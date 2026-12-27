import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26054 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11678031918) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 6641611587432091074604) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 1022439175700070488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177961) (lf 990893083829141536) (lf 16175177961) (lf 16175177961))) (node (node (lf 1646737) (lf 1008905281503756340) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 136347495596086) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470487) (lf 7969822179145682452492) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114393) (lf 990906279042613296) (lf 16712114393) (lf 16712114393))) (node (node (lf 1812111379) (lf 17046683676) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 1022408384273760268) (lf 12416622745) (lf 12416622745)) (node (lf 14832845004) (lf 6493974571253223391252) (lf 14832845004) (lf 14832845004)) (lf 3211553)) (node (node (lf 14698111123) (lf 12080283700) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 124809335013408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465800) (lf 7969849206241004863510) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490145))) (node (node (node (lf 1597573) (lf 14630821978) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8855401020266358947884) (lf 1400995) (lf 1400995)) (node (lf 1071978771065127054) (lf 6124985642184786214924) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007219) (lf 990900780410650656) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 139647037456438) (lf 13624270987) (lf 13624270987)) (node (lf 8855234388183685070992) (lf 1008918473160163404) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 7969669057857863204878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783983) (lf 8191291218610912624696) (lf 17114783983) (lf 17114783983))) (node (node (lf 83417800140907063963435012) (lf 1008918473160097820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661785629) (lf 127558583697422) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465621479638) (lf 7969786154746709934100) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408175)) (node (node (lf 1297054836503805968) (lf 16107044918) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5973286983) (lf 1022424878693253158) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 7674566195271317061658) (lf 1941707) (lf 1941707)) (lf 3457393))) (node (node (node (lf 1220741) (lf 17046683653) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 918829987132964910) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178579145) (lf 8191029985643268849676) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 7674692301558441803812) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891447050372) (lf 136348368306260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 1117024657037197396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103971162662587912732344344) (lf 8191147080333092323342) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 999920076172542012) (lf 3383707) (lf 3383707))) (node (node (lf 963853893275631750) (lf 1080987063388209180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325167) (lf 124809334915092) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1044949472692011028) (lf 123709890961617) (lf 123709890961617)) (lf 3309887)) (node (node (lf 29140078338083) (lf 15435874388) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679563) (lf 1022431476971077688) (lf 1679563) (lf 1679563)) (node (lf 7315693613) (lf 7969822186842263846938) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 335889) (lf 1144008872278605868) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 98961684086836) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369477) (lf 7674566187574735667212) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 990895283255083046) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 139647037456484) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 9150666044325327929434) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558297154224209946) (lf 6936651393026784149524) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178773) (lf 999920077514719312) (lf 3178773) (lf 3178773))) (node (node (lf 12416393367) (lf 136350985551916) (lf 12416393367) (lf 12416393367)) (node (lf 1515681) (lf 1022405086678351898) (lf 1515681) (lf 1515681)) (node (lf 13134604257418382426180) (lf 7010501420816051503126) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424597)) (node (node (lf 56628540203047) (lf 139652607492186) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 1022425980218163268) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974511) (lf 6789140497428692369440) (lf 1974511) (lf 1974511)) (lf 98959536390151)))) (node (node (node (node (lf 155655) (lf 12080021511) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 8855247897879028072492) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 127558584352862) (lf 16040730823) (lf 16040730823)) (node (lf 16175145137) (lf 7305757417884556427296) (lf 16175145137) (lf 16175145137))) (node (node (lf 7379454317793767374980) (lf 1116991672560844852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1117010363385823286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 1044938477038698508) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 127558114213936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 98959670804508) (lf 10134659219) (lf 10134659219)) (node (lf 1116994424494424216) (lf 1022424876948422668) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701915) (lf 7674566191972782178324) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 18143888236557) (lf 12080414772) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163609419908) (lf 1022413883442593828) (lf 112163609419908) (lf 112163609419908)) (node (lf 9150666052579047833768) (lf 7969930271034297679894) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457381))) (node (node (node (lf 1204363) (lf 15033491552) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8855446056262632734764) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 7010429357724455305228) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 990910676015448096) (lf 1859795) (lf 1859795))) (node (node (lf 24740957921293) (lf 1008918475643289676) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482931) (lf 1080976068271964236) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061472918) (lf 6125039686479826386958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148553160883421374) (lf 127558114279480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 83572884127876) (lf 6711574556) (lf 83572884127876) (lf 83572884127876)) (node (lf 1548469) (lf 1022405086275698708) (lf 1548469) (lf 1548469)) (node (lf 53332689952801) (lf 7674674278363839266836) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 15100813457) (lf 117661435084876) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 1022418282294476848) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 6789140494130157486106) (lf 1958059) (lf 1958059)) (lf 3424627))) (node (node (node (lf 122887) (lf 783720902088310828) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 1116988373153251374) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 6789095450437302304780) (lf 1728595) (lf 1728595)) (node (lf 16645005492) (lf 990896382632509476) (lf 16645005492) (lf 16645005492))) (node (node (lf 9961448974183116652550) (lf 1144031961552699399) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 981902373222563926) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 1044938477172916238) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 990910678028714046) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 1144050653250650140) (lf 1677910037) (lf 1677910037)) (node (lf 12819308705) (lf 1022407285433204758) (lf 12819308705) (lf 12819308705)) (node (lf 15101304993) (lf 999920073488187412) (lf 15101304993) (lf 15101304993)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 119861129461846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 127558584041528) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 1044938477978222618) (lf 16175177933) (lf 16175177933)) (lf 3383707))) (node (node (node (lf 598057) (lf 918829990555516974) (lf 598057) (lf 598057)) (node (lf 91277957943850287122137102) (lf 1008905279020630068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544182333624451366932) (lf 6789140486433576091660) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783959) (lf 990906278371524646) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 11677319196) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1144037459110953056) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 5903651739295679725588) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293461) (lf 127558248792158) (lf 3293461) (lf 3293461))) (node (node (lf 14563877013) (lf 112161863598126) (lf 14563877013) (lf 14563877013)) (node (lf 5033730115) (lf 1022424877887946778) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 990883187553255446) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227993)) (node (node (lf 8486285992611741450374) (lf 136354475212896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 1022439174357893188) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 7010510433512864399392) (lf 16040911023) (lf 16040911023)) (lf 8926167068)))) (node (node (node (node (lf 286731) (lf 442375) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 1144008871808253996) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 6936615359831718608908) (lf 16040730767) (lf 16040730767)) (node (lf 974965) (lf 8191201133424225517600) (lf 974965) (lf 974965))) (node (node (lf 1812062219) (lf 119855693643830) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849709) (lf 1144037459110920246) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 990910674673270796) (lf 135804250415303) (lf 135804250415303)) (node (lf 25502318652) (lf 7969840217733447778360) (lf 25502318652) (lf 25502318652))) (node (node (lf 10403111059) (lf 98962757812252) (lf 10403111059) (lf 10403111059)) (node (lf 12819259547) (lf 124809334849548) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195735) (lf 6789140490831622602772) (lf 123710025195735) (lf 123710025195735)) (lf 3162407)) (node (node (lf 33537051025421) (lf 139650057355316) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430036163) (lf 1022425978070679588) (lf 14430036163) (lf 14430036163)) (node (lf 893003) (lf 1044953870872805398) (lf 893003) (lf 893003)) (lf 3457383))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8043591159733843034158) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461164236816) (lf 990873291277369356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 1044957170078826528) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 1080976069681348684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1144031961552699476) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 7969714093854136991758) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040049) (lf 1044942878306500668) (lf 2040049) (lf 2040049))) (node (node (lf 1237015) (lf 139646433132572) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1022413882368851988) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7674692292762348781588) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178809)) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 1022431476434206768) (lf 14027399365) (lf 14027399365)) (node (lf 1071986468854513834) (lf 7969741122048971030554) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424633))) (node (node (node (lf 1171591) (lf 94566926155820) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 9371909855430677545006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 7969687071156861091852) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 1044931881713664038) (lf 8121147479) (lf 8121147479))) (node (node (lf 783705509597364358) (lf 1144034160575987717) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996881045) (lf 9371954913417183887446) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905540248) (lf 8191327224318187470862) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 1044949475913236548) (lf 3244301) (lf 3244301))) (node (node (lf 2214797333) (lf 112161729380396) (lf 2214797333) (lf 2214797333)) (node (lf 12685090993) (lf 1022424877619511318) (lf 12685090993) (lf 12685090993)) (node (lf 15101206689) (lf 7010456384819777716246) (lf 15101206689) (lf 15101206689)) (lf 3227975)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 120958896332860) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 990900780007997466) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1384583) (lf 1008901982968873006) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 8265105214304626065460) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 7969741114352389636108) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 127558114132006) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715085) (lf 688156) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 9372026979807314968678) (lf 1515577) (lf 1515577)) (node (lf 999920078253867210) (lf 6936669407425293664276) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 7969822190145161576596) (lf 123156980039726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 1022408385615937568) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 7674674279463350894614) (lf 135805324288199) (lf 135805324288199)) (lf 3440987)) (node (node (lf 1384489) (lf 16643981412) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 124809335324742) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 6789194540624220913696) (lf 1974385) (lf 1974385)) (lf 9060515868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417387) (lf 1116987273641623596) (lf 1417387) (lf 1417387)) (node (lf 1071978771065159878) (lf 5534689831825006821388) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13651122103079349665842) (lf 990899680899006496) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11476770955) (lf 136348368306230) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 1117024657037197366) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068487) (lf 6936642382528994508814) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640414) (lf 990896383974686776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 5637586972) (lf 14161240211) (lf 14161240211)) (node (lf 104466222497946) (lf 1022413881966198798) (lf 104466222497946) (lf 104466222497946)) (node (lf 14967070935) (lf 6936723450620822208532) (lf 14967070935) (lf 14967070935)) (lf 3408169)) (node (node (lf 33537050976269) (lf 14630469686) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 1022413883576811558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 6493974574551758274586) (lf 811083) (lf 811083)) (lf 3285391))) (node (node (node (lf 172037) (lf 16643981317) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 981880382318624814) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 6936651388628737638412) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 6936804524210208047140) (lf 8121131061) (lf 8121131061))) (node (node (lf 112711552868493) (lf 123154228576340) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 123152013983828) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 990883187016384526) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8191291220809935880252) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 1008926169741606940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 174830805049390) (lf 1022425976996937748) (lf 174830805049390) (lf 174830805049390)) (node (lf 15101321433) (lf 990896381558767636) (lf 15101321433) (lf 15101321433)) (lf 3309881)) (node (node (lf 11476983971) (lf 14362001492) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1022420481854636088) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 7010555466210603302938) (lf 7584194637) (lf 7584194637)) (lf 3375485))) (node (node (node (lf 57349) (lf 94566926286892) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 8486511175887282241582) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 6493974566855176880140) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 1044936279760240678) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473615) (lf 1144037459580928096) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 8855446081551400173658) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 6051207677487115059220) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 990910678565584966) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 123156845821996) (lf 5972959257) (lf 5972959257)) (node (lf 1548465) (lf 120956346195990) (lf 1548465) (lf 1548465)) (node (lf 843875) (lf 6789122477532624715798) (lf 843875) (lf 843875)) (lf 3244369)) (node (node (lf 810742502202318980) (lf 14630551642) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12249124496039062568972) (lf 1022431477373730878) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1044953871141240858) (lf 8523735143) (lf 8523735143)) (lf 94566925828124))) (node (node (node (lf 1384581) (lf 98964972421172) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 8855446060660679245876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 7010555458514021908492) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130793) (lf 7969840213335401267248) (lf 16712130793) (lf 16712130793))) (node (node (lf 14027071633) (lf 819228) (lf 14027071633) (lf 14027071633)) (node (lf 94300641405253634983526424) (lf 1022399588180606988) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709890977997) (lf 990876590349172756) (lf 123709890977997) (lf 123709890977997)) (lf 3244315)) (node (node (lf 10404368996933625331722) (lf 136351119769646) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55530505150531) (lf 1022421579755667488) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 7969840199041750106134) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 3288670245) (lf 139653412798566) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 124809335406672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792527724592) (lf 6936804522011184791584) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 139647037456412))))) (node (node (node (node (node (lf 155653) (lf 11677319175) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 7895990184446622285868) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 127558584303704) (lf 14966989003) (lf 14966989003)) (node (lf 16175177937) (lf 8191183119025716002848) (lf 16175177937) (lf 16175177937))) (node (node (lf 1384601) (lf 98964972798004) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 139646433132598) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 990893082486964236) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712016089) (lf 990910677089189936) (lf 16712016089) (lf 16712016089))) (node (node (lf 3422724115) (lf 810742494416699420) (lf 3422724115) (lf 3422724115)) (node (lf 16711622837) (lf 1022413881831981068) (lf 16711622837) (lf 16711622837)) (node (lf 15034196172) (lf 6789122476433113088020) (lf 15034196172) (lf 15034196172)) (lf 3244321)) (node (node (lf 14698111115) (lf 117659824472116) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 1022439171941974048) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117024664621465768) (lf 990896381692985366) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3514795))) (node (node (node (lf 1138823) (lf 14630838362) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 9150548925446248644652) (lf 1400971) (lf 1400971)) (node (lf 1071978770662473870) (lf 6493920523659648335884) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023651) (lf 7969930276531855818784) (lf 2023651) (lf 2023651))) (node (node (lf 11476885643) (lf 112159112200268) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1117004865827668044) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 6125012664882062114830) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783967) (lf 990910677626060856) (lf 17114783967) (lf 17114783967))) (node (node (lf 83418980732527781374738436) (lf 1144026463994478620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094074925) (lf 675621314609987604) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 990888684977258516) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 1297089471455625232) (lf 16643981366) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 1022431475763118118) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 7969714100451206758426) (lf 1941675) (lf 1941675)) (lf 3482023))) (node (node (node (lf 1351813) (lf 17046741118) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 8265060175009817395246) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 5903651734897633214476) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564533) (lf 7969840206738331500580) (lf 7852564533) (lf 7852564533))) (node (node (lf 918828891648401540) (lf 981902375437156438) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 1144046255204073556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103972048137830297584074776) (lf 7674692289463813898254) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 127558114312252) (lf 3178761) (lf 3178761))) (node (node (lf 117657945956486) (lf 1144037459110920220) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819341473) (lf 1022439171136667668) (lf 12819341473) (lf 12819341473)) (node (lf 15101305049) (lf 990910675210141716) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 29140078370853) (lf 16107044948) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (node (lf 893005) (lf 990893083426488346) (lf 893005) (lf 893005)) (lf 3506557))) (node (node (node (lf 598033) (lf 810743599364210734) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 1008905279020384308) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 7969714092754625363980) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 8191201136722760400934) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 1144040757645852679) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 9372026973210245202010) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558295504352788506) (lf 7010438369321756573716) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 127558114476112) (lf 3195157) (lf 3195157))) (node (node (lf 14563877015) (lf 139649520484396) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 1022413882771505178) (lf 1450145) (lf 1450145)) (node (lf 13134604257418382426148) (lf 6936723451720333836310) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133)) (node (node (lf 88858040197222780681601030) (lf 15033204832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 1022431477776384068) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 6936714450018637217824) (lf 16175194287) (lf 16175194287)) (lf 98965106622492)))) (node (node (node (node (lf 286727) (lf 12080701492) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 9150395803058917769260) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 5903597691702104670220) (lf 14027382927) (lf 14027382927)) (node (lf 132506789224625) (lf 7674692299359418548256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1138699) (lf 1144013270325116980) (lf 1138699) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1144031961552699446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 990896381021896716) (lf 122610110881991) (lf 122610110881991)) (node (lf 9187586568371679461560) (lf 1044957171152568368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403094675) (lf 918833285130780700) (lf 10403094675) (lf 10403094675)) (node (lf 12819341467) (lf 1022425976460066828) (lf 12819341467) (lf 12819341467)) (node (lf 69825498701911) (lf 7969714097152671875092) (lf 69825498701911) (lf 69825498701911)) (lf 3227941)) (node (node (lf 33537319477275) (lf 126455917625396) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 1022418281489170468) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 990906277297782806) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359079))) (node (node (node (lf 1335435) (lf 819205) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 9371954890327439704108) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632368042000) (lf 7231790286609372577804) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 1044953871543894048) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 112159112331340) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170915) (lf 9150666036628746534988) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 6493974567954688507918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089209) (lf 7969849227131725791292) (lf 2089209) (lf 2089209))) (node (node (lf 810731505810817156) (lf 126450682986524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548461) (lf 1022407285298987028) (lf 1548461) (lf 1548461)) (node (lf 53332287299617) (lf 7969822183543728963604) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 123156108083344) (lf 119860458373196) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 1022420481317765168) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 7969732114849716273178) (lf 1859787) (lf 1859787)) (lf 3252619))) (node (node (node (lf 188423) (lf 810742499852582956) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 963865984480493614) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 6936669403027247153164) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 990910676283883556) (lf 2023543) (lf 2023543))) (node (node (lf 1215997189231337478) (lf 1035947769988956250) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103916265447573) (lf 9371927891819419615318) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 990896381156114446) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293449) (lf 8191327250706466537534) (lf 3293449) (lf 3293449))) (node (node (lf 2214797335) (lf 95669054717996) (lf 2214797335) (lf 2214797335)) (node (lf 1564857) (lf 1022408384944848918) (lf 1564857) (lf 1564857)) (node (lf 15101272273) (lf 127558113984532) (lf 15101272273) (lf 15101272273)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 123159664394326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794251) (lf 1022424880169648188) (lf 1794251) (lf 1794251)) (node (lf 16175177901) (lf 7969849208440028119066) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 95666437783598) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 98962758074420) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623764) (lf 990882087370522636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 990910676418101286) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715087) (lf 12080021532) (lf 10805715087) (lf 10805715087)) (node (lf 34638307680295) (lf 9371981940512506298464) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510733373595) (lf 6125012668180596998164) (lf 121510733373595) (lf 121510733373595)) (lf 3162391)) (node (node (lf 12416458905) (lf 11677630510) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 1022431474957811738) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 7969786155846221561878) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277145)) (node (node (lf 1035920284480454790) (lf 139653010145376) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 127558584139844) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 7969741125347505913888) (lf 2089199) (lf 2089199)) (lf 117656804573212)))) (node (node (node (node (lf 548875) (lf 1105974) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 9150503889449974857772) (lf 15637881001) (lf 15637881001)) (node (lf 14966939847) (lf 7010402336126691033100) (lf 14966939847) (lf 14966939847)) (node (lf 958547) (lf 1044938478380875808) (lf 958547) (lf 958547))) (node (node (lf 5033287691) (lf 123154228576310) (lf 5033287691) (lf 5033287691)) (node (lf 11879702697) (lf 139646433263670) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 999920072951316492) (lf 119311441649815) (lf 119311441649815)) (node (lf 25502253116) (lf 990895284463042616) (lf 25502253116) (lf 25502253116))) (node (node (lf 12013723795) (lf 1035926877187244060) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 1022439170599796748) (lf 12819194011) (lf 12819194011)) (node (lf 15101321435) (lf 7010501419716539875348) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 18143888187405) (lf 13690830902) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 1022431475628900388) (lf 15503777987) (lf 15503777987)) (node (lf 909411) (lf 999920073622405142) (lf 909411) (lf 909411)) (lf 3359083))) (node (node (node (lf 1597603) (lf 16107217008) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 8264952088618760306734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432137) (lf 1044916486805815308) (lf 14027432137) (lf 14027432137)) (node (lf 991349) (lf 7010510435711887654948) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098436) (lf 1117004866700378188) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638579237) (lf 1008926169741606996) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 990879888481452046) (lf 53332287348809) (lf 53332287348809)) (node (lf 2040033) (lf 990900782289698876) (lf 2040033) (lf 2040033))) (node (node (lf 47832446984211) (lf 981902372551442460) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823216672815) (lf 1022418280415428628) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212121) (lf 7969840197942238478356) (lf 123710025212121) (lf 123710025212121)) (lf 3211577)) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1022435874480783408) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 990883187821690906) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 1237127) (lf 963864887183458348) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 8265123225404600696878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 990876589812301836) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 6936804525309719674918) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1144034160575987719) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 9372026971011221946454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867454570648) (lf 999920073085534222) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260685) (lf 1044953873959813188) (lf 3260685) (lf 3260685))) (node (node (lf 3825410069) (lf 11543412780) (lf 3825410069) (lf 3825410069)) (node (lf 12685090977) (lf 1022425977131155478) (lf 12685090977) (lf 12685090977)) (node (lf 8302034753247350751392) (lf 7969687076654419230742) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260743)) (node (node (lf 774711505958748292) (lf 136353804124246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 124809335242812) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 990906277566218266) (lf 7584211047) (lf 7584211047)) (lf 229381))) (node (node (node (lf 1646727) (lf 95666437914670) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 8265123228703135580212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721043) (lf 990883186882166796) (lf 52232775721043) (lf 52232775721043)) (node (lf 1693419988264583224) (lf 990893084902883376) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11879456909) (lf 14362001436) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 1022395190134030348) (lf 31339772813353) (lf 31339772813353)) (node (lf 999920078253801626) (lf 7010456383720266088468) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293463)) (node (node (lf 1269787) (lf 11677761582) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1022413883174158368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 990893083158052886) (lf 128108608413863) (lf 128108608413863)) (lf 3490139)) (node (node (lf 2751782949) (lf 17046683748) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 1022439174492110918) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 7674638256163890004000) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 126452897726492)))) (node (node (node (node (lf 1138821) (lf 1106004) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 8265105209906579554348) (lf 11745452195) (lf 11745452195)) (node (lf 999913480043151502) (lf 5682263784414951669772) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023669) (lf 1044942876427452448) (lf 2023669) (lf 2023669))) (node (node (lf 13624254603) (lf 139646432886789) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 1144046255204073526) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 7010429358823966933006) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 990899682509619256) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 123151745204252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366039781530) (lf 1022424877082640398) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202699612375) (lf 7010510426915794632724) (lf 140202699612375) (lf 140202699612375)) (lf 3375405)) (node (node (lf 10478020867438799962132) (lf 15033172022) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1646665) (lf 1022418281623388198) (lf 1646665) (lf 1646665)) (node (lf 13355938164704931299370) (lf 6789122479731647971354) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3375473))) (node (node (node (lf 303109) (lf 16644087928) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 1008901980485500974) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 7010438364923710062604) (lf 15101206729) (lf 15101206729)) (node (lf 958565) (lf 7674674287159932289060) (lf 958565) (lf 958565))) (node (node (lf 774698310208405636) (lf 123151745449991) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 1035951066443415636) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865737) (lf 7674638246268285353998) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 1044949475376365628) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044238889312262) (lf 1144034160575987740) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564847) (lf 1022431474555158548) (lf 1564847) (lf 1564847)) (node (lf 15101321425) (lf 990899680093700116) (lf 15101321425) (lf 15101321425)) (lf 3162431)) (node (node (lf 12013854883) (lf 14630469716) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 882806688678707256) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 7969786158045244817434) (lf 7584194605) (lf 7584194605)) (lf 3391869))) (node (node (node (lf 139271) (lf 1035922481221517356) (lf 139271) (lf 139271)) (node (lf 26941189349415) (lf 9371954891426951331886) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 6789122472035066576908) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7010609516003201613862) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957263) (lf 1144037459715145824) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 9371954915616207143002) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 6124994653782087483412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 999920076843630662) (lf 3244303) (lf 3244303))) (node (node (lf 5973155865) (lf 11543543852) (lf 5973155865) (lf 5973155865)) (node (lf 1548449) (lf 124809334931478) (lf 1548449) (lf 1548449)) (node (lf 1892579) (lf 7010483406417541988374) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (node (lf 121510062301387) (lf 1022435875420307518) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 999920073890840602) (lf 7449927727) (lf 7449927727)) (lf 95666437472284))) (node (node (node (lf 1646725) (lf 918833288956182580) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 9371954894725486215220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65427317923927) (lf 7674638245168773726220) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712130777) (lf 990895283926171696) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027202705) (lf 15435874332) (lf 14027202705) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 1022401787203895308) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123160135155916) (lf 1044919785877618708) (lf 123160135155916) (lf 123160135155916)) (lf 3391773)) (node (node (lf 1270064574820999186) (lf 139649654702126) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 55531042054213) (lf 1022424878290599968) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 990895282181341206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375457)) (node (node (lf 3825541157) (lf 136355548954736) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1022439175163199568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194345) (lf 7010591498306157215776) (lf 16175194345) (lf 16175194345)) (lf 11543814188))))) (node (node (node (node (node (lf 548869) (lf 11678048302) (lf 548869) (lf 548869)) (node (lf 12416524455) (lf 7896017206044386557996) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 124809469722718) (lf 14027415695) (lf 14027415695)) (node (lf 16175177905) (lf 1044936279357587488) (lf 16175177905) (lf 16175177905))) (node (node (lf 1646745) (lf 1035926879268028468) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 1035945568885194806) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 7969840193544191967244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712016057) (lf 8191327243009885143088) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570207763) (lf 1008900880973791260) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 1022418279878557708) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 6936696429023057936404) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 119857170497674) (lf 119858847760436) (lf 119857170497674) (lf 119857170497674)) (node (lf 109964384813188) (lf 127558583844896) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080992019110232232) (lf 8191210135125922136086) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375461))) (node (node (node (lf 1204359) (lf 15033475168) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 6789068428839538032652) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 990906277968871456) (lf 2023635) (lf 2023635))) (node (node (lf 13624369291) (lf 963882479369502796) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 9150548943038434689100) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 6936669404126758780942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114718431) (lf 8191327247407931654200) (lf 17114718431) (lf 17114718431))) (node (node (lf 83418980840616371656237060) (lf 117653516222492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094074909) (lf 1022399588717477908) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 6936804515414115024916) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 10625756950164750401552) (lf 17046683702) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286981) (lf 124809335062566) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 990879889286758426) (lf 1958115) (lf 1958115)) (lf 3359091))) (node (node (node (lf 1613957) (lf 17046683655) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 963865983540953134) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178579089) (lf 6125012663782550487052) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852433461) (lf 990895283120865316) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 1008923973335646294) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 1144050653250650196) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 7969840194643703595022) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 8191246185913173721150) (lf 3211529) (lf 3211529))) (node (node (lf 117657878806662) (lf 131948912345116) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564861) (lf 127558583746580) (lf 1564861) (lf 1564861)) (node (lf 123709890961569) (lf 8191327227616722354196) (lf 123709890961569) (lf 123709890961569)) (lf 3547567)) (node (node (lf 55528894341157) (lf 16643981396) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 120958627897400) (lf 14698520779) (lf 14698520779)) (node (lf 892973) (lf 7969840201240773361690) (lf 892973) (lf 892973)) (lf 3539325))) (node (node (node (lf 335897) (lf 95666437537838) (lf 335897) (lf 335897)) (node (lf 91276186993368266130636814) (lf 1144013269854765108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972254741) (lf 990879888347234316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 7674701309857208188966) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 1144050653720461432) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 9372063002007264231514) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350227) (lf 7969669061156398088212) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227925) (lf 999920078051590232) (lf 3227925) (lf 3227925))) (node (node (lf 10805780629) (lf 98967723868206) (lf 10805780629) (lf 10805780629)) (node (lf 855787295642878112) (lf 1022418280818081818) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076771388835266596) (lf 7674593214670058078230) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 1022435875822960708) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 990882088712699936) (lf 17114718439) (lf 17114718439)) (lf 8925921308)))) (node (node (node (node (lf 548871) (lf 442373) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 9371756731943835041836) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 6124958620587021942796) (lf 16040845521) (lf 16040845521)) (node (lf 16174948529) (lf 7969840204539308245024) (lf 16174948529) (lf 16174948529))) (node (node (lf 1006739467) (lf 112159112134710) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526761) (lf 1117012562409111606) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653084887) (lf 990900779068473356) (lf 135804653084887) (lf 135804653084887)) (node (lf 25502318700) (lf 7010609525898806263864) (lf 25502318700) (lf 25502318700))) (node (node (lf 12013707411) (lf 98961684070428) (lf 12013707411) (lf 12013707411)) (node (lf 12685041819) (lf 1022431474018287628) (lf 12685041819) (lf 12685041819)) (node (lf 69825364451415) (lf 990879888884105236) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664485213765386246) (lf 1022420480512458788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909421) (lf 990910675344359446) (lf 909421) (lf 909421)) (lf 3408231))) (node (node (node (lf 1597579) (lf 1106020) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1080958476085919788) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226405969936) (lf 7674512144379207122956) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 999920074293493792) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 112159246549068) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 9372026965513663807564) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 6936696425724523053070) (lf 1777753) (lf 1777753)) (node (lf 2089201) (lf 990896384243122236) (lf 2089201) (lf 2089201))) (node (node (lf 98966046916740) (lf 131948912214044) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 1022408384810631188) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 990893083023835156) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424565)) (node (node (lf 1335331) (lf 123158993305676) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1022424879364341808) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 6936723453919357091866) (lf 1859755) (lf 1859755)) (lf 3375481))) (node (node (node (lf 319495) (lf 94566925910060) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 8855401021365870575662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 999920074561929252) (lf 8523817079) (lf 8523817079))) (node (node (lf 11745239183) (lf 1080983766262743130) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 8486511197877514797142) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043033) (lf 990906276760911886) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326217) (lf 999920076306759742) (lf 3326217) (lf 3326217))) (node (node (lf 3825410071) (lf 98967589650476) (lf 3825410071) (lf 3825410071)) (node (lf 1564849) (lf 1022413882503069718) (lf 1564849) (lf 1564849)) (node (lf 123709622460577) (lf 6125012669280108625942) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 99517413499043) (lf 14362116182) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663115) (lf 1022431477239513148) (lf 1663115) (lf 1663115)) (node (lf 15906480301) (lf 990896381961420826) (lf 15906480301) (lf 15906480301)) (lf 3441023))) (node (node (node (lf 1187975) (lf 963865986695086126) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 1080962874132299828) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 6936723446222775697420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1144050661371723990) (lf 8191327237512327004198) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11879456911) (lf 442396) (lf 11879456911) (lf 11879456911)) (node (lf 34638307680279) (lf 9372063005305799114848) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 6493947549655459119124) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 14563942553) (lf 117659421818926) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 124809334964250) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 990888685111476246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359067)) (node (node (lf 1035923583082487942) (lf 15435874404) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323533) (lf 1022431477910601798) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 990883188224344096) (lf 17114718383) (lf 17114718383)) (lf 123151744991237)))) (node (node (node (node (lf 286739) (lf 13691297868) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 963864884029325356) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 7674485122781442850828) (lf 14966907023) (lf 14966907023)) (node (lf 974931) (lf 990896382364074016) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 8926298166) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 1117019159478976566) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631495) (lf 127558113918988) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 1044938479991488568) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 1080962874132037660) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563498) (lf 127558583681036) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101321431) (lf 7674584206371291693076) (lf 15101321431) (lf 15101321431)) (lf 3260711)) (node (node (lf 33537319477269) (lf 688182) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023044291) (lf 124809335046180) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 127558114000918) (lf 909387) (lf 909387)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 16107044871) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 95663149203502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206733) (lf 6051207673089068548108) (lf 15101206733) (lf 15101206733)) (node (lf 8121131109) (lf 990888686051000356) (lf 8121131109) (lf 8121131109))) (node (node (lf 112709673787531) (lf 1144026464464650316) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 1117012562409111636) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 1044923084009897998) (lf 66526963769431) (lf 66526963769431)) (node (lf 1974497) (lf 7969930291925018607676) (lf 1974497) (lf 1974497))) (node (node (lf 10256632912558071889926) (lf 1008923970718318620) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 174826577117230) (lf 1022420479438716948) (lf 174826577117230) (lf 174826577117230)) (node (lf 15101321437) (lf 990895282047123476) (lf 15101321437) (lf 15101321437)) (lf 3227961)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 124809335144496) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 6789194537325686030362) (lf 7584194661) (lf 7584194661)) (lf 3187075))) (node (node (node (lf 1368199) (lf 981879285692973100) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 9150566940944269787182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1044919785340747788) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 7674674288259443916838) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140973581) (lf 123154362826848) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 9372062999808240975958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9150593986187843141784) (lf 127558113935374) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293453) (lf 999920076709412932) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 117659287601196) (lf 5972893717) (lf 5972893717)) (node (lf 1548473) (lf 1022431474689376278) (lf 1548473) (lf 1548473)) (node (lf 1859683) (lf 990876590483390486) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 810740302977712260) (lf 139652339056726) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 127558584074300) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 1044949473094664218) (lf 8523751535) (lf 8523751535)) (lf 1089564))) (node (node (node (lf 1187973) (lf 1080959577006932014) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1008905279289163828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587207) (lf 6789194529629104635916) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466033208) (lf 1044936280431329328) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940557) (lf 14630469660) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 666609717308719116) (lf 66524279136309) (lf 66524279136309)) (node (lf 990912328639266970) (lf 7674539170375017906196) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162395)) (node (node (lf 50029725442067) (lf 126455514972206) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 1022418281220735008) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7010609507207108591638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244383)) (node (node (lf 3288670247) (lf 131956831289446) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 127558584156230) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171696) (lf 7969786161343779700768) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 136348502523932)))) (node (node (node (node (lf 1204357) (lf 14362386518) (lf 1204357) (lf 1204357)) (node (lf 1433771) (lf 963864884968865836) (lf 1433771) (lf 1433771)) (node (lf 1071971074081079438) (lf 5903624713299868942348) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007267) (lf 7674737335355692335136) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 139646903238710) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1144050653250650166) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 990873291411587086) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563509310) (lf 7969930289725995352120) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 139646432886812) (lf 1220629) (lf 1220629)) (node (lf 104465551409306) (lf 1022431474152505358) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114587355) (lf 6936768486617095995412) (lf 17114587355) (lf 17114587355)) (lf 3457325)) (node (node (lf 10478020865789331144716) (lf 819254) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4899528773) (lf 1022420480646676518) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 6936696432321592819738) (lf 1958125) (lf 1958125)) (lf 3408241))) (node (node (node (lf 565253) (lf 16643981319) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 1116988373153005614) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 7969669056758351577100) (lf 16174948553) (lf 16174948553)) (node (lf 958549) (lf 990893084097576996) (lf 958549) (lf 958549))) (node (node (lf 918813498284261508) (lf 8926298196) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 1080987063388209236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426865689) (lf 7969786151448175050766) (lf 66526426865689) (lf 66526426865689)) (node (lf 3416479) (lf 990910677894496316) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 123152013983772) (lf 118207768879251) (lf 118207768879251)) (node (lf 2089151) (lf 1022435872601735188) (lf 2089151) (lf 2089151)) (node (lf 123710025113761) (lf 990900779605344276) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 8338730055520019054755) (lf 15033172052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1022424879901212728) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 990888685379911706) (lf 893029) (lf 893029)) (lf 3416479))) (node (node (node (lf 204807) (lf 1080958477495304236) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 8855473078959908634670) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569875) (lf 6936696424625011425292) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7674692302657953431590) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 131950321729636) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 1080983764853358682) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275530) (lf 6493929535256949604372) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 990910679236673616) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 126455380754476) (lf 10268893333) (lf 10268893333)) (node (lf 12416589985) (lf 1022439171270885398) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 7969714098252183502870) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 56628540153895) (lf 131956025983066) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 120959030550590) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 127558114033690) (lf 8523735087) (lf 8523735087)) (lf 95666571690012))) (node (node (node (lf 1253521) (lf 98964972666932) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 9372026952319524274228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 990888684440387596) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130745) (lf 1044938479454617648) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 16107044892) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 1022405085738827788) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15034196186) (lf 6051252713483388846100) (lf 15034196186) (lf 15034196186)) (lf 3490077)) (node (node (lf 1270064574820999178) (lf 12080037940) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 55531042086981) (lf 1022431475360464928) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1044938477709787158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225)) (node (node (lf 3825606697) (lf 139654083887216) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 127558584238160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 7674674284960909033504) (lf 16175194321) (lf 16175194321)) (lf 11543830572))))) (node (node (node (node (node (lf 90119) (lf 12080685108) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 8264952087519248678956) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 15571116252) (lf 14966988999) (lf 14966988999)) (node (lf 16175145169) (lf 7231970441589584003104) (lf 16175145169) (lf 16175145169))) (node (node (lf 1646761) (lf 1080962875541815348) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 1080981565829988406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 990895281510252556) (lf 122610110882003) (lf 122610110882003)) (node (lf 16711884985) (lf 999920075367235632) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812127763) (lf 1144008871808172060) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1022420478901846028) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 7010483405318030360596) (lf 53332690034775) (lf 53332690034775)) (lf 3178789)) (node (node (lf 18143888236565) (lf 123157382692916) (lf 18143888236565) (lf 18143888236565)) (node (lf 112163408068740) (lf 1022408385884373028) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117020816129196200) (lf 990900779739562006) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424613))) (node (node (node (lf 1597575) (lf 15033171975) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8486511174787770613804) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 6936642381429482881036) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 1044949473497317408) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 981896877879017548) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1008918473428697164) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 7010456380421731205134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114587327) (lf 999920075904106552) (lf 17114587327) (lf 17114587327))) (node (node (lf 810731505810817156) (lf 123151745450012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094009373) (lf 1022401787740766228) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 7010591491709087449108) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 15100813465) (lf 13690896460) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 127558583894054) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1044923084815204378) (lf 1958091) (lf 1958091)) (lf 3391859))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1008901980485746734) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609772716176) (lf 6493947545257412608012) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114357) (lf 1044938478649311268) (lf 16712114357) (lf 16712114357))) (node (node (lf 1215980696489771014) (lf 1080981567239487574) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 99517816152213) (lf 8265123247394833252438) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 990895281644470286) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 990906279982137406) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 1144046255204073500) (lf 1253401) (lf 1253401)) (node (lf 12819308721) (lf 1022405086409916438) (lf 12819308721) (lf 12819308721)) (node (lf 15101305041) (lf 1044953870738587668) (lf 15101305041) (lf 15101305041)) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 17046683732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 124809335210040) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 990895282449776666) (lf 7315497005) (lf 7315497005)) (lf 3359103))) (node (node (node (lf 598041) (lf 918829990421299246) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169894) (lf 8265060178308352278580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623812) (lf 1044923083875680268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783975) (lf 990896382766727206) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 11543085084) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 1080987063388242016) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 990874391325884436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 127558114541656) (lf 3277077) (lf 3277077))) (node (node (lf 12416393365) (lf 11677384750) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1022420479841370138) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7969741119849947774998) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178841)) (node (node (lf 783718705347707014) (lf 131956428636256) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 124809335308356) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 6789149504627947126816) (lf 1958119) (lf 1958119)) (lf 112159112134684)))) (node (node (node (node (lf 155659) (lf 1089590) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1008900880973873196) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 6493893502061884063756) (lf 14966988943) (lf 14966988943)) (node (lf 8892402629997261095088) (lf 990895282852429856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812045835) (lf 8926167094) (lf 1812045835) (lf 1812045835)) (node (lf 11879702701) (lf 1080987063388209206) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 990906276626694156) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914994790460) (lf 7674692312553558081592) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14161191059) (lf 1008905279020367900) (lf 14161191059) (lf 14161191059)) (node (lf 12684976283) (lf 1022435872064864268) (lf 12684976283) (lf 12684976283)) (node (lf 1576312652513886294) (lf 1044923084412551188) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3309861)) (node (node (lf 33537051025429) (lf 136351522422836) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512067) (lf 1022424878559035428) (lf 13490512067) (lf 13490512067)) (node (lf 893027) (lf 8191327228716233981974) (lf 893027) (lf 893027)) (lf 3424615))) (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 7527082325669036064814) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716473473078722576) (lf 7969660049559096819724) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1108019663920054450) (lf 127558114082848) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 80999653353768227677749252) (lf 1035940073407561804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 1008923970718318676) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 7674566188674247294990) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089185) (lf 1044939579771568188) (lf 2089185) (lf 2089185))) (node (node (lf 98966248267908) (lf 136347495596060) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685058221) (lf 792714904921833492) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315872) (lf 1044936278552281108) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522869)) (node (node (lf 2617548835) (lf 13691027532) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022425978875985968) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7010510430214329516058) (lf 1663147) (lf 1663147)) (lf 3408249))) (node (node (node (lf 581639) (lf 918828890909671468) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 9150548926545760272430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 7674539165976971395084) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 990888686185218086) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 1117012563281772634) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 8855446079352376918102) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570696) (lf 990910674807488526) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195149) (lf 127558114328638) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 11543167020) (lf 5972893719) (lf 5972893719)) (node (lf 1564833) (lf 1022418280549646358) (lf 1564833) (lf 1564833)) (node (lf 15101272225) (lf 6936669408524805292054) (lf 15101272225) (lf 15101272225)) (lf 3211591)) (node (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504387) (lf 1022435875286089788) (lf 14698504387) (lf 14698504387)) (node (lf 131957301805228) (lf 990899680496353306) (lf 131957301805228) (lf 131957301805228)) (lf 3473791))) (node (node (node (lf 1253511) (lf 981880385204600878) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 1116991671688134708) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486509076) (lf 7010510422517748121612) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 999920074696146982) (lf 2039929) (lf 2039929))) (node (node (lf 14026940559) (lf 13690830876) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 1144046255204073572) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 6789095454835348815892) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 14564139161) (lf 119858445107246) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 127558583795738) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 6936804516513626652694) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 1035923583015338118) (lf 16107044964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629957) (lf 1022435875957178438) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958063) (lf 1044926383752790048) (lf 1958063) (lf 1958063)) (lf 123151744991239)))) (node (node (node (node (lf 548883) (lf 13691314252) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 1008900880974118956) (lf 11745468587) (lf 11745468587)) (node (lf 16040845455) (lf 990869992742436876) (lf 16040845455) (lf 16040845455)) (node (lf 811059) (lf 1044939577892519968) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 131950321729590) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 1144040757645852726) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 6124985643284297842702) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438225983) (lf 7674701319752812838968) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 1144013269854748700) (lf 12013756563) (lf 12013756563)) (node (lf 104466222563482) (lf 1022405085873045518) (lf 104466222563482) (lf 104466222563482)) (node (lf 17114603743) (lf 6789149498030877360148) (lf 17114603743) (lf 17114603743)) (lf 3309863)) (node (node (lf 33537319477261) (lf 14362001462) (lf 33537319477261) (lf 33537319477261)) (node (lf 15503909063) (lf 127558583877668) (lf 15503909063) (lf 15503909063)) (node (lf 909355) (lf 6125039693076896153626) (lf 909355) (lf 909355)) (lf 3457387))) (node (node (node (lf 106501) (lf 16107233392) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 963865983540707374) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948557) (lf 6124994649384040972300) (lf 16174948557) (lf 16174948557)) (node (lf 8121131093) (lf 1044931881579446308) (lf 8121131093) (lf 8121131093))) (node (node (lf 112711552835723) (lf 123151745449989) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286613) (lf 1144034160575987796) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 7010501416418004992014) (lf 66526426882121) (lf 66526426882121)) (node (lf 139654621692128) (lf 990906279847919676) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10256777027746147745798) (lf 1144031961552699420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 174830805049398) (lf 1022424877485293588) (lf 174830805049398) (lf 174830805049398)) (node (lf 123710025212065) (lf 1044938477575569428) (lf 123710025212065) (lf 123710025212065)) (lf 3277113)) (node (node (lf 12013838499) (lf 139651667968076) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 127558583975984) (lf 14564335817) (lf 14564335817)) (node (lf 925805) (lf 6936768489915630878746) (lf 925805) (lf 925805)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1008900883457245228) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1008901980754280494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 6125039685380314759180) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 990893084231794726) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731791) (lf 1117015861816655968) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 1008926170010091610) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454455960) (lf 5903633724897170210836) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162383) (lf 990906280519008326) (lf 3162383) (lf 3162383))) (node (node (lf 3825475609) (lf 119858310889516) (lf 3825475609) (lf 3825475609)) (node (lf 12685025441) (lf 1022435872735952918) (lf 12685025441) (lf 12685025441)) (node (lf 827491) (lf 6125039690877872898070) (lf 827491) (lf 827491)) (lf 3457357)) (node (node (lf 810742502000967812) (lf 123159932829786) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 1022424880303865918) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 990910675612794906) (lf 7584210991) (lf 7584210991)) (lf 1105948))) (node (node (node (lf 1253509) (lf 1116988374025961518) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 8486511179185817124916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587159) (lf 6936768482219049484300) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693419988130136120) (lf 7674692308155511570480) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 11879587985) (lf 15033171996) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1022398488668962828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999919527894007962) (lf 7969687075554907602964) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195163)) (node (node (lf 50029725442059) (lf 131953073193006) (lf 50029725442059) (lf 50029725442059)) (node (lf 46734412128323) (lf 1022420480244023328) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394278) (lf 7674692293861860409366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 3825541159) (lf 136354877866086) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 1022435876628267088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 990888685782564896) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 139646903238684)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 8486466138791496826924) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 6051198665889813790732) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007251) (lf 7969885240535582031904) (lf 2007251) (lf 2007251))) (node (node (lf 11476787339) (lf 139646432886791) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 963882476215369804) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 6124994650483552600078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884026638398) (lf 990906279579484216) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46732801187861) (lf 112155823800348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 124809334865934) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7010555462912068419604) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 1318945) (lf 15435874358) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1022421580158320678) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 7010483408616565243930) (lf 1941731) (lf 1941731)) (lf 3441009))) (node (node (node (lf 1155205) (lf 16644104312) (lf 1155205) (lf 1155205)) (node (lf 103915460059277) (lf 1144009971319881774) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948497) (lf 990874390789013516) (lf 16174948497) (lf 16174948497)) (node (lf 958517) (lf 1044936279626022948) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 131950321729620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 1144037459110920276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769417) (lf 990888684574605326) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 8191327249606954909756) (lf 3514795) (lf 3514795))) (node (node (lf 83573018345606) (lf 1035951066443415580) (lf 83573018345606) (lf 83573018345606)) (node (lf 17114325167) (lf 120956211978260) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 990906277163565076) (lf 15101321377) (lf 15101321377)) (lf 3277119)) (node (node (lf 1351717) (lf 819284) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1022425979412856888) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 6936804518712649908250) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 204817) (lf 1116987274514333740) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 9371981913024715604014) (lf 26941189316623) (lf 26941189316623)) (node (lf 981902380672499858) (lf 7010483400919983849484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 7969840207837843128358) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 139646903238756) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930803) (lf 9371981937213971415130) (lf 34638441930803) (lf 34638441930803)) (node (lf 1558297154224275482) (lf 6789077440436839301140) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 1044953874765119568) (lf 3326223) (lf 3326223))) (node (node (lf 10805780631) (lf 131952938975276) (lf 10805780631) (lf 10805780631)) (node (lf 1515697) (lf 127558583762966) (lf 1515697) (lf 1515697)) (node (lf 1859747) (lf 990879889018322966) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 56628540137507) (lf 136354072559706) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 127558584090686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 6493992592248802672672) (lf 16175194343) (lf 16175194343)) (lf 98964972404764))) (node (node (node (lf 1384593) (lf 981883683739484212) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 1117004865827602486) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 6936804511016068513804) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114409) (lf 990896383437815856) (lf 16712114409) (lf 16712114409))) (node (node (lf 1543675923) (lf 16643981340) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 1022407284762116108) (lf 12416622761) (lf 12416622761)) (node (lf 123160135155916) (lf 6125039689778361270292) (lf 123160135155916) (lf 123160135155916)) (lf 3178785)) (node (node (lf 1270064574753816586) (lf 112162266251316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 97926090784102505085681668) (lf 1022435873407041568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 7674701301061115166742) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 10920724719606218145828) (lf 139654620758136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8707854107422429315212) (lf 124809335472216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 7969822190140798730272) (lf 16175194289) (lf 16175194289)) (lf 11677319173))))))
set_option maxRecDepth 524288 in
private def p26054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4be020812e8af7156c2bd45798ab615e22bbc55b0aed15d62ad857483a3010c0e841d9808607620eac04303a9075e02181d6870701141c14387808a0e1a1c2c04507090e2602283889fff172c7ff41e980aa07a2778c0451de102861cf88e0813f034404f80a10b610dc61cc855d06e218ba80ec5ad04460884317901b88ae116401a50198bb215a213bc05100aa09da80bc5c1038a08ca7e6c6650bc2156c2bf8fcca02b015c2515013991634e40c98e14a023061c0c98c52a01f1784806c3c1083d402e26684a2a013008c0128184a00f0c0c169474d8e9a09d2802c5590bb619740f08568a0070a7412b4d998c7616f43474d97853a0864128471d8f461c72680c18d16c133fe6cc8d01031a316262bcd9718ae063467f50018a1a1a6262ecc4b18ba06346ce4c4b830e064c6254fff807e010c148821704a13ff60e28b8c9ff707cc5d34fef9fde01aa7fcc5df0aed1e263d18788818f01240634ff78bb2159a7fac42f0e0b068c3ad87990e091b1e3d586c700d5238621788e100d53f7e0358fdf038d3fce3c387b30f7d3fc63b386eb8f6a1baa3d3c7bd0f4e18627f2cfe50ddd1b8e3db86e29fdf3f8c3624fed8e0606927f5c0ff026d1b3e14482fb0e6a1ca20bec17d0d9d3fa632187a98f661ea430c47698f561da27f3c6ff0daf1ed436b4fe58f561c0a7f1c7b70d9d3f8607c80889fbf1c2436246c980d61b243b548e18d8e1eac3ac470b8f561c2a46fc8df11c202227eec0ef01113f6e2f182789fb33bcc31e8fd78b221a327eac5eb07961aa431284f0878f0abc15683c68ecb1ecc3b24fd381f602227e8c28f04e93f3e14782788f231e8c3c84fcd872e15d27e5c77d0a5d3f26227850709b93f1e7bb85b09efb0d042f685b109de0f441e78f7d06393f1632a85d90d313df61568f7c9f8716ac31484f49f830f2c2d84f798f023de27dfc5ef0b613ef621b841c9f770f041fb4f85876a0222776ceeb06363bb415682af1f091bd63da86f49f731c147dbc6c900d53bae2d7822104463baa7dac7030e6b1eac39a47398ef21ce27d9c5730b0d1db62ea876c8f2f175434c459b8f2e166a7c0c3cb1f2929be2f182748f8f18b415682af1f0213da3ddc45b00691dbe31e8a6e8d7b1af43dd46c18f8e1f2c36086bd0f721dbc7b0cf610b221a4a7b5c3bf0b863daa7d8c21d06760c627d7c21d0b611db63c0876d1ef13eb610e83410bda0c547acc6270d511db63b686990d8218447ac4fab8f921db27bcc4e109be16547bc4f1983060f4478c8fa98446060c18d4fa7810202140d54fa58bc23cfa7d1c6590d391e063e387cb0d821af43dc876f1f451afe35f87809e9f01ac7a782fc9f47138426f85910c261a327d0c11102893e7e2ea86590d311e562e287949f3b1a5435b4f9b895e12127ccc2f104fe0d92269c5c51f161a62267c4cf010a134a254c33d0d51128e254862509453e5e2ee865906661a6a7cac5e10b610f361e683c900693e4e3468f551f2319542ec869a8adb15642b64f8f8ab6179c1cb866b0af93e361e08f6e9f173d5434941e98ab6157c0f447938d821e4c2cd4f898b361ee43e487928ee71afc3b94f878f7a1dba7c2c3d11f013e0e05281811f030f3c01a43c7878e0f0c01a4f1b8d323c6c3b74f7f806206127bec2af00693dee3c787cc9ef3185434c4f778aba157c01a47578f461d5a7bac5f51ee71eec3de879c9ee33bbc3cd4f6f8b9a3cfa7b6c3bf1ed71f2c35e876f0f8e1b043dc868d0c2613727b4c5d50d353d9e0dd81ee9ecb087413c4f559eaa1f1a7b1c62d09551e3e3d9878e84cf085414082669ec3137430986909ebf058c09f4f5d8b6e1a327adc4250be53d663dc868c9eaf1db47aac7c90f711c8e3d187229ea701540f385e91e493d4617d806b1e9f1cdc364c7990d910b76021820103660752169c2d30c420b7205dc03f048a02ea0bec7b70e0105ee0be800f02f53d3606e81a0821b043c086862e9e970aa418a4f498bc6030c05d85c90136087c2d84e238082191c0974e1f8c4e18b42504487890e12343174e1d9c3a387c1cf8e229c3b0e841d38e1c9e8f01040b38088893315cc1d784989e8b06cc0e94f43840608041274f4187520eac1fb4f3f843216c279ec5e7078216c2798c2171e61126602a8498824f042c0934f3b83fa0bda79cc185062613bc2d84f378216059c0934f35878a16c224cc1eb00660e6224ac499092a18ba799c607088d3cc62f482769e5f015c1d780889e5b091c7934f2b9e4e02f42e6824e9e530ee434286070b113c9e01f80ba8e131edc384474d80aa1d32792c20100aa06cc0f5474d83d6007c044401380aa080c0f640018026001c000806b071a1b0c183c7b50e990c16182830701113c8e1dc80889e43144c7834f1f80fa134278ec5ef08453c6e35e87ca9e3318b427b45838b0613da78bc39100693c5610c832b06313bfe2ab86430b823bfa789c2a905b53c46257852c9e1f1bbc3d586da9e1b0f1427a4f0b86060b5a784c4550a323c1e1e584f09e0b115428c8f03879613da780c63f0b8a0c8c3474eff838a159277ec76d0ede1b0435e87b90f963bee3468ef98b1a1a6277bc3cb08aa13da3cac5dd042a1a6c2cd87cb0f7a1e5277ac2ad03d53bce22684dc9de30dac1d483849ddf1f243e34eed89ea18b418d4eeb89ea160e22d845d006916062c080870b05) (q (ReplayFast.packedGroup 6 0x44e604880c6a26f039406d8caaa26b2d5423e8bfaa26737dc741852b1d0144c680d84a4a0af18fc82b4f7b8caa3e447bd87828f6f0ea43db512f835e071a896c24303a544ae5a282bb172d44a631d8f92943b16f42e28a1ca24f011401f83faa24b0c9c891c5c50d2544860b4812e854f086418c41c1854e0704160511f855e0c6a88ec4af023e446e225846aa23303c406151178dc61bb288ac5e70b61444e04b8184a22302740c2510f8e5a0afa886c11f057d442e3198690a2130c9c86fc63d206116fe2df90dea20f1b4c3734ae7843a0c721ecc3bf07b128a653c8ae7038a28a222fc11908be00b40c251058efe14ba881c5c30d2544060888140a1ff18542ca84dca1fb1a7c34e858d0c221a3287dc64d21ad43e608f819ca1ef179c33583970ae943d61dd858aa1e707143218562a1e30a943d450ef8cfe15d2876c32b20f943ae31e8690a1d3193c3d450e7842e09e2872c2170b61438e0e282bc945b16f42e28a2ca1c3113426f50df86fa159286ec49508394076154901d1e95436e186862ea1b30f342d850d78d1a3d5434e50d5a03a0c6a869c66b0c5d434621a90cf878241c62f39070a19b166426e50cb8bd61aa2864c0950069422e2f6908aa18f171434650c58cc615f2536c63f0c7a29b252ec5dd14b942d619d90b4a18718cc346504f8c7e413a85dc2a50c7e42ea233c4b108cd43062d4906ca17f057409f50bd9ef6401285dc5590cba1ea285cc2a9062d1e063c0869ca16f088c18c50b5843a41b2859c325216318fc34850af8eaa19d2856c1451f42044c18b50ab8c6618f456050a98c321ee2853c2e30ce93ee67dc81a0a14b021c04184d69f37112c7cd50a38c6640a2785c6471e1542862d78252a13f058c0a1509d81e20fea84dc20503d9426603f80830355282619283271411425e0b581ab00fe0c227e3c18303020c4c7e3509588fe3b6a849c07d088d424615482d6a11f0d34354508d82be04fa845c33f0d51422637186c2a10f0cf483a50858c7a40a47ab87b0a107112c2335081864e134a83fc3550d1541f610c8314a0f70aa431750798c9a18cc77e50778b7a18ec3465075843241b2839c0991e4d419622690649fd70f147f55071872e1062837c63d0cae12bc3bd852ea0db0ca47a55063867640ca77ecefd09ba16442ca9062a0d73d5434c50698c8a1ea2832c63d1fb23bf426e87cb20c91d163a287588ef71df43bd86bd1dde3bea833ceef09ba41962ca8698a0c71a64830c7cb20bf1af4346505d895a19c282dcf550d1d41662f48574a0af047c192846d0d1e1d863b087c2a04340843e15055840e079a829cf8709b941461c58418a09f0c94347504d8c7a40a23a1c37f0e8601aa825c6350ac1412604f841ca08f1d6c3d6504585e20b52821c09d01a1410635e87aea07f18d4339503d842616227e5c4af1fb23f2a81dc7190d8940e60b3812aa067087418a44e1a066138281bc10d025540d6362871905111ef62df87bca0673d5c34750318b8a1a3a7eccf870d7a3f62817c6eb0d7540b621a83c1083140ae14a8293011140a62e1868ca033170c80c90279eae1a32812c0f90355408e24584d4a0431afc2965019889e400e1df84dc9fef0e2c2b34feb89f213c27bec1fd1ea13db610885849e930a6c14c80889e57044409f4d978c6e12e4338428b8d8a1c641454c4b8b863e4a3e4c4a30942116409f47bd86fa158220dc5a708351ede1b583988f6b055c7a847b3896219c23d8c3bf1de5028602780a08f5708747be409f80a2027a3d2c03f1e911e8e01f8f2a8f4316dc7b647998ab240623c5c19518951e1e0258fea8f0715647fb47798b96400a3b1c5cb1b2d099e2eb82668ad715642b545618aae1582090c0390241159e2ac8566839300ec0e441cb8076072a0e3c03b038d0e0601e838086ff00f41bf40b1806e02c2057c037015d02ce01b80b28273012c09c4137809604da09dc04b027504d602581348193012406440cb8092032a0f1c04d03c5049601c8124824700e4091438d809e0e3237dc7bd0df518663e486188eb71f243c547498f321d2238ac7990e291c363cc870c8da71e6436946dd8f321b723a9c7990eb51d463cc875280331eac00c47138f561c4a377c7ab0ddd1b963d586e48e8b1eac3a8472f8e8a1cba38fc7450e3d1d863c187628dfb1e0c37e459b8f46166a3aec7a30f411d563d987b08e5b1ecc396474b8f661d823a3c7b30f0d1d0e3a1874a8e831d0c3ae473b8e861d52395c7790e811c663bc872a8e2f1de438b470f8ef21c3a35cc7b70d711c463db87468def1edc37b46cd8f6a1cea365c7b50e2118663d2861883ff1c640ff406b8d9a01aa362c6cb00d51b0e362806a8d771b0c03540198d76006235cc6b90031407e2e985698ab215a22b1c5570ac515962ab85649ebf014c7af4ff98ab63fe2807c437201d3f5628e8fd49ecf01547b34f5384023d4a05dc0f301753e860298fa09e8b08047a24f3780823cda24cc2070931049e02081269e53084c79441e780aa079a0f5c05503d507be02a81ee8733015c1cc41ed80aa07b20e9c04303a53bd602a8ef4818300fc06040bd807e02f20dec55f03790dce2ae8372825b01040964129808204a22bec55b0af905060298140828b014c0a2414380a6050a068c05101a102fe01f80be818700fc061412b808204aa09fc053027d) (ReplayFast.packedGroup 6 0x8048f441238072048a880c163220110460748f26880b101420885b0a2af0edc8ab474f873a0d9c1c6837f0e221d3a934c5ef24d14a2e08082b902414a2604180850ae61622938c1f724e105060b1848f02814a1e02692858d8a1ce417b528382d204a278fc0811e3d3c8e01580d0800b1d447db80050719306e07d8f228f171e2c60d818b184d2c1e583819703162bea940c5ad0abe49e405e807f01e60754127527f88fe2d7a5edcbdb0a562f6293ecc030a4e302293dc09d1eed49e62d69278966b2cd45c58bb905762cca58ec0d7163949e612a914504a549de594815516fd49d615b8153024149ce0a480ff026949c617282f6a4df2fac1d18bfc9ff73fec5cb526d857644ba304c6090b012cf60ac81511679048e7db86e7024549ae0749269812a03425b3c1570ab6041c0d086ff0dd604d41748f25174d2c1e5b38189160d45be363916ea4cf065c58a52659772065c5825263808600fc12a52538b5a18ac2af861d04a6093c8fc9252a4c32f540c58b6e96cb2ee40c58b64a4bf037492ec08f015d45162af9144a4b705a426b525982520b5a92bc3631709495607380d91639494e16b81d4a4a305940d5415d82ba04240944a6185d2298259ad251166a0ad45955251856e0ae45c6524f973a0adc596524d8106073c0974bcf979a14ac5e7524b87d602f2924c03d00762e3a7efc1af1fbd491e923819503162c9a923cb35030e2d9a922c0dd01ca2c32921c6c70d861b448a7c6e3229d49061f88386a47f1b1c36d80c6a46f48dc5838193166948de0ca9236a47b008c03680bca47716942d58418859b0b3491152399e8607aa91bc19715ed48d65fe852b180548ce5fe83a7180530065db81f5174d1f8e1d687e297f72fec5bf8b830a4a2df25fdcc0117ee149c5fd4c018a5614a4600523196f6061c5b44b6b96fa061c5b5522f82ca04ba916c10b025948ae093806f23f147be0ae91eea4531b5c06452278dfe48963758134a447157c5f95221805202f290fc14b026d4876027804b16a5486e3118629094e101c25252198ab6157c0f5521797022fe42958bfea42b157c909c20d03a948465bd846516fd137e283844f09bd483e2ae83848fc7156c2ae848b07311f7e7f180ae8fbb1f7c3f180888fb71f6c3ee8088a41b0f8c1d88382a3f301048fc520b972e2d1415c8bc8a413059c09752078ab601cc0388584a40b2c440c98b40a40747dc3455201a0760a1a8ffc2dd04e947f62d285ab23f7014402b842297e7082c0ea4b5d97e6300423f8b5ca3f3042c04b8f76a3ef156c8fac085010616128f9c5d50c9a1a6a7d9c3af1f651b2636484c08e8b1d1421551f18ea21daa8f7c10902553ece1038fb2893f0f2c20f4497892e127c31751ed840a07aa8f5c10902ba05028f4c1b303a1479e0798f26a3cb0ab41108314a3c715f482a8574a3c3173412a50b7830642da8efc169024d43be33190ef0c5d427607c909ca3bb172422280f107f9476e3068364a3b303ac82147bb8b5e08843dd84f08f8f18b43e351d78b5e08841118582a3ab196434d51d3878210dc83851d18cd64072822c5bd2089473e32b844f1df9473682d8698a39718b427284ed1dd60c728e4c651096a471e34691c5a08219c28e1c39721ee46a4255857d1ebe081c8e0c02f03cd46fe28d86a8a37b0e2c2128418a377199c19e9168a37305840a151b78eb61ee28dac31b23670d1418e51b18f821d742f951af80fa04fa8d6c5eb09511f1e27b83d10f8d46ae0e69188a3530e5c33584a0a003195c80051a789da3bb27f6c6c71fd9469604b83189e7b156c79e51a38f9a46863aa8670a33f14447f5519d8da202ba231c72d0eaa1ea415f84630ce9466e33585748f271e4c38d5199841a07628cbc2a50c3146561da8382a32716e421385f2a32309fc2fa518f849e095414d80bca31b08342c250458f9e1f343c487550ac619cc0df9044a31716dc349518985523c4c16a81670251461e777869a8f43175428487a10d314616312868aa3073dc434c51318c7a1a3209ec02f005204f489851818572071a08acf3d0731044e08a81130c5d45fe04a80e91e4e02f406890e5878217bc87246df8e761b7a8bec21b03ca17a413a517b805e42328bcd0b501a143162c290c50b15100620085a107f145de1fa83e10b6145d61568221063545ce39c86e8a2e30594094516f8eb210aa8b6c6cb03c60964068516b806e038435d44918ae212441cc44218202061c091441b883610828b4c5e50d51459e04184d4a2cb01f426a5163826a00540f1500d8bd640328b0c59d0b4e0ff250cca19097212d450a4a19943212bc51150e58b9a43928afc16d09a945760888f5e9eeb16dc7ba515b85fe0d928acc3dd07da16c28abc54b088d455608b862ea2a703fc09151518c5e1c3e0db81d48dab08040f34069841a162a033c06700c601a40e3870f0dd21b548a7c121001e02ba883c06700c6004400a9106a29b042c0945107815e441c09147778dba1dda8a5c097017945260518184a22f048488b8136a28f0dac1c246f9811a03220bcc10702f204dc37786f8a28b08240ea4f759eea1a328a1c20b03a51e0628487809f0b01147c240179f6e01ac378873b0272005c1c65141874e14ac07288e0a0f311542524ebf8a1a41e275acebf1d6a14a4706513f8b1a1a6a89ecff30ac144ee06c80d71be5))) (q (q (ReplayFast.packedGroup 6 0x1ef2397c72f0f8902de1e085e10b9210648078ef1016e0fea3abc411083902de05b80b901a10f663dc8fab09c611343df874b0f821d5c1ec535b8c1e01fc2c343d9a6b60f629c7c5ab0c5d4e3631e844b0cb513ce1e584f288f711ec3d4519183ca46429c5cef10831461630f9184a713063463253878bde107a9c2c6630ae94e0e0a9846aa7031884313868aa6ff19c4230904aa6fb061c235537b88aa3c242a191a88afb015402b857ca6f3174c2fa53778ca60a94231426783c2099a9bac5d30c9e15a25e2c2a517894dce01c803d08d94dc63278672a647047c991465b8ab2196a086c10d0259087e10f821b00694dbe32087890f794db62328e28978b2f14231536b88aa18ba3d9c6370f654cde31b933688cf112c2334fc18bde3f029b4c37d20954d9e0148128a6cb0f5c69f53638bde10623d9c6510f654d8604280830b154d7e39586f2a6bb061c6e153239b8648b469645778aee4c8c2be535b831a11b232dc65b0f513fde3c88ff6a6b312c423544638c6e118a8ebc3c123ad0ea620083a907f14d5e021803f049946561b79194a6ab0f041fe53538b42183a79ac5c91e6943c632990f09ff319ac7fc45c7815a171c11a4db98412074a63ccd1f1b72063463c53519a6a321c0c98e0ea69f0664707534da626452a9a5c16722994d260c78d9aa68f0864154832d0635411e0f09046a3af10d420f47c7843a0c621f9d1d70f8e0c6a1efc3df07e616c2573c34115cd138e22684e2a68b047c69a53439b8638040c48c82a68306540cb8c3289c70efc271518fa31e025c12a533f81e6030a99ec59d0b4e0fda1b6c36d070d4cee2eb85f4a673198c2bb4f7f805a3dfa99bc651096219d299acdf71a46061c6de439580ae0e5401a533381ea4b1a3cdc75b0f354cc62f78274a09316a42d685af20913a6e7518d2d08ca3a6a997c44d09c54cb6316830d09e9387e70f8f5f9ebe12aa995c2ad26120c72823c64f0ba615a48238672a653475c3e3831ca64f17242f083c1201e10642088ef107f5414e800844f0a1a414c3e55325812e030292cc2a924b2042c789914305ad4966154918903a6020c1059258a6470ebc2c551918bd2464413a5321843a3d2a98fc3c50b923f1a98ec64d0cb22a0298dc5bd0c76158a98cc3cb1f8d4c5e1e88034a62b116c1e784f0a6270f147b753118b964c3e10c824ea61b4c248ba530b8c864c127d2c5cb07963e928cfc455233d4c26015802f030913861df84e08f270a0410a879304694696060809923494c1e191821505023c0480b871f8e3e1f1282dd05b0d354c1617a86530ce5000e0258002a0c316dc83052ff8b6e4bfa002c3a100091d0e1ce87428f77088c3dd50ef8ab643ba929c59f24a545060ac914086e3015c1b850838c7a420a940c59f250104f603b813ca34f13948d34fcb8a0e3f2a97dc66925f54bc60a792f0a5cb054c9724fe180a63f82945c15325154c0e06d9138a4db07cc936518183f6460281fc64f207d4c0610692f2858b082c162512f83e644ba825c5b5209549e62cf9278a4bf062492f44918776124237cc0d50df144b6104912ca277036c89d513781ce44da516c5b714591e6632a87988f0f05243c347838caa1e0a914c0d9051248a4392526981d249a2208c095082147561d9920ea2d3199c8b44f5383663d4a7a2c0431e89418683091d4a5ff416c8ea52fd8776135a97dc5e522d2126c2be52f9a2ea0c6c10e81e6859f059c09782cf252d4bde1d380e70d754bd607a80c2a5e70ed42c352f188fe041c09c51f18bde410a2bdc4790a4a15ec8f884c08af711e41c640178cd615ea002c04f08fe000e00b800500061bc409c52ef8b42107a976c3b507114bae2e5860ea53704a409780292536073c79352e981e64b1a973c0ed2085441e2d485af0845019e8838066a5cb0ae409252e381ea0fac8a552e18b3a16a412752df8cca12aa60dc21118354b7605280a30b614b6e07d82110c160a8296cc0f9088d4af607a92bc8dab06cc36a52d78bc20f042e485b08b07160c96ac18100693f860af8fe0a5a73dcc2fb52d1a09e0a9485451658dae1bac063800f026909ee040916484e709ec2d48272a59f17b419f821d06c609e2966c2a906523c2a962d2c507ed451e33786b687f3451c1fc52cb8f821e242b24fdb852e3f6a964c0f1258f025c79352c58b9a3c9c20051538292454a912cfb70ed6130a8aad2250e61046608c9154847b08f42d852a986ce4aa2961c03d07463eda949c14b25254b060278feca57f0f4c215473b8e7601aa95ec3e70179492e07a924a84af1a0433d8112849b09342d182568ea31bc43a8838ca5771bac09c41a5834a453c38052b980523c9a95bc4e709f94ad67f281a2a5670d9c1c652b1875e0e62913d22703414abe07880bca55b0484371870103410e0e1b583a907054aae334851f21954aa61cf838ca54f1ce437952a5811a03540634fb583423ed417d52a3812a03a405e52a1908e210c044529f812e1e8a94ec10b25054a6e00e802501114a6600d802301114a5e0868128a29f3f8c8a75173a2e6049294ac07d0102135a949c04b1f71388e0958e2302191d0e02783670e853cce1dc85471e650b1616281d48427084c2c352918bce15da050c1fb0076055c07280a0a51f0b2c81c442182a21082946c099013616c2880c48f220147a61da83848403) (ReplayFast.packedGroup 6 0x28ca26ec2eb0bda08741b68329063e1ab41ac835504ea28940ed8a7726ea29e21e8c36d232e13f4282832b06520c7c31b835527ba1efc3dc8fab144a29cc22683d109b9289632982f517890db6175836d21da189c8658505144a0bac1b690ed055e3c540c280a50d4a28941b690ed1e2a05cc31590751ede294a563c5ed1f9d29c68668f5c94a718dc55387bf0f721d547d590e11d5528961b690ed0c4e4f14175436da3ca0bac329863714a62b3427e93dd0f7e1ee499693ff158e0db4512817306320c5c2d482a30c4e1aa428290cc944b19bc2678fab0eaa0bac329863721c24cbc282859922d243c430c81ef279a29c417084b11cd50db6539836d14492b1e9ff87bf0eaa1d9417586530c6e4e5c7d682a30a0a1ea48668bdd159e2b1a566d323265a42a452982eb0c6e4f743e087bf0e461d549c693cd05ea28cc5038a7914ee2b34133538d8a3a45a2996d2ab05d54c8e175851d1f59294e154831702e647949918a5324b14c8e1758f4b0b520aa418b91e5232e1aa430d9258a32f147417550a98d5a0baa755ca7326162b5a566c7bf159a4e344f24a539e9616a485a82eb0c6e186c35686a90a0a294c31b90a91d56175c31b8a25221f0a047ba4a539d56294a854cad91d574f445164ad180fa0a824d6c2a905b6042c8c443d18b324e8a1b6c3231e022f448cb42eb86da113426c86530c6e2b444d684fd12860f4483a83291456479419391091d5a2f443df87a905be0bac7498e6105fe079a575c557215241da56dc2f5054a0c948864ad186da2b444d684d909fa11343298637277a0ccc9d98bdd0f9a1f2c87886bd280126b68a38adb13592ba617a934295b70db426c84fd043a0a5c2f193a904f22b6c195841126a92b6e10e85e3052e09dc2e49063078e501a4d6c637154e1f044f1936f13592b461b686530c6e42d419482a9062e05cc5334a7b87220dca533cfd712e21f2c9d94a43855e060418b48d98ca61ee477793b312e12206329863712e24ecc3e586bd27b90f4631b894314f60bd415290b3023e0c941e7d10f0f7d0db633786b70ca618dc56d88d9099e0db41e78ae915a2250c2ab85bd089612c434692d10f7e29ec3aa87a920ea0ca499b82df14560c9c75543cf879e194ca0443cf8ca618dc1e78aa70f723bbc9d993c314850f3e194907505520c5c7a585af0b46500c2b1436d91b219bc35b8297280a140c10e85e30cde42d43248277099e4e641aa8a671f860c7431382af055a4cb408683d1079e0db401a8e9b05ea2202533c17314ce2bac3df4a678a0618dc53393af05ea4c8aa02c5c9078a502a9ccc21d0bc642d431b90630c563cd457587bf154d2bae3aa898705ea4cdc4e54adb8ca62b6c56b89390aae41dc3df87b9281a3bbc53993b3216a294a46cc637280a236457489430aae16f434687c10f7e1e44a068a7b216a41d419482a91e96296c8f290b7062e16a4802818124b22bac30d9398a81b0bd41929376a80b4f2433786b70ca618dc2e483c5280a0c7c194835928164ef49d987cb0d7a1a42a05c21d0bc609dc13a93ad0abe156c31581eb063a01e49d25405878a17243299405280e50269de93b30f961af49d790b3280341dc53a53bd91d2295c51994010aae0bd419293bca80f418c31593aca80b41d415483171e12500e2739326a80341dc52b53b386664eca533d02914cd434e22a90d2a7ff11342258ac6a7fb194c3c7875526ea0b9433953fb88aa14648ae8f04a19b1efc3dc87a91f564332567c65309624cdc1738484959b1efc3aa87c10f222b34567937505ca4f328c8c7c10f7e1e443aa9190a7f3044c0a253f785be19ca8c8d37105ca4dd210dc21b2321417e3d9905f0f5d4fd6191905aa0c3175483053f38daa15e29f8cf2504e94fbe916812d055e0c5a9f6c6370f79457633583972352457425553eb83c24dd29f4c7a70f521f2c3df913ea71b1d549c682df266d465e8cb87b8a7cf19343cb53e58baa4002993c437264d4f8e1cb84a2a55f025c95753b1845a34722b1c5e1086e4ec477883f68567158c1598672a7c30bdc39b87538ea610aa9bfd37f0f513f967f2813aa7bf16a4129513fa27e1a3298bd315262e13c29eec68d0d221714503832512094f6e82e91a8a7b3172c12953d78bb215b29eac50d13953f5e7c386bd1fae4cba9a2c32526894f4e3aa87b29f334dc47cc85f4a7a33d5c87053cf8f7e41da9e6c637266e4dc45664a2d945a1a32931c5af079e0f449318034a78718dc52b902927861efa9e5c0c1264a026c27a492192420df449e53c98a063c229e3c04300820b6a8dfc5ed237d4f1628e90caa37f19a48df53c38c6e1d1c3de53c1872e19ac2f391e2a77f177482d53bda6ee1efa9ddc66b21a93c6e78d87b0a77307842b653b78bc210dc30753b58a1a41929d9c5dd0d354ec621b875726a9461e8c387b8a75f41dc49e53ad8bc63eba9d5c08d01aa02c21d9c3b309ad4ea62e48045007e4e7210fc4a5094618a422c845700ae087a9d3c5ed1f5d4e960c181811eed4e8e4c390f113354e8623187be816f10dc05b539f861e16c210fc21f0b614d562e4843726a94e7621b83c107f54e6e1d88388954f1a3483b85c3154d310e0cc8c42a7330e548f15397868240ca8cbc653232d4e563d98a70a72703ac04f539180da00d29acc44b26b136ee0c38dbaa1d3156487447c58c7a)) (q (ReplayFast.packedGroup 6 0x3982079c0f3229528f63568a3c816f02dc9934a818c3e186c7af84a0947b3f2c3238a3d15821754540931d11561e5434d4a819f96191c51e8a81066642d45244a3d953228f47e58647216a2954554833315192aa651e864715322a343238a3d15c22aa47e54a999532141430f93051fd6191c4f48fcb26fa17544558a990a0a4c141e290770f821d743c885bd0c8e18c428589d327f627dc32a8f93203e3dd42f9878304ba10941c5936312f12aae7cb89a295333f2c34a86470d6e2aac7e58a990baa22ac3ca8a3d1f96191c34c865915192aae7e58a990baa22ac3ca86990cb2195c3238aab159a2a22555cfc50c8e2a5254cca9926261f043c488ab0c8e40043e28aaaa003191c51e91c315c12a663238f9d1f9528f67e58647147a3e7253fc657276928f67e586470c6228f456090b5150228b45244a3d915616f431886471f964f4454c90b50baa28f483b87c10f721e447779001255a2a2453f8ad7152a19547c99409203d4f463238fcb27a20ccc85a8978a7a33f2c318906126fb191c4fd50e18baa1a7a7e5d1e30c8e186c4fd86af13d23f2c4ef833d27893f2e19e88ab0b7a191c4e291310f861afc3dc8fab0f7e1d2c22682b10c62186c86592ab0a0a274c87084af1f963c449be846b0852461a9b7d08712c14c4e83b88aaa60b22ac32389b525ff41dc956d36f0f81478e32389fea3a74f44898518782023d5e0a892ac95bb0e4c8f148ab9156191c4f84aa98c624182516c33320c126be2f18f34915726fc85a8973145a177445582eb0c9a26bc34c92ff0f9926be51688ab05d64c14282850b15521ebc35e904d226216dc4d74aa991560bac516850b0a0a193498288ad139922ae85a897311561ee47778a2d1f2e2672456c6310c3e4f6a455c631115a22ac18f8690915b256c88488f8915728b432688ab0c6241d49a3833102e61a342c685b70d361f2c7eb86b515b922ae82693050c6241d49a39187115a22ac34685b30b6e3d5c2ef8aa8a30f4c14318861d2626177c8c351c38c3e4ffa034c3af00d146ee2db9130a31f0f1427b4ac987f6140a4d7c9cd135e474c4f74a2d93e628b43dc91310b6e501a516ca2d0a0a27cc8dd9304945b3eac4f986310c42186c194833d062e1ab483a8173145a43843df93d3278a4aac5644fc78bce470a2bbc6d5039e15da7abc3131f8e463c0e68f8289c7138c7ab904ca7d3013c02692d0a60b4c149f4940d13da26747cb87cf0f224fac4f7540d93da1ad417593e9260a1934318940d066250463d68d96a81f00e401e846ea81b18c483a899d06663e4c2e2895aa60b4c144f9540984ba3dd2982d4092609502e3c88566a81312e431889ed27ba501e35689eea80b0cf483685a90d51500e1948316a803410482653ff8a263faa9f4d0b512e54f7632785b7238d46de2db9375236e1a3298fd31f0a053dc67b8869aa7af17ac20c53cd88324f0e1d68398a77b0a749ec53b3a06a07f433950278b861854308902720054ebe28586570f2d3bf632b8efca747143480c539d838a0b02835d06b2145458e284906494e718dc5394fdf8cc21aa2389c1f31fbd1bbe377871322c5091612292e8a73309041005395828604fc3328112a71b0594093537f878210dc1fb422381824c94111831aa6f700a403e812aa6ef17fc9465359872619b22bdc3a10af50f467808323038a0f443df4fbf843a3efa9a7d31b24bf3fcc83b4fef9fde497a996c0ff0245114622886b8a657064c9a751cf84424caa320c509239d04f6037813c8b7f19042df52d18caa4f5a943c5c9273943ce2e090f2858b06dc16250458c764112779c63f25a11dc601d92868b2301fc2c5458f889a4334347858f0b221ea43b88ef2837306e40f7519ba33641da991d19b22614c1635782eaa5ff1d546cb52638efa14b28dfc5d30be5466e8208d96a32f41dc8db9004a30f1a342db89eea22f03fc88b4f998cd63e6289fc2910c1d449e2f0841ca1e317542f947ad8f5e1eb435e8eef227d43662f090d8a1a7142486b50d1849e094c0e6803524c6025c27a50a98c6a19c282fc63926093f3e07183a320693e661cb84aa9d5717842e4843706b2183a5eecc7f1bf206246df4bc580fe01f41844adba78225d256bc51521a12b3e85a8976959b14449bd4aa78ba63e62539c5b720bd299e1908a53842a0a042e342eb85d6266a512c7550c6e155c9bf4563889a24fa26dc3c10ac50bae175833d09b50b4e08e82d291b313bc7e348d58c6e2b6a26dc4db13d522062ad90d28bd317a48cd461785ea4cda26dc66f0d2a1adc175833b09b618dc46c8aa689b7194c17583310c6e220419d8a6702e6136c19582190c2d22065128ad705d60cec46a83290656220246ac3c5144a0bac2e4865314a64ecc3e586bd0bc210dc53991270c5616b446a9319063529ce31b9313218e2562529c2eb067625c2512c2eb0676236483b47958f961af483b4617863618ac96b44db889a299c832893f09b6256430b879512e124fe9f4858f0b26461c34644dd8baa4bfa1e8c72d05790bae175899a86db18dc9ac42eb85d613f426e42eb85d60f448b486ad06da0cac194831f0c6e4f743e087bf0f221d5449f8a53237e4e5249fc72d0c6e0bd41529377057e156408f893e89bb18dc1b6832906564f743e087910f7e0bac1e8916909ba0c7c3568355144a294e53b8a7927d6) (ReplayFast.packedGroup 6 0x3fae27385209fa302f406185cb25193e26329865f13a53bf65e283649cc3268c199897895e30aa4a0146cf9d5a322c0cc8d388b2f07f43674269822e0612132c2690b2e0992576c3591f592b762f5842295ab0f049c34ac18cd61622545c3ab0731297e9c784f694a311348344a3d8aae16f47c48d98942f156c2c34a15a2361ee2471c5b70d1d1c4e10b8712919308340e948ab855a088418e42c38c7e0c84884811f0f7e1cb416147c5889e143477e47ad8c8a047c1604771825a48b488f47578b86413a389c5ed1fa11b9604b80348c8f16f489446319f962bb42578ad489430b4c021804105b10b3e16982a9278e474202ec2d305aa0b3c16d40198dca006402e812088570d1495542d3894210ac51e88ab0c620ca435782d28c370134389458d86f61582250c42b0d5a270c31888ab147a186c21586ad216a0cf483a86af094241b42d486a90b6a16348e4851f14891636318842b0d5a42d419e90750d5e1284455842b067a41d451e86310b6a2a048e492ab1429128650b8abd1502291a21dc1bf269d10ae2c6842b138d00b67788387071200b4040843b01a2106a230c0e722dd10ae4559077147a10ac32984610f5a1efc3aa87b30eae191c25086b68cef12f49c18676885711843d688ab0b7a18c43e087890ac20dec98d803b147a1efc3aa87b30eba4bfc2c686710ce6365c7e584bd20021f143b88f750be6039c21588e30eb2232436348e388561d6456b88e30d8d1dc63e284610f7e1d543b847c5947a1efc3aa86310ce23f2c23087b30eae16345698ac115e11dc651e86310ce23f2c3d9858d0bae1dc456090b514a11dc685a8a5e894316345458ad7152d11863ab858d08c2174c4fe44618c6222ac51e87bf0eaa1f043c485bd0c9e1584338846115d612f425687c505d640fc1bd87b30eba1e443ab858d0c3e186c2b4856705c20e2c3b885f315a614542504771947a193c3e087910ad21efc3aa863111561e2481f900126361634158877101ce3dd454d47ad91564bfc3d647c58c9e466a3abc7570b1a22ac83b87c10f121f144db4acb80fe03423abca3d0eae2b2c1ba84431f960bac455837b007a2b742d785c90b1a0ac431885bd05a644c43e087bf0f121d2c3aa8d970cee1854329900108d6054c21b83fb013208fc79380d3255a1cdc4228fb6959722ac31885bd227a44c23abc8ab0c6216f4730858d1fd62b7451e88ab0c621d5c35a82d28eaf0dd42d785a9063e36643df87550f662b2c35a82eb1b2e193c56f8437250e0e5c11f87569fd73fac56e86b509fa17249aa823f09b53fae7f58505203e02da7f5c43715ba16bc2e4858d147a22ac318861d0b7a0b4c83b8fd90f821ebc3c487b30ac20dd41fd917f201e14544ea42d39f960bac2de91310f821efc3c4874b0eaa4c6c6cb8677037e185417882d308d53dee2de8e61a4be158256ec61d25ad110e2e48443078a13e41fb4aa98d5a2682540c5d7221d1eb62c689b7134e0cf44558a3d20ee1efc9e992ab135116362c687ad1502412c30d8add216a2aa256ec3310a0a0964199880f10260ca478c906d148647942d48add00692aa62c68a81209641742828a3d1156187c97f89691fd60bac28588ada7f625b23d6caa9150216342828a3d0c9a18c43d688ac9553412c82e858d0a0a28f432686310c3e2aa473089a91fd650441754e619552417451e864d209a1ee4777869b0bba3982554d05d147a1934455863109621eb48544a81a09641742c68a3d1156187c5408aa90a0a19347bd8f910f9e1f343c4875527da1ecc6cb8ff713513dee282908295532a04825905d0b1a141451e88ab0c3e3dec5545083939e12c4285908305d63fac4d84aa98c9a2aa27bdc50506663984258850b21060bac7f590b512d12a065408f7a95532aa43e087bf0f121d549f68d9713263fde7f582ea9503163434b83312096141451e864d11564c4c199899f20ee0ca452187c11fee2a02989d313216a259a989cae120ba28f44558aa9260b1f043df87910eaa1e64172903e9ef722ac7bd899f216a1e544ba4f7b8b1a141451e864d0c62187c30d8f7aa09741742c68a3d0c9a22ac158863126261424226850d05d641dc57587c10f7e1ee43c4875d0eaa3bbc82590b50b1a141451e864d260a22b44cb8f9712d94c1651e8631263a3e5c9828974a63b1ad44d05313933222ac85a879512dd420e1be904d0ec2420a982c64d27ee3e42956d00105ed412e2de864d0baa478c82585f50be642a48f9931b0ce60dec0fc80e7097a0b7c9f051e3a6d2470e7f9904ca2373bbc7cb506792d63e5c4ca505da16a22ac4ca896b0f2b1e547cb4f7b9ef63e441c587cd09421d5482e5053937614344dc501f8c3a4394993500183f64c6a382c70508613fd67d590669f9712e417543bf877e414a7afc15901ca3fd22c6c8ab0b1a1e547e2458d91564f3c45587950b192aae19988ec8b1b1d545558a3d0c9a163417586990bba2b849e98a3d1582398685a896c95c342d44ba4acd87221062560c51511592aae51e864d115641dc3dc8eef0d321774566458d95822b8451e864d0d3216344ca8aab22612b8651e864d15821a647cb858d26462b3685a896a95831e544554aab947a1efc3aa864d1b2e265251eca3d115641dc3dc8eef0c8e42d45558978955316f48984a99895e446a51eca3d23c52a3673d8cc704be)))) (q (q (ReplayFast.packedGroup 6 0x994884899113e6258c0e2843a8f6b014402a827c8f1b1fe419885ad20d915ae2fa8f7311c510ee5c58b9705ca3ff45c34265a21e09942ad8a971136227c54991090abe18ec21d8a9b0d622a743278bc9176e1e340ed81ef1e4a0964508831f06b636645c287c10f7e055c07187910eaa4ecc2b583a10ce110ee132855b152e226c44f8a932212188c30e8bc9176e07f43c68f2508762844327835b153a2e1434580e30f6a4754541837b17d51e361328bb70ff20cc42d285ad04ea2e9c12e8a3e8877156c54b85d31526076c792856914221e3418f901e84cb099421d47238ab61acc35a858084cb2a4c31d85bd0b4a1fe419885ad1ffa09d451f855b152e176c18f835b1b321f043df87890e461e443ae87552636158413286b50d62181c5488a9d0c9e19c42b4825d176214ac5b942658ab62a5c2ed8ffd1136227c3fc9109153616042fa85f30cde07e412e83a3173609945b847f98ff24424311861d14ca22843458bdf068a0d3c5ea8b851faa2472450c55b0ff22a5c53286b11536174c54986b315222274450868323ee2e7c21d834d06c6306c5ed8b78887710ec5084b9f8b7a0c7c1a2835b1b322de45ed8fdd0f8129963fc8a930c76156c54b8a9d0c9e299430485810d6a181c548843b14220c7c1a2835b1b322de45ec87bf0a564682508ca93221216b4315859f0c3a284221dc43b152529963fc8a9317be0d1421d8bb89423093c16a8a111fde29923fccb9f06b21fe288fc55b0abe080c0f54b99a23e2e62894c0410abe157404e810b00691fe63fc8b9f068a446a577c5b70b7a2bba88dc5a50b5a446c13a47f98ff225ea88fc2e91699446e5ef8ffd8ab6157c10381ea977344245ef834d1ff92e7e3fc897b0c56418a596cbb916ea065493291f916651fe62ad855f04b207bc88d81e1173e0d341a7834516e22e745cc85ad0c560c6c3fc8b2d160208bc0cb8906965b2e748848b9b0c56157c30e911f165a0b5c0eb8a0d04562e1a596d1f900da4b1a3fcc62b0b5a0c6c5ce91091736167c129911f0ff20654596884723f11fe631585ad0636442430e891721221fe48fc511f856248ac927511b8ab627e2887c5ad0c560d341ac8314a21318ac1aa85ad218f0d2c18a50a78aba4832841c5bd0c764b2c83b50698ab6157c8f6505d8ab6157428c8398961f2c24587846515ed413e9088b289f7b3ef45d9504ba5323c9a680cd01164f064c0c48b268423084450b503f8abe36e280fc6bd1b3140762af855d00ea4e42680cd011651400e1dd8a169ffb167c2d6824f1ffa2eda800c08100fe285a5c4c1fb03fa2e227fec61d0c560b545e48b9717aa0ad41158a0c9fef188c30e86070d15124e2ad855d09260e627f7c3231ff92f3e5e78b769fbb1d747ad4fd5863e0654930929d16893ef6598846517593c5e2ad8ebf810201fc2c24e1f8ba6364631d8f748483157c1208db89b132dec5848b6901ba05447f74d81822249ea132c1571ea20bec06b80e30e62099436683369ad70adc15c8e44957f2afc4f44d6785a64f1c80e4abf85d62afa650c3b71fb92c8e17589e895d7167497748b985d622e256ec323064e1f721e7c3cf0d1d29b62278ebe8eb718cc9ee475787962b72397d2631f0e1af48018613205117962f0805700a20f047de45bf8bca199c2be457f8afe4e12240c32511c50b0619290b30e5e0b02016c05300ae12aa009c02d002611542828f05090245744fa448193fa20dc78281831066060447e84550a0a268424085be85db1f2c35e82ec8b7f0bb43df87b90e5a3bbc7c88f97066225dc85a898d0c7e0c9415290ed1386257c4f7811f273912061568f170cb500b600989fd005a274428589e6805b004c4fe83cb106620dc2828a6d0302060c7bb89d10eae0aa4016931509e218942df843515d61d6c196848095d710048b0938a8eb710d48bf92c723ae106c04085e7073116fe4d989c3238616fa016c9fd14da1d5c16988fd106e060c41981810796141427c84e915d60c7c193918912be073485a8035134225dc01685bf06e61e141c583930eb627d40f092d095d726cc2e189c30c7a1a3c3e087890b7f26cc16989c313de16fc0df832913591d5e4e188fd089618f432b8181025a263408f8b2309f226cc2e187570f7e1d2c235847d13423e845754b2391fa263419289c3023e0604096844b0c7a195c59f86910f7e1ea415289a094db26844fe850514da0b4c19482a9278e0c6c1f985a90b5e47ea536c9d10a0a29b432c88371066270c4c6932908960a94198893e95d72c8c779465b8c4e387a009c33d002512067bb82d30c5e116c8d5803480274aac00942eda0ee27ba009c5051342274432d801309020bb486585eb0c963f7c8558aeb13dd004e28285eb1fbe27ec7fb86af219618941e584f713a212d48b48fa10026020403f827b0b123642009c65b0a0a17ac7ef89fb1fee1abc7ea90cb0c4a0f2c27b89d1096a23f48b489f51f42268431186271b0236249718c3d200225dc82181e11942359c13080131ad540069d383e9136643b4056895e9b1317ac282849f1b12410c2948fad06b635726c0c5eb1fbe133a32dc5050bd63f7c4fd8ff70d5e432c31283cb09ee274425a8fa10cb6133c6c0465b8a0a17ac7ef89fb1fee432c4e884b522d227d44d0864b0c4e1204876895f0c66431c3df8755214e196a7fbc6af13cd) (q (ReplayFast.packedGroup 6 0x7cc5de855f05620ae415b8b8f1796091c0eb4105802a2d4407f810317c607cc5de815301c202bc09082b1024902be07f804b17c607cc5de81530072156c2ae86e10dce1bac7db839b24de0e7c5f0839908e204e41748ffd174100560818be303e62ef40a9811d0072014c08283430e6e1b9c344842f163601243618709015e2e3c15c928b02422da407e8015038e1b94584822d175a1c5c36982f88dcb157c2ae803f0dc902be0818be30d1200e408281f3177a054c2178b1b00921b0c7f183430dce014c2af855d0086227c158812101fa003c080803516d2025c58480af044a23245f5442f86861b9c02981f3177a054c2178b8f008636045b4810111420482217c3430dce10bc5d6810317c61a24082805303e62ef40a9803905724a2c0908b69001200546c086c3007e1c24584822d038d10be02981f3177a054c08e8241171e0ae4945812116d203f42178d808d13039c0728a9317590d0e0818be30e1a0d0c2aac0e701b61c945d68b1b1742124e101826b03d10d0e01c810317c604140f98bbd02a63edc0268ba103e62ef41a182dd171e0ae43f04343823a18ac2ad861d1e4a0b62082c39b074e0e7c2498be48207040c5b4810103e62ef40a98105056204843748739023a18ac30e82d905ae156c7928ba124e22f5c2aa834316f515560818b69020207cc5de810505620474315861d05b2054c09086e30e0209043c2410582062da408081f3177a054c2aa81210dc61c043448b7b020a1e1644d8bac820b07cc0818b6902022ef40a9855502421ba439c810505fa1b4e5328bea8d130d8c3c28b8f02062da408081f3177a054c2aa81210dce1b4c5d687af161208b434447af8f5e4bd41f58be68f5f1e145c7810316d204040f98bbd02a6155409086e70e1a089489787a797423ff45f5478582062da408081f3177a054c2aa81210dd21ce408e824105ba2eb45d08f3b05ca0d3c5eb4689811e037c057455583e62ef4092c2b9113e2e3a081c1f3177a040c5bd8125056e072e1ad8bca824b07cc08e862b0c3a049416c8689177a072c38b890883972e3c58485ad0b3e2eb4128822d1205049644f81f30c56047430e832905ad040e0f98bbd02a6047408180e301ba035c5d68b091636090401f824500a2103c6c08b3517d22d4454d9116820b156c0f881fd17d62eb430583b90b09040e0f98bbd02a606840f98bbd0aaa072c5c7889f056207cc5de811d0aaa072c5c78241175a07f438187350e021b8c0a980390242049417e82f70012041408186530c6e1b1c3d384bb0b1b1ebc33841cb8e061cd438087090dc6054c01c81fb05724b9409082fd05ee002400a81050206194c31b86c7038e072c30c85c10f0a1632541c55f11920cbc90a41f38ab62a740f9489b81c60682344d2e317cd10be03b813e841f09b482141f395061c2401c90691742013439281f3175a07d41b08b7b02a2226c12c825f163649ac217836120d22e840f98bad03ea013434480391612083c6c4442f83e62eb48348ba10072013454187090e4a07d41b08b7b02a22f8c344889b04be2c6c12c8b490d8e1d64821808100fa45042178be50a461a1c26b489b96921a2481a420f8abe08941169143171d07ce592820f16362dc4584808d15061c248348ba10e4a01343448fe30072054444d8b8f03e648fa5b8c3510abe44b45c7906917422a0c38486e317960aec936822523ce025c5b48101031e04840a88b24841f2a0c384906917421c943718051041e2e3c1ae8b7b02a22dc401f80951eee03f405d8bcb057606540904b71a0d22e8454187090e4a083c5c78b0916e20d445e5420f80a2083c5418fe30abe010c91181d3225a0b24158822516122f2c0cc914f24ba05245b48d8116a12dc6118926c8e4b2f8c2af80e701b603845d68b1b161202ec896872517962e3c112926c8d130e6c3444a83a0d22a0a592c35d16f51a262ad868917c52a0e5418bd7164a0d1c5d64b2595062f5c5b880e316492dc65d081f516e21a145f54b7195062f5c5d0804d0072156c5b886c30736084c5f54b7182a22c961a48b7a8d130e9c9378be50d12084a541cba1164a09745414b2597421c9c1af8bad03ea2c945f180e705122d262ad85f117d61a142c04b258ab62a767948bea95072eb45418bea953711c42ad855d08fa120c5f293c317c12a0e2ad86850c111c5e59b911f174218ac2ad861d05e21c5c12081e1171e0b6415c89128e2f1c5c0ab8a928e2f2a0c5a8871715252a5e01b9284950705745414a9386c62dea548c15d16a11bbe06586ef0db52a0e178824115060b941a68bd68927124c5f042418c56187412082d722892a0e59b815303ee2e3c0d782b903c61b2c39882f694cb19bc51fc55b0c1128461cd821124dd1c9604a91e68e2f28fc17481f7009a0bdc17d8a11171e49240d782b503c62f2c36587170e4a299406b80dd01c62c6c5848bad0177025405d4a658cde1b141cd8beb0ab6160410885f105122eb251fc2e90e621bac36587f9002a04d2508c2e903ee0bdc450c2b1113f48545f5489b848240fc5e58225032e02ba3fcc1f705d2078a3c6c0d701c62c6221dd11f08760cec88d443b9ffa41a45e485a50b5a447c19882790ab6157c0f580791e8a015431582e7063a10446c0912916922d3457c8b25045a0ae44a642658abe1e3431587f9066216b418a832b03ae) (ReplayFast.packedGroup 6 0x542ae91e900c9022e2af8c01225a3fea032c7eb070e019403081f10116005408190a7018a157c91a8b450f0a488c0e982b1059208945ea8195113e069458a40ed81da083a44fc08b070e1e142af912d20d230023f5c38701160b343c2d0691ff50e1e1c38c028247061c0914387802a3bc406280150206429c5fe80e5246a0564919855d17ea013c3c28b15006e01ac3a092bf070d1e1600a81030aba4902045c015020615743c2808b24822c52091c10102451e160f8855b0abe2f240fb81eb174d022e3f580c50f0a005408190a72466022c06280dd006e005477892c117e9022e0628015032606245a2808b16dd1fae06280150206429c91a46e98ab61ba20bec55b113e285a059c17d016514fe29f87ea914307e40fe8b97059a2f2244fcff70b09040e0818c0691372db40c38b408ff3015c20e47ed96da062c5e9410980a604223d7c0e301ba2c0a3d3c15902962d5a392c72517e11e160ac877782ae2f0a0f4c1f103d23fea38ac0e516391c261758a688a7f300c93f8bf4818b005438a80c50e1203ac2d285ab0356154429f938a8ed3157c39bd09903a9031608180c516411cd635885848207040c00a47158e2a0052122c6290b5a18ac08d82450629155604692288a7b14f42aa473182924cb2305c55b0c163db2392cbff08fe2d6a236c44b08d91c560818b848e13021490746e5980a2fc42418b5a8db318ec7bd442f96ba07ce0f9847908fa2d4a0f9cbef09062d5a0e5c05302221b92062c015018a0ec4907417982da06aa09cc5ad0c560d3c1ad8314820b16942d5841c818b031400a85a50b563bc420e41038aba47a2045c10b011503e61a79074815f169420f408ba41e0214094401597ce022c082808b002a151c5f14015802a2da40458523015d00560458535002a2cdc0ae8be901f2022c2918b5103e61bac37f854717c603940d140f9802a04e459b40918c4618a40298057094d023e02890c88117005459b808b16f6059408187090b4a16ac07c408b802a2cdc54886d917ca0564081870917ce139c5b481cb09b21464048905d17c211fc49a81790a56022c0478be324962c22048c6d9012210bc1dc87148db3040c3848015166e05a428c84d107762faa0e5cbe70db202443848103002a2cdc311861d09ce2da40e5928322e22dec0c5818917962c241f580f5251e3ccc34541cb82061c242738b690db200a49258b09031206440e58b7a8db3005459b842f16f6059436c86f781e206aa36cc1030e122f9c2738b69085e2dec5848191039510be5f3810301221c242738b690db22f8c00a8b37085e2f941d38beb1522056408386f7024a3fc490f46f78ab61574238847f25622f8236ccbe30a562f94217c68317d505fe1db925a81430fac28140918e12040c0488519099d02460488103081e2f945f5873116f62f8c295842f01ca05fc5f083a102b20244027855b0c122eb4050893d0fda3fb40fc9082814317c45f18051002a2cdc8948b6903162f2c1aa8a83177a02845c7417f8e12040c82e83af17d502463988b7b1636035c392870909b2040c00a8b370a3247ac5a8809116d23fac5f34091820e024489c86d90dee05fa398c7090206005459b85a50b56059407cc1ab1f4e03e4075905d08391c96081851d0e1110be2ad842e821304247bb4717a6ce3c9a38ac015166e188c2d6862b0c3a1a2c18183551e6e0c6a384c4fd17cd1c0e0a682e90ff20bec38a87368dd3181c2c046d382ca130e84e81aa86870fac97a410397ce2fa400a8b3702060d0c261929d17ca149c5bd855582ca4092261c62b0c3a188c31482f886872fa4081834317ca155400a8b370c4618a4315861d09fa136452f92e316121a242618b1a8d130144894455588e211e41cd8be089872fa495287770a1d10be2c08bea8737156c2ae8a8a8687005459b86230c5218ac30e83428207040c5f18be9002a2cdc31186290c5618742928be506874a7417cca5f09f9040e00a8b370b4a16ac0818b7b02ca06ac075841e83e7041c54d8136838f042402080531eee16942d58095083d040e00a8b37020604e60a58a9082072fa45f180e5002a2cdc0d186ff0e061bac3b4810317ca4a0c00a8b3701fa04245a88a9b243d040e5f183a7020604962608fcb0985040e5f48015166e11c454d91eb16a102be0728015166e042c94e8be502b2068c381873502060ac4057934b1779040e00a812d166d02be0ac855b0abe02bc0f881f703d62e82057c015166e042c17b8beb1ffa2e8417490bf16a100560f98bbd02a602bc00a8103175a04e4584803f024a071c5bd923101c6025c5f392e317c60d0c5f4852905f22f5c0d191fd0e063ddc39a811105ee0b9c5a84343868602bc00a81c724624adc5f343438a460be45eb81c716f6040c5d680e303e62ef409c8b09024a054c0d187030e6a49c43d342f9815e00540e38b7b032a2f2c1859230838f071c2a48be6838f04e458480f1024a040c5d681f3177a054c2d285ad069e2f5c84c81ab2432057c0b68ba104ea2d445f2825d05ca49c407f8a3514761cc425792ba827302bc00a819316f606640e541058a922dea081c0af002a040c58481931525040e1b180af002a2dec9188195048a2f2a057c1f3177a04740fe81fb175a09045c7401582062f8c0f98bbd02a600545a880ff020a2c2409281210dce02bc3868554824b))) (q (q (ReplayFast.packedGroup 6 0x1c1c03b807500f201ec21d90b515b910ee85a883b0c66006c32684630aae36643df867309421ea422687c10f1228943838715044a221c10f821d0bc60cec14b827508763cd497f887a894320ec1788463003636643e087890c9a1c1c2ab87150c6600fc02282a305be128426e8887250e1ef443d46739076118c00d8d990f7e1d5432686330ce51c56780832305ea0a949d044638e0e006c41d86330c9a01dc02280790e2a1efc3aa90b5061222f444a888305ea0c8c33a82bf8e5a0bd41528463057e11945dd47158e0e1714861883a8e1b01dc03a807900f62b72383c70700b22142383c83b216a016442587d921661efc39688d510991bd619287d88dcb17542db91cc871b0e3442c46e1808200fc0228c3126ca34ea305c85b110a169e0e2934e8b1f109c8d8454f854a0bd41e8453d87820ffa270c5571fd1135e25a86512151124e25a86510ce90e367ff88dc86cf16f42db88dc86bb342c631818d1b450166195805886af170c27043539bc20aec6fc401b80361aac42143519a1a4e246d243479c324db468642518b9a0942164c07700ea01e403d92a084fb309c682818919e109b60ab8d2a848b19a483c401b8036210a107c57503d5006e10790b50bda0d0410e801b06320c7418f82a30d5e0d641ad82790a3a13f403c8077061200fc122888f118221f457487e8848b18f4020804500f201dc184807b0d5e135c74d8505007e43ac3dc8fab081e100410f858f0f62223432988b2843f224443f82f5119d083e2f68341043a01dc03a807900f645a4576874c8037007400d851d030906be0568c68834b22a428488a682f750043d9405b9f964f7202cc28f26ad00662a78dd68013015402885af0b4e09f2003c059001a002c004800700b60aec0cc8019233905ae12f82868263036c9614103a2420b4c94b40d38296489a055c2b91a6d023e281918f09f9018604780ab0aa2018405580d325ea0fac20881030211034e0b580ab01a60e1c60340d3811e05ac0bd81310156018406981090b3e16b4127862b0c3a069416b8768834b4a8c0b28433253505ee1ad808e82d7018405080aa82630d840474109976a036458f40ab811e018408480ab0b5a18ac1a483530629042600a83750b56167c1fb92a317f2036c58f40ab8156040e1b1808e815702ac0478061007e034c31185a50b5618a4315855b0c3a040c028809500c6104408d80d1021213f40d58fa709ce05b409e812186e21062084c6230b4a16ac2cf855b0aba151429b821f08320e64043832b24a502ae030808f0156042406980290b3e16ac00a8375017a0fdc0b28549035504260b2862b0abe1874031812b020644b41ab82d48157023c03080ab00c60d74081d2551632036c5d840ab859a023c03080d30b5a00a41a9835d0f45023e030805f0b5a18ac081808f16fa036c0738b1716e602ec18d408f80be0184047805f01560182081c05f00c204240818b7c8213018402f80d301b6039c58b8b7300c61a24107824482074b8c5c040ab80c62c5c06c8108811f00a49258b8080c700fc2af855d011d018603080df00c6040c090921b073604c45d78b4d01be2ecc23f805f16e6034c92880df002a0dd47de892501561d3a098c121070e017c92b412182420182081c06102060486070805f16fa037c1b18bb08207048403080df01aa2c64205810302da0edc03186230c52103c25584d082430d8c081c06101be017c5b9805f0205018e030805f00c604842a6854117010486070805f0a9e2df2031c6230c52018c28a84a480c7018403180df00be1544084cb7302070e1c5c2406380c60184070805f0b4a16ac5be8bf90a6e1062031c06101c2156c2ae839b25622ff2030c0611616017c57e806315e60364090406380be2bf4205813080c32be40308af701fe040c241801506ce018a081c06100be2bf4589810915e6040c58680e71606124c580816b02f614dc588416b95ee2be400a83750c5618740b5816d04822c145878aff05b20ae4530417b80be2bf406981aa82072c4c084840f15e5018657c810300c22bcc084c0db01b22c340848b0280c3017c57e806102632c34073812186c62c0a081c103161a039c581805f06c62bf2081c05f15fa0484081838b0b4a16ac2828422824300541b38af90d122bec0838062820714f4589405f81ba040c02f924502130e1c58a406188162c2c241840f1625017e08180e50b5a18ac0988715017601442498bcd1746017c18d855f225a2e4c8fc8b3b24da0894974405f81ca04c42af8103225a2e4c38a8493174606bc028803f012a3ddc07e80bb00be018406987070e1a1b9c0848b5522da05ec1748bd9068e2f02084cbcd007e072c084924716760aec090417b80c2034c177916c80c7017c03181a48263035c0818131070e2c82098c17b25c601440e5803f012a3ddc07e813116b505ee1648051007e02547bb80fd02060e1c02f806301a6005431185a5081e102c6048bf516be2dbc1b3810904da2d14354818704ca0d4409086e1060e1bd41c6850d02f50d465a2855f225a2e5c15d920b06a22f52136c26d01a10e1e1dc860a85930254028803f1eee03f49258130834b1d4409b41318262017c0318015081e102c3728bf1026e0d9c3a8410381c603943c687af176202549258bb4818b157c0f881f903aa2e52032c5ab0b4a1fe200ac01523aa) (ReplayFast.packedGroup 6 0x1d743aa85f913f6417c44b41af80ea201c31f8011035e21bc466821f119e224482388ca835f08dc403863f00ea1a343dc8fab035e27ec8e488c6835f201c31f8f75002216542eb8fc910d901e68658505278a4aac35588070c7e01d4419880f103a20847c482a5089e29c203bd04120bd01d635882bf058601dc03c832b06121ab400e807700ea00fc021807900f6239444e88610fee237c9d482f5038a06bc45a42c38d62007416186ad11c90b0e01f80430ef2007415f86ad10c20074191807700ea010c03c807b113a0c2417a8e39038a237a15fc01d0d5a222a11bc8b911ad08a60c98187188d089e32190e2803f007c74a82bb1a5d02ae1698f12803f0ad4055401d803a08dc00881a5003e08a44318323044d08a600e8237034a007c114801d046e0694386801f803e16dc2ea801110922134428884b0cb20ccc31e86f520b508a600f822921be1ee47778f9710f24c1c44a422990fa4c1c45e42278022089c435885110fa18fc15f4227803e004403b807500f201ec31e88e30f723bbc11482bf10ca218c3ed82a5023e089c16042bf803e238c3dc8eef0f821c747cb8215050221e480b8894845300441148848846f00fc02182190656478200ec01d046e0ccc4074237834a0afc11b863f003e16dc7ae90610f72223c7778f69112a18541be90570fc90afe00f88a3046a223200ec2bf002200743598870857f004400f886710d621dc8f18872846f007c43c887d046b18f483041c9823e0db200ec01f003a1f2c35e91bb1146153c45e401d8a46007c00893af003a219c43688650cb21e849e4886e803b007c29185d51f2e16dc01f8043111a223c00e904d0f821d742fb827f05022134022c32b0499010632b8040803f007c0d281c90022011443188490b4e21ca022c1c9034a011442c884b0dea36643dc8eef04533e5c4264045834a01144418f010f723bbc7cb8894808b01dc03a807900f62b7410a85dd008a01dc03a807900f6366451e87c10f1208a405683d51dfe1f72114cd990f723bbc7cb87c10e3a011410a85c3046e071443c4045808a007c9d4884f039300fc021876280b3177c2bf401f803e22fa022c1a50b8a007c00881c90cb2011443a88870666177431f93f4808b1ac40088059008a21f478082a505ea0c8c3df87b90e5a3bbc15e8f97044f07144394045807e011494388b28393225c9d4881480b318cc31f88888083142c34c401f8392089c3588011007e010c43288990bba1934114869b0ec60694426887906463c043e0871d275222340088865042a01e400f81e7008200fc3f28059015a171c12e8c20845300fc02287cb0d7a4134943888c844f225c0e4c011039221d47cb87cb0d7a41dc46e41c98cb20724358801110ee18f403b803f0086011403c87631092069418488631e020c8c17a87bf057e42ba0e4c1c9044e3e5c3e586bd209a00fc02281a5250e21ea113cf970cb21ac43e586bd1e0200fc02182270ec6217a113c7cb0d7a41343e687550e5a18f402282f511aa19d47e584430fcd0726008803f008606940e486b1044e21bc43f8f970f961af43b18f0110a9089e32c91630d6a2c8a0e4c1a50cb218f40088875119a221c19982a50ac50696169804100860ca4789401b8f2e3d547ae40118942209400d80110a120722008c1a50036004440c803f008a089c94388cd22c6196444b4227834a006c40c843b039229fc8b19085044e19544588fcd115d07260d280110aae10ea0d2c01b103246ec3dc8eef0f821d742db85d50a4600440e485f3084e06947cf801c844f004440c88c3210a22920e4c523002200fc02281c909fa10020e4c01b103246ec3e0875d0b6e1cc2008d0b5103200443ea811f100d01663f2811f10f1007644984271119004621d801d00b20044358885c8023007402c88190c7a006c01f80450baa16dc1138f5d109e1f041e2875d00223d6c1fd40118b3a206431e801b003a3d743df874b0f821d743c88059044e213c1e280110b6e17542f890b5067608743a68f7509f20fa413f885704ea2a640ed88530f321464838860a80230e342db801b0586206431e843b04b2010401f8f5d0f821d740088c310d66140c01f804115ee439442c40118baa17d40fc80df050e1ca4393870b1fc6072400880b0844f17c421d86b3044d007621d86b110660b0c21d85f10d66089c114801d038a42d4403422980ee01d4020803f00f201ec1ad83630ea22b749d88c26844f01d403d83d30a06111c370401d8586006c2e288190c7a01dc03a8041007e01e403d801d0ea22b744718c270f8208b43ae8714803b0b0c020803f06b2007411382291845007600d88190c7a0c7c47187c10eba1c74161835908c60d541a285d50b8a010401f80450b361e146158c29183a08d4612836903f2055c00e87330e220e041d190f0803b10ec3378077008200fc00e82fb05ce04fc60c47858036206431e831f11c61f043ae85c5045a1c52231c041007e2bd41168b2e85871f5402080430676344c85a881900ee007409f8cd908c6203c40382e705851da635985028ea310ec0208043200d1d3601f8045109e21742008731884a43c238ac5d50be91c1e1738c348ce7012c39845578d6223322a7c63b20511286359843a88c701643fd443b907618cc38384630876223c85a854f10f910ee21d84630e0e42d42d388788877)) (q (ReplayFast.packedGroup 6 0x15ae2db86330ad524ee2ea90f110fe3dc229ec53d088d24e60fe893891b3054446c493982a645cc17e493381b232ba484cee30a563b9a472c0e301ce389a46fc0d901be302a46ec3030d6d23660aa81491ab9235e0a5815919c9233e12e8261192d211e433813e8e9303d422346e789360512210c107108d0dfe2e4937e8247142c283893a801b054421081230dce00343a4837e919b0ebc20c48cb8b3e16ac1fd46dfa6061b7c3b748c998c606446d148c785a60b1c31748c3918639cc0fc8e3c918707ec0fe8e349183230446181f51cb1230e73a88c183ee07f472848bf9bda07dc70040bfa2b202fa064c1a11fce032245ec26b0406079a45cc14905ce008445ad2a705ed22ce157865a9163264c1998968915f2c8c4de48a991fe02b44b0488b911626323c5c27d032e1e2a453c66b094d229687093e71cc1212e19d90631f7e479442548a3a6124f0244fc18f0322307213ecc5d04f91bbe12f86ee913b23a408f896a91331424499489783c21e4a44ac63f189506be31581ae912742f47cb48918216444a008c0510021223e0aa815902b6340a051c09d014609e2446c0392485222e4d082f513f522260418ad0910f33cc6cf81931899221670a8d39030e3732441c9350a1a24e243fc6590caa195c542487d831a0624683487b8d561482439c86f10e627aa43cc3c10bce107243bc055040e02220dbc1b703ad21d6077833b208521ce9ea89d690e32684199897690df21bc4f0850713a921be285850913911ed62d1859d0f691e3e4be833312c9194612e896683b308040ec829304e911d6328878f0eaa43a42b384750ce121b61c983728bb7176c9dc467585ea194c33a486b8e964412433c085212516e62dc8427237d21962ec85d514b90dbe1da836f0709043e27a810f0255218e16a82ab03cd03fe07f927490c300dc06f8fb68743012c97883a1205d04960a783a108fe0492410c31b22ea18ac157882090bb0ca43d747738a12217434e869f0ee643fa377c1f50ddd217e10e833b04f121763e887c30a1243f242dc15b2509216608e82f105ad215e78792a490ab0ee422348538f6e1072428c28126750f0e1e18372909f19ec08142c18c7e0b02426c5b71f164eba424c63d10921d847ae484b855e0f32424c44d26e515962de8d991fe600ec01e863b0ac9211e0a682e7085a4a9c79d40d381c6034a008c0111941210e0088d8090770044994483380224c7a412c01121a1208600890d887e700441f9481d8022236240cc011262d205600893ba872b00441ca480f80224c62403c0111fc1160e00885828f7700443dd48018022306a3fdc01123951fe600891a68fef004486a47eb8022406a3f4c01120551f9e0088f48878f00441e347e580223baa3d5c0110f551f760088eec879b00441e647db80223e0a3ecc0111e5d00d600880348113004404447d58432094a3dec5bd0c6a41dc9828f928f67004415782ad043243623acc27b22ad1b6e31486250c3e4fe2368c011076e3f4a216c14d026902c604680d50da21b6c3ac80b101920a0421647b1874e3d7a386c5d70e19034e08380d28e0707dc38147af8552359a32dc62d0cb51e863198a808c3700ec30d43d18c7e0f42110c0a3044104c6024813082fb0ee40be415f82be06aa240c63f0901119e31b84668f2718cc8db478d8c7a3f5a3c2c50b20dd11a608084688edf0e749594137855204da003c231000d091628d824488af115c53d47578a3a1d5a389c33f0e2517e619f85f88ec70b4c848475185a641ea16ac2d305a90b6e16982da85af0b4c16b464985a619223a6c2d324251d0e14e832b26211cc616990448e4f017c5b3471185a64962386c5bb0f251bd696e8f3889b7172426d46e18b464122322c66b1f8d190e16989ac8c2b19148864005829e0012309c03d0e85182e16991888bf3085c56345c785a24e622cac5950ae60dc22cac2d305b9090e12192e88b130c9c19189168aff285481445618c8a44722abc011274a3f0a013c05100ae106c42380270a42015c02883cb083a17842e885571052207c41b93af0f9e1e243ae9193102e0fdc1ba85b7105a18ec2b04027908e014402b841b0a0a3c2401388171046409c7b58fc50d3220c42e885638cd615f2013c05700a20f042ab83f7004e01cc1c245578b3a168420e416b83ea40ec0b5454f80ae014c22a92de894310d4816841b24d2458224ed1bb1eaa4eba110c01104424b52237c111235e410a234c18f24e90b6616982d888c7123c84f444388863f2c4f484af13a5110e4de89b9096a2712089c161027e050c24e8112860b0044182443b806e035435d43d5826a4d7c19a438d812e139c0c24381810201fc2c443698c6618f455a43678c6618fc3b7432d807200dc60e410382d2040a164c011274a4daa161c2fb254e04ea15fc26104be399a139ccbf197209746654237851e439c1398f5325c1087e2dd8215050208ca0d7c011078e3eba0d2c2a505ea089a09bc2d3065a0b5203dc14f029a3a8a03cc0110c4e18b40168a7b006901d60a78136808b11bc30984688087087413a403f869643b2010c2e724e500762ce85a904a900460d2801d059200444008075004209fc14087fb007e010c022407580ea20ca010c33d0d5e01e4330807b00ea199c01092ab07320d9c403863f0bd606bc28e83cb08321a3421287c10f7e) (ReplayFast.packedGroup 6 0xf3e327873080b718dc02d40218c7e0f3a008c011099a1b7460340118042133436e90f70d560d6c3408f090cca0044244815d04ae436c8bf82be84af23d447d890111e21bb45f140119e121334010801103e2102c20786ab06b60d1436e86870cca19bc2558459020645fc12b9111057d095e37683ec80431cbc1a28665099617c412b802107ba1d221f6ce8b1c62364c7538ecd01c62ad21eec3ed07ba03d4195823f266610247b18bca84af133412b813e80433c2426686dd21ee1994010810306b61aac26686dd1692215a010c4cb0df20082376c8f51202142447b402188e21a1c26686dd07a60d1401086ec8e5f132c2f8840d08061cbc07a874907da08fa5f1c65520c91cbe784842517c60d6c26686dd0cca1cbc5f2c10316911cbe28284ad0e5d2f8e26686dd21ee3c2426586f90a0a1aac1ad84cd0dba2d2447a88fb120223c4476865d20c92f860c48b1090af240447a88f70a1223bc48088f111ea23ec2ea86551e3508fe946823e909f0cbc38b46f982d204a4018838516d2213a36ec68325f9008664a8d9519aa352c7548ecf0dba0082376cc7d1ada348c65f88570f0d02be2d580ae8dbb1bb43788fe30dba4eac14086f897bf0b9c1728d6897b7097c637423f847e3c9a58cc62b0205250e515828114b523064608ddf03f637c244ccb191a79220e2ae855b0b5616949e6459d8b3a168c13a41239106250c09189369107220c091889897b3038c06b8cc097af3b046ed818b1c592d4e5eb8b531a1a062c67c4b5397ae06545a94bd79a6a383c0c38dc6979b055c0a58d7297973c54839831c956b0b9c55a42ab8daa07bc15582d497870aa48ef489591de23ac480889511f5100643c840097834ba45814bbd82a234b25ddccdd05ce347a0ddc05725220e4c0dd487f8baa21fc8c185f6977316d42dd895a90a73c54839831888030f048b0885308012ece077904296f748848b847e78fce479a5a4cb491c5d237e75883d71911035646f80d4966f2cdc0c4818718492bd657a8cf516f6368257acaf516f606246164af595ea342221dc0151fda10ec1ce8bec9763025c9a68184975f0ab401a4bad832a34fa11fc5cd047e16c2114c22919fd237e07188de974306340c78c8696f333ec0cc8c54944b173412947df944a1f7a5b5c2b911711e2e740878b01b2333259dc30305a91e2e5bc8e808e070624647424b80e601bc26a40bd817a092c94643519bee357c6598ded1c02097c38142bf8f160d42139cb6b1675098e15f827304c639fa5cfc12b1c4600a47938b68973707ac9984a91a61240240c283cd15212e567128d3f0326323a5aece7b16ba37da27dc3cb078213ea5c7d3151efd2de66c58e9f1cd23334591c14d0ddd2c865908b23190e06246e34b2383162c8a5a4cd4b03263252597cb791bed05be593816e96032cbc5804afb95f62e3c67d4229969208a40c48c22971f064c62a4b87929e0a044b34b7b830e064c6274ae995d232725bccc7d0326348a5b8c59f0b560fda5b4c59f0b560ffa5b3ce251d6e065c6474b5d832e31f25abc4211cf5098e1318e4e96ab139c27f4b53831e36925a8c07300de1342377c2e90ddd2d361a286a8913f1abc35584ce8f17404467c8189186105be0b7830884fb1e2c13e889f188633a25a4c22919d92cde624819319dd2cbe9a08c89032634da593c08722cd2c9628e84fe95f7061c0c48c3295ef340457e8b2715ee061c57d4b23832e314a590ce0f18ca06446d24b1d987e064c67340b381663d3215fc2bf04e52c6e3f181048e5f23d447b872f11dd2c660c98c8c962f055c7a742558b3e16b412a4b0f8b3e16b41294b0d9c5e32540cb8ec296174b1405e4b098b424282582c59d27bd2c0e5828b031a192c169a88197032a30c2581d32b18c92c067098d0f0332319a576ce2515da374a499ce2f1bba061c6a541499266052257ccd0f18ce06346d34af5831a3182579d1690bda4fc2576c1871a7d0ff62e683fc95d3064c60b4add836a075a124cd6f1d1a0bbc729423d849208f2568c15102ae34ba1a9c35319fa340c15a8d0485772b4415d8d3105723902568c2bb056e0ad468a4ac78b6e46c431f88e2956b055c7da42bb9c7634a415d8e8e952700e401e8037185503860708a92953b07f40fc8d108293052466b814d1a0519ce0fe867294e3032473a80c914e12a6e026804b1aad038607180e09527038407380df18c100ee01c803b006e307a548c09d083d0eb61d6902295170f0420e4a85950a3a5c6bf82e91cc92a165428d7105ca3592542c2e705de3952541c2e705de395a540c2e705de379a53dc1fd03ea379a530c04b14c106ee0dd8034887700f4072843a944b038c5124a3d85ca355a3efc7df144924ce0a88a3c8343052c7f281a0918307e40fe8de08fbf039c49940c983f207f44608e3e811b02347a680c90e020a043ef4a7191822992534c1b703ae157c31748c185ba2302532c1fb1c6d10ee1d18fec86d710ec36b86f8822b0e0c1b5811494c301340248c9e94bb0154101808886a70d4c15b82b91bc509b6447826c8293054c0a881491ab1038607080dd01ca31ea070cc5901c237ca4d6c3cd1e3903564d68cab01aa316206dca5d14c2038406d8c0a94c3318406a8cae94bb037407280d7182928f60ab814b19bd28d602880e90111289689d9137197526b606e80d7181d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc06d801d01f6101c27681830302212c8f280ef0b9d03ee203840d09da141435b836501f609fc21292db054222249c0820921de0b540938bc111fa203c48040bf869a02fa077c03507ca0f0a05fc33b01b61adc3378fa10796109400e8311030603bc3b182d5037e3d1405f9315163a13c42c1918506de45340d683b900fa4b1c821853d0b6606f41028abd06a2065c2938c90840b23a42eb85f30f3e1e743a386bd263644c449441bd80262af447e40bf803a0c4407782d51e8a1d8c189818301b61adc7d084ed081e103431780bf01aa45340a3820481df0c4c0c1831101b61adc7d083cb003a08ec98a84f10b06461491683b9233205c40de8499040e21dc0f680ef0ade108a11dc3130302060c18886b706621094276840d0dea101c31780bf0b6643bc9168b03047624ec48385891d8508ee4fa89450c8e251a00ec0db07120ffc22284ef0d6e0d9414782990536293c00e85cd07fa0fdc11d83b51e7a3db200ec6b70cfe19e408c84ed208613bc8a5818320ea479445f8035003a10743ec839323e90ffe06d83890d6e0d9442a83c50b9a29ac278918506de0ee47b683ff04763cf2535c0db071221541e2840d1edd215635b836505362154527d38121d92076019845c8713036c1c487d58d6e11142768311121218be33f86790c5d11760ea824c87130e241a680db0d6e173440e845d230a1f541dc80f517624c3c2f3918c903b0e242e683c509e2103440e4389884a036c4338923229a2924581834d049a06fc535862d230a0b5c3ea885515620b742d98a4f01de3cc447485d70be61e7435e838894d72924433914d16060f2c19884f1081a101c3b1831121de22521c4c3891eb9293e9a78944949303d48a54a4580f60812491c0db0d6d164604085909213242471748bf8cfe08348a8487fa2ca1bfa407cbb910fd1eee6408c3d05d231c2377c6ef01c6035c65e46ef9bea036465846bf9d92149c70a469f9b260bbc73744db89b612e42578a4e89b7292425a8a44871318f431d863f14d5083e432869e840b3a247548e7119aa1bbc6ca40db9f4a136c1c48fa516361f740b99325040a2c0c5b38b2b02ba4d2c8a682b1216a190c03d807d0f761b5482183a70a5629846f688bf01b631946af8e0105d22a5a102c7dd071211147d285e11636203c8f286bf11d2418c425821d052e24dc13a86270c020d9420a8205041d1afe35f8900901f1ac40b9833b069a23a435f8631120e2ba41178e828f772ba40cb8e288d7f111428286b10bba23bc47988ff0cae41aa1c4c4370fba06041c487bb07960eca1c4c7dd0ff2103c7d285e10d62101c49b838916561d44321860727e619b21c4c7dd081e24dc20386b1087a1fe47d284ef0a0a10940c0818311d2248c2ee86bf23ca00d41c483728d7f1784198880f0d3e16cc5dd86bf125d24de10e833b1fb5248e4918937129212d481090a297c74ddc8f34bdb832a350a50ed1e90a5d1f46324811886030c0417f844087630ec41d5837285e7171417946bf8fa21afc3e586bd22623c4450e4bcd9d923b1c2958e14977718cc87d4b7ba502025c93c4b2ba45a4c945814ab19d7e2152318c631156212d42578ac480f72f3403d8d5e963b3af470785271d812c6e75e8e0f0a563ada222c4451636149c2948edc888b38a471685251c491106222844101112c6e770852b1dc901760e6805c95d332449928dd6957b38b40cb8bd7258e324a547c5fd22b10ece2fe83b294f3172c7ca4a298822030497a809b083d250658e8d5e919f2ba4659473b8e7620d641a825d04c2303241acbdb18251cee247818d04bf097c12e82611945097e653825f1b5d123e4678d1b04be326a1d9c6030b6102fe07a80be873b0e746fb80df18c90e7607180dd18f90b260b483b2818b00541ce8bf4808b1ac402286290c3a19940088329065629a489080c5157a250453c8a29023e2caa062c0c51e12031402285ad0c5618743328345063a0b24273854e818b011400886ab06520d6427e8bb5018a123c3438bc6891f005401e847104ca2994602848f091601845ad921d17e205341ce873b0edd18560288057083501161ac80448aab17849a984188a5f17249db40458d561ac4022452d84c21552179c5bd12b501162668665002212b41aa868106b60d1458d810313860cac194831f21d61efc39688fd008a29e454782a514521eb2022c31f0652268431e90eb0f7e1d2ca0787c30d7e1ee4777872d0cb23e5c9ca9163131a20d40a489dd023e1854009804517760bcc2978fcf0a592c6e00889fc8c2b0a9430a4a658a1227723b6c5b70ed9235e2db92d3231500461ac80108e6317542e989f8885738146f782e51c2d004621586230c560044398861d0c5213f495b802d059121e6465850290af3f144cf4851872e21e2421c9e905d62a823a4c3cd26c510ae3a4842a905f389c0c38dd48f670f049eb47b1908a4fa4417474980221cc427e86810cca115486d473180221cbe78284fc8df30bac4de4011802210ae21582578be21ada008c683180e3c2434184cd0cca004487b86ab004e0d6c34082570df24a5c499809726121fac86d46f997ca095a376c62b0f6519de29587b08557426c155426d82a209b22ddc5bb10a118de0788b7a89572c6c057445783fa2992204c15111ad0fb6028884287930f2422b416b809a05aa1eec6370ced) (q (ReplayFast.packedGroup 6 0x63469a470182ca40da23dcd1d18ee06346db447388e611ea377c219104112be2b084af10d51b8e76b847f1b1519d625a86748daf350c714819319211afe75c852b1c211ae60df87428d0b0a0446b467f87d22bd233ec44f0a0e433233cc6390ce919ce1938a0a89a7177426945898b120c94506465f84c22cba32bc0c126f6030a323cdf71b7a062463e462f9c024d74696460b9a5a38040c98c828bcb31d46da81891be1170e15f830b2025165651c8a3120be29522b7c5e10822403c51444b38cae12ca27ac6331eb913ce1928327140913862e180208973448c885910314250a6e14d8efc8967193432c8a8889334ac420d42b38eaa18e42da82b309c111e63b0836c88ef11f423c8d8688eb4dc4170847488d31ae439e443d8f3617ca21cd1e50e2110ce32f8ef2808717b402143b1966e0ec220bc8991c4110360b483ac87ff38943818dd287f30fe45c043fd91362e021fccbe116d90fde9238b7687cf2e0c5a1819316250f962f2923c8787221c43e8c5f030e30a21d8cd0318b606346cd4389891e064c41a436f81b22c8a1a8c8df1d75007e7578dc91d2a39f46be8e47003e1082188cc7f1a4a06346df40bd862202f4061431187ea08fa182c40911b2342a180c039211211a217fd18b21d6270a15dc3af251221da14cc01506ea232a102c7fb09e906d67008d0d057237920d9c20b03a106b61a9852b0575024e0498a9f09722a920d0c21723fd04de30e86230d1504960da8db881df10648f8841a81970ed443b40c78b4616a43074093896a12bc551405d85ce10b200ec01d00ba21cc2908c0480bb155c00ec0c710e6007404980c70196060c0c09315006a0f2c15691e509e2418c19888af0c4a23dc077922d229a1ac402e807d1112004c7938b5d128606b44cd40ef9e1626f49a28986818f024c00e80c70126007471680ef245a04dc077810b1d82060c98a91eb006a182c9a5914d1b2604940d98ea700fa39bc55e82e9123504de76088911926065c47b4125839a1d0c46e813681df3b0407788f681b70a6406d40ed84324ef206bc33b051e418c1028364819713cc43940c797ae23da049c0930fba1482049cfa1003a03b404984150822103c0638ebd1c1e35ec75b8c871d660e9c072847f024a24d450d876b015a1d4a063c1a111ed024e7d080ed003a23dc4e58959064e3af47078bd11af6331c0ac80d708fe068c75986ff080e1b5c75b92a50196031c33b80930e190a661928327140d0686193895881db0684290917f082e105404e801d1f4a23dc581829920ea42d407680d1049a020403f86d5218a2c3214cc181025906867d0801d0a423e940d09075066227ac4cd89e7035b278c31d9060834314847d281ad1d7a2f446bd81a113d623dc4e5898713ce196423b81bd8b6e3bca0d6c8f7064a261a0d0cebd1c1e05647078d7b198e035c43f81a282470a841b2410191120d92071c3f90801036e4878323120902ce0a780b281a703d406992f48167056c6ac408d8dde37d46588dff1aba2c8c6f5401d803a0234059830501b60d341af8b1d10de47ac5eb8ea71a920adc57888ea81b70234182801d016646e44378bd723d62c7414c8ddb1c5a352475380e302020adc7ab40bf837a333a059c08d003a02cc182834d06be02fc4378bd71b263a9c17388ec81a741cc8ac40b3811a007418280b3017e21bc5eb82991bb638b46c9890101a60ccc3e388e881670c14046801d06960a644378bd71c5a3b946c98ea711e61f4c07184b303fa4a4a046cfa1003a036c1828b1d088a22440d683d3011a02fc17f91db0d6e08ec059819710de38b2059c07b0cde048c6c98e2d1dca3a9c06e82e7156a02cc0d081fb03ee089423f8ee91c9a39bc76d83b90cf21654154820085ff3cdc18088dc811b023458e41ad803a036c182844511222c740d6808d84761114085834b069a21d403d839d053221bc0c291491c5a334c05283b3032e023447e41ad835a476c433914c835b3cdc46e82ff087a10fc7a340db803a0c1406d8b030476048c6c98e2d1dca35240a58f4d0dfe1c0437586e30f0e12bc8a940db860a111458e801d14920f9c07a81ad0622036a0d6c445163a0d2c1a68875035a0c4643780ee835b0a6409181ad1b2638b47728d491d4e2f6425c84bf0ce50c1600e8520837b33342958cb281ff2f6c71440db817e111458e84370866036c35b835f0cde01ec0b8808914ba20040f88ea91c5e2f7c17d87330dc606f42938d4901fe364a06dc43701b60d9214cce871d06149c6fb423b992632442938c64837b3a8c6a180ff1b1902ce06e80b2835b3a1c7728ea71a923b5415b84651271036e0d686b6803b1f7400e80db037a1adc3428908840b0b1412641bd803a036c0de9333040a08ec49141ad887206b211dc3030302060c1e5835f069619f434291e5006a116c98a83b1081e103418284071eca10e42ba80fb1129081658188dd1e6d06f600e83cb037a13c4316803e837b06040c183cb09da10342038f6f27360dcc01a834b23c906b6219830481df38b40ca8d48817f1afc766401d817e03bc5e68365088a13bc06d86b7003a3e840d6888901f645345e040fb81f623a20d6c18306ca0a541499033216a212c9c085cf258a48b40b88f8481f72aac48040ef817e036c3ea40bf81b602fc35b83650796007407784f10c5a461481992da81df) (ReplayFast.packedGroup 6 0x48dc0ab875d0df604748f791df0d12298490d926f0d8e499c0584261a50e2d52116c30b069e100a107c20f114a21c20cfc32712b506760718b5480074adc00140b18b0221540cd819d033e2ee438a8ebb19920d44058419f8ea619dc3ec40e386264b5a001c003082e0f541b1834f0d6e038c8ec809d2066147413440e3a1320d3c8f2938d0d6e1a9430581d10d460d8496784db0d9e08b450480db03ce098c071819f0dae109c20e851f080221a42d783cd055e0c520cfc17309be147428f845e81c7098c06d8a091f4e067c28284070dae109c28f841301c613cc51784af148108b67498e7b1a6a321c6638e451ad608b41308a0089bf036c84c8fa7033e14142128807080e14c4253851d0efe1df427987551f0e137c2ca460ba1da1c3c12644db8d6e0d3c7d392ab22bd0f5620b836309b6105c84c80030d5a182c01383d50bc624dc10e9033082a09d4313884b1dea180482c470d864a0c9c4a646d79a7e066464743d5a3b21ab41b080ed0be24e341ea85890d9e18e6192878e8c17000c20b84db0d5a0d8407685f1271a067c2828425081e24dc36783d50b12036c730878f0c9a18e43bd853089b70d3c20bc003080748b458143db8bf6180437a400386b648b400143b3854a0082001d2b700050dae4f489710f422562196c98d13de169c4af4309931a27bc4af89a111160a941e8400f87d20f6c9cf4003801e000c35b835906aa1a8c352832d06121f448884309972a2cbc30581fd0616404c35b830f119e09e4130830904da012436b83a706d631942958970865b2cbc18590130d6e0c3c20788cf04f2098418487470dae4aac26d4309906a25da007c30900070c2c187922d256e404c201835906aa1ab4597839d0c16054c29081fd08e20ecc5ca800f222210540888003082d003e95b8359073a48b459783550be20c2c00791010222126c443832c880748b495b870c865b182c0fe90130be224dc467800f009209840a0874704da1b5c45f852b06590ece20183b28e1b13bc5a485fb0c024e7a007d0130c160524007448f9bf60ba46f441b5a66a23040da43098a3a1ada12fc085010e0c220c3c25f030e123a1a9c4cf00390ad630387c6835b0d4c388870d035a062c15a8daa918323040fe8a9d03f2061c6d448c38a5636ec690482b818e15c489345658aca20aa454c55b0796445244ac263017e25c241ac011113d1f5641a8dfe832f1f5446481970316314239dc8a913690ae663c82b90e762592444cb3116e6061c5b1488589fa0ff243fc1a104010c464838310803f21fc00f41b5915e2f340da8aec81b322141fe8153266a230c1e9915915da06d424d80d9112a22ba0dac1b5111214ac457487d8bc214bc97584ff0cae2d4a1c4c26104ba0e223e9c7d302a205646a347d39c560554687473d9476296452d87bd14ad1c46388873c8f17086483942498f1609246ba82e91cb50d7643e835c8f8f2bec57c447b92b6283c51587bd144d063623d87c70fa6063461c8c1106de31b215cc909057232dc6b0836f1c6524266718c9b06de346a483c907032206646774907984a063c624487f96f2063c0c88c328f17092417382e51ac5197e097812d00fa4ae205fc78b017e21fa296ca8317be35ca1eac6cf1d2639ec6638c8703fa14b20a9c15302ae2ef20a9ce0102a634321c4c3891951003e0fe865f1282233c91482e7001e0f5205fd133017e14ac6c68e6b06de3a8a46fce931b86064464145fd8bfa034a46ccd5f187e06246aa48cb868a2c821a3c64d0cb20d1a382c8cb0e0a316a465c18b032e3122400cdff1b82061c69547c799c2346464c836f1a391cce66f8d1705de349a388c7c7032a4d22382c1911b3508f611e930e8dbf0c9438846bf9d6a1ccc35f40b38fbe1f643a980b3074e200438286de847b485411e44098a5e13fa182c409060922fe13090348587053416147e78fce0d9245dcdd9030e351a45cd22d1ded21d643a8c568e07321c3818dc6868f195454a40d99966388470c834701b2184a161c2e7058522de6e6889b9c2a062464548999922062471446c993d20bac45b88bb0d912256295888f9a86061c6eb48899a863a8c7258b6b1b19221e1d3839f1db1000e4a0839f05ce000a43fccb31bda357c700836f1bed06d66af81b51c02343445c8e1490df025c94a8f26860b2364182814f19ad1e6e3cd8365178a214a42ac86f10aa3b7a2b9c355178a214c9638219253d0aee15d8573070121f643e8c2f031233da43ec193030e314243ac8751842062467548758326061c622486f874e21ba136c26d111e21d2059c15901651f5670687d51b8921d66ff815302ae342a437c3a31da521ae9128855874a3b423ecc7d91cf11dae3b58e0c8f370d945e2879b258d20d63dd81891b9636c41778d52904328f46ac429ba2960a6c992480f960e2dda3a9ce8f1aee39dc3a98cc28f371e6c87648018a561b7a3ecce911af233141b78e5e8fab062464247d39a9e32941b78dac8f8f33bc0c58d028dbf36746568e070dbe38223cfd209025e4484901810c8f370b149874787841a0742386c1ad0e191dae699819319091d4e1b78e5c8e8f27a41758a468cbf2c0c2e188cf06b2197a384c70913d11b261d386c88e7b36fc69281871bf104f6097812d224204f2399c5270a4a382a388ca751466298c8cb8a768e1b34cc15c8e428e07))) (q (q (ReplayFast.packedGroup 6 0x1fc0f3859114e20c2400f883501861f4c06c842b01b2386c70b8cb502621cfc19b40d98a5622ea061c82f1a810236001832b0cbe1adc06092d70006026c06083e107d61adc8bf878b00fa030c04d800301820fac1aa802f068a22ac1f086b722fe24dc1ac80c720aa1414195835b0f1601f418f807b02922a140f49127075a13f44578f050886200404682f51186061c4b240c38286126c89340c18a06026e04d802f00060304061833d10a602d6040806d00fa02d40788bc50fcd030e060809b005e000c8bf86b725ae0f942f0843706fe0f043c587e5083a477403f829f0a420e5c979887c8183026c017800301860cf41a680c081873c548d240c1805e026c001923d0fba1adc2f08fd101ea03c443e8b530c021bbc32b409b805e000c8bf809b067a22ac1ad86ad06aa1a941ac8f65018647bc060807f00fa079c0a192fb070224ca060c003005e026c1ad86ad06aa1a941ac80c1018647bc19e832b22fe3c9c8398bcb00520f7c0a08145036e0362061d17f067a3d9419580d31156030c03f81e701c6448444a40e38c5e222c41a889481870cf419580d3179606dc32f862f111620d40da40c186b2000c8bf809b067a1a947b2832b01a60d54356835b005e22ac32b80c3018218bc03f807d0052079c09f88951116004413d409b865600bc001917f06b61adc1aa834506b217f4013809b0b923eec2f08eab25ae0f0411f83b50fca01fc29088510b0d026e01388ab126e030c060807f00fa00a404d820503ce04fc29088950916449a06dc627163100e69998a4904324562017c003005e4b2419592af0b9a1bdc0378039067a41f41e386a51e7d00e635b8003005e03c43c592d7255d00be001917f005e1adc19e86a500724ba49638f6500fe01f45e28f2b06ca036c9559325061e45dc963917f25d23d94999827b1129036e0f3851d239d00e6195907d0536045c0528f6e805f000c07b802f264a4ba49638bc501c60d92017c003043200bc5aa85e122ed00be00185cb053a03dc3cd80030432040435685cb045a45fc49b87430daa0a7411280f7069600bc880811123de1b9c1ed8ff901b62c6c07f80390a562eb201cc26d0fbe00e206dc9e90e7a1b7c546402f8696000c10c81010d5a172c116917f126e1d0c36a829d01ee00bc246866b01b500e670e8038805f000c3a1829d043204042f0802e807334346f68cb31bee00e40b5402f8b964bac37a802f0e9a046206dc0bf1336261c06d897113ca07841928e5282032a3c52440f780060c3c19592d7264900ee0ca8d410a56351a00fc36b13cd000e00f862b000616b48da401f8076000c1348f15115604047d3909903a204ec7d88317212e03dc3108627055e1c04846858b003d04ee1ad8101800609a478a803b02763ec413e83170c42189c15790372072040209dc00300761adc351813b035e2b9c310810c835f00ec00182691e2a0c7c09d811d06aa06bc1ac88ab0452179401d86b706aa04ec8f7800304d222ac78a831f224204740d78229268604bc04181e7170e083c3ea4229a3de04bc04181e7021e259c4d18b870bae15aa087c10f05ce0b9461b8d4d0312355a087c10f05d231bc6f481891b5d083e221851b09f906be4d0895f131a222c2e283b2827700ec35b86950d4a0d541ac800304d222ac78a82bf076208a41e181fd111604ec41a835d04da0a2412c821d15ce09dc0d78339041e1b3454992f70cfe140a144c28910ea0b943284289a0aa1f1a134c03b067a1ada07bc0f70541083e15f83ef0b9d06be3d581af09fd00ee356803a831b268c25a899681b7266c4f482f5130d00ee001803b22ea03b47d880db21320d3c84b836303ce074418b83190c42189c15785a30b521c049c98311211a0ae40c686390b11036e01d800316421cbc01d800304fa4fbc01d800304fa44840cb8fb101da1414198834b04d201ec10780db09e612d4192867284d31c145ee422d9f02148209dc81110120bd441e410f9ab630ec0c48d5080f701ec329865913fd01ee4d1864d134900ee01d91ef06aa0d641a2832b06b60c7c2f880030a0a043c2388f0509fa191c890934303fa22dc03d88d9073a0b9c161813b0de61c643958289066e0964326822c821f00ec0018345021e168c18e86210c4e0432116c1e902920bd41998990821f1484001803b079617842d8810f275a0d641168eab0a0508b629083cb0c0e08b420a82610c920432130c82b0cd908b6370807d025d083e0f4814905ea25344c489910b8218d486b414992ce2694269894e821f1f94037810e80770d6c00182bf0e5e0d6c001803b0c021f1a01dc521079617841aa835b00060ec41ac8229068a0f0c455832b0be24eb401d814308c6020c03e814706ba079c04f820f10ea03541c482e5146e12d42cb403b8a420f2c2f093ad06b6000c1ac822906aa0ec40fe8345078622ac19585f10292133c1ae820f056a03843078af50f0e415429583a7007621d454d825d2069083e11481fd0be21f1c303878715ea00ec1d380e1104e23820f4c97913fe134c4b040b1a46e2bf45bb81991651029605284ef0309000e05880030c5616b418a92b706b648b409cd205170102c600181390676000c30e86230c520c2c93c8a690ab600541ba822d067a139c130858103d2148480482650abe07bc01e81730a0a443c1a5820f170a2cb43e787cb00be) (ReplayFast.packedGroup 6 0x4f0c2d285ab0846014407640958172025457b40b98d660284005c04f0d66002c05d8045253a04c402786b301760114005929d016605a409784cb0c56157c34382d5253601fc0e980b90a0502ee027800b017600541ba85ab0b3e0fec359850307f21a2425540bb809e1a1c00591eb01b2156c2ae93c3243a01840b4801506ea041493786b30cde00f4315855f01fe0ac494e8f1f0e2e0cbc16a912d011a22843628739170a0bf45b2408d97562d8c0c58b72801700541ba810524de013c359866f007a188c31485ad0b3e002c0468045005a132c26680b1017e072c03084ab24d603a42088a3504b20a3411281f11e864a7c061820b01b22cb49008b991ea102360058883009d002e02786b3002a0dd431586870176002c02280bf05ae4adc5b88b7b011902ee00a83750b56167c09c8af707f62d52005c04f0d6600541ba85ab0016025c094800b012b1acc95b400b84e602fc02786870fc600541ba810524de18ac255926b01d2104404a80bb04b23cb4112888905b2039c064800b15a22e12094cf1f16150416341804e81ff4484027c04f01fe0412027c187026e013c09d810b02521ac48fb4187809e04ec1818f3682d700e48fc413b827602cc0a4c5ad0c5646ca09dc13b028718ac2d6831a8283005401e920114f607f45b2413b81fe04dc35891f71e2e013c427861d0c461ac43cf804e82631fb45c040ff809e0c0c904404f809e03fc082c0c7026d03fe1b0804e818f1acc2ad8fa721321cd2027c6b3002a188c314804f01fe031c09c8bff039612945a08c0517022d6c232852708fa2aba063c0c70162188c30e804f01fe041435984fd20fe044e303920701d9041606386b3020300541ba8878818f03fc02786b30cde188c314862b0ab6157430e80a103962fec252830524764ac41b8868b015e0204935841125460f4c0808105219609c404580c6820316942cf913e81ff013c35986230c5218ac30e8a5f1109013e08080ff009e04e41fe86ab0c46187434580f50d661ac4082c5ad11ba488c1aa835f253d0406027813907fa072c07f921b0d66181c903855710f503fe027813907fa00541ba80970b562c2c60386b11e2d013e359804f01424adc57b404f8d664adc35984fd0a32156c2ae80ff026e4ac4136801504e60e8c05f8af7020a49ac20880bb04b20894123888901ce2304005c015007a0a1c9008729009e002c3858bbf1722460459c40ff86aa02fa07bc15b02b22dd2078cb89175103b62d5855f0aba060c2c140c78186031a069cb7f029e2d1a063c061002a0dd4937803d22de2fdc89a886a818701340258b4a817f0fdc9238b61031e2ca2059cb07101e2bf40c88b60814b0d2418a409b80e601b42234099803e02d400182d302ba044c3b1401f8d5a007a01cc02500de04a200fc039003e17c405a800305a645fc154934706360c5c11185a901321e2c10e83d301a6479c03f806d252a026c1f880a508e2125440a92f9069602cc05f8327129502fe193896312ba224c4a740a580064d1c05a82a9063602648f385a901a616bc8bf852109ca09843a8409b8b52034c8bf800305a6031c061809a8073007c8bf80030552025c05a82d30a0a03b40858891071a029427687510c9600e42438495114e190c8a6934b04863c94037807d0f163c9c7a585cb104a0cc41b992bd017e27a41758abf15762ae41e7869c807303b408580a5071a45fc05a85e107ca00e407b801c81db02d400180ab81561d8c10582a9069600fc8f281d2818f02d41f28352803f007c1af80b50006007c14e80c705520b548f28db8818f0d3400fc0f1016a000c07f8b21003e0d948ad81670a0613f409485c9078a00c40128441143a0fea00fc0b501fe03c4590800305a6140c2e484fd078a007c1fd82c9032e1ab4198850502620b1c07688812602031c18d40ed816a03fc59085030b9213f41e2801f07f603c428283310d5a0b240cb80ed020104c63bc872f020322bc3188a1909661a741938f552245007e05a80ff003e2c8207fc0f1016a03fc9a5836481ff03c408580b5033a0f6c58640f7881a449a078c0b516064adc13e40e380e601c450b40d981b22dd40a68b4681b3052c0ab8b4e8187115478693ca818313b422f40bd88ca184a05ac3290005026e2d785a921ba148201dc18918e500be4fd84b513a1007e21b85028007000c00f855f0ab618ac2d6802f06360c54915809b03ae4b249639333010201fc2c3834b10de2cd43848bcf00762e1204dc01f0b5a18ac0178315063616942d5859f00062dec353834d0d6e08f4297408d802a0dd4992933316e100be00f801506ea16b43158003065600bc19e831d012e4c949639333203a2dc40c084fc805f0cac00f85a50b5a18ac2cf855b0006443c35b91b3258e4ccc040935a803f007c0178003011a0cf478a8853016a4692046c01f005e000c04686b70cbe44848f782190b960c6c11686270c5a129c02b86ec811b1adc05e809b000603041fa801f005e45d45f180c3011a03c41a7885281870d2c0d98572811b026c06080bd0006007c01783f517c60fac28288af06ca0cc42979199011a3c9c94a81ad132225344c785c5177502f635b82190136000c06083e114f102362fd86012519007e001832b0cbe00bc046833d1156000c04d832b06861a548bf835b06aa0d6435286ad1eca2c941f883e1017a)) (q (ReplayFast.packedGroup 6 0x44ac8c34063812e018a05cc08f001a011c05785ad0c5646cc0768408815f002c31185a5169a1ada047c00b0dd2023c050c299001a140a047c00b0dd2011c2ad808f041a161c1d7923a811f023c005855b0b02011c2d6859f049e15ba047c00b0dd20034080808d06564b1c0a4408d80164002045d26b015d020600680a080d72f545c28bc9172e2d145b7805f01e207ec180406184622c52027c00b147d0116315855f008a075a023c047001a16b431592b70635011e00692b7029100362a385430019011609482d6801b152429a800d053216ac314850101da13da006c00d0a6a071c29a800d008e03a40058015007a188c31485ad0c56167c2ad855f0c3a018406984a5009e0114304912d06be0b5491c80c303161aec375812f025a021407e8371085e2e1490f8b5e808b011c00691f90a6a013c2d6859f049e0b340228723170a2dbc5af8727179101162d6859f049e01ac0e782cd044a14d4069806123f203a42d2808d008a475c90c926b018609640a0406b8abe05f2027c411015d003602386230c5218ac2af861d009e072c05f853514be14041e9800d04fe44b416d835f166a1ad40ab400d839603a400a862b020a01ac16b872314e20032035c105039603a400a90690e46022c006cc03170a2d140068b6e809f032402380e90a46002c00a803d0b5a18ac2cf855b0abe0184027808104fe182489680f325d20b6c1e9822506be2cd491c80ff0186062c0358741011e17c42188ba30c362e4a047c08f02ad02063148623008e013c29a84a5012e032429185a50b5618ac2ad855f0c3a1c8c05c82d70102075404381208103005431582d70c3a29c4030803d0c4616b42ad87a301020dc45ea8b85168a48740ca843a8173011c02780970c56018c16d803f0251018e00585ad2446018a047cb85032a2d12031cbc50f45013e314862b0236018c29a80ae808f011c14c85350b5618a428084f7009e0fb4057404f86b218a431184a50b4a16ac2d6862b0ab6157c30e8345015e10641b88081010e2e6c82140478a6a02bc1958410808b4a8c057400b808a013c0b6800b0a9a4092005c04f0172013c0228545002a0dd42d5859f00161b4c281400b808e013c02286b10d061514343816d002a0dd42d5859f098618ac16b80450016157c0a187371669013e0278137018e0112027c3610089011e1ad8045817a002c0278683008a01540c58057018a011c0298b85002a00f403080d91f71011602780b9009e044c07a80bd011e01140b5418b979207dc5d3416b82d218ac2af912105aa44b410486d10201055e2ad89111226387c48a4113817a023c1208045166a18ac16c827f00161ac435582650ab6244448989150bb2364207ac04f098e152c29c8882811f055c00a8375011e2dc45b480f5009e011431580bd02260b5c0b483b725360b52089c55f022605ac0eb817da49a07520b5c08f002a0dd40ab8b690226013c0b48b7101ea01142cf86230b5a093c5cf4113811e2e04047804f017a1a0c538804500be05ac089408f808a013c315808f017a05f416b8541076e05a4268929d0a821cba0bec04f224202f42af80450b5a167c0ab808f07d6094c0eb8b35009e1a0c538813b0227002c00a818b12220dec486408f809e02f4089862b008a1a0c2a182d702ba4a74158866f0c52023c3f1921d02fa22845db4113820a013c00a8375017a1a0c9378a71031e0b74890818b002a0dd4027868324de0114082800b170a2f24927804d0225063e00a8375017a013c3418a7124de167c022810502ae16b4127818f166a062a0c7c65f053105f600a837524de041401e817c8317002c3378015007a1f840becbc9162e2e120b5cbd3178e0adc5a04157809e1a0c3b48c068227005401e81128287242c48a890f084e2ff2098c22b045e2bfa022c0450172013a089c0f11f71011602781130a8201142d6862b23664adc5a8813881e3054407841138d5605240278543008a3fac44140f182ae2cca05ec687009f013c0a19109026e1acc005801506ea16ac2cf80bd229a00e404191f902fa0fec09840bd809e442409b8143017a05f4041914c817b013c0a186b3002a0dd42d5859f02d62b22027c04f0286442407b81370d6600541ba859f0ab603c490b817d1fee0ee403f81f1156214f41e981cb00c2486c1cd8bf117fe02f45a040f1a56e13f40898bfa809f442409b86b3001618ac02782d7242a2cd4487404fa2121acc005835901ee005401e818b127a1fbc49381bf009e0dec078805f1fd9062e9a7893c830f07dc0fa8ba8828705240a1400d88ca0032098d217026104ee02f8b7301be2bf209cc0ed09f904c600a8921124d04a62af9142820b017c5be80e716e503fe5c6861b173903c60788b8903f22e2a069c7a701a503de07b877716fd03a600a83a3074a2fda064cb3d24ed013e00a8375209d002e005804f017716b43158095869e0c52027c35b0017013c04a80bb00164a74059400b81760254005804f0d66028494e81308177013c3598045012a05a400583b709a102e63418c06812b002c04a80b1017e4b8c5e98b81032a2d0204ac5ab0c52025405c84f1009e1acc02285a507fa032460240b9809e1acc022887b009e1acc022809516a2155a04ac0b9012a0f9c57b804f0d6601142d280bb01930c2c7ef8872817702e404a8af70ab6157402786b3008a) (ReplayFast.packedGroup 6 0x23f435980610d5e013c4a4891700be1efc3aa905f1239013e02786b300c21abc29a88ff00d618cc2db850100ca06040c185d500be1f043df87b90eba3bbc8f9833101f60284040c8ed27fa23ea035c05f0f7e1d5447988eb11e2185c476406181261acc03080679342270c4d9898d111601aa030c0610d661abc04980219322271c4d28067064a047c15285b7004101e64ff879313f1018602785350d66148c04680810a02019427580970b6e4c94549818103060cec85a84710baa215426c808f0f821d74050807900c2418a03cc09706aa09b403c40a184360e542f44079800e0d642ea869500f642d404787b91dde1a643e087910d7a0cec2878fbf0bde1dd42ce887f08320e2c03c408d8a02020403280930a021a5403d8455011e1f043dc8eef1ed20cc405080ab071646a404640ab894611bc20d40a183020cac03090ec81030204045c0070a0242d4032833b09d63e840c1808f0f821efc3c8874b1f7e17bc5758419019a0e2c050859d03b6022c0f283930b050286032818306760d641af829323ca05c4044838f0b05022e04592d113ee27040e489ce812f0cec85a832b0536011a040c50100ca0204049c3290155020625980911ed239843c788b10c66024c7ae87c10f7e1c743a580810666299c4a7409389663da4198832b05362c02048c7cb0d7a023e1b38f5c811b1c743c88783131625744d88a6712e9022e4c78793131501e634a87b106b20c3c070933103b64b44363895d1316115c14181c303fd01ae152811f064a1382027c04f0d6614d4280806526c24532032c06507e5019e4c889ff05ea2692027c6b30a02013c9fd8580809f1acc027806280bf3d7431e8633125d013e35985010a6a1abc027805f00ce20ec27484eb000e3c640c0875123ca00d4336857106e5019e194804e80bf0d2c1a28762809f013c03c850109d613a4033806b0966175402f808b04fe0d9c7ba408b86ca097c81e8f1903024794436803480bf0cc47b487cb0d7a017c1b3902880f3140402784eb06b20d1418f806706560c3c03c85ef08320aec13a407989721f043df871d0eba1d2c03c80810b7625544a8817b12a502064b2896d039225aa03cc9b5131e25e4533896080d727fc4db89d502f6271a033c9fb13a2270c0bd89b2809f1404033827d25460f2c781841f15d6116c2d4804e80cf1404032c3451075018e47f88f311de05ec478406187963c64156807880bf269c4d982351325013e4548498809318543a440478656035a022c239024900f656e81d8802b053c1d0400d97822d4a005c6270375001e0038c07008a002c006808d02f1002e003803d180e00541ba800716e2002c374403d800e301c0038045001a023401e9251168100f6003803d1622002c00a804707ae1ba45fc4047800e2ffc00a8465007a2c44046800d0016188c3148aa1123e024c0cc8bd3016a057c252403d8016156c2c085f1002a001c5ff83a5001a00f488c92a30c6e089414e8b1f02122d045da804902aa0a2c0fe8361178d0036003800d008a002c8528c070016400a006c00d000e002c00a8375008e1ba45b8404780161ba4022800b000e485c42180e90ab615745c08bff17f2017c0ac804725620ebc7d984710422084c5d281870d91011e0038015008a002c4f482eb17022ffc0ac8bf1008e13043b383072551011e022800b13d20bac003801515720de45c08bff02b22fc42bd83d7162218d439281cb1f86406455940458d6a002c2ad8581001b301c003c045001a001c016c06f00da06aa006c007008a011c00580e300ae014c3118629005a092c217800d1189011e02780070046011c9258060809f001c005855b0fea1fc43f9804f0c6641dc32784ad238901860228007001602d405984e72011013e048800b01c6015c029853e808f001c0288064808b169400380510b56015c29a8422800f443c003400da4fa2e12003c007001a01840b29025009e001c0308045008e00342d285ab0c5218ac2cf855f0532183c27f84f721324e3403181d3015e0d8416a4063865e2c3a030c0450276001c023800d0016005401e86230c5216b4315859f0ab6157c30e804f00c2094c03182cd03a63d1404381f124b603dc0ae84a501860dc460480c503e61aec183876f17e9018e030804f008e188c2d28b85095201142d6859f04a62edc5ea8131008e001c006800b0b4a156c35b860f02fe49f423d89e880c3011c00685ad0c5604e48d9404f809e011600680070c56187431480470c4647e417c4007808a02ec003404f80161ba4050404586b6001e02780450162011c00380630c56019c12082d7166a0954488890317aa01849a7406786be001a031c00b0b4a16ac1c388cd0421013e003855f225a0114027862b05b6002c00a837500c64ba41a180bf14220d7c59a87e100d5018e0068047000e0a7400586230b4a423c35b404586b2001e2d6859f011e02e40318253016204ec0228b85176e2f54098895b026200545cb8b45162a44ac0fc800702a222341bd806680c7023c31580b900c60b5c04b804505ba011c006800b0b4a167c040860f0d6e1c4c0454097811e02e45c285ad0b3e093c023800d06862edc6048bd517fa2e5c5a2822b0a5206544824063811e011c00686230b4a167c03192230102183c46e834b0d51018e05c808f0c562e1416d805f00c602fc5ea8b4516de)))) (q (q (ReplayFast.packedGroup 6 0x1a643e586bd0902261c3e78791105242d419492cd02ae25c43fc80f50cc640144f2412193d6010c28289d720ca26f2021c043065604844b8833b216a0a3c11b91e50122011c0afd09908b9048609089eb13363e5c3e586bd20ee278a090c04313360cac0aa833d1f5a1aac8b4897113d2225c4f2404382aa23dc4ac8327024227ac19e86ab22d227a44f285d30ad61e4c13f828103b6010c4b8412192b2057c4f4816112e204840b5898682430554140821511ee0c9c0ab81bf043e048438d861113363bbc1998f6882d7055498389e282c3055447b8959216a261c24087c10f1243cc4f1415f82aa1a542f8914682b313a40c2415582aa27ac35689e682ab279c358815513ce278c4cd81590f2a25c20acc8f702b20c940af415993d218d46cc87bf0e5a42d44c382f5054a1ae415e415591ee25640ac89e9064e18cc81887bf0e5a278c0aa8971133606940afd0b5130d05564ac88f7064e18cc0aa903082b31ac44f3415786520aa459d41558f723bbc7cb899a82a30e9c8b54149832a3d5a0a1c24d160a06820a0c52b1d4904ee29485271d3904e62eb843d27d504de4d181e112f104c60d481a701110426101810882530e7c1eb87450edd0496191822682431714818871f0465046e029901482333f143c1850520a1045633280e28227003c2a9410d866619649df41098daa218a077c41f15d63d042d480ef2679041631991c6820714cc0074101a786031205dc11d0175022e2e5808a809311640f2804881ff36e416a40218bae1a12007c5470041001e003800e803f001c00f4099800e026207dc007206d03de003917681eb001c46340f3800e26ba078c00717c503be003811481db001c42540e9800e3efa073c0070205038e003936a81c3001c7c640d9800e043206bc007274d034e0038fc08187001c7d240bf800e4b5a05ec0070ea102e60038404813f001c08c4097800e4a5a048c00722fd023e003809e811b001c3d2408b800e3cfa02fc0070b61013e2db90f080430084027805f09f223d202fc6af0d6a1acc29a804f0042022c480808d11fa16dc867805e811b29fc479408b926224bc496864d0c6629b47ae89250f7e1ee477790cf1ed224ac9fe8918809f1abc02740618eaa16dc31e85d326f21e4c3ad937121d207d402684bb0be60b840304063838a1eb2027c6b5009d0186073885a809f0084030804f0d6613e428a809100c61f2c35e90b305fe0c9c046898d0116257a046c08f1eba18cc0464091800e00841e0806115ae13e402786b307a6148c85a821d067617bc56a8fbf21ca473c1b3902d019e16cc1f7870d07221a34324832d0b02159401a87c10baa21547ba82af0f221d7413f88e520660c7424b87b10be60d54916830514e245ba031cad7068e2194031807992ee3e5c4d040638d3616dc73086331eba1f043df875d0662473c03c80631f2e2b6a03cc75506624de455393fd06562e1a031cad7133d013e01086b3009e018427c86b500c61f043ae8079156e2b9457185b711a623441e9852315ae2b7c2e9875b0f264de42f984bd012101e601086b300c2013c35a80630f7e1d543a587c10eba0f4c2918ad7108221144ff89c713fa27e43988079089a16dc3ad93790be60f74048c1f509761182045c00706520aa47c6803f20ea4d1c05d834d11222c12031caef0d19018601086b309f21ad4045806106d227744ef89bb139212cc7ae84b10f7e1d5485489d880c312cc031806120a6143431e8f5d0f821efc3dc87890eba3eac7778f6906621cb44e9863d089a0244997817315e2025c4c1409193a612cc2cc87a9054643b44aa85bb12da42d44c182b31399022e4ff89d5138e29cc4fe406393f629b44e84061896641944dc8a6d1389013e319863d1589008602783830a02008428884a30a0214441c180610a01008601086b300c50086357802080cf276c4ee80af13bd00862808535004213a40324021804214d402783830a02128c030c06509d602fa010c04f0a6a1acc28080bd004201ec35a80b906ce019c7ae85d50122022c3df869b20ce1e3c030874b0e5a072404bc8d5132d00861c1837513fe1ad403280c30042025c16982a9110202e205ec3830a02019427580bd229903261998996818f417c4c240c587964d8a061cac3155a41343df874b0e5a119c56984a31e5605844d080bb11aa29f205fcf2b017b01f407740bb86521d8a05cc00707060ca415490b50ea219b416d82d725da1b541a590c10af1013e35a804e81672664199896e8163114c22840af8c663d743df87550ba611d43c940ab8c9e024a050c983132e4c2c4e6408183ba15a2035c26712c5017e47f88fb00be18cc7c980810f7d013e02786b300d6028435789fc8143140429a89fb023a270c4d990ab209a1efc3a5836d13a222e44d0857f159d024e2e9856680d701ac02786b30a6a0574280809308aa22e412284a50cd6025e4d289f900f242d40f0897a812701ac02786b3023a1abc4db89ff13aa271c23c904c80d71acc027853502ba1404035845511721294251866b071602343198f5d0f821e443c189b1133e15fc570408da16a0182035c6b3009e14d4259850100ca4534916807d00d618cc7ae87b91dde3da4198808d2182127a046c09d22f101ae08e89d3136a271431e904d0f7e1d2c236837d13e101864e289a31cc208d2027c09300c2) (q (ReplayFast.packedGroup 6 0xb440cb81fb056205740ca810f031e066201dc0a723de0674590803b032a013408381a1010a020c0a3816902ce22649a1810f03ee10b437986f10dd61ce41ac86ff101a4d0c323839d25ee3edc17d83ff097e19bc25b80430346265c35a853b1c5e2b0409e41a1825e029a0ced22f014d06660538c8b02ba360c0c88ead05963a640a682d11c9207ec158810722aa0bda01dc03b1bd9065e6f2818918d5065661f81891abd025e31280968317062c61f418f820e0b9c0a688b500b9062e0c88d7a814f0afc053835b0e062e840c88c30814f33e4629811d014e0664381835b057d060e61f8c7d18a6322c2108c8282ff0d641b1827c82fb39b46688d8f1d0a0dbc752417b9322169c4b141798a2a023c8d440bb85e202ea0b8c16d14ca2b620b6c509008505ae1c9802282af113403040578306015a09dc8670889005e00b8dff1bfa14947014089872e0222091c12311fa05ac473813b0f821d743c485bb11d242d447590f311f104c628581308247048c480816d11d204ec3dc8eef02ad05b60b588e7027623b43df872d216a23ac47c86b10646069447f416b82761ee4777812312020cac4768f9711d2050e19d90b5051e08dc048814282af3e5c47641418a6a151c2a48543021904ee83b88f882631acc02141238d5a1aac47e88ff0b6e18cc34688f90f7e1d5435780430d5623fc26b88f3067a4aaa004c00902ad040e004810282370024098411380122172086c0090225003e004800e80cb002403240f580120d4a00ec009003903b600480ec81c300244d640d78012088204dc0091075024e00482ce80e70024419407180120fca037c009103101b6004881480af00242c1405580121fea029c0090f5d014600487f8807300243fb403580121faa016c0090fd1009e00487dc804b00243ed4023801200d200fc01f1502123a00fc8211ab5005e09d81411d41004631985b70d1a1efc3aa87c10eba1e442ac85d30f261d6c327937926e2004407a85f302b60ef497b859b0d96096c0d881e28023174c04991bd0be5002602880570012106c01280230fae004400b8043103e007c41b806f00da01c403992a10a4221342738325064e062a012c05700a21a943ab8023002e00240b584fe8047004400b8043003e20dc40f8009004e227c0bd86a5084e05ac40b4017801201bc036807100e6005c0b692a0802f206c008881f001205c453f882280230044004817880231f5c01c802d003e01bc0368055004a008c0388073106e206c00881851046113400b85bf01ae20c440288130ab219740f0887520964d1c0de880a802f002427e80268023004428c854e80230024008851f0c29004600f806f00da015c02a807100e6026c41f92a110260044198833b23e620143e7879127d6005c4184011802201bc038806d00e64a8440987d700ae009402988311126201499090330006196a029c01f00ae01540388073002f162c00b4011803e1f5c05a811b002220da004c0530a76038408680091009038604d806f00e201b403980e1254217540298823086a205c1df817f103d0436070806f00e201b403992a1021a205c40d863d0afe204a086c0e100a605f402a805109f2098c13f806f00e201b403992a1013617542db8053084a17dc3ce86bd086a205c826881a801305f402b805100123c72070c6af00a5026e00f883680a7007c04d84250fae014c06b85eb106e201407080210ff9014e2128053063e007c3eb806f00da01440388073065620dc95087fd0baa008446b880504fe0482029c01f00da05f4038802d00a641d485a88dd0245014e00f87d700de01b402a805100a601c4039880b106e4a84409863f064a16dc124810d06be0484402417d80de01c40368073067a4a84409801f106e0cc411a881a82f7015c02986e31db9007e35a802d003d041607382d6803f0414804801f00ae01442f083cb0845016633680bc803f1ad40bd80570fae014c00f80590a0a20c406186550bb242043fe417b8d5a01bc036807100e64a82082c6ad02f6041435a88da82f7204c3eb805102f61ff489287b91dde3e5c49b880482f705f44028f970f961af483b882c820b1ab43eb806f00da01c4039810502f60cc435892a1107e3e4431987cb1f261af42e290b303171ff49a3880a82f71ac40288053102601bc038806d00e61ab495085230fae015c00f817b1166441c18e417b907e148c037805500a601cc40f84d50a1612d40bd8d8f05de39b2082c6ad00de01b402b807100e64a84418881300b2177c2b18659107e20b440f85bd0209061e2da91be82ff152c29d811a82fb085c14885e304ed05ee02b80531d8a361423f8eca81af0d0406b4105896a04120bcc5150c2905c6289861481af00243da80d682db145c30a416b80ae01445454163a0421a4a0b0c65d0bb5055e08b8bae81130224047c6b502ad022687b83bb1f1e081c33585e70afa023c7cc81630112058420d80cd0c8905860478f9902c643dc0b0866b0bce15f41dd8f8f040e022421f90f482c31a0c87b408fa1ee1b7424484591f1e19ac2f3857d00fa058420c83cd03ca10642d0808f0835058680590f70c0e4d8487b4157a1ee3e3c10384c721e9017e1e085cd00bd0086193802082ab1edc1f187b2820714dc08141218bde217a07ac1fd0be9010e45786ab133627ac32c812111ee05542ea80430a0a) (ReplayFast.packedGroup 6 0x422c19f828f0bf2085c3338af3012227dc12682510ba60c7c19789b5131e109c5634047a10e0cf4195907d131e45a47b3832513ee04dc731402d805a27fc19e92ab008e263c09184810f7e1d2c01289e913a615844e240478652048c01689ff008e00944f49087216a0cf4a02896112f245a4334802113ee0aac44f8525026e397a023c32726dd00b601285f11f39009601280278c7627c2012c1230d5e16dc0a089ff107220f4012831f06aa0d641ad83290656238c4c7802d12c21efc3e189df0e961bf4289806900ca274c0b981811e4227140968449008e047c2368153167e348c219846b015234b41d28f7c804b1abc4ff89a3004a42d47309060804b1abc03d89a3024616dc0a089ff0baa263c016832513be13748e68027066214148f28b8f004901a609186af13fe0ac4016804d13bd008e1e48022809b0504784404b813e056405e40358a2a00d2023c32121f100d61cb808f2782128c8bd810c805b263c02390b30f723bbc3df87c1064a1a5426c89a300f60a947cb89790676473c016859314a22712016c63f0f8a274c28a803504fe0d8c14b89fb11ae109408684c5099200b201ac5ef043a0cec3c889d3024209d406781db006a00c43cc89f6808f263c34a816d000618fc19290b30f8a1b047e287b913a627dc018844900f63fd2022c72d007f2354091403b8f7e1f3477d401d8ebe1d2c77787bf1df5003e034800f003a086451286b309fd007601f800f00760074034824d261a2fcc22e836501061a0433d833101f6013201fc09700760d3c8f2815e801f01a410c8a2516120934359800e803b093401f801d00d201141a78084808b09348f2907520fa11741069380803b01a410c801d008a011c9c08094808f093410c8045058a0292022c01d00d208649ec8a25010246149c0831b008a199425281110d66211a022c069160a00741268081230a011499c821927020c6c9ec8a251612025c01d80471766108c1d583990096111a04bc6b300d1011616e8f250cc602f201fc2c5007d0076126820d077208649ec858500d201145128b0900761c3c18a801d02364b6200ec6b30a0600a400e408580d21acc021821900d21acc5128503088900ee034804504324f645128303259a03e4359808500761994281801c807702f42818043027600ea042c2a90cf60412034c24d010a025c0408763008a086404c8627062a0c6c5828b09039a042c85a809d27b20d3c034409d813a2ecc053802326b21062034c0d502ba09345848b050d6e0504211841f00d2152c52240a7813a2ecc566802280eb01d44db40998132021604282190ee10266022821927b22c141269075216a15dc2c086b702820d3c5868122812f42d436a4085960a08649ec8097008a0d3c153907d0d6e02145c781170aa20024548409784324f64040804506ca0214198804d809a048a042c1410d6d020610c824d058a431a025c07f10390116582833d1eb241f2007c07103023c64281931509e2008c30f8625039a479406c8123069e2c0a006c6b500860d8c35886b501320a740078359001a18341a6835f088a012c5908169024e47945e180fe801f003c35a84fc801f0d8c3588081052e003c97385ff0c1a127a007c045001e05fa022c29f053a41cc99f85ff01ed003e02283632242003c02186b101020a74386860d06b21afa022c04506b20d3485c404586c64a74007804306c64a743588081053a0d641af834d0c1a1afc38682a91e96011416a40818206026203ac9a90a1a26aa02ac0550179017631991a280af1abc021404d8b862c0a025c60501e100ee30f8096804b009402b40378cba0202018c089235100a687b8f8f040e0e5c04485e7084609c40f3866b0f9201f479140198e66006468d82e919c5006617382e519b50056296810e801341f478a90b7001100160488029069e005401b8dbd014e00a400c8db31b9a05746aa82ef03ea314c06f80eb24a200146e9917102ba3554018814d06c2370a018c0fd006200ec1d3839f1bba375c6e8849101cd00162a6840b000a375a01dc04b10c21bc409a403786c600a200cc0eb006e03ac9288c53003205746aa80eb02ca49446de80df0aa2374c2918ddd10ee032c1d7803b1b9d00de13580d1005622f2014cb21065200a2002c0051ba100a6053812d002a00a46e780a7006204bc042838480530054014840f1ba6369401b8dd70a56029c62980dd02ba355420a803b9ba211fc094403780522c8405380e70a7219ec05a4029814e03f400a8c531b4a03740ae80292242029a014cddb1aaa36940a58dd70a4e11f495a8074802b0054465834f002b029c0ae804d0076029c1ad8195020e226c0148899029e00dc1aa9343002a0b9c02e8c650de61bac39c86ff05f619bc06d81a306b20e7206dc523016a08ea01bc10906aa4d0a014c04d06aa00ec026835b014e065444d83590c8e036c0b4934308420ac4095802904de46ca014c0291596470200ac04d06b200ec026835b014e06540259343029a041c44d805d02120624375815107fe00dc173839d002a102c710410983f607f40cb85c70c8d01360538b2102ba48bc158804d0076051c1358108809b0d84590403b809a0d84053803b009a057409e82b106c6051e46f818b030606445ab8eac821f043c733413d86b60132087c52d1b060ba474c404d814e00ec59082cb2686))) (q (q (ReplayFast.packedGroup 6 0x18cc34a8257011a25fc03c831d02e6016c0c0898502da0d5a02dc18501a6016c03a809713121ef44c5917d02d501e618685030009002e88587b91dde3e5c4b285ef067619bc34a80ed04ae418c7d8805b00f20abc051800b13121ef44c5409f810e25f47cb89648117265c9f28998803f17c400f40298be200a2017c5f1005d01962f880648027022c009409d94de004a006c00d0025026e49b8012813303cc00940978aaa004a04ac743002501ce0398012812302dc009408f8186004a046c0bf002502267e6801281070234009407f8d62004a03cc605002501d6301801280b71804009404f8bbe004a026c6ad002500ce35a8012805717c42e7401f8026007c019802b009a1be400c93fb12d6016c4ba402b92d600ac02783d3009a4f244b7404d805601344b7404f8b6e00ac027896f12f2010c22a8f0527f6199489880bd11d205cc4ba87c10f8625943ae86fd113a0c940cd8529030e25ca027c96f233e25a2015c50902da1ffc40185b712d618f42268f5d0f7200ac4b48ad712ea156432a8f930c320cc415190ed1296013c3598020809f18f47ae87bf0eaa1f043ae85b70eb61e4c9bc9371097612f40fb804f050a45ba015c96b0c7a3d743dc8eef0f7e1cb447485b710061ffc27183d902e605dc0ba83770d6600848f983311e2a2bc44a5870d12ca235444e8335038211a200fc00712f625b40988505000e01e426c801f10e601d40a0802a80f3004c00380268067001c4bd401f89b2007c4398633002900ae1e0843509420ea493580ee803f25ec9d1896c803314244b740078246006400380bd067a007c089802a8017189c00540158d6a005200cc6af0d5600ca009c9c305da00644fe8089134219648b189dd0a46004c31e801d1f8a01e44fa90b5131a048c9fd856113a1004e009807e80330224291863d13421aac4fd8fcb0ca60cf404180190a0a27747ec858c8113048c02186b300861abc4fd8089131a0c9485887bf0e5a23544d0408993fa42d41768078810f0cac0a1400d801a048a042c87301124f8a041c007219501fe0b889fc8047033c0114031852a033409040298a4600c41cb808900521164251813f09f60f04846813a80fb41dc4f940698f961af4859812280cf1a4434986111df1015e2c7902880ab0e4432d404786da216499b40198a3a0062019c33d000e000c865402b80aa117c578401f800e501200cc0072359005e7c386bd1ec1005601089fa800f1abc0218015000e199c33089a3133e1d6c5544015800e1984334818c800f0cf402386670cc219a431280070d461ab400b8fa1171e3c1c8e7801523da0064283806680331a7c7664015802a07ac0438b27073201a200bc33d0d5a001c31380470cce19843348ae7062e22ac0f7835b06aa048c00a802f02ba427c4478e28800f1a8c3138057067a011c33386610cd21ab4041831f000e2b9c04d84ff05e6005c212802f02c6141c4b789dd13b604e44ef40178c4e0c74573900d0b5e168c333866924d605541fd400781060ca419e86ad0c4e015c02386670cc219a4187835b06aa00642f6835904f209d40038017164e07ac0198101239d005e00b888b004202bc17a898a800f0c3c00385cf0171006604186691f420d6c194833d0d5a189c02b80470cce198435083590056007c03e8529150a4ccc003875910ce01fc093801880fb00bc03e889f02f901f6017926b208601f413d81271a8a01fe091802f03261eea015c1ed03de021c03f80330056473c068839909d6108a041c33d0d5a189c02b80470cce19843349063062a0c5c85681b9010602141b082490e1a048a042c123005e1c34124816f178a3cdc839876a8107189c19e831700ae10e2017c4b5004200ba02bc33d21d9011e02b86670cc219a4313833d21da1ab4023894f1446287c51086330b6e225c5019397216a0c7c50280770d1d011e3338669139e020c09191250f821d7429186690c96021404785d300b616ec2dc80471495023e04281230d5a44943e087910cd22a1c8028a4c810b020c3568627067a19a42f6821d272e0d6413a81db0f262742041c6610cd2274a023d0770db21f043a7940a806b011c01a401b8a12006a040c6331eba4644830406980d2363423b8d9280d301a477284831db101a623b909480cb25b44b5897b093a25da029cfa10db63c0a024d07713b1011e0bc8f8f072e1454024402d806227da005c00b0ae9009e01389e1004226944e381230c6616dc34687bf0eaa1cb43a587c10f2223544c882d3055242d44bd93eb13f222044ea836d01764cda013c0210c6616dc34687b91dde47cc3df8755004e02cc4cc90b5018d009e01086330b6e1a343dc8eef27ce14148f983310136048c3df87550e9601ec0138fa1005a42d405087550e9618cc285804300a607244ca8679054a11cc23e804680a71d54319898112fa112c99b82df05ce1ea4023c14116b100b60168f97019226540e4836d266e02ec3c7402d92da25ac0e4836d266e02ec4b24027809a095a012c5ef12cd008601281230042000c05a80270d461a9c5788053018202f2013c02504ad0086016802113fe01ec013801a8043048c0238961224a1f043c8871d064e268c03289790042294c21289b50f660cf41c5916902c227da032c065216a263a032c123008e258489287c10f1243cc4f84047805a048c01289e9008e) (ReplayFast.packedGroup 6 0x13d43dc8eef1ed21f043ae87910b6e4fa4040937526f2004412e8024800f000400280150c660ac40038009004e13d43e287c10f7e1ee43ae8eef001a020440681571329003632680091ed20cc43cb90b5003e3e5c064899f0652024a005cf5b006900260198000800f0004002800709b2009c01940078562271c4f0844d0002001400a803309ea1f043ae88410f7e01844fc87550e960b4c15490b50652011c4ea88a300d900163598000800726444c0898314fe2612000c0070002000c002817b13e5001600189a500022644005812321661f043c8863f0006001404a8003010e25ec2eb85b70012010a002c08712f60864002400b8002000c4c889a5054a06fc09182c1023e271a004c057136d001602f85e7200a27e2000c003000a000403f807d0f7e1d5403d8043000601fc4ff8d97138d00160268001800e00140108633008616dc00189a5108a2104013807b09ea1f043df87910eba1d540048471001627e4398879326e21d6c05580370be6077c0ad82e1097e10a400090e901621b0a005c00500062694013807b0012008427a86330cd6002c00690cd089202f2006c00500062694013807b001219ac02185050052044a005c00500062694013807b0012010c2db82d305460ca4049806d005205cc4e3850523a50026010804309ea1efc3aa876509b218cc00189d510e600bc227867d09260b8c2424005800a4b3408e86ab0006275402189c70c7a46ec3b08a98800b1aac33285b705a6000c4d282a9216a0ca496681130072038c4bd889102ba0cc41a68173138e27848e9878d0a0a0214390800f00d627e2001c009000a000c1698043055242d44ca800b00fe268c7e5800d216a259c16982a9001601fc4d1869500f617744cb805d0081002e26c8695004e127408a89968013000c00490b5001625ac7cb87cb0d7a41dc4df400b8086000c85a86950c7a005c0058a2d00c9002e03f80170c7a010c0028003063e196415886950886006c02780130a0a00ec00587550ce2274a009c01900e2060400e84eb00e6004c21c401d80de03d41a791e480330aa47d482d30c4a006200dc2a91f520b4c33680590033014422d807101ae012c836834f01e9005e0028003216a0aa426c82d30d2a0454013800d9e12146404885028017196431e803b0eca00743bd8f9b0f0a3c4454c813301ca0522004c6590006010c85a80090f7e1ee43aa8eef1f2e25ac31e802b216a3e5c4b5865900fe365c4bc4009a1d6462c885807f138900160018009000a26644dd90b521d628544b7400580860024001816d002e00143e587b90ee63eac1988f7902e62bc2004c0030012002c0b6804300fe1db40b98af1268e0cc43b987cb0d7a41dc0cf81228017002c001400980060024005c999216a25bc7cb87cb0d7a0122004c00300861a5403d8009268e41d40b983310f01002685a869500f6458c4ca896b12a6271419985c50c66434a002c16d002e1f2c03340038012002c31f80430d2a048c85987bf0f721d547d58eef001a3e5c00188731f463e7c1988005139219d403f89de800b048c02186411ef225b40b9821d01363ec404680790639000e021800b024642cc3dc8eef001a3e5c32c8fab0f821e2400480030c7e00b400c816d1ef21dcc00d8173066222ac56d821d0136023427f8004805b002c09190b30f723bbc3e087890012000c7e2816d0033255c87989d8801b002c09190b30f821e2401680038012002c31f80430656000c4cc816d0c82265c091930d010e0c9436093c110ad000e32c821906560024005863f001a048c19286e500fe023400184ff1d810036004800b0086021c00c80691f2d0026005863f0086048c19290b30f723bbc0068087001219647cb808f0057007c3724009810e259c2ee8041132e00ac1958f911f8a0cc4282800920fa290c02a400d8016048c85987c10f120034016c94f21e62672015d3fb133d0036005812321661ee477783250c7e19647cb8089001a1b947e286990ba20cc402190b30f7e1cb4015821d0062026401e808300a600b41578181063900b604c802d0a32027a029c2a5008642cc3df87550c7e19d4029805b07a201fc4f8405b80fe2582029c47105ce01fc001873b00a63102015d0b30f7e1d5431f805b0cea00aa006c00b024642cc3dc8eef1f2e1efc3968325001a252c00f8973034a00ae03f8978801b010c1e580890662141434b800b024642cc3dc8eef0cb21efc3e08791043a03a403190bb089213c4015800d013a076c2b6838b00ea0312015c5ef0796025c01540638a160a9485987bf0e5a0c9405093fb12aa273403189b881430c944f689c100c62572016c331064a003404c809d0402027c9fd89ed12ba069422a807f0059027e15289a9028a25544e680ad024a071438340898086002c09190b30f723bbc7cb8659054a18fc34e90611f2224fc282850b08920f2c278805b043a0264281405b915a25d2005c00b12ca25f47cb87cb0d7a41dc4c4400b8016048c043870c8017010c4c48d990f723bbc005898f00b602244c2809f043a1f043c885ef01a601fc1e593af0056260c9fd8f091316025e1f481188113010c4c48d990f723bbc31d800b131e05b43208fc51306262c0448f9f12f9016e4b2897d1f2e1f2c35e8d991311002e4be812322161ee47778f9712ca002c1ac8121019e0cec10e866f0006)) (q (ReplayFast.packedGroup 2 0x140138003132a001c4c08001000a005403b84f4800713640008005002a1934003884920ca13d428287c10f7e1ee43ae872d1dde3da4198800900163e5c00f800d007e000a006c64d20ca141426c80010246473c46a898b02f20e5c87b8ad708b2465401180e0801717542db80010116002c4cf40098c9a) (ReplayFast.packedGroup 0 0x435780010066001c0008005002a000c4e38991134a13d402287be8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26054 : (runProg 6 (evenMask 217) (s26054,get4 s26054 0) p26054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h62 h64 h78 h79 h91 h93 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26054 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4054 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z5057,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z6678,Z1976,Z1976⟩,⟨(R u128 Z2896 128),(R Z7440 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z170 68),Z4286,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R (R Z5470 u91 91) u106 106),Z1186,Z1186⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨(R u128 Z3090 128),(R Z7674 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1432 96),Z5978,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7070,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3470⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1735,(R Z6334 u46 46),Z1735,Z1735⟩,⟨(R Z2713 u114 114),Z7260,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4090 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5161,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u103 Z2028 103),Z6735,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2934 121),(R Z7470 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4368 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1231,(R Z5665 u106 106),Z1231,Z1231⟩,⟨Z2236,Z6912,Z2236,Z2236⟩,⟨(R u128 Z3242 128),Z7720,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z461,(R Z4842 u78 78),Z461,Z461⟩,⟨Z1517,(R Z6094 u52 52),Z1517,Z1517⟩,⟨(R Z2450 u79 79),Z7113,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3538⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4962 u15 15) u79 79) u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1827 4),Z6418,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z7301,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4117 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,(R Z5248 u106 106),Z1113,Z1113⟩,⟨Z2068,Z6761,Z2068,Z2068⟩,⟨(R u57 Z2954 57),Z7525,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4578 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1313,(R Z5783 u106 106),Z1313,Z1313⟩,⟨Z2264,Z6979,Z2264,Z2264⟩,⟨Z3341,(R Z7763 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z543 u91 91),(R Z4885 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u93 Z1594 93),(R Z6154 u46 46),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2491,(R Z7161 u52 52),Z2491,Z2491⟩,Z3611⟩,⟨⟨Z869,(R (R (R Z5016 u15 15) u79 79) u106 106),Z869,Z869⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6510,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2760 53),Z7348,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4186,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R (R Z5317 u91 91) u106 106),Z1137,Z1137⟩,⟨Z2138,Z6787,Z2138,Z2138⟩,⟨(R u121 Z3026 121),(R Z7593 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4692 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,Z5832,Z1343,Z1343⟩,⟨(R (R Z2319 u46 46) u61 61),Z7043,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3412,(R Z7837 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4918 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6234,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2581 u52 52),Z7206,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3710⟩,⟨⟨Z935,(R (R Z5035 u15 15) u79 79),Z935,Z935⟩,⟨Z1959,Z6602,Z1959,Z1959⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7400,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4059 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z5084,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),(R Z6702 u52 52),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u128 Z2903 128),Z7446,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z174 68),Z4302,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z5478 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,(R Z6846 u52 52),Z2219,Z2219⟩,⟨Z3098,(R (R Z7683 u46 46) u52 52),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4784 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),Z5998,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2404,Z7076,Z2404,Z2404⟩,Z3489⟩,⟨⟨Z654,(R (R (R Z4946 u15 15) u79 79) u114 114),Z654,Z654⟩,⟨(R (R Z1764 u106 106) u114 114),Z6354,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2717,Z7278,Z2717,Z2717⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4096 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5174,Z1082,Z1082⟩,⟨Z2050,Z6739,Z2050,Z2050⟩,⟨(R u121 Z2942 121),(R Z7479 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z242,Z4486,Z242,Z242⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5694 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2240,Z6933,Z2240,Z2240⟩,⟨(R Z3263 u125 125),(R (R Z7728 u46 46) u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4862 u78 78) u106 106) u114 114),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6110,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2463,Z7122,Z2463,Z2463⟩,Z3547⟩,⟨⟨(R u96 Z804 96),(R (R Z4993 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1848 68),Z6450,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z7309,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4122,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R Z5274 u106 106),Z1121,Z1121⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z7535 u46 46),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩,⟨⟨(R Z304 u39 39),Z4619,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1325,(R Z5790 u114 114),Z1325,Z1325⟩,⟨Z2275,(R Z6999 u52 52),Z2275,Z2275⟩,⟨Z3355,(R Z7787 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z548 4),(R Z4902 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1638 96),Z6178,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2496 128),(R Z7167 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3637⟩,⟨⟨Z887,(R (R Z5021 u15 15) u79 79),Z887,Z887⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6526 u52 52),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2782 117),(R Z7360 u52 52),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4208,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1154,(R Z5375 u106 106),Z1154,Z1154⟩,⟨(R Z2158 u46 46),Z6795,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7619 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5842 u114 114),Z1349,Z1349⟩,⟨Z2328,Z7053,Z2328,Z2328⟩,⟨Z3418,(R (R Z7849 u46 46) u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4925 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1666 1),Z6262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z7223 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3727⟩,⟨⟨Z966,(R (R Z5039 u15 15) u79 79),Z966,Z966⟩,⟨Z1964,Z6618,Z1964,Z1964⟩,⟨(R u117 Z2845 117),Z7414,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z5101 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),Z6721,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2914 57),Z7450,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4338 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1212,(R Z5493 u91 91),Z1212,Z1212⟩,⟨Z2223,(R Z6874 u46 46),Z2223,Z2223⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7692,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4793 u78 78) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1485 93),(R Z6014 u46 46),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2428,Z7084,Z2428,Z2428⟩,Z3498⟩,⟨⟨Z660,(R (R Z4951 u15 15) u79 79),Z660,Z660⟩,⟨(R u103 Z1802 103),Z6374,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2724 53),(R Z7285 u52 52),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4104 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5200,Z1093,Z1093⟩,⟨Z2056,(R Z6744 u46 46),Z2056,Z2056⟩,⟨Z2946,(R Z7486 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z251,Z4498,Z251,Z251⟩,⟨Z1288,(R Z5760 u106 106),Z1288,Z1288⟩,⟨Z2245,Z6941,Z2245,Z2245⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7746 u52 52),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z493,(R (R Z4867 u78 78) u106 106),Z493,Z493⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z7131,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3581⟩,⟨⟨(R u1 Z823 1),(R (R Z4997 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1857 68),Z6470,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7327,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4150 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5284,Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z6774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3002 57),(R Z7576 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4645,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1331,Z5801,Z1331,Z1331⟩,⟨(R Z2290 u106 106),Z7028,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3375,(R Z7806 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4909 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1643 96),Z6202,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2500 128),Z7179,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3645⟩,⟨⟨Z911,(R (R Z5025 u15 15) u79 79),Z911,Z911⟩,⟨(R u117 Z1917 117),(R Z6553 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7379 u46 46),Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4226,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z5383,Z1172,Z1172⟩,⟨Z2189,Z6813,Z2189,Z2189⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z7628 u46 46) u52 52),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5865,Z1394,Z1394⟩,⟨(R Z2342 u125 125),Z7058,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩,⟨⟨Z595,(R (R Z4930 u15 15) u79 79),Z595,Z595⟩,⟨(R u65 Z1700 65),Z6298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3737⟩,⟨⟨Z970,(R (R (R Z5044 u15 15) u79 79) u114 114),Z970,Z970⟩,⟨Z1968,(R Z6638 u46 46),Z1968,Z1968⟩,⟨Z2859,Z7423,Z2859,Z2859⟩,(R (R Z4028 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5154 u106 106),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u103 Z2024 103),Z6731,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7464 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4358 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R Z5503 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2232,Z6891,Z2232,Z2232⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7701 u46 46),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6054,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u103 Z2438 103),Z7097,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3509⟩,⟨⟨Z669,(R (R (R Z4958 u15 15) u79 79) u91 91),Z669,Z669⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z7295,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4109 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R Z5214 u91 91),Z1103,Z1103⟩,⟨(R u103 Z2060 103),Z6754,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2950 57),Z7512,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z270,(R Z4562 u106 106),Z270,Z270⟩,⟨Z1302,(R (R Z5768 u106 106) u114 114),Z1302,Z1302⟩,⟨Z2254,(R Z6967 u46 46),Z2254,Z2254⟩,⟨Z3319,Z7756,Z3319,Z3319⟩⟩,⟨⟨Z517,(R Z4876 u78 78),Z517,Z517⟩,⟨(R (R (R Z1577 u15 15) u29 29) u32 32),Z6142,(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R (R Z1577 u15 15) u29 29) u32 32)⟩,⟨(R u128 Z2486 128),(R Z7141 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3586⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),Z6494,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z7334,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4166 u114 114),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),(R Z7586 u52 52),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4670,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z5819,Z1338,Z1338⟩,⟨Z2295,Z7039,Z2295,Z2295⟩,⟨Z3384,(R Z7823 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4914 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6217 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7191,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3691⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5030 u15 15) u79 79) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1949 u46 46),Z6578,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7390 u52 52),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4254 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z5399,Z1179,Z1179⟩,⟨Z2194,Z6820,Z2194,Z2194⟩,⟨(R u128 Z3083 128),Z7647,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1418,Z5962,Z1418,Z1418⟩,⟨Z2376,(R Z7064 u46 46),Z2376,Z2376⟩,Z3445⟩,⟨⟨(R Z621 u15 15),(R (R Z4934 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1718,Z6314,Z1718,Z1718⟩,⟨Z2662,Z7252,Z2662,Z2662⟩,Z3756⟩,⟨⟨(R u4 Z982 4),(R (R Z5050 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,(R Z6658 u46 46),Z1972,Z1972⟩,⟨(R (R Z2885 u52 52) u64 64),Z7434,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4055 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),Z5064,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),(R Z6682 u52 52),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u128 Z2899 128),Z7441,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4290 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,(R (R Z5472 u91 91) u106 106),Z1195,Z1195⟩,⟨Z2207,(R Z6835 u46 46),Z2207,Z2207⟩,⟨(R u128 Z3095 128),(R Z7678 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4752 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1433 96),Z5982,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7071,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3471⟩,⟨⟨(R u93 Z645 93),(R (R Z4943 u15 15) u79 79),(R u93 Z645 93),(R u93 Z645 93)⟩,⟨(R Z1760 u106 106),Z6338,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u114 114),(R Z7261 u46 46),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4092 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u93 Z1069 93) 117),Z5162,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R u103 Z2029 103),Z6736,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2936 121),Z7474,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4474 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5669 u106 106),Z1235,Z1235⟩,⟨Z2237,Z6919,Z2237,Z2237⟩,⟨(R u128 Z3243 128),(R Z7723 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z462,(R Z4848 u78 78),Z462,Z462⟩,⟨(R u62 Z1518 62),Z6101,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,(R Z7114 u46 46),Z2454,Z2454⟩,Z3540⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4963 u15 15) u79 79) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),Z6426,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z7302,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4118 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z2070,Z6764,Z2070,Z2070⟩,⟨(R u57 Z2955 57),Z7526,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4590,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1314,(R Z5785 u106 106),Z1314,Z1314⟩,⟨Z2267,Z6995,Z2267,Z2267⟩,⟨Z3351,(R (R Z7764 u46 46) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4888 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1635 96),Z6158,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 Z2492 128),(R Z7163 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3613⟩,⟨⟨Z875,(R (R (R Z5017 u15 15) u79 79) u106 106),Z875,Z875⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7349 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4190,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,(R Z5320 u91 91),Z1146,Z1146⟩,⟨Z2140,Z6788,Z2140,Z2140⟩,⟨(R u121 Z3027 121),Z7594,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4707,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1344,Z5834,Z1344,Z1344⟩,⟨(R (R Z2320 u46 46) u61 61),Z7044,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R (R Z7838 u46 46) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4920 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6246,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2582 u52 52),Z7217,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3713⟩,⟨⟨Z938,(R (R (R Z5036 u15 15) u79 79) u114 114),Z938,Z938⟩,⟨Z1961,Z6606,Z1961,Z1961⟩,⟨(R u117 Z2836 117),Z7401,(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4060 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),Z5085,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),Z6716,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2904,Z7447,Z2904,Z2904⟩⟩,⟨⟨Z175,Z4310,Z175,Z175⟩,⟨(R Z1208 u32 32),(R Z5480 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,(R Z6852 u46 46),Z2220,Z2220⟩,⟨Z3102,(R Z7685 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z418 65),(R Z4787 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1476 93),Z6002,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2407,Z7077,Z2407,Z2407⟩,Z3491⟩,⟨⟨Z655,(R (R Z4947 u15 15) u79 79),Z655,Z655⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨(R Z2718 u114 114),(R Z7279 u46 46),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4097 u15 15) u79 79) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z5177,Z1087,Z1087⟩,⟨(R Z2052 u39 39),Z6740,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2943 121),(R Z7481 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z243,(R Z4490 u114 114),Z243,Z243⟩,⟨(R u121 Z1270 121),Z5702,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6934,Z2241,Z2241⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7736,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4863 u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6114,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2472,Z7123,Z2472,Z2472⟩,Z3550⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4994 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z6454,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7315,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4126,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R Z5279 u114 114),Z1122,Z1122⟩,⟨(R u57 Z2086 57),Z6769,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z7557 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4630,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1326,Z5795,Z1326,Z1326⟩,⟨Z2276,(R Z7005 u46 46),Z2276,Z2276⟩,⟨Z3357,Z7788,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4904 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6182,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2497 128),(R (R Z7168 u46 46) u52 52),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3641⟩,⟨⟨Z888,(R (R Z5022 u15 15) u79 79),Z888,Z888⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6538,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2783 117),Z7365,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4214 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R (R Z5376 u106 106) u114 114),Z1161,Z1161⟩,⟨(R Z2159 u46 46),(R Z6802 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7623 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1352,Z5846,Z1352,Z1352⟩,⟨Z2330,Z7055,Z2330,Z2330⟩,Z3422⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z7233,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3729⟩,⟨⟨(R Z967 u91 91),(R (R Z5041 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,(R Z6622 u52 52),Z1965,Z1965⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7418,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z5135,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2014 103),Z6722,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2917 57),(R Z7451 u52 52),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4342 u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 Z1213 96),(R (R Z5498 u91 91) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,(R Z6878 u46 46),Z2224,Z2224⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7693 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4794 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1487 93),Z6018,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u103 Z2429 103),Z7086,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3501⟩,⟨⟨Z663,(R (R (R Z4954 u15 15) u79 79) u91 91),Z663,Z663⟩,⟨(R u103 Z1803 103),Z6378,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2726 53),(R Z7287 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4106 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5201,Z1098,Z1098⟩,⟨(R u103 Z2057 103),(R Z6746 u52 52),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7492,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z254,Z4502,Z254,Z254⟩,⟨Z1290,(R Z5761 u106 106),Z1290,Z1290⟩,⟨Z2247,(R Z6942 u46 46),Z2247,Z2247⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7750 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z509,(R Z4868 u78 78),Z509,Z509⟩,⟨Z1571,Z6126,Z1571,Z1571⟩,⟨Z2481,Z7132,Z2481,Z2481⟩,Z3582⟩,⟨⟨(R u65 Z840 65),(R (R Z4998 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z6474,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7328 u46 46),Z2753,Z2753⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4154,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5285,Z1126,Z1126⟩,⟨(R u57 Z2102 57),(R Z6775 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3003 57),Z7578,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z334,Z4647,Z334,Z334⟩,⟨Z1335,Z5813,Z1335,Z1335⟩,⟨(R Z2291 u106 106),(R Z7031 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3376,(R Z7810 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1644 96),Z6206,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2502,Z7183,Z2502,Z2502⟩,Z3647⟩,⟨⟨(R Z913 u114 114),(R (R Z5026 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,(R Z6554 u46 46),Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z7384 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z3973 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4230 u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5390,Z1176,Z1176⟩,⟨Z2190,(R Z6814 u46 46),Z2190,Z2190⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7639 u46 46),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,Z5954,Z1396,Z1396⟩,⟨(R Z2345 u125 125),Z7059,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3428⟩,⟨⟨Z599,(R (R (R Z4931 u15 15) u79 79) u114 114),Z599,Z599⟩,⟨Z1706,Z6302,Z1706,Z1706⟩,⟨Z2649,(R Z7244 u46 46),Z2649,Z2649⟩,Z3739⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z6642,Z1969,Z1969⟩,⟨(R (R Z2880 u52 52) u64 64),Z7428,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5158,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2025 103),Z6732,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2930 121),(R Z7466 u52 52),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4365 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1222 96),(R Z5505 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7708 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4806 u78 78) u91 91),Z436,Z436⟩,⟨(R (R u93 Z1498 93) u125 125),Z6070,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2439,Z7098,Z2439,Z2439⟩,Z3527⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R (R u53 Z2736 53) u61 61),Z7296,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4110 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R Z5215 u91 91),Z1105,Z1105⟩,⟨(R u103 Z2061 103),Z6755,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7516,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4563 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,(R Z5769 u106 106),Z1305,Z1305⟩,⟨Z2256,Z6976,Z2256,Z2256⟩,⟨Z3321,(R Z7757 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z518 u15 15),(R Z4882 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6146,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u128 Z2488 128),(R Z7148 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3606⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),Z6501,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z7338,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4170,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1130,Z5297,Z1130,Z1130⟩,⟨(R u121 Z2126 121),Z6782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),Z7588,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4672,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,Z5822,Z1339,Z1339⟩,⟨Z2310,Z7040,Z2310,Z2310⟩,⟨Z3385,(R Z7827 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6218 u46 46),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨Z917,(R (R Z5031 u15 15) u79 79),Z917,Z917⟩,⟨Z1952,Z6582,Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R Z7392 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4266,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5402,Z1180,Z1180⟩,⟨Z2195,Z6823,Z2195,Z2195⟩,⟨(R u128 Z3084 128),(R Z7648 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),Z5966,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z7066 u52 52),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3452⟩,⟨⟨(R (R Z622 u15 15) u29 29),(R (R Z4936 u15 15) u79 79),(R (R Z622 u15 15) u29 29),(R (R Z622 u15 15) u29 29)⟩,⟨Z1726,Z6318,Z1726,Z1726⟩,⟨Z2663,(R Z7253 u46 46),Z2663,Z2663⟩,Z3758⟩,⟨⟨(R u4 Z984 4),(R (R Z5051 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z6662,Z1973,Z1973⟩,⟨(R u128 Z2890 128),Z7435,(R u128 Z2890 128),(R u128 Z2890 128)⟩,(R (R Z4050 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u15 15) u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),Z5079,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),(R Z6690 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u128 Z2900 128),(R Z7442 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z172 68),Z4294,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,(R Z5476 u91 91),Z1198,Z1198⟩,⟨Z2212,Z6843,Z2212,Z2212⟩,⟨(R u128 Z3096 128),Z7679,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4761 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1438 96),Z5986,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4944 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6342 u52 52),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2715 u114 114),Z7262,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4094 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨Z2030,Z6737,Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R Z7475 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4478,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),Z5677,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,Z6922,Z2238,Z2238⟩,⟨(R u128 Z3245 128),Z7724,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z466,(R (R Z4859 u78 78) u106 106),Z466,Z466⟩,⟨(R u62 Z1519 62),Z6102,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,Z7118,Z2459,Z2459⟩,Z3545⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1833 4),(R Z6434 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z7303 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4119 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R Z5268 u106 106),Z1116,Z1116⟩,⟨Z2072,Z6766,Z2072,Z2072⟩,⟨(R u57 Z2956 57),(R Z7527 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z281,Z4596,Z281,Z281⟩,⟨Z1316,(R Z5787 u106 106),Z1316,Z1316⟩,⟨Z2273,Z6996,Z2273,Z2273⟩,⟨Z3352,Z7779,Z3352,Z3352⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4890 u78 78) u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6162 u52 52),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2493,Z7164,Z2493,Z2493⟩,Z3620⟩,⟨⟨Z882,(R (R (R Z5018 u15 15) u79 79) u106 106),Z882,Z882⟩,⟨(R u117 Z1905 117),(R Z6517 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7357,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4194 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1150,(R Z5326 u91 91),Z1150,Z1150⟩,⟨Z2151,(R Z6789 u46 46),Z2151,Z2151⟩,⟨(R u121 Z3028 121),Z7599,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4726,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,Z5836,Z1346,Z1346⟩,⟨Z2322,Z7048,Z2322,Z2322⟩,⟨Z3415,(R Z7843 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4921 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1653 96),Z6250,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2585,Z7221,Z2585,Z2585⟩,Z3719⟩,⟨⟨Z956,(R (R Z5037 u15 15) u79 79),Z956,Z956⟩,⟨Z1962,Z6610,Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z7407 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z5087,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),Z6718,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u128 Z2905 128),Z7448,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4322 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1209,(R Z5485 u91 91),Z1209,Z1209⟩,⟨Z2221,(R Z6865 u46 46),Z2221,Z2221⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7688,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4789 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1479 93),Z6006,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2413,(R Z7078 u46 46),Z2413,Z2413⟩,Z3493⟩,⟨⟨Z657,(R (R Z4948 u15 15) u79 79),Z657,Z657⟩,⟨(R Z1787 u39 39),Z6362,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2721 53),(R Z7283 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5179 u114 114),Z1088,Z1088⟩,⟨(R Z2053 u39 39),Z6742,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2944 121),(R Z7483 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z248,(R Z4492 u114 114),Z248,Z248⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5704,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2242,Z6936,Z2242,Z2242⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7737 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4864 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u93 Z1531 93),Z6118,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7124 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3566⟩,⟨⟨Z811,(R (R Z4995 u15 15) u79 79),Z811,Z811⟩,⟨(R u68 Z1853 68),Z6462,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z7322,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,Z5281,Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),(R Z7561 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u103 Z317 103),Z4634,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1328,Z5797,Z1328,Z1328⟩,⟨Z2278,(R Z7023 u46 46),Z2278,Z2278⟩,⟨Z3359,(R Z7791 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4905 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6186,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2498,Z7175,Z2498,Z2498⟩,Z3642⟩,⟨⟨Z895,(R (R (R Z5023 u15 15) u79 79) u114 114),Z895,Z895⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6546,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2789 117),(R Z7366 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4218,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,(R Z5378 u106 106),Z1163,Z1163⟩,⟨(R Z2161 u46 46),Z6808,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3050 u91 91),Z7624,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1353,Z5851,Z1353,Z1353⟩,⟨Z2334,Z7056,Z2334,Z2334⟩,Z3424⟩,⟨⟨(R u68 Z590 68),(R (R Z4928 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),(R Z6278 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z7234 u46 46),Z2639,Z2639⟩,Z3733⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1966,Z6630,Z1966,Z1966⟩,⟨(R u117 Z2847 117),(R Z7419 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4021 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4074 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5148 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2021 103),Z6725,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2921 57),(R Z7457 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4346 u91 91) u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),(R Z5500 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2226,(R (R Z6879 u46 46) u52 52),Z2226,Z2226⟩,⟨Z3211,(R Z7695 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R Z4795 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6022 u52 52),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u103 Z2432 103),Z7089,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3503⟩,⟨⟨Z664,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z664,Z664⟩,⟨Z1805,(R Z6386 u46 46),Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R (R Z7288 u46 46) u52 52),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4107 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R (R Z5212 u91 91) u106 106),Z1100,Z1100⟩,⟨(R u103 Z2058 103),Z6750,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2948 57),(R Z7508 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z258,Z4510,Z258,Z258⟩,⟨Z1299,(R Z5765 u106 106),Z1299,Z1299⟩,⟨Z2248,(R Z6944 u52 52),Z2248,Z2248⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7754,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4869 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),Z6130,(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨(R u128 Z2483 128),(R Z7133 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3583⟩,⟨⟨(R u65 Z843 65),(R (R Z4999 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),(R Z6478 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z7332,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4158,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5289,Z1127,Z1127⟩,⟨(R u121 Z2121 121),(R Z6777 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),Z7582,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4652 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,Z5815,Z1336,Z1336⟩,⟨Z2293,(R (R Z7032 u46 46) u52 52),Z2293,Z2293⟩,⟨Z3378,(R Z7812 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4912 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6210,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2507,(R Z7184 u46 46),Z2507,Z2507⟩,Z3651⟩,⟨⟨(R Z914 u114 114),(R (R Z5028 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1931,(R Z6562 u52 52),Z1931,Z1931⟩,⟨(R u53 Z2808 53),(R Z7386 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z3974 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4238,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R Z5397 u114 114),Z1177,Z1177⟩,⟨Z2191,Z6818,Z2191,Z2191⟩,⟨(R Z3075 u64 64),(R Z7641 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,Z5957,Z1398,Z1398⟩,⟨(R Z2346 u125 125),Z7062,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3441⟩,⟨⟨Z606,(R (R Z4932 u15 15) u79 79),Z606,Z606⟩,⟨Z1712,Z6306,Z1712,Z1712⟩,⟨Z2660,Z7248,Z2660,Z2660⟩,Z3753⟩,⟨⟨(R u4 Z976 4),(R (R Z5047 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,(R Z6646 u52 52),Z1970,Z1970⟩,⟨(R (R Z2881 u52 52) u64 64),Z7429,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4086 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5159 u114 114),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u103 Z2026 103),Z6733,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2932 121),Z7468,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4366 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1223 96),(R Z5507 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2234,(R Z6897 u46 46),Z2234,Z2234⟩,⟨(R (R Z3234 u61 61) u64 64),Z7718,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4812 u78 78) u91 91),Z440,Z440⟩,⟨(R (R u93 Z1499 93) u125 125),Z6078,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u103 Z2441 103),Z7108,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3531⟩,⟨⟨(R Z677 u46 46),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1822 4),Z6410,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z7297,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4111 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,(R Z5219 u91 91),Z1108,Z1108⟩,⟨(R u103 Z2062 103),Z6759,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7518 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4566 u106 106) u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1310,(R Z5770 u106 106),Z1310,Z1310⟩,⟨Z2258,Z6977,Z2258,Z2258⟩,⟨Z3331,(R Z7759 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z523,(R (R Z4883 u78 78) u114 114),Z523,Z523⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6150,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2489,(R Z7154 u46 46),Z2489,Z2489⟩,Z3608⟩,⟨⟨Z859,(R (R (R Z5014 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7339 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4174,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨(R u121 Z2128 121),Z6783,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),Z7591,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4678 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,(R Z5824 u114 114),Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u61 61),Z7041,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R Z7833 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4916 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1649 96),Z6222,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7197,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨Z926,(R (R Z5032 u15 15) u79 79),Z926,Z926⟩,⟨Z1954,(R Z6585 u46 46),Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R (R Z7393 u46 46) u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4274 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5414,Z1181,Z1181⟩,⟨Z2196,(R Z6825 u46 46),Z2196,Z2196⟩,⟨(R u128 Z3085 128),(R Z7650 u52 52),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z387,(R (R (R Z4747 u15 15) u78 78) u79 79),Z387,Z387⟩,⟨(R Z1420 u32 32),Z5970,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7068,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3456⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R (R (R Z4937 u15 15) u79 79) u91 91),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨Z1729,Z6326,Z1729,Z1729⟩,⟨Z2665,(R Z7255 u52 52),Z2665,Z2665⟩,Z3759⟩,⟨⟨(R u4 Z987 4),(R (R Z5053 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z6666 u52 52),Z1974,Z1974⟩,⟨(R u128 Z2893 128),Z7438,(R u128 Z2893 128),(R u128 Z2893 128)⟩,(R (R Z4052 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4058 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z5081,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),(R (R Z6694 u46 46) u52 52),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u128 Z2902 128),Z7445,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z173 68),Z4298,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5477 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,(R Z6844 u46 46),Z2216,Z2216⟩,⟨(R u128 Z3097 128),(R Z7682 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4767 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),Z5990,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2402,Z7073,Z2402,Z2402⟩,Z3488⟩,⟨⟨Z653,(R (R Z4945 u15 15) u79 79),Z653,Z653⟩,⟨(R (R Z1763 u106 106) u114 114),Z6350,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2716 u114 114),(R Z7274 u46 46),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4095 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5173,Z1077,Z1077⟩,⟨Z2044,Z6738,Z2044,Z2044⟩,⟨(R u121 Z2938 121),(R Z7477 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,Z4482,Z228,Z228⟩,⟨(R u57 Z1244 57),(R Z5687 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z6923,Z2239,Z2239⟩,⟨(R u128 Z3247 128),(R Z7727 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4861 u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u62 Z1520 62),Z6106,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2461,Z7119,Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R Z6442 u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7305 u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩,⟨⟨⟨Z88,(R (R Z4120 u15 15) u79 79),Z88,Z88⟩,⟨Z1119,(R Z5270 u106 106),Z1119,Z1119⟩,⟨Z2082,Z6767,Z2082,Z2082⟩,⟨(R u121 Z2976 121),(R Z7529 u52 52),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4606,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1322,Z5789,Z1322,Z1322⟩,⟨Z2274,(R Z6997 u46 46),Z2274,Z2274⟩,⟨Z3353,(R Z7783 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z546,(R Z4900 u78 78),Z546,Z546⟩,⟨(R u96 Z1637 96),Z6174,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2494 128),(R Z7165 u52 52),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3633⟩,⟨⟨Z885,(R (R (R Z5020 u15 15) u79 79) u106 106),Z885,Z885⟩,⟨(R u117 Z1907 117),(R Z6518 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z7358 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4206,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1151,Z5356,Z1151,Z1151⟩,⟨(R Z2157 u46 46),(R Z6791 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7601 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R Z5839 u114 114),Z1347,Z1347⟩,⟨Z2325,(R Z7049 u46 46),Z2325,Z2325⟩,⟨Z3417,(R (R Z7844 u46 46) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),Z6254,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7222,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3725⟩,⟨⟨(R Z964 u91 91),(R (R Z5038 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,(R Z6614 u46 46),Z1963,Z1963⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7412,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z5095 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),Z6719,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2908,(R Z7449 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4330 u91 91) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1210 96),(R Z5490 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,(R Z6870 u46 46),Z2222,Z2222⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7691,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4792 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1481 93),Z6010,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7080 u52 52),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3495⟩,⟨⟨Z658,(R (R Z4949 u15 15) u79 79),Z658,Z658⟩,⟨(R u103 Z1792 103),Z6370,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u53 Z2722 53),Z7284,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4103 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5196,Z1090,Z1090⟩,⟨(R Z2055 u39 39),Z6743,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7484 u46 46) u52 52),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z249,Z4494,Z249,Z249⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5754 u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2243,Z6940,Z2243,Z2243⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7739 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4865 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1537 96),Z6121,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7126 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3570⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6466,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7323,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4142,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,Z5282,Z1124,Z1124⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),(R Z7574 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u103 Z323 103),Z4638,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1330,Z5798,Z1330,Z1330⟩,⟨(R Z2289 u106 106),(R Z7027 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3373,(R (R Z7792 u46 46) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6190,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2499 128),Z7178,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3644⟩,⟨⟨Z901,(R (R Z5024 u15 15) u79 79),Z901,Z901⟩,⟨(R u117 Z1914 117),Z6550,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2805 u114 114) u126 126),(R Z7373 u46 46),(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4222,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,(R Z5379 u106 106),Z1167,Z1167⟩,⟨(R Z2162 u46 46),Z6809,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3052,(R Z7627 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,(R Z5859 u114 114),Z1358,Z1358⟩,⟨Z2336,Z7057,Z2336,Z2336⟩,Z3425⟩,⟨⟨(R u68 Z592 68),(R (R Z4929 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1694 65),(R Z6286 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z7238,Z2646,Z2646⟩,Z3735⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5043 u15 15) u79 79) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1967,Z6634,Z1967,Z1967⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7421 u52 52),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4076 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R Z5150 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2023 103),(R Z6727 u46 46),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2927 57),(R Z7459 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4354 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R Z5502 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2230,Z6888,Z2230,Z2230⟩,⟨Z3231,Z7699,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4798 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6042,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u103 Z2435 103),Z7096,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3505⟩,⟨⟨Z666,(R (R (R Z4957 u15 15) u79 79) u91 91),Z666,Z666⟩,⟨(R u103 Z1808 103),(R Z6394 u52 52),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2729 53),Z7294,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4108 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5213 u91 91),Z1101,Z1101⟩,⟨(R u103 Z2059 103),Z6751,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2949 57),(R Z7510 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z264,(R Z4561 u106 106),Z264,Z264⟩,⟨Z1300,(R Z5767 u106 106),Z1300,Z1300⟩,⟨Z2250,Z6950,Z2250,Z2250⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7755 u46 46),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4875 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1576 u15 15) u29 29) u32 32),Z6138,(R (R (R Z1576 u15 15) u29 29) u32 32),(R (R (R Z1576 u15 15) u29 29) u32 32)⟩,⟨Z2484,(R Z7135 u52 52),Z2484,Z2484⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R (R Z5001 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z6486 u52 52),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7333,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4162,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R Z5292 u114 114),Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z6780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z7584 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4662,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,(R Z5817 u114 114),Z1337,Z1337⟩,⟨(R Z2294 u106 106),Z7038,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3382,(R Z7819 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4913 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1646 96),Z6214,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7189,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3675⟩,⟨⟨(R Z915 u114 114),(R (R Z5029 u15 15) u79 79),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R Z7388 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4242,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5398,Z1178,Z1178⟩,⟨Z2193,Z6819,Z2193,Z2193⟩,⟨(R (R Z3078 u52 52) u64 64),Z7646,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),Z5958,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2347 u125 125),Z7063,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3443⟩,⟨⟨Z608,(R (R Z4933 u15 15) u79 79),Z608,Z608⟩,⟨Z1717,Z6310,Z1717,Z1717⟩,⟨Z2661,Z7251,Z2661,Z2661⟩,Z3754⟩,⟨⟨(R u4 Z978 4),(R (R Z5048 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,Z6654,Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z7430 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4088 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),Z5160,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2027 103),Z6734,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2933 121),Z7469,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4367 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R Z5663 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,Z6904,Z2235,Z2235⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7719 u46 46),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4839 u78 78) u106 106),Z459,Z459⟩,⟨Z1500,(R Z6086 u46 46),Z1500,Z1500⟩,⟨(R u103 Z2444 103),Z7109,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3534⟩,⟨⟨Z758,(R (R (R Z4961 u15 15) u79 79) u91 91),Z758,Z758⟩,⟨(R u4 Z1825 4),Z6414,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z7298,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4112 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1110,(R Z5221 u91 91),Z1110,Z1110⟩,⟨(R u103 Z2066 103),(R Z6760 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7520 u52 52),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z277,(R Z4574 u106 106),Z277,Z277⟩,⟨Z1311,(R Z5773 u106 106),Z1311,Z1311⟩,⟨Z2259,(R Z6978 u46 46),Z2259,Z2259⟩,⟨Z3337,Z7760,Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4884 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1588 96),(R Z6153 u46 46),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2490 128),(R Z7159 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3610⟩,⟨⟨Z864,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z864,Z864⟩,⟨(R u53 Z1879 53),Z6506,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7343,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4178,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,Z5306,Z1135,Z1135⟩,⟨(R Z2131 u106 106),Z6784,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3015 57),Z7592,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4690 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1342,Z5831,Z1342,Z1342⟩,⟨(R (R Z2318 u46 46) u61 61),Z7042,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,(R Z7835 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4917 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6226 u52 52),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7198 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨Z932,(R (R Z5033 u15 15) u79 79),Z932,Z932⟩,⟨Z1957,(R Z6594 u52 52),Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z7399,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4282,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5451 u91 91),Z1182,Z1182⟩,⟨Z2198,Z6829,Z2198,Z2198⟩,⟨(R u128 Z3089 128),(R Z7656 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),Z5974,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7069,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3469⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z4940 u15 15) u79 79),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1734,Z6330,Z1734,Z1734⟩,⟨Z2697,Z7259,Z2697,Z2697⟩,Z3760⟩,⟨⟨(R Z992 u52 52),(R (R Z5055 u15 15) u79 79),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1975,(R Z6674 u46 46),Z1975,Z1975⟩,⟨(R u128 Z2894 128),Z7439,(R u128 Z2894 128),(R u128 Z2894 128)⟩,(R (R Z4053 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26054 ok26054)
