import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s15623 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6789194530728616263694) (lf 155659) (lf 155659)) (lf 97318323159184) (lf 1135030266232520908) (lf 3490139)) (node (node (lf 3288473613) (lf 792721501656055840) (lf 3288473613) (lf 3288473613)) (lf 94905178124557991190806554) (lf 136904835899593) (lf 123159932829786)) (node (node (lf 12819112079) (lf 891820484667686980) (lf 12819112079) (lf 12819112079)) (lf 5973286983) (lf 1024117) (lf 9298167931624653324364)) (node (lf 11342766245) (lf 14698602707) (lf 3162383) (lf 124807186874428))) (node (node (node (lf 1253521) (lf 972855591146553358) (lf 1253521) (lf 1253521)) (lf 4094107701) (lf 1843297) (lf 3457393)) (node (node (lf 679955) (lf 8560081973902582349860) (lf 679955) (lf 679955)) (lf 139100905971885) (lf 1958091) (lf 112161863598126)) (node (lf 15100813465) (lf 13893214411) (lf 16712007896) (lf 9298276032309361573990)) (node (lf 11745452195) (lf 119311441748167) (lf 3277083) (lf 15234482256))) (node (node (node (lf 13624254603) (lf 828744800177422358) (lf 13624254603) (lf 13624254603)) (lf 93696104730988573316399126) (lf 843875) (lf 3506559)) (node (node (lf 12282159251) (lf 828759093828583472) (lf 12282159251) (lf 12282159251)) (lf 17114325175) (lf 15906676909) (lf 102266795671606)) (node (lf 125905692565667) (lf 121509793849485) (lf 139105000063164) (lf 1044959918455324698)) (node (lf 130304812916909) (lf 136903762043081) (lf 3260721) (lf 675616916227932172))) (node (node (node (lf 1171471) (lf 891797393983979546) (lf 1171471) (lf 1171471)) (lf 11511308765289750265880) (lf 108203214782563297027211302) (lf 1867876)) (node (node (lf 12416458905) (lf 972874282441506864) (lf 12416458905) (lf 12416458905)) (lf 125358017413317) (lf 17114718415) (lf 138552156323916)) (node (lf 819750800968704162) (lf 130855776895174) (lf 1024121) (lf 1022424878693253158)) (node (lf 97318524477583) (lf 121510733373595) (lf 3260743) (lf 990868890010124300)))) (node (node (node (node (lf 1204363) (lf 792711606051405838) (lf 1204363) (lf 1204363)) (lf 3959873587) (lf 138553499295948) (lf 3318163)) (node (node (lf 5436219409) (lf 828750298675085344) (lf 5436219409) (lf 5436219409)) (lf 103916399583387) (lf 1049465172316979368) (lf 138553498501216)) (node (node (lf 12819030159) (lf 990899676470018116) (lf 12819030159) (lf 12819030159)) (lf 5973352521) (lf 8121147495) (lf 9298122896727891165262)) (node (lf 11879653541) (lf 14698569875) (lf 3178773) (lf 124807723745348))) (node (node (node (lf 1646745) (lf 6493974572352735019030) (lf 1646745) (lf 1646745)) (lf 101716973740197) (lf 6510338137) (lf 3424627)) (node (node (lf 14161207443) (lf 6789194543922755797030) (lf 14161207443) (lf 14161207443)) (lf 138551150149804) (lf 1663147) (lf 125356003328046)) (node (lf 11208532131) (lf 14698537163) (lf 1024123) (lf 124803965648908)) (node (lf 12550758539) (lf 118761685926038) (lf 3277089) (lf 124809334472796))) (node (node (node (lf 7453250302387237781643) (lf 990874387568263190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 105015777091751) (lf 1859747) (lf 123156980039726)) (node (node (lf 963870386017198226) (lf 855780691592855600) (lf 963870386017198226) (lf 963870386017198226)) (lf 13356277955) (lf 1957999) (lf 139650191573046)) (node (lf 810742502202319010) (lf 1062970472097464516) (lf 8523604031) (lf 1022424878290599968)) (node (lf 8707655931444491223180) (lf 1117015867454570696) (lf 3178809) (lf 720652911562194956))) (node (node (node (lf 9731956875) (lf 6125057710773940551712) (lf 9731956875) (lf 9731956875)) (lf 136901614297257) (lf 1071984270166999238) (lf 2080894)) (node (node (lf 1270064574753816586) (lf 972874282844225584) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 118211393167559) (lf 860241) (lf 125359358771296)) (node (lf 1035927981531652258) (lf 130855776862350) (lf 3514795) (lf 1022418282294476848)) (node (lf 7010555477762724118670) (lf 1126020317460381850) (lf 3440975) (lf 990868890144440332)))) (node (node (node (node (lf 1597587) (lf 7305793436785970806798) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 69825498701911) (lf 3506533)) (node (node (lf 10805715085) (lf 990879885126402080) (lf 10805715085) (lf 10805715085)) (lf 9224227823600260169882) (lf 614443) (lf 98967589650476)) (node (node (lf 104464343285902) (lf 120952588042320) (lf 104464343285902) (lf 104464343285902)) (lf 14564270279) (lf 8523800631) (lf 8486511193479468286030)) (node (lf 15637815465) (lf 761925) (lf 3293461) (lf 1044959921273897028))) (node (node (node (lf 1006739467) (lf 747680006884605974) (lf 1006739467) (lf 1006739467)) (lf 101167217918116) (lf 53332287299617) (lf 3252619)) (node (node (lf 151736094490642) (lf 8117360117232259432486) (lf 151736094490642) (lf 151736094490642)) (lf 69823216705583) (lf 1024109) (lf 8265060175009817395246)) (node (lf 12013887651) (lf 1679437) (lf 2072827) (lf 1022424877082640398)) (node (lf 26941055082509) (lf 1777753) (lf 3162407) (lf 5903597691702104670220))) (node (node (node (lf 9887797121270329483274) (lf 720660608143589402) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 855785096552530086) (lf 107598678076773038304280612) (lf 113261912113206)) (node (node (lf 5972893719) (lf 8117450194722365145136) (lf 5972893719) (lf 5972893719)) (lf 1613893) (lf 909359) (lf 123157785346106)) (node (lf 1026919682631073957) (lf 1062970472097415308) (lf 140204511707326) (lf 1044959918857977888)) (node (lf 34637904994347) (lf 1117015867454455960) (lf 3309881) (lf 8117360102938608271372))) (node (node (node (lf 13892968591) (lf 738678305187987488) (lf 13892968591) (lf 13892968591)) (lf 1116994424628740264) (lf 1908841) (lf 117661569302606)) (node (node (lf 14698111115) (lf 8560172056890246201400) (lf 14698111115) (lf 14698111115)) (lf 127008023109831) (lf 13577299093589848621104) (lf 139653010145376)) (node (lf 3825541159) (lf 6510223439) (lf 3227913) (lf 96765278289968)) (node (lf 8781505959233624260750) (lf 8389369947) (lf 3490133) (lf 675618014800035854)))) (node (node (node (node (lf 335889) (lf 7969885230639977381902) (lf 335889) (lf 335889)) (lf 12550824099) (lf 69825364451407) (lf 3359083)) (node (node (lf 1204243) (lf 7305658340891777351716) (lf 1204243) (lf 1204243)) (lf 68723570860077) (lf 2056429) (lf 138550008840236)) (node (lf 1297089471455625232) (lf 15638143177) (lf 8121032793) (lf 9371954913417183887446)) (node (lf 3959808043) (lf 52232775720983) (lf 3277079) (lf 124809065988176))) (node (node (node (lf 1812062219) (lf 792716003158392854) (lf 1812062219) (lf 1812062219)) (lf 34638441930791) (lf 15101296856) (lf 3375485)) (node (node (lf 10256777044238889312274) (lf 855775194034716710) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 12819325103) (lf 7315693613) (lf 112162266251316)) (node (lf 10773348923201055662114) (lf 51132458639373) (lf 8389369917) (lf 1022424877619511318)) (node (lf 103915460059277) (lf 103972048137830297584074776) (lf 3359023) (lf 6493929530858903093260))) (node (node (node (lf 94567664820362) (lf 7969786158045244817434) (lf 94567664820362) (lf 94567664820362)) (lf 1515577) (lf 1062977070778040484) (lf 1687630)) (node (node (lf 3825475609) (lf 7969885249331675054128) (lf 3825475609) (lf 3825475609)) (lf 112163609419970) (lf 7449731119) (lf 113263388508236)) (node (lf 100617059377319) (lf 52232238784527) (lf 8523849825) (lf 1022424878559035428)) (node (lf 91277957943850287122169894) (lf 104576584825608357357961290) (lf 3522875) (lf 891789697402585100))) (node (node (node (lf 2214731791) (lf 7231916398394055458848) (lf 2214731791) (lf 2214731791)) (lf 94905178124558541550665770) (lf 8121032805) (lf 126457662455886)) (node (node (lf 10805797007) (lf 103360401899580) (lf 10805797007) (lf 10805797007)) (lf 1035945575865450695) (lf 1728691) (lf 139654620758136)) (node (lf 7046766629) (lf 1728595) (lf 3178765) (lf 1022435875017654328)) (node (lf 797232803100295312) (lf 123709890977997) (lf 3359067) (lf 6493974567954688507918))))) (node (node (node (node (node (lf 286731) (lf 7305703364793423233038) (lf 286731) (lf 286731)) (lf 1466419) (lf 123160135155916) (lf 3539291)) (node (node (lf 5435957261) (lf 8560081971703559094304) (lf 5435957261) (lf 5435957261)) (lf 105016045559987) (lf 136904835899561) (lf 138553095848026)) (node (node (lf 10403111055) (lf 8560181070686570725444) (lf 10403111055) (lf 10403111055)) (lf 7047028807) (lf 8389566517) (lf 9298185946023162839116)) (node (lf 11879653543) (lf 14430134467) (lf 3211535) (lf 1022424880303865918))) (node (node (node (lf 1384593) (lf 6493947550754970746902) (lf 1384593) (lf 1384593)) (lf 3825639461) (lf 53332690051153) (lf 3482023)) (node (node (lf 1812127763) (lf 828752496758816804) (lf 1812127763) (lf 1812127763)) (lf 103916332548268) (lf 1958059) (lf 113261375242286)) (node (lf 15100813457) (lf 13758980291) (lf 16712007864) (lf 1022407284762116108)) (node (lf 12550791339) (lf 119311441748119) (lf 3178785) (lf 127558583386192))) (node (node (node (lf 10403045515) (lf 846759198686937110) (lf 10403045515) (lf 10403045515)) (lf 105015777091763) (lf 1876195) (lf 1409068)) (node (node (lf 14429642899) (lf 8117396151526836600880) (lf 14429642899) (lf 14429642899)) (lf 17114325167) (lf 16980484301) (lf 112162400469046)) (node (lf 125906229436579) (lf 130306960629957) (lf 139104999932092) (lf 1022407286104293408)) (node (lf 103915460010125) (lf 136903762043033) (lf 3309873) (lf 693631313797922828))) (node (node (node (lf 1215997189231337482) (lf 972862187813601306) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 11511308765289616048152) (lf 131407277777095) (lf 1884262)) (node (node (lf 14563942553) (lf 990888681219424304) (lf 14563942553) (lf 14563942553)) (lf 1630279) (lf 17114718383) (lf 117661569302606)) (node (lf 1035923583082487970) (lf 113813011087502) (lf 8389599329) (lf 124805710479398)) (node (lf 105015240155279) (lf 1126020867820241098) (lf 3375437) (lf 76972122832908)))) (node (node (node (node (lf 1335435) (lf 8560081961807954444302) (lf 1335435) (lf 1335435)) (lf 12282405043) (lf 53332690034775) (lf 3514795)) (node (node (lf 9731956877) (lf 882793493264105504) (lf 9731956877) (lf 9731956877)) (lf 105015911276699) (lf 9150634525732254580904) (lf 139653010145376)) (node (node (lf 87971266216078) (lf 972886377069412422) (lf 87971266216078) (lf 87971266216078)) (lf 7047094345) (lf 8121147447) (lf 9371909873022863589454)) (node (lf 12416524453) (lf 981902380672499858) (lf 3195157) (lf 1022435875822960708))) (node (node (node (lf 1646761) (lf 6789122477532624715798) (lf 1646761) (lf 1646761)) (lf 103915996995749) (lf 6510338129) (lf 3473779)) (node (node (lf 12013756563) (lf 7231916401692590342182) (lf 12013756563) (lf 12013756563)) (lf 1564735) (lf 9224444023323630321834) (lf 138550143057966)) (node (lf 11476967587) (lf 13893197963) (lf 1040507) (lf 1022435872064864268)) (node (lf 1417261) (lf 972895731106496662) (lf 3293473) (lf 1044959922884509788))) (node (node (node (lf 1155085) (lf 82469680971798) (lf 1155085) (lf 1155085)) (lf 105015777091735) (lf 1876069) (lf 1474612)) (node (node (lf 204823) (lf 7969849220534656024624) (lf 204823) (lf 204823)) (lf 14161584323) (lf 909415) (lf 8265069186607118663734)) (node (lf 1026915284316102818) (lf 990904631520952460) (lf 115457101795695841518534718) (lf 124805307826208)) (node (lf 8707709976289488486540) (lf 1008925627905540248) (lf 3211577) (lf 7231916387398939181068))) (node (node (node (lf 11745239183) (lf 6493992592248802672672) (lf 11745239183) (lf 11745239183)) (lf 136901614297241) (lf 1071984270166999206) (lf 119860458373196)) (node (node (lf 12550627475) (lf 990888681353740336) (lf 12550627475) (lf 12550627475)) (lf 118211393151171) (lf 860209) (lf 126458870415456)) (node (lf 1384489) (lf 1071970524325265550) (lf 3383707) (lf 1022424879364341808)) (node (lf 8781442908838841073806) (lf 1810525) (lf 3342673) (lf 6493929531958414721038)))) (node (node (node (node (lf 1597603) (lf 882783597659455502) (lf 1597603) (lf 1597603)) (lf 12550856883) (lf 69825498701903) (lf 3359079)) (node (node (lf 11879456909) (lf 87967239110688) (lf 11879456909) (lf 11879456909)) (lf 1548349) (lf 109412288176133264657432618) (lf 119858310889516)) (node (node (lf 104463940632718) (lf 1044956066809086032) (lf 104463940632718) (lf 104463940632718)) (lf 15638012103) (lf 7986798679) (lf 9371954909019137376334)) (node (lf 15637881001) (lf 12544308438262711205956) (lf 3162391) (lf 124807857963078))) (node (node (node (lf 1812045835) (lf 6789194535126662774806) (lf 1812045835) (lf 1812045835)) (lf 103366241173668) (lf 6510288929) (lf 3449251)) (node (node (lf 1237015) (lf 8560081975002093977638) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 893005) (lf 8265069182209072152622)) (node (lf 8338730055520019054755) (lf 51132727140421) (lf 2089211) (lf 124804099866638)) (node (lf 33538393350157) (lf 6510288983) (lf 3227943) (lf 7231763265011608305676))) (node (node (node (lf 1207006484530069517) (lf 6789194537325686030362) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 855785096552530070) (lf 107598678076771388835266596) (lf 1523770)) (node (node (lf 270361) (lf 882802290296651824) (lf 270361) (lf 270361)) (lf 55530505183301) (lf 8523735143) (lf 138550948364346)) (node (lf 30239724216359) (lf 1695823) (lf 140204511707326) (lf 1022408385884373028)) (node (lf 26941189316623) (lf 1794139) (lf 3359035) (lf 792710506539778060))) (node (node (node (lf 927837190414786698) (lf 6494001599448057430048) (lf 927837190414786698) (lf 927837190414786698)) (lf 1116994424628740248) (lf 7047274597) (lf 119860592590926)) (node (node (lf 14698373275) (lf 990893079265935416) (lf 14698373275) (lf 14698373275)) (lf 963883583378350274) (lf 111830139851395718072385586) (lf 126459138850916)) (node (lf 7046766631) (lf 5436448841) (lf 3260681) (lf 1044959919931719728)) (node (lf 1450033) (lf 6510321741) (lf 3424599) (lf 7969669057857863204878)))) (node (node (node (node (lf 335897) (lf 972855590743834638) (lf 335897) (lf 335897)) (lf 12550824083) (lf 69825364418639) (lf 3457387)) (node (node (lf 188435) (lf 747687704405524516) (lf 188435) (lf 188435)) (lf 103916399665325) (lf 1941707) (lf 9298077842039919706156)) (node (lf 158336117121048) (lf 5302231115) (lf 8121032761) (lf 9298167939321234718810)) (node (lf 11745468587) (lf 48934106488855) (lf 3293463) (lf 120952923586640))) (node (node (node (lf 9597722763) (lf 8117360108436166410262) (lf 9597722763) (lf 9597722763)) (lf 31339772698647) (lf 15101296800) (lf 3416479)) (node (node (lf 1252047979033067543) (lf 990883183661285414) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 140200551866543) (lf 7315497005) (lf 113261777895476)) (node (lf 10773348927599102173218) (lf 100344827939109294114947140) (lf 114852565098911132447113276) (lf 1044959918186889238)) (node (lf 103915728511141) (lf 123709622509769) (lf 3457327) (lf 7305586270103599759372))) (node (node (node (lf 112159850864778) (lf 8560081968405024210970) (lf 112159850864778) (lf 112159850864778)) (lf 66524279136309) (lf 1044961022799544484) (lf 1753174)) (node (node (lf 5972959257) (lf 8117459201921619902512) (lf 5972959257) (lf 5972959257)) (lf 1026932878649893058) (lf 17114718439) (lf 117661435084876)) (node (lf 100617059360931) (lf 52232104534031) (lf 1040505) (lf 124805576261668)) (node (lf 91277957943850287122169870) (lf 104576584825608357357961242) (lf 3350935) (lf 7969885229540465754124))) (node (node (node (lf 3288473615) (lf 7305703374689027883040) (lf 3288473615) (lf 3288473615)) (lf 94905178124558541550665754) (lf 66527500738633) (lf 139651802185806)) (node (node (lf 12819112091) (lf 882809985938522174) (lf 12819112091) (lf 12819112091)) (lf 1646665) (lf 137454121795762) (lf 139654889193596)) (node (lf 3825606697) (lf 712787) (lf 3195149) (lf 124806918553656)) (node (lf 97318457409704) (lf 139103322218715) (lf 3391835) (lf 6789122473134578204686))))) (node (node (node (node (node (lf 548875) (lf 792711605111881742) (lf 548875) (lf 548875)) (lf 3691421747) (lf 138553499295962) (lf 3162463)) (node (node (lf 3288604689) (lf 7305739403486046912544) (lf 3288604689) (lf 3288604689)) (lf 105016045559963) (lf 1117020816129425608) (lf 139652607492186)) (node (node (lf 12819062935) (lf 107758448410692) (lf 12819062935) (lf 12819062935)) (lf 5436416069) (lf 958565) (lf 8043744299713359953998)) (node (lf 12416524455) (lf 14430134419) (lf 3244303) (lf 124807321092158))) (node (node (node (lf 1646737) (lf 7231817313704694988822) (lf 1646737) (lf 1646737)) (lf 4094074917) (lf 53332690051105) (lf 3359091)) (node (node (lf 10403111059) (lf 990882084149657636) (lf 10403111059) (lf 10403111059)) (lf 138551150198964) (lf 1859787) (lf 119858445107246)) (node (lf 123156108083344) (lf 14698520779) (lf 16711876792) (lf 1022408384273760268)) (node (lf 11745452171) (lf 119311441649815) (lf 3211553) (lf 124809066037336))) (node (node (node (lf 11476885643) (lf 882787995705966614) (lf 11476885643) (lf 11476885643)) (lf 101717107957927) (lf 1892579) (lf 1425454)) (node (node (lf 118209782145171) (lf 828759094768107568) (lf 118209782145171) (lf 118209782145171)) (lf 1144019321196298414) (lf 16980484269) (lf 113261912113206)) (node (lf 99517413531813) (lf 121509793800333) (lf 1139548160517701820) (lf 1022413883174158368)) (node (lf 130304812884109) (lf 136904298930377) (lf 3424567) (lf 6493974566855176880140))) (node (node (node (lf 1216014781417381898) (lf 84668704227354) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 101717107974313) (lf 131407277777063) (lf 2031736)) (node (node (lf 14564139161) (lf 96763332132912) (lf 14564139161) (lf 14564139161)) (lf 56630687948871) (lf 16040714415) (lf 126457662455886)) (node (lf 1035927981128999074) (lf 1071970524325265550) (lf 1024097) (lf 1022435873809694758)) (node (lf 131404458762415) (lf 1126020867820241050) (lf 3457357) (lf 1044912086343876620)))) (node (node (node (node (lf 1597579) (lf 828740402130911246) (lf 1597579) (lf 1597579)) (lf 12550840499) (lf 53332690034767) (lf 3375461)) (node (node (lf 10805715087) (lf 891800692518862880) (lf 10805715087) (lf 10805715087)) (lf 9224227824150620029098) (lf 1117020816129196200) (lf 136354743648356)) (node (node (lf 104464343318678) (lf 1044943972181082182) (lf 104464343318678) (lf 104464343318678)) (lf 7047159881) (lf 8523800679) (lf 8265123242996786741326)) (node (lf 15637749925) (lf 761945) (lf 3227925) (lf 1022438074846249028))) (node (node (node (lf 109962438312080) (lf 720658409120333846) (lf 109962438312080) (lf 109962438312080)) (lf 103916265447589) (lf 6510338081) (lf 3506547)) (node (node (lf 14161240211) (lf 792724799251415078) (lf 14161240211) (lf 14161240211)) (lf 34638576148527) (lf 1941613) (lf 139649654702126)) (node (lf 12013838499) (lf 14698504387) (lf 1007707) (lf 1044959917515800588)) (node (lf 26941055131661) (lf 118761685827734) (lf 3195173) (lf 127558583386206))) (node (node (node (lf 1206988890464952330) (lf 1044917583902015510) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 101717107859607) (lf 57731139018789) (lf 126455917625396)) (node (node (lf 2214797335) (lf 8560145030894435418160) (lf 2214797335) (lf 2214797335)) (lf 14161600707) (lf 1040495) (lf 112162668904506)) (node (lf 1026919682362613922) (lf 1062962225558880396) (lf 17114808558) (lf 1022435873407041568)) (node (lf 8707709974640019669132) (lf 1117015867454570648) (lf 3227961) (lf 7305703363693911605260))) (node (node (node (lf 13892722831) (lf 6789140497428692369440) (lf 13892722831) (lf 13892722831)) (lf 136901614280873) (lf 1044962122311188646) (lf 123158993305676)) (node (node (lf 14698111123) (lf 8560280138883256778800) (lf 14698111123) (lf 14698111123)) (lf 127007486173379) (lf 7047094321) (lf 136354475212896)) (node (lf 2751782949) (lf 53331750412365) (lf 3178761) (lf 96763667677232)) (node (lf 8781505959783715651726) (lf 6510321755) (lf 3424597) (lf 7231799294908138962958)))) (node (node (node (node (lf 106663500726410) (lf 7969876223440722624526) (lf 106663500726410) (lf 106663500726410)) (lf 12282388643) (lf 52232909938767) (lf 3457383)) (node (node (lf 11879587985) (lf 1044923081460154400) (lf 11879587985) (lf 11879587985)) (lf 33539064504365) (lf 1958125) (lf 123156845821996)) (node (node (lf 1318945) (lf 127550328914000) (lf 1318945) (lf 1318945)) (lf 14564270277) (lf 7986798647) (lf 8265123247394833252438)) (node (lf 3154485291) (lf 1761367) (lf 3211543) (lf 1022435875957178438))) (node (node (node (lf 2885787659) (lf 7010555464011580047382) (lf 2885787659) (lf 2885787659)) (lf 103366442524836) (lf 6510223393) (lf 3187075)) (node (node (lf 1252030384833749010) (lf 828753596270444582) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 12819325111) (lf 892973) (lf 8486430111093989425198)) (node (lf 1351717) (lf 44535388872717) (lf 2056411) (lf 1044959917650018318)) (node (lf 90673421238059478307651620) (lf 8120901719) (lf 3260711) (lf 639588118269378572))) (node (node (node (lf 112711552835723) (lf 7010555466210603302938) (lf 112711552835723) (lf 112711552835723)) (lf 828762948696850582) (lf 128108474179749) (lf 123157785346106)) (node (node (lf 466969) (lf 8560172052492199690288) (lf 466969) (lf 466969)) (lf 6778593349) (lf 7449927759) (lf 139650460008506)) (node (lf 56628540203047) (lf 52232238784583) (lf 8523849849) (lf 1022413883442593828)) (node (lf 34637904994319) (lf 52233044189211) (lf 3440955) (lf 8560081960708442816524))) (node (node (node (lf 1187857) (lf 747685504442744864) (lf 1187857) (lf 1187857)) (lf 1116994424628641944) (lf 66527500755045) (lf 123159127523406)) (node (node (lf 981886983751221386) (lf 101161378644024) (lf 981886983751221386) (lf 981886983751221386)) (lf 1035941177416278210) (lf 1859795) (lf 136354743648356)) (node (lf 3288670245) (lf 6510223437) (lf 3293449) (lf 1022424879901212728)) (node (lf 3288719405) (lf 8389402717) (lf 3178841) (lf 7305604285601620901902)))) (node (node (node (node (lf 598057) (lf 990869989521752078) (lf 598057) (lf 598057)) (lf 6863008549520194945170) (lf 12913288357932669026382) (lf 3506539)) (node (node (lf 221203) (lf 792723699739787300) (lf 221203) (lf 221203)) (lf 139100906021045) (lf 1941675) (lf 100067235512366)) (node (lf 1297089471455625232) (lf 6107537483) (lf 8120901689) (lf 8486529217773582450784)) (node (lf 11611234467) (lf 52232641372183) (lf 3162395) (lf 120954534199376))) (node (node (node (lf 10403029131) (lf 792716004097916950) (lf 10403029131) (lf 10403029131)) (lf 34638307581975) (lf 15101264032) (lf 3383707)) (node (node (lf 12282175639) (lf 91265773994022) (lf 12282175639) (lf 12282175639)) (lf 17114325179) (lf 16980484325) (lf 123157382692916)) (node (lf 10773348927599370633253) (lf 100344827939109294114947084) (lf 139104127525053) (lf 1022424877887946778)) (node (lf 97318390243469) (lf 136904298930391) (lf 3211569) (lf 675616915288408076))) (node (node (node (lf 112161729912970) (lf 7305793443383040573466) (lf 112161729912970) (lf 112161729912970)) (lf 11511025036863824265240) (lf 1062975421309026468) (lf 1785946)) (node (node (lf 12416393367) (lf 891809489551409200) (lf 12416393367) (lf 12416393367)) (lf 125357748953282) (lf 16040911055) (lf 123158993305676)) (node (lf 127005875298467) (lf 52232104501263) (lf 8523817057) (lf 1022435873675477028)) (node (lf 105015240155307) (lf 104576584816600607743361050) (lf 3547567) (lf 891789698342109196))) (node (node (node (lf 5435957263) (lf 792721500716531744) (lf 5435957263) (lf 5435957263)) (lf 94905178124558541550600218) (lf 136904835916005) (lf 119861129461846)) (node (node (lf 10805764239) (lf 891817185193279550) (lf 10805764239) (lf 10805764239)) (lf 4899528773) (lf 8121131109) (lf 8265123241897275113548)) (node (lf 7046832169) (lf 745555) (lf 3244301) (lf 1044959920468590648)) (node (lf 97318457409680) (lf 139103053766861) (lf 3440987) (lf 720654011073822734))))) (node (node (node (node (node (lf 286739) (lf 8117360104038119899150) (lf 286739) (lf 286739)) (lf 3959857203) (lf 138553297944780) (lf 3277151)) (node (node (lf 5436088337) (lf 828750297735561248) (lf 5436088337) (lf 5436088337)) (lf 103916399648923) (lf 1117020816129425576) (lf 125359358771296)) (node (node (lf 12819062927) (lf 1044942872669454404) (lf 12819062927) (lf 12819062927)) (lf 7047028805) (lf 7852564533) (lf 8265105228598277226574)) (node (lf 15637749927) (lf 14698569923) (lf 3260687) (lf 1022425980218163268))) (node (node (node (lf 1384601) (lf 693636811356061718) (lf 1384601) (lf 1384601)) (lf 103916265447603) (lf 53332690018385) (lf 3391859)) (node (node (lf 12013723795) (lf 90166262366244) (lf 12013723795) (lf 12013723795)) (lf 138551150198956) (lf 1859755) (lf 123156980039726)) (node (lf 2617548835) (lf 13893198019) (lf 136904768684216) (lf 1022424876948422668)) (node (lf 12550758563) (lf 118761685926086) (lf 3244321) (lf 1044959922616074328))) (node (node (node (lf 13624369291) (lf 972859988790345750) (lf 13624369291) (lf 13624369291)) (lf 101717107957911) (lf 1859779) (lf 113261375242286)) (node (node (lf 14429905047) (lf 8560118009296671146032) (lf 14429905047) (lf 14429905047)) (lf 1597507) (lf 15906480301) (lf 123157516910646)) (node (lf 125906229502117) (lf 130306960629901) (lf 2089087) (lf 1022418281220735008)) (node (lf 8707709976289488486564) (lf 136904298930329) (lf 3522871) (lf 6789122472035066576908))) (node (node (node (lf 1216014783430656015) (lf 1044919782925271066) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 136901614297269) (lf 128108608413863) (lf 2064508)) (node (node (lf 1269787) (lf 1044931877553176624) (lf 1269787) (lf 1269787)) (lf 12027664488512367419458) (lf 1144045712428351662) (lf 138552290541646)) (node (lf 1035927981531660455) (lf 130855776895118) (lf 991329) (lf 1044959919260631078)) (node (lf 131404458745999) (lf 1126020867820175514) (lf 3490125) (lf 972854491634925580)))) (node (node (node (node (lf 1335443) (lf 855761999895183374) (lf 1335443) (lf 1335443)) (lf 12148170915) (lf 69825498701915) (lf 3457381)) (node (node (lf 11879456911) (lf 972865486348484640) (lf 11879456911) (lf 11879456911)) (lf 9224218816401005428890) (lf 1117020815994978472) (lf 136354877866086)) (node (node (lf 104464343318670) (lf 118753564754000) (lf 104464343318670) (lf 104464343318670)) (lf 13490512069) (lf 8523800663) (lf 9298140911126400680014)) (node (lf 12416589993) (lf 729157) (lf 3277077) (lf 124807723860036))) (node (node (node (lf 1138699) (lf 6125057705276382412822) (lf 1138699) (lf 1138699)) (lf 103366442524850) (lf 6510288977) (lf 3539315)) (node (node (lf 945853788618670227) (lf 7969786164642314584102) (lf 945853788618670227) (lf 945853788618670227)) (lf 69823216705591) (lf 893029) (lf 7600977388355065577518)) (node (lf 12013854883) (lf 14698504331) (lf 1007675) (lf 1022407284896333838)) (node (lf 33538124898341) (lf 118211594469526) (lf 3260709) (lf 5534662810227242549260))) (node (node (node (lf 1207006482650996746) (lf 6493974574551758274586) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 100617327796375) (lf 107598678076773038304280644) (lf 1490998)) (node (node (lf 3825410071) (lf 882802289357127728) (lf 3825410071) (lf 3825410071)) (lf 8338874188302428700867) (lf 909391) (lf 113262180548666)) (node (lf 1026919682631049378) (lf 1062970472097464460) (lf 17114808510) (lf 124805307940896)) (node (lf 1433647) (lf 1117012018962432152) (lf 3277113) (lf 792710505600253964))) (node (node (node (lf 113811198697611) (lf 7305649331493499338784) (lf 113811198697611) (lf 113811198697611)) (lf 833265998702641304) (lf 1071983720075411622) (lf 138552156323916)) (node (node (lf 12550627467) (lf 1044931877553291312) (lf 12550627467) (lf 12550627467)) (lf 127008023044291) (lf 663601) (lf 138553498501216)) (node (lf 3288670247) (lf 5436465229) (lf 3211529) (lf 124806381568048)) (node (lf 8781505959783715618958) (lf 6241869901) (lf 3473749) (lf 7305586271203111387150)))) (node (node (node (node (lf 204817) (lf 882783598598979598) (lf 204817) (lf 204817)) (lf 12282388627) (lf 69825364451415) (lf 3539303)) (node (node (lf 792721505079378060) (lf 972865486751203360) (lf 792721505079378060) (lf 792721505079378060)) (lf 68723570860085) (lf 1941731) (lf 125355869110316)) (node (node (lf 158331889188880) (lf 1044956066809102428) (lf 158331889188880) (lf 158331889188880)) (lf 15638012101) (lf 2039929) (lf 9298140915524447191126)) (node (lf 3959791659) (lf 52232775721031) (lf 3227927) (lf 1044959921408114758))) (node (node (node (lf 5033271307) (lf 7231916392896497319958) (lf 5033271307) (lf 5033271307)) (lf 1499191) (lf 123709890961569) (lf 3219847)) (node (node (lf 1252047977019793426) (lf 8560118003799113007142) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 140200551866551) (lf 7315693645) (lf 102266661453876)) (node (lf 10773132750418941878306) (lf 51132727140365) (lf 2056379) (lf 1022407285433204758)) (node (lf 103915728511147) (lf 8120967257) (lf 3375405) (lf 7969633027961332547596))) (node (node (node (lf 112711552868493) (lf 792718202181648410) (lf 112711552868493) (lf 112711552868493)) (lf 855784546461073558) (lf 1062977070778040516) (lf 1671244)) (node (node (lf 729113) (lf 891809488611885104) (lf 729113) (lf 729113)) (lf 6778626117) (lf 7449927727) (lf 8265069188806141919290)) (node (lf 10846928735012546469922) (lf 44535523106831) (lf 1040509) (lf 1022418281489170468)) (node (lf 34637770711055) (lf 52232909840411) (lf 3473723) (lf 882782499087351820))) (node (node (node (lf 1140973581) (lf 6789194540624220913696) (lf 1140973581) (lf 1140973581)) (lf 1116994424494424216) (lf 8121032807) (lf 125358150811726)) (node (node (lf 10805797015) (lf 8560280143281303289912) (lf 10805797015) (lf 10805797015)) (lf 1035945575462789314) (lf 1859763) (lf 138555109113976)) (node (lf 3825541157) (lf 101553310987325458780586000) (lf 3326217) (lf 124806918438968)) (node (lf 11215841098488869093392) (lf 8389369933) (lf 3211609) (lf 693632413309550606)))) (node (node (node (node (lf 1188989886728962064) (lf 1044913185855504398) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1482805) (lf 12913288357932668993614) (lf 3285391)) (node (node (lf 417811) (lf 8117360116132747804708) (lf 417811) (lf 417811)) (lf 139100906021037) (lf 1958115) (lf 102266258800686)) (node (lf 1297089471455625232) (lf 6107553867) (lf 136904835801273) (lf 9298276031209849946212)) (node (lf 11611234443) (lf 103367511432038939215151174) (lf 3244315) (lf 6644547664))) (node (node (node (lf 11476770955) (lf 8560081966206000955414) (lf 11476770955) (lf 11476770955)) (lf 93696104730989123407855654) (lf 827491) (lf 3408255)) (node (node (lf 14429659287) (lf 7305739412282139934768) (lf 14429659287) (lf 14429659287)) (lf 12819292335) (lf 15906676941) (lf 125356405981236)) (node (lf 99517413499043) (lf 121509793849541) (lf 139105000063196) (lf 124804905173018)) (node (lf 103915728511117) (lf 123709622509721) (lf 3244337) (lf 7969669056758351577100))) (node (node (node (lf 112161729937549) (lf 882790195668746266) (lf 112161729937549) (lf 112161729937549)) (lf 94300641405253634983526424) (lf 108203214782563847118798886) (lf 1835104)) (node (node (lf 14563877015) (lf 8560181059691454447664) (lf 14563877015) (lf 14563877015)) (lf 125358017388738) (lf 16040911023) (lf 126457528238156)) (node (lf 127005875364007) (lf 100949364644900102929465414) (lf 1040481) (lf 1044959919126413348)) (node (lf 105015240155303) (lf 121510733439131) (lf 3162439) (lf 972854491232206860))) (node (node (node (lf 2214731789) (lf 8117360113933724549152) (lf 2214731789) (lf 2214731789)) (lf 94905178115550791936065562) (lf 136904835915945) (lf 139652339056726)) (node (node (lf 12819112087) (lf 891820483728162884) (lf 12819112087) (lf 12819112087)) (lf 5436416071) (lf 991349) (lf 9298140910026889052236)) (node (lf 7046897705) (lf 6107619411) (lf 3260685) (lf 1022424880169648188)) (node (lf 97318457376912) (lf 139103322218701) (lf 3473755) (lf 747675608838094862))))))
set_option maxRecDepth 524288 in
private def p15623 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x275619086308c67110428a862889b31364319461b8c36045a4e9c091069927460c2816685b7009416d49cf898211724e6c02107a1272e10684fa939303840164941864a25024e3c2cb05b1271626d854c9387183c22749c188e214824dfc00b043926f6096814893770b5c1c9833b0bca17ba1dac4fd06fe0ed42f549b987fe26924dbc4bd0a7d26d618883130a41115e2408456936712f449445eb85ae17aa4d8c523063214924d7c193091126b60c7826e8aeb170c2ba49ab88ea17ce25b85f28bd70fbc2f5861293530ffc21d45fb8c7e17ec30949a782fe05c422f49a5898614fa4c8c49b0a7d25c6271854c92d7113c1c985f10c212576201853e92b3130c1fe853e928f130c2a043d9863a0f624a0c3f907c5247e250854c92370644244463d86fa18ee18f83d88bd70e4c2f585fc8c6b0e041f145f385ae113a2f4c4e10a990e7e2f485f3073d18ce0ca849286c712841b14613863a184a318c4dd12e10cf6296833c8c5f110c4c8462d8a6a246a22bc44308ad117e220845e8c4714bc48f4621831e18ea30fc0dd12b9184e296896a8c17062c4a046098126251a13ec52f04f9113e21f844e8aef18f42bb45e18c7a184a2dac61f0b6916be30f85ae8aff187c2bf45c18c3e17022c3c61f0b0d177630f85e08b6718c42d945978c62165a2c6c6310b19171e2ee85c68be3182c2f845e78c16179a249c623092517b631186208bd718cc2f645db8bb617aa2e1c6090b85181631a86048b6318d42d844f38c5e13ca315c62d09e5189631584f28aef1894279401f8aee007a2bac575003d15be2b7801e8adb15b400f42798a5e09e2140c52f050109ee297827a84ff14bc13f453b8a5214ea2a5c52b0a950f6629683d887b714b41ed43dd8a5a0f72228c43f08a1114e21f8452927b060449e495381262562492c531124909ce29a8272929b14d44a9428d8a6e0a32355c1811299153e299854e8a9b14cc2a645538a66154a1f3c53507cd0f9629a83e4852314dc14843e98a6a0fa21f1c53507c5150e29885428267112409942cf888e0b3a237c44508dd1166221845888b7110c22d446d888a11b2235c44508d511a62228468851f14dc147445d888611722a2c5310a89150629885408a7f14c429f46998d5607d434c49a3894e06a40d384fb13430e0c1c2801488bf134c22f499f88861164291818b1329267610982b512e9264622484a7029a0722491c101087909ae135899088af248c22b499b875a0ea416682f49333038c0924715878a1c524c7c98f0cdd265e06f80dd0a492656290852301ca09ba4c9c3c307592646134802c931f0fbc34140bd84d602f4129498d8882135c28a815508bd262e1d18524923f066448f4989874213ea4c3c21d09f526162978199055a09e24c0c43712b516ee2dd85d6926f24dc2794955841625522dcc63d0b71255613382308ecf05b43b347138e26007a38dc3bd0a41183e311860e8ae318c42b8801e8e33077c0b14717874a04422fac5f50b2718d42c94715878e00b2387c6150bfd18ee07089808c4f18ec31384f28c6f1c3c2cb458b8c6e162a389c9830add1c362d3811e8dfb0fdc37e470b813602da382c70508161034207870a8e0b1c1438984150e311c1620b84190e0d1c06386841b0e29104620884130e091bfe37f83ed07de1c0237fc71b07e61bfa2bdc9550af5171631985c48c5318cc31484f28b03168c31a85808e1f18c42d347098e1e1c2438b470f882e106c38749838c6e15ea4c0c095005925fe2bd86370b2925f6072802c8e13106438445d98bb2177430145f38c6617ca4b1c5dd0bb1185631186148c7314bc15789628ba7174c31c497b89321254160855292f300ac1004461888211824b7c3170059167631a859c8c3716a42b9c573003d173631885cc8ba318242e844938c36124a10dc53709f2086410d896f07d1259e1c380148aa3084c4b343cd80e20d9a1e4c3c900520f320fec5370aa107ee0fe802303f5154615e855092ef14dc15e854e92eb031c12b497386560c9c00a497185e20d8230cc44509ba0bc42374601888a11240b1456b8ad6186424945698ad218022fdc63b0bf525be196801492db111c22480148bcb188c2f2492587fe24924b5c37d07de0f624b4c443097a11624b3c0c704a5259627c83ae88c30b942304963841209e22fcc3810bc7031c1d7433d87b20cf42fc863d0bc523be27784e911dd16ee31185ba927b058426f893c8ae7187c2b9496185920bd24afc181025205324aec24b04dd256e04a812492b306fc02c411b81a60274058811b12af162c4aac6370b49254e1c083e492a301fc08b494f80660132146c20d05192536094814a92970c842554949862600b244ac4eb09de22524a3c1bf0401251629984fa928708cc1374941845a09ba49fc05900b6131c0e345ad8c6e16b249ec1810252059249dc1df0306059a2efc6350bbd24e629884bd0a8124de31486330ba9248629a8920926b00841e5461d8bce124c2b4861c926703b407880148ba718f42e94931818e044a48dc91b07d124be2618402925b031c1d4492b821a078c08549298886115a493c5970c621612492c4c30a89248e18a852092430ca41f1491f840e09e248ec317091909ce1c083e884e309cc013827092370e1c1c480149233111426f815f08dd121e010802704011216242802b090d) (q (ReplayFast.packedGroup 6 0xb7c38e879109d21e2238ec51f14d21c743af84e90eb51c7624f84a5088e11141de83c505ee0d8428f84430b561c743d18793089a13ac33b876f06ba063c399808f0e291c762748a750f2e06fc1aa872d066a1b622d5c7ad09d21e82248c5ab09211af6011802104ed00a6014802b04ed1a36221868c8b57131413f86bd0542141c0708443088e26e416f85ab0e861d4438e838f0f111d46222844705ee00ac4da82768e8713d44cb892d04e11c76221844705be127c25284f506c20e9c38e8743071e1e3a3a1c355072e19c238ec38f0f0d16ae2d585210886111c16f878b0f4a1e6424f84a5088a26bc18983610f2a0d5433b82d70db116ae3cc8a6f09d21e9a283c27f098a16ac28386bd886e14fa283c71d04fe0a844dc87430886111c16f878b0a4a1af433282230a0e2a443ae47438a4a147433245ab8b561c7613f89b90886111c16f86bf0ee91a3634684790cc116ae38e85ab0a46146c332471d8b5609fc221844713720b7c3c886bf8cae0b5c33046bd8d7e0b5c35c457b80fe00cc026857b023118be51685a28b5718bc150827f0886111453f84851522149422285170842110c244891b152605ac2d5875b150e1e222d5c0d9010e1af42d5811e8d7b1744131822309de1d52317c319092310f413fca89098a0a8413f84910e3a299c317875115221d0c35e462f8a2e110c22284490c5e04940148027029a122c53b86bc94cf124413f844508ee1baa38eca89092209fc28b82a1088611142628a6714de1d4453984790e3929ce54484c50542299c13f851714de11dc3a84a6f888611140c9848b005209da534c443089229a2319c443088a12122fec0cd016d141e28385190a361de2283c77d0a3a1e9a248c56704ff0a84262865f14f62a345398a8104fe0c643a6427f898a129c1508a811522197c53c83eb14f62a345398a7f1506149454a81910392061c013864b08861984283829f0ca6081c29784450cc60a4c54783cb0cae256402a865d12da0df454b8a6f0c9e18cc2ea85fd04fe12441ee4a6f89ee29ba54bc4f509ee039c06180ae952b110c222848895271d14277874a9523110c224818d029925ae25b82d712d52a165428748951f0dd416b87889507147c3a6ca7d0e992a0626282a114f62a34539865f0886148c541802b031629fc5404a83854229ec2628a8d14e6197c4ca8443089205342908a8f062a2a065458a81150a2a0c2268660951f09ac2914a8b95161d2a546c2a1088611142628025004618bc544874b09122a2e27487509513197c21684350f412a1e221864b0cc2088c22687770a3e1e8a542c4350f112a0e21a87a2950310d43ad4a7f8886111c16e474d8e9610bc3a64a7d886610d43cc4a7b8cbe127c2af854d0df129e6262853e94ef1d7c111877c8d1b110c222868d0d1f11cc3474a758f4613bc3b94a6d81ca00b40c78a6c94e7299c538c9990a4929be062825494db062c0e44a6b81e203b44b64a6983160532380c5470e0a1c023a3c443088a26ba3a1c74704461d0a533c62f145129960c9826e8c5f008c04a80910c5d298e24f854c94c313842a94a5f825e087252ec4c11251296e16482dc94b316942c580b094af06140b24a5582520522529c09300b1294622e818d12511abe1ba83710d5d293e26381cc949b024c1a6421b81e6086c3164a4b864a0fe41f3462d81e618b4148421b89f2086a316c4a9034e06a43164a49812a26622f3c2d70bcd291e14e854083fb13840fe421b87d20cbc10d470d8ae21c32522c32504e5290e06383ac8b7b02040fb804d130616f2520c121077e10f251fc4930c4928f6091843c932f0ef4290852503260ea4496899704dd184630785fe8bcf113c19d85e70c2105460c6815094770c5c17049a3841613ea30bc1470982071a2e3c537134509064c681550c2e171c1204a398582032251bc0c9146b02a405384fa8adb28b42b64a33892a12841a6435188de12221a5c35109360d2a518c20f042a09ba517c4c108b1252e16e82d9097e252a516c5930169288624e84a9069d0da618c8a2086c70d8c1b449e7804e279a515c0b5000e055a514c0e10249289e0ff818f0322149a512c0fb0a9d288e24a84a1069d288628f848c943f02540ff802702492876048899894370c0c2b84a19805607fa50bc20b04a12596063896512e911ae26f815f08d515162628544815702ac01e828701e9285630a8624942702ac27d4a11816200040264247848e13ea507c45505b9181e2c38606941b00f402d4a0b8062019402789830b0515562aa855d0ddd27ae05889eb016d158e2b186fa8b3b028c07480b70b2e167a2bcc033009a03a42ce8578941313dc12a4a0783120532502c45505c1280e03882c4940305bc0b6889c93ff01ec03c887c93fb00e403249fb810e01f43fc49f986121e8a4fbc24b01ba09d24fac9a1075127ce0938136837b06f40a549f18ca60a5432141e383c6023c0fc49dd8a6e27724f7c09100bd27b605889eb8b1616524f4c29d041a150424e828e93c705e42b949e184260adc4f089e288a712dc22949e7804207fa4f2c15f04ad278e15b855293c3128c14849df898a15024eec21309f52706217833a8c530ec44e0446989ba0bc42344623852e188a284c5090c51276e133852493b3066c255445385ae114a4d1c20d13460a324ebc28709f516fe2df85cd04c5) (ReplayFast.packedGroup 6 0x1e456a858114f52cd61bf84150c752cce18e849296630af410d4b2b888625ca229c50508a5276629889d895bf129c56f45f38a0a17ca381c4b10e052a260968a888a1315845978509165a1894333423f841208fc4c2462587f617662ea853e8a13158428445d5892a1532284c65d0bb22cb41be84ff041214bc4e289710c8a26142ea85090cc51766149837d0a160824297862507de176433089390ccd189659586568bb313fc21f85d905ae12dc3124b2b8ac22cac597c5670cbd2cb62ad8668965726e43334b298ab61bea593c3ed0cb90fd61fa86e08c63199c1fb865686530ca431849cd804a273230ec31b0c392616104898493d7026c4f54b2580da025a34dc4b30d3517ee2fd854a9387139403881ea8c4b189428c89c296470bc41d7499193220f9a50ac441142a2632590c6151319176621f82d70bb12c5658a854c963f1554378453b833214ea2e9c209050114ee13c85d30a75171617582ce847f05542ea85c5047d291e1c083e9129a0c9420443fd864a0ff431a49ab89fe26aa146c29d051a127452345c7853a171a58ecac701e90eae4d083aa96370f3425481ec9633128c0e54217864a18d210ac215042d2c5e26282a10a812c562508272962703cc4a64b11845613ea587c91f0c6924c615f8930961b01c40f4463d883218f2585c111021a010c0394b09806201dc0284b0786260eb2582c5e3021528660128a1896070b042a74b01867e12aa4f6c09b019627b2247cad10632123a57ec3ed15f92766262827f13b10b8618a82e08c3b18740f74aff897a11720a1c14315d52bf6206863c8bd70df42f540c5818a0e1405745098882142256fcadf15f703bc075896c95f3129427d4af7958a13ea57ac2d703dd2bce25481c88b6b055c2da859887bb0df41ee4a59813a02c24f6c9ed0169279604e80d314b1261e0088013130d18ae15f89e48be301ac04b45d9872617c4315427d8bb209f2578c38109f5085e10b801495df260c0284ad7942603d2247c027091d259e525894101e203b44b3419d841e067216cc31505b10f7618f83dc833b067456b4aeb88ba2bac22c4aed85962bae18b82d88e0712cc257870295d30c841a74ae7831e07e22edc09300bd12fe24a84a10691116e0c7827486ef0c5416e41438286005200fc01f0bb60dda187c45908b60c3c16484bf05b10bbe177801495cb181c494831315c72944246892895c300341c546278a5a0df4313491d88b2247422e4adf84260ad414843cd89ca0f320d1c1a305720a4256ec03d00b92b6e0d1828c95b301b41b143e587ca0f9c1c4832f00290e1e1c3832d07c52b5e09f813285e70c4c1794a2d819e28b219ec31d0679109e1808426883b00e420e4ad5819a04621b4c19306d1090628a82408bd714142f54a8781aa2a1a4f9c16d13e5282e03b8a0a852b0a54325414d831a0532544c18b15112ad60c38ab494df125c5374a1784ce285a0dec189037927fe03e89fe93f702244fd49a78a1a269a22fc50d08bd1c2e065870a8e33060c38c4609831e182237fc03b0dfd296e1878a5a8bc7022c2f1493d862a29fa094c12912792586187896095a7139403881f0958b08445624ad186320f424bec18f12f92b3e0688570959b049c09c4acb89360d9a564c3bd0759281618b8a04829b11540a64427872e109c1dc4abb81262b0a0e3c4950946071a341cabb0d020fd43414ac7808e01142554ac5841e00524e5c463095525ce29b89ca8677083c108897283df0c6c19d41e983de128c0f441db89a2076a55fcabf06912b0e01e805895770fb455d462d89f218b2560c3f70cd92afe263805906952af607d83e695770fc43444a2d84be28b42e44ab780622ada55cc0270046049255bc077009d2aa616c82dd097e1162389c03301061c4c5544a13815a284a55ac46702c9296652c81189567039413a4ab1862e0b72557c14914ba0532556c34500b52aae072851f06320f3a317c62f022d255e0588957022d181e164830f05b1108e18a83ca883b01f41ac842307aa0194303841c9553020c19a804e954f00cc0274aa58ba2166a551c18504dd0dae24d836a954301dc19a835914152a7e018807700c92a762d2811e953700ec045805a95330e741734243848613ea54bc18d12912a561ce86e29527064c13b493f807a24fa547c12d043908a611484fa8e87260c3a14a8d8042008c121822704dd2a26114814c94ab064c245403f807e01042554a0f862e283a0c0c18114a907060e081fa8dff022c02c45458542151237eca890dfe0fd437e4a8987e21bfa4c7c98f07e20fdc3354a87813a088c058492d82e224b2541c02500460b74009814c926b009449a4a818326062c22c4a7b8072018a13fc4c504fe1502374c6e908e61baa53cc04312d929be2538a6e94ef099c5344a7380f21cca537c1cd132e072a536c3350106014a533c0cb013602d2508c4f7020203f412b492d84720972379c4770de51d9e4968791060a1e8a3a9c7530ece1d7a4f9c22513e5281e03f894e932f110c2248a068ea705e40b98752925b0c2c18387888ea301fc04387288e87162c508471d868a0b7a35ec7a308621e9a2f1c03b00e5141e072831107a112462cc80b684ff141c24880e5054209fc24f84a509ea129c2228447098a26e438e827100521af41e78a6d00b600ec1b382f50bc51c76223851f0886))) (q (q (ReplayFast.packedGroup 6 0x3742d680670ec2045411c849f094e110c22481bd01261d640b68165037e29ec0fc873d039e07c401c81a90e92034c2b8858500c506a6070812513de0ae44dc82a682cb112422181bd0eb2047c0c780670ec203742d6858b093e129c27b877f046608944f981ab14a600f439e809d0162034c06587490e72069c30f81f0823f03742d680670ec204542c581650eb2047c3a480d3035200ec4b6809912a61dfc0f1c225016106a6033876101ba16b408a81650eb205b411c811f0e92034c2b885a712a21c9a0b2c18f01ba260c221844914d2052c0de821f03561c9c3a1894f01961cf40d48738823f063c06e85ad00ce1d8408a82390eb205b408f81e30f0603e407e873d0e720274065823d0ad9047e3b0875902da049c070818f035604dc10f8a1104dd04563c484430892022403e80830ed61cc43938953037a28f43bf8759035627ca033c2390f1206143008067011201f43b581e10e61019e03386d5049a1ce406585730b320594277876a80cf061430081cf0886112408a85990b0e047c3b581e10e622ce4033872706a60d5c0de87870eb20eac0bc8790823f1b54221844502ea05f43ac879114ee121206ec59501ba045621386d481bb1d8408f80dd0e72032c08a82390ade1e24041872709ee110c224808900fa021c3b587310e92063c0de895301c2250a11cc2fb0886111422d878881bb092c3c180dd0e4e08e452b40dd89161dac0c780dd023e13dc2218449037a18244a142398b0608e428dc0771671122e12587830a360214245451b8ec205bc12587830ab2146c2b745598886111417d86ed135e1e4228dc0d3091703fc3a4423984961e0c3b082390ed6074c52b445b86121d9c3c5851f14a908e61258783023e160c0c7861f043e298c3348239021204143a487310f1e1cf453c89fd08262792125c2ab1381084e043807d0e9203f4398411f893e047c125899d0f0504562218449003205b40b781730eb21dac3c88213037a0454393411f846e165408f4165831e11142248165084f093411b811f94ce1ce208ac11f031e169402581150e9202542138a6f0401109e221844504ce121208fc789031e17dc2d284f7022a1d2407080951286116c54b85170a3e1e1c3c584270f1d045608a8a85023d055e11b89570ec213dc222825902ae16c40aa87590462088c326423981fe03f43c1871f0e61055e12c85b102ae08ec39c823905f61bb43c8848b0a4a15643c482ff0f0d08e612c85b102ae08ec39c82390f0617243a48a790eb2088c06a81710ae6173c28d826294f301e452bc1090e61290623a87908ddb0bec3768303132f15643c345c984b216c452081568b6313dc109822f132d055e06a81710eb2049c11181570b62172412e451b8a36290e28b848b063214743c54a41847608e439c80ff0f0528f601d8a528a37146c3c849538076254a504c1fd035601324fcc7831383127c4cec78f0aa61524334471f888a11240e781d702d21d822adc5570ab61c7a4c0c4a5092e29340164957888a11240c18164834713dc0d147a1850a0a9238cc0e313011bee2228449030e059237cc1bf03f51bc6221844713720b7a186c6f1061a0c2c3cc46f193f21e9a376c307061a1e2a36ac4450892295a0d1cafb034515562aa86f08d931e8421787a48d4b1b5415686c88917064424541fd888611240fe45c78e4e0cdc3c44563829608b40e5455d82ee05ec3aa4559888a111c1d282f684a713dc222844904a61c645044351831a2a5c18c83508aab159437d45518886111426bc025004612221d5c445088e255a148c56709ad084e2218449037607f60c4814a8353029453c40c58632122205ec2b50a9e02f44ce8551030a031c0fe8277018a290410981a90ace1bc2109c6650aba197a075c0eb163e1bb20fec0bd056a153c2e3815d82ba1bdc2ab86f882bb158459440eb81d61bdc2ac86f881d715542b140c5856a15444ce80c701ca031407780eb02b906a637c8277005207f4072899a834f025457340c5856a1544072899d030a084c0638291034e03140d4815d82ba0bbc1d5444f964e197a05ec2b50aa2084c4ce8185089e02f44e08a2a8d271a940fa86929457157c32f4a0b8aae1bba227c44f0cd1069e0d181a702c527d624a8aca9383031c56483bd0a4228f44a44991842a13ea1b5c49506d50f961c3893307c925d61fd80f313211c3e1ac8a0a89af157c37c44618e1e11820ecc4d703b10946128810504a911862898460865f14d4252832f15ed16ee29a8af907d11436286854a847f145411f448b888a110c24541d9855a26140aa85bb03b108660c6814a834f08640d3829088c31354230432d865a0b3a4b2c03d002911ee29a8af0889f0adc2a742d585aa11ec227495786260bd226cc43f09b124de24a836092630c941fc83488d830ac415986c0876f0edc32f44d989721362310c2d70c3916ce2958209126e18e2229c5650dd90fc604e80d312ad0ea633383f10cb90ba630985ff0bca0c7416b84b7138217aa0f6c6130c22114a0adc36102b30c4417b4045818e139403882bf126204442d9896502b605644ba89f514860ea402282e909f207b4310825292eb038c016831106c5259615f896512ea2b4c17581a5042916ce03884e5012a2c6a2cbc5970b6628aa59cc03100c52cde27d8a1307be03d256ac3a309f529ee0df8aba8b03) (ReplayFast.packedGroup 6 0x2b04344424b86fa144426682af0c4e13cc51f863f12c6152c1eb8280813f035403f809f12a101962c385dd00ca0014173423d804a008c24642398a4214940c989c8846f0364216811c846701fc5534225860a0c2c48140bb82e208ec1308aa5017506d625a819503ea06d20cfc00d002203d202ac4c7033e01540e4422189f2171400a421381a202da037c1a500de01220fec02d12fa0644291403981ae0e6401c85f50e15078e40588cd03ae22ca0dec5030379076614b86230306175c2758b20837b0a5c29d41b1844621aa0d4c53f098a0a8a0c1c19903b1026604c8813102e0d544084179848613ec0b2c2271329058e19b88ce829f0f8407a414b91ee0e4447841398a2216ca09bc07109ca0afc58d41278a0a25aa08fc20b08f5046e0c3831308ce122208ac1d303ed03762f489c505f10336066862e81b718dc08b40b98a2a285205ac4b70bcd026604c890506ae240204cc35d06b223fa014c38f0f4900663a88029010e005c0038443088a11240de811512a61d6c01d811f0f0225b43b18099003211343d180b901ba1cfc06d8109016a1e142c882250ba2046c496877706d229f206ec449088606f43ad89f303562aea06dc115007602be4b684f509ee02ba05cc087089200a422181bd0eb6045401d896d0132254c00b85af0b1e02d60f187808033021c2248029088606f43ad8115023e1d8c01d896d0132254c3c08017003216bc2c781e28033049c00c81390356294a030c5b5016900a604280870edd006e17f8572800f001c49e80070886111c55881830052006c3d380db02e61d9409b86d48037001c05c8443088e1c7401480dd02e6060c030814b0ec610c400d414b805203740bc818302d605f40a7801902ca052a0a7c4a70886125c22487550ac629a20a5c4450892058c0e786d5046e047c09b87230e6e1cbc59c892714cd04de53b868c8037006c00c816b08861124392875314d2052c10f81ab029d0376014801b003205ac0c180b900c2110c22486bd01ba29a40a5821f035604dc396814f8e862a7206ec01900c2001c3a9814f0ebe1b540e78175046e09343b9873b023e299c39a85990b02161c3a08b3901ba1cb206dc7a702f21d72014c0db03621e54030800701721e6404387a7061a110c22380d3143615bc2be858b05be0cc41a280290e55036e0038443088e036c19882de81b7001c05c8061042602e4003830d0352018406d8443088e15bc4c1858b03fa00a60c18007009e0004058821f14fe1484014421380ea04543a8803b155906c60d88006835301843d180870d7a036c186870c826f001c09b80b88307001c05c8443088e06a40c182130e3a1cb2109c007017206a40c18443088e07f616f834509d21ca20d4c1a902fa05fc0bc87690b621d5a0d4c77d02f605dc3b985b10ebd060e0d4806103060c34030807f0e1906c62218a5a835329f403041a7832625ba05cc0b9034e1e9c1c687aa834f069c05cc0b9000d060e06d80d90ef1053e0b586010ea504560438a7280c30184003814f000e24f40d88115062e06a208ac93d0306127c25284f509ee110c52d810101fa03e42a985bb06c20454364865e8363001c49e849f094a13d422184470de2153433480b90a420b7c52d8941074e0d840d841e189d229d20d8c443088a156c2ab87090f4a1eb428c84730e4106a631987470a49060e39a84e90e6501860308007088a0d4c4b0844708862ac40c1893d034f148434641838f460d5c3cb4157819627aa030c15700c104ee24f84a506cd01862218447000e2ac4030849f094a04ec1b287970886111433c84730ced05b61ce859c82cb093436a415785c60184252849f06ca19620a7c0b9151504ee24f84a5088a0d9c4b041378886111c38e41158cd213d42228961075e1c14208870081bb110c223803d068a0b6c55640b98886111c55840a18abe282a01cc3b70771001e00380390eea05ec0bb876b0b621d62003c78900721dd406a80070e72026c05c872701ba02c42c780a10b5e022408a876b0ec2094c4ab40dd80721dd42218449043e088c11087590efe070c0a740b9800e1ce404d878900721dd406a8083014202c410f822302da1d62050c09b0f1200e43ba80d5088a111c2c4858f0b2615cc17d876705fe1e1c17b8395017208dc11d86fb0ec1001e3c480390eea035427b8445014203742e7858f042615bc2d681650eb208c41118a8701621cf404c8007026e04ec0c1872703621dac326815704be290c52041838892111c4b241658f12084c05080390eea03542b7898301ba163c2218449088e16c43b58183043e02c404c8001013a005439e803d0e4e01340d5821902c9060e01c816d8b621dac548816589da1e4206ec7890b5e0374044807d022a1dac3988761023f060c0f0860081bb1e2405080390eea03542b940a185f60c2417f89970f15027e2d385cd0b4a16b42c580d502ee088c058826304ba001c050809f0a1613fc2b88137027615dc25c860d05a9019e0e482a2807300e43b584ef0f1100e606e85ad00ce1d8408a82391306047c39880390e4e00c40b2874901c227e455b804d0b8e06ac3c681fd034e1d640e7816d12b603fc21b8b390e721e2c567858482cb047c39880390e4e00c406e85ad00ce1d8408a82390f12260c0698a090eb22adc0b685710b4e1614032836d023100e608f8731031e)) (q (ReplayFast.packedGroup 6 0x220a1dcc189031e08c21ccc3990ac2114a177c20f04222b1417782ce860305ec06a8300814302842aa43998dde159c37b43978d32159412943018b7e07da17dc6af07721ac2171c07b0ff90ade1b786a283671ef40d9884284fb025c016427392e201ca12bc69703ea1aa2129c69503ea1a9a064c0a5019105fe27787e482fb0684356417381c6108a0b7c5310a6a10120abc3050e25054e0b785bc81bb05dc0bd889e81af035c06e817d02de22da06ec0d7115205cc46340d782e205fc0bd88b28003074c000406586ba0192068c6550c921a0433a819904f902ee06780ba809724d44cc40498f760d5c3d7403982a226e44b8854d143e136c2f48947052628942a78b0302020af407f804b0092149406e825905b628a403a8253007203443db87bf0fce149c3ed40d1885e0344139835906ae1f7201cc7bd0fbe1f8c2148038809305444dc854d0942130c4cc804913a5012e2a781510a9a012c06b80491465035e0a981511372153c07f81011606289419885250a42095c0708a2914ca01d410f8157154e15f42c68a590502035c423415790c6219443087f7104e0c041db4153809605444dc854f057a17a44b881011606153450f84db128e0a4c51989610092149412c8157085609cc1ac835502a5055e0ab842f0cbd09ce38886d70d6608fc365415789de23a2024c1511372266449a80490a29054e277880281a30ec421783ad02ae054c3fa87ef073203420abc4ef1011054e1cb83550e0d0546298815102a6143429285210aa603840c9854d0a9e271406e8495093e150407f8101160609bc10f82270a7609cc15b881510221fb440b839702ad0ade1d68335071e1fcc40c8821073a1b6a139c7b3071e1eda0a9c5d902a6158c51282731362144a139c1530ac609ca0a9c5250a42064c07085530a9614640d581510a6225c42a6854f138a125424f854101fe156415b821f04ce089c171853b08ba26bc17d84ef02a620f441b8aa10f71054e03e80cb050219144f6858f0ae6054c457838f1155158e21b85d884e7153424a853f145200942508a2504e5156e17f852786aa019228cc5190bb2149c5148a708a4f10dc292852101c2064c581826f162e190a28cc5d9012a02440108025024628942a68b03092a12842a082730a4a182c28c45138a9a1284139415182a2143607185d9086e28942a684a1024a0094139415182a2095e290825708fa037629083130bd2153c06e80ff1335095e29083130a4a27144d741518aa6149c28685250a42064c070822d04de0544544895f04ae187c2a742578582095a0a8c5250a42054429e84550a251566292822d01c214840c982b70a9d054629f89b70a86131411681508aa71494070852113de2c0c58b8a648a4f152c29342e392e2153426d82e28a9702544b88a268a4f149c28cc52501c214842988a250a9a125425184db0a820724092851909ae29942898227093e14ee57684fa8a4f1494290819301c214c42a6854f138a1254251849f01fe15040e482b7044e13ec4918aed08ba122417d8527071e242c3ef881b121e211c1dbc35d076d149e46788ff01322114409890500f6019215bc26f056e0a8a28cc9db13c20a8a024c5e912e203845128315094e153c4cc854d138a2c0c08080ff0046024424a84a30942258413789d10a8201241d78227045a04ce09989a08a2b025404885e90a4603fc15e854d138a125425184d712c2150422a851484e7129c13984028a27144c4944515875e072427c82310545144e070845d045a2c0c53245118cf22634323450d8baa1502285c20d0ca513ce32f85650ccd13562918481090600b2196c0f5065a0052269c3bd0879132e22289a2876f01dc03241a5862a2a240d284fa82930bfc54c412b82560522068c0a306120edc06844b9813617f2253c0e30795092e005824a89231ff443a81d310f9122e11d8a2c88cf19e4323823f0ca1116e0fa818288a32b64016444d811e00b2218ca130861092e004821c840b061c01640b9840a02e2104c209049510ce50984fb086326fc07a4427832e174a208c4d1099e132c35a43dd882e106433843d7886a10cc48743b986de1aca1d5c66d06de19d21cfc50508a10ace1598644871b0e64068436d86da13bc275886686db215c274885a86d313ac4724365960e14821afc02b004e0f2a176ca170d562552109c131095507c61338522830b0084137416182c206140c3852282bf06340c982308183057c06041a585960b72068c0d1077217d410941a18d821a74157869e80c3110c27d400384ba18a42f5400182de165c2c280630002000c03040c189ba11bc1768071057e07c40d281a1042a0054060862a86a711f4291432b925e1502186c4d30a1909f613e83dc85eb14b459940cd84760332090c121024600b2174c23b13d9004e0b381690056004c17a42e58a260b9426a8415063e0dfc1cf835e82c70ba40b188e3066a23420b1c33902c50ba63e887cf06661f2a173c16f02f622d2171c16713a2061c293411580f60452066c0a3019906f610381bc85bf12dc57a42ad87da0ba211fc2ad047d0a06065828080df0cac03742db812228a216ac3830b890a5e53f894a8503026c058426185962ac200dc08700350196065809b073a0194248425f82de15d408a425d8c2618442f9425384a61f7c18087d884a70bfc18487da849b) (ReplayFast.packedGroup 6 0xa3c002815112e228644f3838907950e7644488850ff620ac1db87c687132714581854f12e2279c4d681fb057a153424f84a3092a14cc1ce85410a4618941c4828b0a750e763d08407039a0f7c0768a8f09f50a3e2a7800502a225c407d81579432279c21d83ca82a3153c002854d093e128c24a89c50a66055c18c8a13051e05442a08285054607240c6848902820dbc160821c86df284c0308b3707be2b82147c54d092a14fc00284a30a9e0aac4b887a1039615f415e863101710766440887b0ff201944144157800a153425184950a9e05442a08523050a039415181c90582182a0a8c54f000a153425184950f42072c2be815107d625dc094415182a210ec2794151944a0012066c151086e263c12a40058a9a12842518495019a07641f58437000a150420383e909f20a3c0ab81bd878e138a0abc54d092a1504251854f055625c40e5857d017104a62a782ab12e202e6333864b0c8a06f43294005819a076421b83c709c60012029c657009b0dbc32c4005819a076421b807f01720fec4e283c70842153424f84a3092a17a417c853307622c0c4bb8a37054606ac0e4860b0252148c50282e50aa6055c08c85a30b4a177c2c98983073a15ec0268a6d00a6001442e882510be0dbc0a4439d89de0e720abc56509de21cc43b87c502ae21e2271c2b7011e153424f8533160628dc08540b9819a07641e2854d0942101c1f48379138e27141e3854d094612544b882a5055227841c481c90c16191429184710cce192c331864f0a52140c05c4389878e26b40dd82b70a46117426b41d98bd2153424a853f09420f9c2a782ab12e227141d88b0312ee076417242b7878e0f140fe416d857a0a92066c5e906be24d42a684a108621024271803900fe14cc24f85dd09f6100c1c483d3138a25c417c854f16060adc0b38995021201cc28f802f0aa60c440b6865f085a0332218c54d092a10c22eec54d0942125427c83e9080610c629f84f285170a2c29982c10861176e1d482548b7b176c41c43f38a3e0fca2c8c06106ed149e003870d0a4e0bf43c942438a4608a41214577941a070c4e784d68aeb128c24a81c90b222a3a1f9ca130a3207820bcc1790a450c8e1f98254844b148c27d80e514610756112870d03aa15d20d8c1b109de15da16ec34b098626dc1a7832305b9131e26381b9095516c645084e91139114e20284528acb13bc42744538d060952171c45305c5100636985650da1033e2d882e480f7238c067807b103908ee3f8880d04761ffa0a8c4a702a20c6420085bc8487148c12189948ac3158433240cf819e238a28cc09303f91436277851882ff1434275817e8bb713ac42642fb89de0bea2e9c5d3112115862b086668b7b1bf412ac5bd04a9174e277887e8b9306fc2ed45bd89de16f2271c20103fe138c4ec416589f6059429145c7888a110c06281e08b8b22441c8888a8b7f0e4446745b3900a13ac40f409f86221e6c3f088f3013e22920abc17102ad0fb6201816306220fdc33683ed11c50bee2d982fa8b7b13a4476425591c613ac4894223811e07f2106c2a9054e2cac4b9820d088a088a10ac26b042a148c10282548b6b058c336422383c2057c24440838446020a2d9c4e903c5078653a81e109d61dba211c895084508ae11589bc852f0d2c5108321062a0a5c16483608b3b2b0c02c8009056d033e42488f311762074067859c82db2144449888d02da20b215bc10b056e043a1a4c497094a0d22172c6630cba1964172865a8b63197c1b886588adb0a1415343f78d26058c33543f58c8607d432242b781be28e20ecc56d03b20ada1f9c3f307ea1b721f9c3f307ee1bba2cec23b00010eae27181ff0755075611281d50e1904fe015859c804b2cc41f28025054a083c118402596620f9409f82a48043009401083ce8b5f0c64246859d804e0f3a2cbca1913ce0f3a165c31505962aa2064c0df0191164624a84a3093e2c440e4458f8322113212dc6650c96096c327458991ca20143e788d7076e20e22c2ca13050a2c722c1cabf00b50eae24a8b1886eb0af4088431186ea0eaa17cc31105f1107624d8af2860f23144298801083a230a0eac307060623fa031c06303a6075445c424f849e04bc0b441b1836221da2c0c8930ffa0d7444642239182088c44e457d896212d434d4577910e088c4384571837607ea03fc07f0ae115d648682fd120d158e2b186f30de901fe042807e8ae301fc04480810f9115be43e87c511021c3c3fc455986c60c442ac41d98ada0dbc36286e50dce1aec0ec86ce8adb1a8437086c30d9a1ae40ec86de86eb0dc41ba86d8819b212c47a8865019a22f22b3c447130d158e23c868e84e7022c01d82728ab313841b382f786c60c9c17b4225810e04642d385a90ae2006c1124527810e1562229c08508a50b8e171845282f705d40bd886c85c70224171430b8a4e0c1418588d48ab30c1438642e984460ba22aac837066a20e21ebc42d07ad154e06a80d3019620aa2a5c0750059149e4738307119d020e460883905d222b203bc0770106201228cc4e9107d14560c4818f0469144e40284e9101514363ea84e90f9d0e763dc87d30f9a0e7425c407f8a1a01fc04387ce8a1b1f14041887c80f301e4286808300fa1ec2286c7c900ee1ff203cc07f010e01e43da44db811600b2229c9ff13f62012211c87d09d2)))) (q (q (ReplayFast.packedGroup 6 0x13e449882cf06be24d449984890b3a005e0a0845c8017153424f801b12e200142f485e3021614cc00e8a130a3e128c24a854f057a002425f853f007a03d41c3800b141e005c49f401d800a006c4b885e90bc6042c01e854d093e153c15e80090a6600744ac8ad6803b15340048005003a006c4b885e90bc6042c01e849f0a9e0af429984f307f22b5a00ec01b0a9a002425f843b062a0f2c07285228037001404a80e30012006c1e78315097e153200dc0050122012c15b8517001200142a7854d097e0c542508abd01f60af401c80810122038c58185330a8e006c28f820500420634241826106ee00742b34021800a012c0488714803b087c1d4807b09de0c1c06e80c88037153c2a684a1157a00e42ed400d89de23bc28988df107e01f42ad4009800a2a6c0068009160625c400289c50a660dd4085803d141a008c0108935012615642a684210b8e0be400d862515ad006e25184950216283401180930b8e059c03a8add0222101c07683df00b6147c26b84fb0036071c30b8a8e8037112c2a985170356070c1528aeb043e0b1c00d8055023a16942d385ad0b9a0074173813d04c6228a00ec8ad113a2804566401b8aa613bc028811d0036168c2d3801d0bbe17340548801106622fc03288c480b7171c0b28243038d00360028a9b000a002404e800b887624d2004c005012a001404880e312e2271400485af079e165c18a825500b6002c1f2898f136e158c1c8802480131534250854f01f60f9c24f82bd0072145c002808101222c0c4b889c50a66151c02d8a1d131e003400580090e2a05a41c5816b0162147c0c884fb0496087c03d80c989de0c1c41d88b10173026c24540b192e20014048805b001a0b6450e871500721534250854f01f60f9c4c78495057a0aac49482550e06172428a80b8813b28340854095886e2872040c971020200ce53085e2800b00140198081012a0ffc2b04095800a00cc2b084c3123e0d3a040c005079101de01284eb119d01a647385890606235a029c08100ed00ce02989c512e22c0c002813f02ce16bc2cb8ab301ae00cc03f842301a6158449c82e10ac6009432b866105a6186a029c9c512e22c0c002813f02ce16bc2cb8ab301ae00cc1e48421004210ec0bf807f0846034c08c85a500a6189403480c9012a29840838558812b0be458582bd03aa067c16c40698842034c08c85a5130625dc1b68a0707e2087c0d582a280a7101c59882a5054e087c0d58742806725c40028597138a16bc010813f0792038c21b802d04aa0c541c880250ac626dc2b0402591aa13bc4834017804a2cc4153401183520a92002c00500d209b428f80e50a9a004410f849f094625c42a78533002e05cc5198315079600cc0fd84210a96108c4f2836d020e09f2019ca4f028e069200bc00500d2005c28f8971012a07ec2a7826d043e01fc21183f106da041c04b871500d2147c4b8809503f6153424a80110a82102419140178a66153424a849f000a01a40678971012a07ec28f80110a82153c029821f01f605fc1b6801707a6033200bc09d006607ec074859f0b4216342bf82810162005c2bc8aa70aaa13bc0d940cf8a3e0c544e382e10452116204ac54f0a9a127c0028053002225c4034826d01ca12542a084a30a66072c0e683ab143211341148935012a10ec08583df080d01a62f480110a9a12540028541046a08bc09682110a46271418c818d0912115425082f909f20b3c4b8814703f6033c27983c7005a00540348096819f129c0918714811f147c136822d05960592024cab70fd5004602485e90a9e00444e283b1057a0a9c4ac89b9019d01562c084910d450146277887b05fe0762024c5e90a9a153c24f800500a60044519831502e60cc4149821f094612544e2897105f20aac28b8533076206ac14d80730ae2279c4aa83cb1276108415b819d037a01d404780e71426259c51180f5033e00bc1bb8aa908960dbc238851f0406142c13d85d70c2a029c172855300aa04642d289830b1601441408048814f144432840538a66037c0534011852600142a6849f0bd227144b884110a9e0aac299801103e628644f381fb07962c5c15b80230246055c0de840707be039c27d8179040611c4285827b0bae17b402984f1096212cc33740a984c605dc0b8889b113220bc1aa814880ab01542c08893111a2a5441640558aa602a402a817702e221a202ac05504c502a61ce82ff110901562e585cf0b5a15cc09e82ff10dd004614980050a9a128c24a8971138a25dc02a83c500e6004200dc11d0b4e16a42e6801b04c622fa053ca35147101ce0e4822d028a051c244852280ab25dc14980050862102458b89c512e200465818054800b00442a7854d000a28cc251849512e207ec0398a4f031207fc54182c1014d01ce008854f000a1534519831512e2279c1e589b902d900464bb80050a9a288c1f584a3092a00440e589470c8612d409440558c86194c322866308b6193a008c54d000a28cc008854f057a015449a89b9054901562a785e912e20af42a6849500e62c0c0068377014e015415140a788aa267a008c54f002200142a68a2305160a3a008c53301be28e400880a9014e1642145c54d093e153c2998285054a2564145819f06de0dda147c54d000a042c0b9c4a1092a0a3c0b9834c851f10dc5114151862a271c2b382d8800b) (q (ReplayFast.packedGroup 6 0x89404080cf022609144998aaf01961c2c0f480430b32161c17d85b30062146c03181e30616278c2d8400d8136027c00683a506c6021c07f80f70a9e291404a400d81362874029809b013e0cc41ca817f0102029403484e90019014e04d8053143a05fa029c3950012026c04f8081010e032c198829300a60164052851306161c2c2ca85991306161c5848a9f0a3612d40ca84cf06b20d6c3b6877111ce15ac4f185b70369029627780a90b6501661d08331072a03bc16483430a460c3c540822d132a016405e89910e160a8c017859503562bba04fc08d1331026e04d8422813b148c12381648137021c049c42d0cbd02162d185930e15020628685bc80fb026c06980db016d01de3e480738e1625fc553406d8b4616942c9898300da08cc385882680db1f0c3de80a30bf901ae23684e680bf1c5c0f485f914bd016621b816e808f011c0a74043864e0b52000c80d1082000445a402b805a2b140af4025807e0162004c02b001200940468a288057010c1cc8009008603941e8802b156614fc4bd80d68087002428f83c1004a039402184db153609b44d280111626114a021c0090a3e095421183c101ca021c21280430702114c34089a507de19b2021c2550846021c21281e1008600441368227005a13ec4a2847b164a14c4036404384aa078458980b10d020f541b640258012009402189cd1451010e004802505b6147c0f08a290046010c2298535070208941f2404384aa02144d2853f13ea01da012c043004a002407283d1062a2b444e6805f007a28342c18325134a114a02fc00901ca0f44015806b021d009602180090a3e108c12a802500be1c5c2a7836300e618d410b80870936109429f824c80e7147c039405f807a147c0f083c101ca0a140408a8d08f6114c07a853107e50096004851f03c2253408784530a62269429f81c5004a017a021c00901ca010c56883d10a0e0c541a5825506c601da021c009078201f404b80e501021c5c074851f08a6010c1b5853e81030a14008826d005901f600480e5129a043c06e804307a200ac035c9f70215010e28f825508a602144d28076802b04440528014804b2a3456a810a8013009450e8081004a010c4a683950016151c2998971138a17a42a682730012127c17183a3074a1a0c2e9806b09f6093c03e80d30232168c2d486050b82107c04e839709de0b9c0d5881d022a22ea040c5d9001501b634180950159012e5968664804b00942f480d7004a012c0368093008625341e083c3005a047409283b1089e0954238806b0d0219b4343837d024d01ae2e9842d00f9012e01285e90199009627989b7010a0d2c040802500860f0c025808d0249012e29f84c5010a0d2c4db894d013e0c4403585c507da012c1fb8257085a0ab432b4025804a13ca08ec4830a4500964db808506960094040c48f04aa01de1c8831100ed0096021894d004a02144db8039069625340404025810a0d2c4db80970622027c2478255072216fc2758024813f02141a583110b8a26dc1e083c3089e14fc291879d092a08141a8809e81bb037408540ef86ee296c1c183ae819f271c30383ae815b244447584ed122d012e12985b48087012c083854f00861bfc0e280ac8087012c083854f008618d424d80ad8a7e0282021c04b020e153c02180ef00da02b429880d707820f0c29f8523005a081424b8a13031a033c07a40ef8096041c2a780ad136e02141a58080815b012c083854f014101ce04a8086809702b42a7854d161e0a1424a8073015614fc0254073815a153424a80730a7e0e62039c0ad0a9a128c24a854f138a0f0429f87a100e615b2056c0ad01d318d424d838716260e0429f832f054903761d28362815b02b406bc2910cbd033e29b80ef05120a1c57d813309f502b605680cd814227d429f40ad878202b4052898b019a00f405780f4815b0f040568a1d019b02844db82dd0103025404040ad82220a1406780ab007a012c07a80ad0199033e088828507860f0404b80a10a4626dc29f8205092a12740f58351058a255400840cd8a6214fc24b84fa81930d8c09d8988816314dc4eb40af8a6e0a1c57d84fa81531c2c2ca85991306161c58481f50a35025604a80a90cf6103c33940a9881a104c342409d900e0d7446d40958d1619d420c868081272ba45118499052d02462988a13007a2b0c14f80f480b3131c02c405180a2107449b408791de0da448a4085936e0c5416e82e081030b84010865680fb23ac27789108043008448887e9066a242203dc17b10d605dc43b406580ca0f74339841b0cf9019633f8685082a19ea02dc8f5117a229c174884a80a310740e484a306c100ce2238445094a127c0ad402180421f5c19987e280430cdc19c8904803b0074043808511c9007644080891125006e334865d082e196a005ca2b0cd100264b88b04800b001406f85330a9e153451c849f1469001600280e500162c0c09f8274800b002c004800500a21582002c01b000a0084004800b003a00cc02589a90791014649283c880970a9c15281c3046100ce27c80ab12820f22010c971057a00cc1ba401d803600244b880050a66042c2f1803b015e138419084c70dfd002e4b88005001628644f385188017001400d89710bd2178c085803d0a9a127c2508495138a0be42a782bd001214cc00e83191426002c1a28b3701ea) (ReplayFast.packedGroup 6 0x127c1de854d006619a42d5806507f6016a034c0550015019e00384430d7d018e3a6843d0cbd006600c874b01121d12030c54100b5016602c855d02ea1d5a02fc25d0cb90176334805b8aae199a02bc5250a4213d402b83a680b315743b44057936a1d1a006c4f70886112410c800c80ab0004002405386ca08e2024c0490a81013e1de8524809300042924047818e02fc137404188fa24a2011c0230309007e4f8801f0d6d00461fd8010807b10fc310403b8a1e105c2fd40378e2a148201ac505027100c615a8adf0c5a2772008c0110a8500be27a84f714d616ea016c2f7079900ae01683d7005500b61eb88970856223a015c42f0852224a00bc4c1002d009e0c0812b15a5009601b80350925007e4f882950d21004e32986430532199a004c6ff00ba01041b3400180020024009839904fe0092009c009093e1534000800907820f0c0098669088611141e0891b0786088c09d855f06221ba43d14013800e0b442528497149a07f2006c2310551002600485e90015002600484f30002002c4b881c10a7d00260008009001a25c400480d6801b279c50c83d0801313cc29880010012148c304818f001a25c42a6854f0ae205e41c082cb1466100a006c00109e60024291818f07860f041118531149200342018381013a05e4088400d800229241e183c109e6088c00485230c12063c4ac85230a7a14c4006829d03e2089c0b2808f15aa0e141a68047021500361e1800d04de187c0bc8249057e042c1d0806b0b0900261e084f30a7a14c40008009080611ec0058971138a153c2b881fb12360a0c150845d0c0e17e40a8400989e600040048b1703f625c4005400980020f042798009138a246c4b886f914920f0c11181fb053e11c41f581f305262c0c00f801306e2016c3684013938a15345198961160601e42a782ab0b02034c009802f0215004e2a782ab138a25c429880b307460184101803a801313cc4ac800107860f04111853114920024006c111021e0e8c06380af0865002627989590a3e00041e183c1044614f45248531001a246c00982b900120a8c19f81bb139d004e2b881fb09ce11740db8b00801b004c1d183a5018e13ec00682830589004e009810a804b121c4e6897907a1007e36286e50d9e060c351400d83ca077c237400983ba079425540018002127c2a6800a8003000400480fb00850026004800d0002038c568803900150026018800880270a142c2846309be11940154001801a000418c8ad1004e12344e280d68003002400083a3074a030c0638013003e040c08280b106c6153c02c80470a6a11ec0128add081206ac58b815100be0874097802d06220152016c2e3005a0c44069803d03421a940be403d9172203c47d88fd05fa097a016c3111192201445681d702f900960588059068a0ff41678048803f00340048001074600c429884fb003e031c238810f0556080c059800b12e2271401d40138002031c06183a500120e8c006851f07860c640128103020a02c42a78047007a100c204853501e211ec29e809706c6004c01684d503d211fc51d84e704260cb2024c405054a11ec1078932807b00240128001018600341d180b1008e147c082854f02060f0c050853d07fa025c1a6819f09aa0dda012c009001a0c641e180010746009408782ab018e11c404b802d08fe00c429884fb040602cc00589710077191432782410cc50096000801f8212010a009c205025e17c40b04001801a0c64004802500260004201840915ba033c29a838107c214f40dc857713960eba000c01300120d1c1a28025001a147c28b839500020124088828500b20e0423d83af007601ec22e811b00a606c44148877017221ca000c00900260d041a28331004a00f4006851f0aa60f0c28b831905260e54024811105c60a1402c838112b211ec1d7820d0f4206ac02b821f023e0bbc102894902d602844b88001003e013c21a840100b71a9c37581830d8d013e46080bb1159007e17188390fd620f41ac801e8003154c277805b0e16166c2e185d103ee098c027800080b721043f8883103a60c0202cc03d080a02ac2988b36803f20e441e883708560c1400f404f89de08ec0e98831116a22f411b8637097101260098025020e022c2a780a107fa0242017c33101ce0e5408b84f30016169429883fd12e2260c50980d101ea10b40178085009e1f02015c3af058a13e4128401380120094006851f07860c641ca80490806102429a838101da03cc07883e108f614f41d780cf00560c44021800b020e15345818971138a025c2ba8013152e020c02d8053085a094a015cb2504420bac0158a970262019a024c33100fe147c2a983c306320e540218107012e081402480530add012608b85a51306021402c84ef00921ee202cc7bd156e1fc2021c54f00150096004802508062c5400540258012003428f83c306322914202853d00b20d141a08024807706340e1822a804b14c4086810b01161bfc01d8025053e079c2f185e90086085450140598662154c1ca807f00b2045c2d2898300da13bc03e882304661ee202cc07f00b220b403b885080b313bc414884f00e61f12029c51709de20b444380bb10e900c65238404801b003404389cd1332024c211400d8012026c1e183c1072a003420185350702148c27d8a1d024a089c546817f004601d4046809d02ca))) (q (q (ReplayFast.packedGroup 6 0x24e41fd814103760534043801b0e36012a00cc9b712720ffc02080170c8a134414f83fb097a2944334865d003200ec32d801d0061005e0cd807106c6181c52e89cf002e0c4c0dd802d156a270a011c9b707fe24e415180130572195c020802700e2015457f401383f60fd4009401d89a61c6c24081208027004c00e84370096148401a801307fe0fec01f801d086e0fac01b84710096197432b837d07b209742b486610c8211f4331830d0046149201bc013006a0ffc02583fb007e007421b85490a2e108432b801b0082013c0708123006e018c1b1403f802619a201bc10101f203f401b401d802619a421e83b100260fac210803507fe0fec02584d3007e11c4555865b0cba195c00d837b024e0f644728881003a231433085ff06e603641a986150e1a269c331403f8036021a01ac05d002700c403d8079086e153c15e852112e2194c2f48525032611c42a780e104b200d4080854d0992125415589c502460b040908063034e115c01f8293002619840e38135087e19140cc852f095e0e7c30685b90bc215ac0ed835b014d00fe2338099071e23841aa88d8806b23a42a785e90202271407f883d071e234c4b08ac911ba01b401a403790aa23244658045106900c6332804b12ee194c2848b030c9d00be58b864a805727a407d828c804700bc011802b04ce0574334802f004600ac13382650cca00643228531007e198c018866108ea152400489b907f6017c32b4031897a24741168540805f008c155802f15b60a7402e402f804619a401782670095008e0328023017a00c400d805d017a196c018865d0246038401b8277152619940c589690cc226e41da8656806f09ac13489b9006e016432b40658cd2048c011805d0096152413583c51372004429086570cba0166240805880470194011802b8cd200ac3274065805e19a2011c0e10556086c55189ad004629941388b0d03d203f402d8065010d0136155854e808b0c2403e403587361b8a015c2af0ca50096178806f06c601341d640098a7e12b42a18293053a26942a289b7004a195c32186610ca600ac0cb85e90cd2133401a80090c9d00d621f86390bae0bd432e892106f200d2004c545134a14fc24a8009136e07c40228a3b03f60fd40b14045857e0bb2016c045005900fe1058074806700fc01940618a5a082202dc3bd00a501563038362809b03f421e403d87720802010c02100ba00842b080210cce0cc4010803d081201e42a6849500c2013432c83eb138a0c6c280866300ee198422b85210906048201ec0210ac2008427980610871008632c804d007a01040108b2f12721984312831b09fa11e432e83ef016901065968020807b00f4010c0210cc900f6597802b0a7a0fac01086590636013419883fb007a10f459689c50cba198c27f847700ee19845728041082a196c034854e8083243c48a851d047a23d40708a93034e016a01ec02b07f614f41f580210cb2013459683b1099e12cc4e280050cba198c2a78971077614b427f8067088219143308ae305a20af430e81990ca500ae01080258bb2012a010c0210a7e00ac32f807b0056197c1fd865d0a5a00841be83eb0cb2133c02684b30cd218f420c879f0bfe15a419e85e50c2a17b417a8641004a0b7c0f7866105a226cc02084710cc613c422f830d035a07440a9402b8842008401e80390a820154015403d8842002a010c5d500161754334852b097a198426286430cb2133c02684b300420fac29e83fb0cba10640f6803d035e23e2010c5d50cd212f426286590662150c21c843b00020b844f7865b0836008203ac4cb08d6246403a80c1059a0bca03ec0a3071901ee01c807980c210f203bc473016901d6063862a80df0bc40374067896e019a036c06d11b901ce206863a80df01bc23483190c32061c0398b2301be1142039c46909ba01d4568851f0a9a01ca03ac3a309ba0ca44c9836113aa126c2a6895d01d501ce1b0849b002a0282037c469063218640c383bf08a101b6404835711c901ae329823f0cc501a607f83ac80cf0df418e89ba806700cc037406383262522030c3bd0009009e013818103122c3202bc057002500b606080710059016e49c822d15fd00a658180290ca501660018660805300a4332405785261502003c007146d01260038584807f001c5634033800e00fa017c2b30c9d00a6284864e80330ac43294015809e0122006c015021d001e24f854d0096127c2a68669000e125c0304007803200a40008007001a1c640f04019805200042218445018a00bc003c4970a7e001c1688349093e15340198018805f003421b8ab8805314842928747136a001c24f84a50a9a015c1b0802f00ca00a2006c00d092e150424f854d00b9006625284f507c6263c03287a8801b003400382d10692019a000c3bd0001003602d852300c601b40068019000e0b44252849714f60d34033401980d2018c02d849f003201b402c800d088a111c21083bd0a9a0564019806b14d60192036c443088a0634062400d80e601b402d84f70462003413f82a304fe06442a881a303f1003600382d1094a125c00681bf069a1022039c06d0322018c18c800705a20f1c4c0806680db016c02c801900da01a6034806280db016c031849f094a13d4222844708420ef42a6815907d200cc032806b8e9e1dec06a852680b7018c03480630a3e) (ReplayFast.packedGroup 4 0x4c3298643084e0b04327400b8032002c3224019857619a2005c0130006073c0fd83f50cbe102c1ca80070766002c142832b11d5002e009800303f60fd442c80050015001e003855f0006197a003c0070cd1005e006864a8027003401740118006002a006c0030016087c0018977000e197c329865d040e25c43228199001a00443018963009a09e2008c5e915fa1962006c29313be007a003c5e912b2003a001c003000e0ffc2f4800e800f26e44db8003087600e421c89c50ac6121417080091606096c138814a8007012c4dc8657000e1984006801107a6000c00d871b009e064c1de843d0246011c02d401180120fac4dc800d07a6001c33486570cc214141be82d700220ec409385eb072611c420c801b0bde1c6c32c80250c1e19944d586628023002421e89b9000e1984282843f0cae2c5c32184bb0cd20034091802b0ca6065c009800f00c20f34327833b007a04da007c0210cad003600689750cb90036006800907f61972006c0110cb9001e49c8017162e26dc1fd83ff097a14c40098657008201c427283cd00660d8c254833b064e181c0a189b314a2003c189802d02422ad421e800d138603240248487000e24aa00bc023136e0ffc32b89b707fe24e402080170032181c1b18a9b003a28bc028831713ce163a00ec019136e)) (q (ReplayFast.packedGroup 3 0x149407d866304b2292c11f81550cba14e400540038a9e0ef4001400b88c22cd2001c00308790006000805c8013000427940078002199a001c00301fe048c029803080070ef401840018006001c261800b0a820a4c006865b0c96000400a829d13b60964327801112e227140358644800719940018b2e800f005c001800708060022005c00b009a0042005c0030086000c51580070cba002c33480e7001a192c4f480030026190c1bf865f0a5a194c2f482c305821964322864f063e00641f580730bfe180c26c89630cc2261425e805680330034004864a8017000c003844f001619a41bf80030cbe102c1ed860312c6) (ReplayFast.packedGroup 1 0xc00289770001000e004803100060002002c65b0002153c1ca80050bd2003c32c802912e2191400386530582193c004843d138a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15623 : (runProg 6 (evenMask 217) (s15623,get4 s15623 0) p15623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h32 h64 h78 h79 h96 h104 h106 h111 h120 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u56 := (R (R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96) u120 120)
  have good : Claims4 f s15623 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6971,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1234 u96 96) u120 120),(R Z2395 u106 106),Z3739⟩,⟨⟨(R u4 Z346 4),(R Z7431 u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1473,Z2706,(R (R Z4876 u14 14) u78 78)⟩,⟨⟨(R u79 Z739 79),(R Z7800 u111 111),(R u79 Z739 79),(R u79 Z739 79)⟩,(R u4 Z1827 4),(R u57 (R u42 Z2952 42) 57),Z5691⟩,⟨(R u68 Z999 68),(R u121 Z2121 121),Z3382,(R Z6546 u104 104)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z7028 u111 111),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u10 Z1300 10),Z2454,Z3829⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z7510,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,Z1544,(R u117 Z2744 117),(R (R Z5235 u32 32) u96 96)⟩,⟨(R u79 Z791 79),(R u117 Z1900 117),(R (R (R Z3099 u122 122) u123 123) u128 128),Z5866⟩,⟨(R u117 Z1062 117),Z2217,Z3446,(R (R Z6662 u104 104) u111 111)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7242 u104 104),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1367,(R u57 (R u53 Z2518 53) 57),Z3885⟩,⟨⟨(R u79 Z531 79),(R Z7637 u104 104),(R u79 Z531 79),(R u79 Z531 79)⟩,(R u79 Z1598 79),(R u117 Z2786 117),(R (R Z5418 u32 32) u96 96)⟩,⟨Z897,Z1959,(R (R Z3206 u122 122) u128 128),Z6286⟩,⟨Z1117,Z2276,Z3548,(R Z6761 u111 111)⟩⟩,⟨⟨⟨Z281,(R Z7377 u104 104),Z281,Z281⟩,(R Z1419 u32 32),Z2639,(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z589 68),(R Z7673 u104 104),(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2846 117),(R (R Z5596 u32 32) u96 96)⟩,⟨(R Z964 u67 67),(R (R Z2024 u104 104) u111 111),(R u64 (R u56 Z3275 56) 64),Z6418⟩,⟨Z1161,Z2330,Z3647,(R Z6870 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6979 u111 111),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1248 57),(R (R Z2400 u78 78) u106 106),Z3756⟩,⟨⟨(R u4 Z353 4),(R Z7441 u111 111),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1481,(R Z2715 u120 120),(R (R Z4887 u14 14) u78 78)⟩,⟨⟨(R u79 Z748 79),(R Z7812 u111 111),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u4 Z1836 4),(R u57 Z3001 57),Z5723⟩,⟨(R u68 Z1008 68),(R u121 Z2128 121),Z3412,(R Z6606 u104 104)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7190,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1316,(R u64 Z2460 64),Z3837⟩,⟨⟨(R u65 Z428 65),Z7567,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2751 117),(R (R Z5241 u32 32) u96 96)⟩,⟨(R u65 Z840 65),(R u117 Z1911 117),(R u57 (R u53 Z3110 53) 57),(R Z6006 u104 104)⟩,⟨(R u117 Z1069 117),(R (R Z2238 u111 111) u123 123),Z3472,(R Z6690 u111 111)⟩⟩,⟨⟨⟨Z225,(R Z7279 u104 104),Z225,Z225⟩,Z1372,(R u121 (R u117 Z2551 117) 121),(R (R Z4777 u14 14) u78 78)⟩,⟨⟨(R Z543 u67 67),(R Z7654 u104 104),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u65 Z1689 65),Z2806,(R (R Z5442 u32 32) u96 96)⟩,⟨(R Z911 u66 66),(R Z1971 u104 104),(R u64 Z3221 64),Z6318⟩,⟨Z1125,(R Z2289 u106 106),Z3581,(R Z6787 u104 104)⟩⟩,⟨⟨⟨(R u79 Z309 79),Z7398,(R u79 Z309 79),(R u79 Z309 79)⟩,Z1429,(R Z2660 u123 123),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z7679 u111 111),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,Z1796,(R u64 (R u56 Z2876 56) 64),(R (R Z5632 u32 32) u96 96)⟩,⟨(R Z969 u67 67),(R (R Z2028 u104 104) u111 111),Z3337,Z6450⟩,⟨Z1176,(R Z2347 u111 111),Z3683,(R Z6878 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),Z2407,Z3782⟩,⟨⟨(R u68 Z371 68),(R Z7475 u104 104),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1499,(R u53 Z2735 53),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z7837 u104 104) u111 111),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,(R u68 Z1853 68),(R u57 Z3012 57),Z5733⟩,⟨(R u68 Z1015 68),(R u42 (R u10 Z2154 10) 42),Z3418,Z6622⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7221 u104 104),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1338 u74 74) u122 122),Z2472,Z3854⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),Z7574,(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,Z1568,(R u56 (R u53 Z2755 53) 56),Z5251⟩,⟨(R u65 Z854 65),Z1924,(R u121 (R u117 Z3136 117) 121),Z6070⟩,⟨Z1088,Z2242,Z3498,Z6716⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z7301 u104 104),(R Z251 u2 2),(R Z251 u2 2)⟩,(R Z1389 u123 123),Z2582,(R (R Z4802 u14 14) u78 78)⟩,⟨⟨(R u4 Z555 4),Z7663,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1712,(R u56 (R u53 Z2810 53) 56),(R (R Z5514 u32 32) u96 96)⟩,⟨(R Z916 u66 66),(R Z1976 u104 104),(R (R Z3261 u111 111) u128 128),Z6342⟩,⟨Z1131,(R Z2294 u106 106),Z3586,Z6825⟩⟩,⟨⟨⟨(R u79 Z327 79),(R Z7405 u104 104),(R u79 Z327 79),(R u79 Z327 79)⟩,(R Z1442 u96 96),Z2666,(R (R Z4850 u14 14) u78 78)⟩,⟨⟨(R u79 Z640 79),Z7710,(R u79 Z640 79),(R u79 Z640 79)⟩,Z1808,(R u56 Z2882 56),(R (R Z5637 u32 32) u96 96)⟩,⟨(R u4 Z978 4),(R u56 Z2038 56),Z3353,(R Z6471 u104 104)⟩,⟨Z1181,(R u42 Z2354 42),Z3713,(R Z6911 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z7017,(R u4 Z153 4),(R u4 Z153 4)⟩,(R u121 Z1279 121),Z2415,Z3801⟩,⟨⟨Z387,Z7494,Z387,Z387⟩,Z1509,(R u117 Z2739 117),(R (R Z5125 u32 32) u96 96)⟩,⟨(R (R Z780 u14 14) u15 15),(R u68 Z1864 68),(R u64 Z3069 64),Z5801⟩,⟨(R u53 Z1038 53),Z2196,Z3427,(R Z6654 u104 104)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z7232 u104 104),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1346,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3873⟩,⟨⟨(R Z517 u3 3),(R Z7599 u104 104),(R Z517 u3 3),(R Z517 u3 3)⟩,(R u79 Z1593 79),(R u53 Z2760 53),(R (R Z5340 u32 32) u96 96)⟩,⟨(R Z887 u2 2),Z1942,(R u64 Z3174 64),Z6202⟩,⟨Z1110,Z2267,Z3536,Z6752⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z7338,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1394,(R Z2608 u122 122),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z563 4),Z7668,(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R Z1760 u66 66) u106 106),(R u53 Z2822 53),(R (R Z5587 u32 32) u96 96)⟩,⟨Z948,Z1986,(R u64 Z3267 64),Z6370⟩,⟨Z1151,Z2316,Z3596,(R Z6863 u104 104)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z7426,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1469,(R u56 Z2677 56),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨(R u79 Z733 79),(R (R Z7756 u104 104) u111 111),(R u79 Z733 79),(R u79 Z733 79)⟩,(R Z1816 u67 67),(R u121 Z2944 121),(R (R Z5651 u32 32) u96 96)⟩,⟨(R u4 Z986 4),Z2083,Z3372,Z6514⟩,⟨(R Z1229 u96 96),Z2376,Z3733,Z6934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6975,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1235,(R (R Z2396 u78 78) u106 106),Z3741⟩,⟨⟨(R u4 Z347 4),Z7432,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1474,Z2707,(R (R Z4881 u14 14) u78 78)⟩,⟨⟨(R u79 Z742 79),Z7801,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u4 Z1828 4),(R u57 Z2953 57),Z5696⟩,⟨(R u68 Z1002 68),(R u121 Z2123 121),Z3384,Z6570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z7176,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u10 Z1302 10),Z2456,Z3830⟩,⟨⟨(R u1 Z398 1),(R Z7516 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2745 117),(R (R Z5236 u32 32) u96 96)⟩,⟨(R u79 Z793 79),(R u117 Z1903 117),(R (R (R Z3100 u122 122) u123 123) u128 128),Z5974⟩,⟨(R u117 Z1064 117),Z2219,Z3469,(R Z6666 u104 104)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7251 u104 104),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1368,(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u79 Z532 79),Z7639,(R u79 Z532 79),(R u79 Z532 79)⟩,(R u79 Z1599 79),(R u117 Z2787 117),(R (R Z5431 u32 32) u96 96)⟩,⟨Z899,Z1967,(R (R Z3207 u122 122) u128 128),Z6294⟩,⟨Z1119,Z2278,Z3550,(R Z6773 u104 104)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R Z7383 u104 104),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R Z1420 u32 32),Z2645,(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z590 68),(R Z7674 u104 104),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1765,(R u117 Z2847 117),(R (R Z5599 u32 32) u96 96)⟩,⟨(R Z966 u67 67),(R (R Z2025 u104 104) u111 111),(R u64 Z3276 64),(R Z6426 u104 104)⟩,⟨Z1163,(R Z2342 u111 111),Z3671,(R (R Z6871 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6980,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1265 121),Z2402,Z3763⟩,⟨⟨(R u68 Z361 68),(R Z7462 u104 104),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1485,Z2716,(R (R Z4888 u14 14) u78 78)⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z7818 u104 104),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,(R u4 Z1837 4),(R u57 Z3003 57),Z5724⟩,⟨(R u68 Z1010 68),(R Z2131 u106 106),Z3413,Z6610⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7191,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1319,(R u64 Z2462 64),Z3839⟩,⟨⟨(R u65 Z430 65),Z7570,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1553,(R u117 Z2752 117),(R (R Z5245 u32 32) u96 96)⟩,⟨(R u65 Z843 65),(R u117 Z1913 117),(R u57 (R u53 Z3116 53) 57),Z6010⟩,⟨Z1076,(R Z2239 u123 123),Z3473,Z6694⟩⟩,⟨⟨⟨Z228,(R (R Z7280 u104 104) u111 111),Z228,Z228⟩,Z1373,Z2560,(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z7655,(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,(R u65 Z1694 65),(R u56 (R u53 Z2807 53) 56),Z5457⟩,⟨(R Z913 u66 66),(R Z1972 u104 104),Z3237,(R Z6326 u104 104)⟩,⟨Z1126,(R Z2290 u106 106),Z3582,Z6821⟩⟩,⟨⟨⟨(R u79 Z315 79),Z7399,(R u79 Z315 79),(R u79 Z315 79)⟩,Z1430,(R Z2661 u123 123),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨(R u79 Z637 79),(R Z7682 u111 111),(R u79 Z637 79),(R u79 Z637 79)⟩,Z1802,(R u64 (R u56 Z2877 56) 64),(R (R Z5633 u32 32) u96 96)⟩,⟨Z970,(R Z2029 u111 111),Z3341,Z6462⟩,⟨Z1178,Z2348,Z3696,Z6905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7010 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1274 121),Z2409,Z3784⟩,⟨⟨(R u68 Z372 68),(R (R Z7476 u104 104) u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1500,(R u53 Z2736 53),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z7838 u104 104),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R u68 Z1854 68),(R u57 Z3013 57),Z5737⟩,⟨(R u68 Z1016 68),(R u42 Z2157 42),Z3422,(R Z6630 u104 104)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7227,(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1339 u74 74) u122 122),(R u64 Z2473 64),Z3861⟩,⟨⟨Z493,Z7576,Z493,Z493⟩,Z1571,(R u56 (R u53 Z2756 53) 56),Z5261⟩,⟨Z859,Z1935,(R u121 (R u117 Z3142 117) 121),(R Z6078 u104 104)⟩,⟨Z1090,(R u42 Z2243 42),Z3501,Z6723⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z7332,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,(R Z1390 u123 123),Z2585,(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R Z7664 u111 111),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,Z1724,(R u53 Z2817 53),(R (R Z5519 u32 32) u96 96)⟩,⟨Z922,Z1977,(R (R Z3263 u111 111) u123 123),Z6350⟩,⟨Z1135,Z2295,Z3589,(R Z6826 u111 111)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z7411,(R Z330 u67 67),(R Z330 u67 67)⟩,(R Z1443 u96 96),(R u56 Z2667 56),(R (R Z4851 u14 14) u78 78)⟩,⟨⟨(R u79 Z641 79),(R Z7719 u104 104),(R u79 Z641 79),(R u79 Z641 79)⟩,(R Z1813 u67 67),(R u57 Z2929 57),(R (R Z5638 u32 32) u96 96)⟩,⟨(R u4 Z980 4),(R u56 Z2042 56),Z3355,Z6486⟩,⟨Z1182,(R u42 Z2359 42),Z3719,Z6912⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R Z7022 u104 104),(R u4 Z155 4),(R u4 Z155 4)⟩,(R u121 Z1280 121),Z2418,Z3806⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z7498 u111 111),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1531,(R u117 Z2740 117),Z5136⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R u53 Z1874 53),(R u64 Z3070 64),Z5821⟩,⟨(R u117 Z1053 117),Z2198,Z3428,(R Z6657 u104 104)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7234,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1349,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3875⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z7619 u104 104),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,Z1594,(R u53 Z2763 53),(R (R Z5341 u32 32) u96 96)⟩,⟨(R Z888 u2 2),Z1945,Z3183,Z6226⟩,⟨Z1113,Z2273,Z3540,Z6757⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z7341,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1398,(R Z2610 u122 122),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z564 4),Z7669,(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1761 u66 66),(R u117 Z2843 117),(R (R Z5589 u32 32) u96 96)⟩,⟨Z954,Z1992,(R u64 (R u56 Z3269 56) 64),(R Z6378 u104 104)⟩,⟨Z1153,Z2318,Z3613,Z6864⟩⟩,⟨⟨⟨(R u4 Z340 4),Z7427,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1470,Z2680,(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R u79 Z734 79),(R Z7770 u104 104),(R u79 Z734 79),(R u79 Z734 79)⟩,Z1818,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z5652 u32 32) u96 96)⟩,⟨(R u4 Z987 4),(R u57 (R u42 Z2086 42) 57),Z3373,(R Z6522 u111 111)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2377,Z3735,Z6935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6976 u104 104),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u57 Z1239 57),(R (R Z2397 u78 78) u106 106),Z3750⟩,⟨⟨(R u4 Z351 4),Z7437,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1476,(R Z2713 u120 120),(R (R Z4882 u14 14) u78 78)⟩,⟨⟨(R u79 Z743 79),(R (R Z7805 u104 104) u111 111),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u4 Z1831 4),(R u57 (R u42 Z2954 42) 57),Z5717⟩,⟨(R u68 Z1004 68),(R u121 Z2125 121),Z3385,(R Z6578 u104 104)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7180,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u10 Z1305 10),Z2458,Z3833⟩,⟨⟨(R u65 Z424 65),(R Z7553 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2747 117),(R (R Z5239 u32 32) u96 96)⟩,⟨(R (R Z810 u78 78) u96 96),(R u117 Z1905 117),(R (R (R Z3101 u122 122) u123 123) u128 128),Z5978⟩,⟨(R u117 Z1065 117),Z2224,Z3470,(R Z6678 u111 111)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7266 u104 104),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1369,(R u121 (R u117 Z2544 117) 121),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z535,(R Z7640 u111 111),Z535,Z535⟩,(R Z1601 u96 96),(R u117 Z2788 117),(R (R Z5432 u32 32) u96 96)⟩,⟨Z901,Z1968,(R Z3208 u128 128),Z6302⟩,⟨Z1122,Z2285,Z3575,Z6781⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z7385 u104 104) u111 111),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,Z1422,Z2646,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z592 68),(R (R Z7675 u104 104) u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1782,(R u117 Z2848 117),(R (R Z5603 u32 32) u96 96)⟩,⟨(R Z967 u67 67),(R Z2026 u104 104),(R u64 (R u56 Z3278 56) 64),Z6430⟩,⟨Z1164,(R Z2344 u111 111),Z3675,(R Z6872 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6986 u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1268 121),Z2403,Z3775⟩,⟨⟨(R u68 Z365 68),(R Z7468 u104 104),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1495,(R Z2717 u120 120),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z7821 u104 104),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,(R u4 Z1838 4),(R u57 Z3010 57),Z5725⟩,⟨(R u68 Z1012 68),(R u42 (R u10 Z2149 10) 42),Z3415,Z6614⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z7196 u104 104),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1325,(R u64 Z2464 64),Z3840⟩,⟨⟨(R u65 Z431 65),(R Z7572 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1564,Z2753,(R (R Z5246 u32 32) u96 96)⟩,⟨(R u65 Z845 65),(R u117 Z1914 117),(R u57 (R u53 Z3122 53) 57),Z6022⟩,⟨Z1079,(R (R Z2240 u111 111) u123 123),Z3489,(R Z6702 u111 111)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z7281 u104 104),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1375,Z2576,(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R u4 Z551 4),Z7658,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u65 Z1700 65),(R u56 (R u53 Z2808 53) 56),(R (R Z5509 u32 32) u96 96)⟩,⟨(R Z914 u66 66),(R Z1973 u104 104),(R (R (R Z3258 u111 111) u123 123) u128 128),Z6330⟩,⟨Z1127,(R Z2291 u106 106),Z3583,Z6822⟩⟩,⟨⟨⟨(R u79 Z316 79),Z7400,(R u79 Z316 79),(R u79 Z316 79)⟩,Z1435,(R Z2663 u123 123),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R u79 Z638 79),Z7683,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1803,(R u56 Z2878 56),(R (R Z5635 u32 32) u96 96)⟩,⟨(R u4 Z973 4),Z2032,Z3351,(R Z6469 u104 104)⟩,⟨Z1179,(R u42 Z2349 42),Z3710,Z6909⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z7011,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u121 Z1276 121),Z2412,Z3789⟩,⟨⟨(R u68 Z377 68),(R Z7477 u104 104),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1505,(R u117 Z2737 117),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z7840 u104 104) u111 111),Z758,Z758⟩,(R u68 Z1859 68),(R u57 Z3014 57),Z5789⟩,⟨(R u53 Z1027 53),Z2189,Z3424,Z6634⟩⟩,⟨⟨⟨(R u1 Z181 1),Z7229,(R u1 Z181 1),(R u1 Z181 1)⟩,(R (R Z1340 u74 74) u122 122),(R u64 Z2474 64),Z3866⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z7582 u104 104),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u79 Z1591 79),(R u56 (R u53 Z2757 53) 56),Z5263⟩,⟨Z864,Z1937,(R u121 (R u117 Z3148 117) 121),Z6094⟩,⟨Z1098,(R u42 Z2245 42),Z3503,(R Z6725 u104 104)⟩⟩,⟨⟨⟨Z264,Z7334,Z264,Z264⟩,(R Z1391 u123 123),Z2602,(R (R Z4819 u14 14) u78 78)⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z7665,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,(R u42 Z1726 42),(R u53 Z2818 53),(R (R Z5520 u32 32) u96 96)⟩,⟨Z935,Z1982,(R u64 Z3265 64),Z6354⟩,⟨Z1137,Z2299,Z3593,Z6827⟩⟩,⟨⟨⟨Z334,(R Z7417 u104 104),Z334,Z334⟩,(R Z1445 u96 96),Z2668,(R (R Z4852 u14 14) u78 78)⟩,⟨⟨(R Z650 u78 78),(R (R Z7720 u104 104) u111 111),(R Z650 u78 78),(R Z650 u78 78)⟩,(R Z1814 u67 67),(R u121 Z2942 121),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u4 Z982 4),(R u56 Z2044 56),Z3357,Z6502⟩,⟨(R u56 Z1186 56),(R u42 Z2360 42),Z3725,Z6925⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R Z7023 u104 104),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1282,(R Z2425 u15 15),Z3808⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z7506 u104 104),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1533,(R u117 Z2741 117),(R (R Z5209 u32 32) u96 96)⟩,⟨(R (R Z783 u15 15) u32 32),(R u53 Z1879 53),(R u64 Z3071 64),Z5838⟩,⟨(R u117 Z1056 117),Z2207,Z3441,(R Z6659 u104 104)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7235 u111 111),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1358,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3881⟩,⟨⟨(R u79 Z525 79),(R (R Z7620 u104 104) u111 111),(R u79 Z525 79),(R u79 Z525 79)⟩,(R u79 Z1595 79),(R u117 Z2784 117),(R (R Z5345 u32 32) u96 96)⟩,⟨(R Z890 u2 2),Z1948,Z3204,Z6262⟩,⟨Z1114,Z2274,Z3546,(R Z6758 u104 104)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z7370,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R Z1415 u32 32),(R Z2611 u122 122),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z580 68),(R Z7670 u111 111),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2844 117),(R (R Z5591 u32 32) u96 96)⟩,⟨Z958,Z1995,(R u64 Z3270 64),Z6382⟩,⟨Z1157,Z2320,Z3620,(R Z6866 u111 111)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z7428 u104 104),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1471,Z2694,(R (R Z4868 u14 14) u78 78)⟩,⟨⟨(R u79 Z736 79),(R Z7776 u104 104),(R u79 Z736 79),(R u79 Z736 79)⟩,(R u4 Z1822 4),(R u57 Z2948 57),Z5680⟩,⟨(R u4 Z989 4),(R u57 (R u42 Z2089 42) 57),Z3375,Z6526⟩,⟨(R (R Z1232 u96 96) u120 120),Z2382,Z3737,(R Z6940 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6978,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1242 57),(R (R Z2399 u78 78) u106 106),Z3754⟩,⟨⟨(R u4 Z352 4),(R Z7438 u104 104),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1479,(R Z2714 u120 120),(R (R Z4883 u14 14) u78 78)⟩,⟨⟨(R u79 Z745 79),(R Z7806 u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u4 Z1834 4),(R u57 Z2955 57),Z5718⟩,⟨(R u68 Z1006 68),(R u121 Z2126 121),Z3386,Z6602⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7182 u104 104),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1315,Z2459,Z3835⟩,⟨⟨(R u65 Z427 65),(R (R Z7554 u104 104) u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2748 117),(R (R Z5240 u32 32) u96 96)⟩,⟨(R u1 Z814 1),(R u117 Z1909 117),(R (R Z3103 u123 123) u128 128),Z5998⟩,⟨(R u117 Z1067 117),(R (R Z2236 u111 111) u123 123),Z3471,Z6682⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7278 u104 104),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1370,(R u121 (R u117 Z2550 117) 121),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R u79 Z538 79),Z7641,(R u79 Z538 79),(R u79 Z538 79)⟩,Z1659,(R u117 Z2789 117),(R (R Z5436 u32 32) u96 96)⟩,⟨Z908,Z1970,Z3211,Z6306⟩,⟨Z1124,Z2287,Z3579,Z6782⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),(R Z7386 u104 104),(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,Z1424,Z2649,(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z599,(R Z7676 u104 104),Z599,Z599⟩,(R Z1787 u3 3),(R Z2857 u120 120),(R (R Z5606 u32 32) u96 96)⟩,⟨(R Z968 u67 67),(R (R Z2027 u104 104) u111 111),(R u64 (R u56 Z3281 56) 64),Z6442⟩,⟨Z1175,(R Z2345 u111 111),Z3677,(R Z6875 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7003 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1270 121),Z2404,Z3780⟩,⟨⟨(R u68 Z366 68),(R Z7474 u104 104),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1498,(R Z2718 u120 120),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z7834 u104 104) u111 111),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,(R u68 Z1848 68),(R u57 Z3011 57),Z5730⟩,⟨(R u68 Z1013 68),(R u42 (R u10 Z2151 10) 42),Z3417,(R Z6618 u111 111)⟩⟩,⟨⟨⟨Z175,Z7202,Z175,Z175⟩,(R (R Z1337 u74 74) u122 122),(R u64 Z2471 64),Z3841⟩,⟨⟨(R Z436 u74 74),Z7573,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1566,(R u56 (R u53 Z2754 53) 56),Z5247⟩,⟨(R u65 Z851 65),(R u117 Z1917 117),(R u57 (R u53 Z3123 53) 57),Z6046⟩,⟨Z1081,(R (R Z2241 u111 111) u123 123),Z3493,Z6714⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z7295,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1381,Z2581,(R (R (R (R Z4800 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z554 4),(R Z7661 u104 104),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1706,(R u56 (R u53 Z2809 53) 56),(R (R Z5510 u32 32) u96 96)⟩,⟨(R Z915 u66 66),(R Z1974 u104 104),(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z6338 u111 111)⟩,⟨Z1129,(R Z2292 u106 106),Z3585,(R Z6823 u104 104)⟩⟩,⟨⟨⟨Z323,Z7404,Z323,Z323⟩,(R Z1441 u96 96),(R Z2665 u123 123),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨(R u79 Z639 79),(R Z7685 u111 111),(R u79 Z639 79),(R u79 Z639 79)⟩,Z1805,(R u64 (R u56 Z2879 56) 64),(R (R Z5636 u32 32) u96 96)⟩,⟨(R u4 Z976 4),(R u56 Z2033 56),Z3352,(R Z6470 u104 104)⟩,⟨Z1180,(R u42 Z2353 42),Z3712,Z6910⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R Z7013 u111 111),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u121 Z1277 121),Z2413,Z3792⟩,⟨⟨(R Z384 u104 104),(R Z7480 u111 111),(R Z384 u104 104),(R Z384 u104 104)⟩,Z1507,(R u117 Z2738 117),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7849 u111 111),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,(R u68 Z1860 68),Z3052,Z5794⟩,⟨(R u53 Z1032 53),Z2194,Z3425,Z6646⟩⟩,⟨⟨⟨(R u1 Z182 1),Z7230,(R u1 Z182 1),(R u1 Z182 1)⟩,Z1341,Z2493,Z3868⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z7586,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,Z1592,(R u53 Z2759 53),(R (R Z5327 u32 32) u96 96)⟩,⟨(R Z885 u2 2),Z1939,(R u121 (R u117 Z3149 117) 121),Z6178⟩,⟨Z1104,(R u42 Z2254 42),Z3527,Z6726⟩⟩,⟨⟨⟨Z270,(R Z7337 u104 104),Z270,Z270⟩,(R Z1393 u123 123),(R Z2607 u122 122),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R Z7667 u104 104),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,(R u42 Z1729 42),(R u53 Z2819 53),Z5535⟩,⟨(R Z938 u3 3),Z1984,(R u64 (R u56 Z3266 56) 64),Z6358⟩,⟨Z1146,Z2310,Z3594,(R Z6860 u111 111)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7423,(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1446 u96 96),(R u56 Z2671 56),(R (R Z4853 u14 14) u78 78)⟩,⟨⟨(R u79 Z732 79),Z7728,(R u79 Z732 79),(R u79 Z732 79)⟩,(R Z1815 u67 67),(R u121 Z2943 121),(R (R Z5650 u32 32) u96 96)⟩,⟨(R u4 Z984 4),Z2052,Z3359,(R Z6510 u104 104)⟩,⟨(R Z1203 u32 32),(R u42 Z2365 42),Z3726,(R Z6926 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z7025 u104 104),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1288,(R Z2426 u15 15),Z3823⟩,⟨⟨(R u10 (R u1 Z395 1) 10),Z7508,(R u10 (R u1 Z395 1) 10),(R u10 (R u1 Z395 1) 10)⟩,Z1535,(R u117 Z2742 117),(R (R Z5222 u32 32) u96 96)⟩,⟨(R (R Z784 u14 14) u32 32),(R u53 Z1885 53),Z3098,Z5860⟩,⟨(R u117 Z1059 117),Z2210,Z3445,(R (R Z6661 u104 104) u111 111)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7236,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1363,(R u57 (R u53 Z2512 53) 57),Z3882⟩,⟨⟨(R u79 Z526 79),Z7636,(R u79 Z526 79),(R u79 Z526 79)⟩,(R u79 Z1596 79),(R u117 Z2785 117),(R (R Z5346 u32 32) u96 96)⟩,⟨Z895,Z1955,(R (R Z3205 u122 122) u128 128),(R Z6270 u104 104)⟩,⟨Z1116,Z2275,Z3547,Z6759⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z7374 u111 111),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1418,Z2635,(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z581 68),Z7671,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2845 117),(R (R Z5593 u32 32) u96 96)⟩,⟨Z961,Z1998,(R u64 (R u56 Z3272 56) 64),Z6394⟩,⟨Z1160,Z2328,Z3642,(R Z6869 u104 104)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z7430,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1472,Z2701,(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u79 Z737 79),(R Z7797 u104 104),(R u79 Z737 79),(R u79 Z737 79)⟩,(R u4 Z1825 4),(R u57 (R u42 Z2949 42) 57),Z5685⟩,⟨(R u4 Z990 4),(R u57 Z2095 57),Z3376,Z6538⟩,⟨(R (R Z1233 u96 96) u120 120),Z2388,Z3738,(R Z6965 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15623 ok15623)
