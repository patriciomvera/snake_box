import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s11650 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12618104419557713788950) (lf 3506557) (lf 138546921832534)) (node (lf 1237139) (lf 1958091) (lf 11543429164) (lf 7231916400593078714404)) (node (lf 90673421238059478307651596) (lf 7852433461) (lf 6040485940) (lf 90673421238059478307651596)) (node (lf 1564735) (lf 3522845) (lf 1032270) (lf 1564735))) (node (node (lf 1237127) (lf 2105561) (lf 425989) (lf 124809334964250)) (node (lf 33537051025421) (lf 7584211023) (lf 11677646894) (lf 33537051025421)) (node (lf 132503030849709) (lf 13872496543863466033208) (lf 12482986042) (lf 132503030849709)) (node (lf 56630687948871) (lf 3547567) (lf 15435874394) (lf 56630687948871))) (node (node (lf 1812045835) (lf 57731273252903) (lf 1089636) (lf 140752723837016)) (node (lf 11745435815) (lf 1153054011731804368) (lf 95663283666990) (lf 11745435815)) (node (lf 1107989974287270054) (lf 1711436586065690684) (lf 1135009369000886330) (lf 1107989974287270054)) (node (lf 6107521091) (lf 3391835) (lf 1080976068271784012) (lf 6107521091))) (node (node (lf 2214731789) (lf 1117024664621465768) (lf 704540) (lf 882795696850763812)) (node (lf 3959791659) (lf 2007267) (lf 102263037575220) (lf 3959791659)) (node (lf 9224227824150620029082) (lf 17249050865) (lf 1116994970625966138) (lf 9224227824150620029082)) (node (lf 12322920480632667160590) (lf 3539307) (lf 136347495612500) (lf 12322920480632667160590)))) (node (node (node (lf 7158066364012550996100) (lf 48934106603545) (lf 3441023) (lf 1117019159881777254)) (node (lf 3825475609) (lf 1126030763894587562) (lf 131952938975276) (lf 3825475609)) (node (lf 846773498580123812) (lf 8121147495) (lf 8456421428) (lf 846773498580123812)) (node (lf 1564859) (lf 3457325) (lf 15435874388) (lf 1564859))) (node (node (lf 1253511) (lf 14832836817) (lf 8926216244) (lf 140752723378208)) (node (lf 1564833) (lf 8523735119) (lf 131953073193006) (lf 1564833)) (node (lf 1080961229026295952) (lf 9445854497302006923448) (lf 138550948364346) (lf 1080961229026295952)) (node (lf 7047028807) (lf 3457357) (lf 1032282) (lf 7047028807))) (node (node (lf 13624254603) (lf 9076870068535266394278) (lf 16644087928) (lf 972858892768444428)) (node (lf 7046897705) (lf 974965) (lf 95665968037934) (lf 7046897705)) (node (lf 1107989973884518550) (lf 139104664395965) (lf 102263037788218) (lf 1107989973884518550)) (node (lf 1679437) (lf 3539291) (lf 6040485966) (lf 1679437))) (node (node (lf 14026940557) (lf 1117024664621220008) (lf 16107044892) (lf 140749300727856)) (node (lf 12550774955) (lf 1859763) (lf 704564) (lf 12550774955)) (node (lf 33539064504349) (lf 3449251) (lf 13690945612) (lf 33539064504349)) (node (lf 62127843434513) (lf 3359091) (lf 131949851967572) (lf 62127843434513)))) (node (node (node (lf 1155205) (lf 1558312547386998810) (lf 1089564) (lf 124806382125104)) (node (lf 14563877013) (lf 7584194605) (lf 94566456410156) (lf 14563877013)) (node (lf 34637770711055) (lf 7986798679) (lf 136347495645236) (lf 34637770711055)) (node (lf 14161584323) (lf 3359035) (lf 737366) (lf 14161584323))) (node (node (lf 1646725) (lf 827491) (lf 102259816349701) (lf 140752723509296)) (node (lf 1318945) (lf 16175194287) (lf 918829987267182638) (lf 1318945)) (node (lf 3557187619) (lf 1007707) (lf 918836584605384762) (lf 3557187619)) (node (lf 15638012101) (lf 3424597) (lf 1032292) (lf 15638012101))) (node (node (lf 774698310208405636) (lf 66527500755045) (lf 126452763508814) (lf 990888684440387596)) (node (lf 15637749927) (lf 974947) (lf 1135002771931217966) (lf 15637749927)) (node (lf 94905178124558541550665770) (lf 1139548161054572732) (lf 1116994970223034426) (lf 94905178124558541550665770)) (node (lf 12249124496039062568972) (lf 3391845) (lf 136347495612494) (lf 12249124496039062568972))) (node (node (lf 12013707411) (lf 892971) (lf 131948912345116) (lf 140751448211536)) (node (lf 1417261) (lf 8121131109) (lf 16643981364) (lf 1417261)) (node (lf 68723570860061) (lf 3293449) (lf 13691240524) (lf 68723570860061)) (node (lf 6107619411) (lf 3424633) (lf 138546787336278) (lf 6107619411)))) (node (node (node (lf 122887) (lf 1810649) (lf 11678031918) (lf 14765162595)) (node (lf 50031738724379) (lf 8389501005) (lf 837765193437495342) (lf 50031738724379)) (node (lf 1450033) (lf 66528440164409) (lf 136347898544180) (lf 1450033)) (node (lf 55531042086981) (lf 3506491) (lf 16643981398) (lf 55531042086981))) (node (node (lf 1384601) (lf 1859747) (lf 1089620) (lf 124809335324742)) (node (lf 774711505958748292) (lf 62129722695761) (lf 95663283617838) (lf 774711505958748292)) (node (lf 12550824083) (lf 2072701) (lf 102260621819962) (lf 12550824083)) (node (lf 1663051) (lf 3359063) (lf 138554572243056) (lf 1663051))) (node (node (lf 918828891648401540) (lf 136905372803303) (lf 426012) (lf 120957017686048)) (node (lf 15637815465) (lf 811059) (lf 8855473078959908634670) (lf 15637815465)) (node (lf 94905178124557991190806554) (lf 1720444884832075838) (lf 1080966172667232314) (lf 94905178124557991190806554)) (node (lf 990904631520952460) (lf 3457383) (lf 8456454222) (lf 990904631520952460))) (node (node (lf 10000416900) (lf 811051) (lf 94566456131628) (lf 1153018271965249562)) (node (lf 26941055082509) (lf 8389566549) (lf 5637783604) (lf 26941055082509)) (node (lf 139100906021037) (lf 3293463) (lf 819278) (lf 139100906021037)) (node (lf 1531287650886656082) (lf 3391869) (lf 1117019159478976598) (lf 1531287650886656082))))) (node (node (node (node (lf 1204359) (lf 12618104419007622332438) (lf 3359103) (lf 8456536154)) (node (lf 2214797335) (lf 1958059) (lf 11543461932) (lf 1153018272636338212)) (node (lf 90673421238057828838834188) (lf 16980582645) (lf 6711574580) (lf 90673421238057828838834188)) (node (lf 69823216705583) (lf 3211553) (lf 704596) (lf 69823216705583))) (node (node (lf 1368199) (lf 2105553) (lf 1089588) (lf 140752723329050)) (node (lf 1279055281468424204) (lf 7584210991) (lf 11677679662) (lf 1279055281468424204)) (node (lf 797232803100295312) (lf 9445854497302812360920) (lf 126456320278586) (lf 797232803100295312)) (node (lf 98531217785703672605851654) (lf 3342663) (lf 16107044954) (lf 98531217785703672605851654))) (node (node (lf 9597722763) (lf 108203214782563847118798918) (lf 15436128358) (lf 127558584336488)) (node (lf 15503581351) (lf 1153054011731804336) (lf 95663552102446) (lf 15503581351)) (node (lf 1107989974287270038) (lf 14020088513050675347516) (lf 102263037739066) (lf 1107989974287270038)) (node (lf 6107521035) (lf 3440987) (lf 112158642389068) (lf 6107521035))) (node (node (lf 3288604689) (lf 1080992019110232232) (lf 737308) (lf 120957286121508)) (node (lf 3959808043) (lf 2007219) (lf 13690830900) (lf 3959808043)) (node (lf 9224227823600260169882) (lf 17249018097) (lf 13690847308) (lf 9224227823600260169882)) (node (lf 1712209) (lf 3408241) (lf 8456421460) (lf 1712209)))) (node (node (node (lf 106501) (lf 136354006106264) (lf 3473791) (lf 124809334849548)) (node (lf 5973155865) (lf 7584194661) (lf 136350985551916) (lf 5973155865)) (node (lf 792728653582860428) (lf 8121147479) (lf 6711623732) (lf 792728653582860428)) (node (lf 12819325103) (lf 3309873) (lf 16107044948) (lf 12819325103))) (node (node (lf 1187973) (lf 17248788697) (lf 126452763508788) (lf 120957285720100)) (node (lf 1269911) (lf 8523735087) (lf 136351119769646) (lf 1269911)) (node (lf 1080961228892078224) (lf 9445854496202495295672) (lf 12483280954) (lf 1080961228892078224)) (node (lf 5973286981) (lf 3490125) (lf 15435874404) (lf 5973286981))) (node (node (lf 1155085) (lf 9076870067985174806694) (lf 16912523388) (lf 120956212314124)) (node (lf 11342766245) (lf 958563) (lf 95664223240238) (lf 11342766245)) (node (lf 1515577) (lf 1153060609606975708) (lf 102260621885498) (lf 1515577)) (node (lf 42336231399437) (lf 3318163) (lf 8456405070) (lf 42336231399437))) (node (node (lf 14027202705) (lf 909421) (lf 16643981340) (lf 120959433605188)) (node (lf 12550791339) (lf 9224480056518695862450) (lf 737332) (lf 12550791339)) (node (lf 68723570860085) (lf 3514795) (lf 126457528238156) (lf 68723570860085)) (node (lf 16174948557) (lf 3424627) (lf 136347898544212) (lf 16174948557)))) (node (node (node (lf 1220741) (lf 12765696388194831515674) (lf 11543814188) (lf 124807724302404)) (node (lf 14564139161) (lf 8389501029) (lf 1116987274044571692) (lf 14564139161)) (node (lf 8781505959783715651750) (lf 16712130791) (lf 8456454196) (lf 8781505959783715651750)) (node (lf 13624729795) (lf 3391803) (lf 819286) (lf 13624729795))) (node (node (lf 1253521) (lf 843875) (lf 102259816349703) (lf 124809335210040)) (node (lf 1297054836503805968) (lf 16040911023) (lf 918829987535618094) (lf 1297054836503805968)) (node (lf 3557187603) (lf 1007675) (lf 918836587021303866) (lf 3557187603)) (node (lf 14564335817) (lf 3473749) (lf 131956831289446) (lf 14564335817))) (node (node (lf 918813498284261508) (lf 66528037642343) (lf 8456404997) (lf 1153018271025725452)) (node (lf 11879653541) (lf 974931) (lf 95665968070702) (lf 11879653541)) (node (lf 94905178124558541550665754) (lf 1720444884832141422) (lf 1135009369000951866) (lf 94905178124558541550665754)) (node (lf 114912724082829) (lf 3424613) (lf 8456421454) (lf 114912724082829))) (node (node (lf 14161191059) (lf 909387) (lf 1080990361923141660) (lf 127558113984616)) (node (lf 26941055131685) (lf 8121131093) (lf 1032244) (lf 26941055131685)) (node (lf 33538661785629) (lf 3195149) (lf 688206) (lf 33538661785629)) (node (lf 14161559698) (lf 3449251) (lf 8456454230) (lf 14161559698)))) (node (node (node (lf 188423) (lf 1810641) (lf 11677319175) (lf 15235514516)) (node (lf 12550627475) (lf 8389500973) (lf 112161863598126) (lf 12550627475)) (node (lf 62125695688749) (lf 66527500640313) (lf 12482887738) (lf 62125695688749)) (node (lf 109964384813188) (lf 3522875) (lf 16912449622) (lf 109964384813188))) (node (node (lf 1646745) (lf 107598678076773038304280644) (lf 1106004) (lf 140752723689542)) (node (lf 92370051022980) (lf 62129454063665) (lf 95663552053294) (lf 92370051022980)) (node (lf 31339638579237) (lf 1711436586065756268) (lf 102261292908602) (lf 31339638579237)) (node (lf 5302231115) (lf 3424599) (lf 16107159664) (lf 5302231115))) (node (node (lf 1171471) (lf 136905372803273) (lf 13690830876) (lf 140748226986016)) (node (lf 15637881001) (lf 679987) (lf 1035923580263383086) (lf 15637881001)) (node (lf 105016045559963) (lf 14093884496544902529086) (lf 1116994970223067194) (lf 105016045559963)) (node (lf 990906280989720716) (lf 3359083) (lf 1135039055815114830) (lf 990906280989720716))) (node (node (lf 10201768068) (lf 614443) (lf 112161729380396) (lf 990888685782564896)) (node (lf 33538393350157) (lf 8389566517) (lf 5772001332) (lf 33538393350157)) (node (lf 12685099180) (lf 3326231) (lf 16107044942) (lf 12685099180)) (node (lf 1531287650685304900) (lf 3416479) (lf 126452293746774) (lf 1531287650685304900))))) (node (node (node (node (lf 1204363) (lf 1777753) (lf 3383707) (lf 126452293746778)) (node (lf 3825410071) (lf 1859755) (lf 11543543852) (lf 1153029267752779812)) (node (lf 103915728511117) (lf 2023543) (lf 8456405044) (lf 103915728511117)) (node (lf 174826577149998) (lf 3375405) (lf 737364) (lf 174826577149998))) (node (node (lf 1630343) (lf 1712289) (lf 8926117940) (lf 1022435873407041568)) (node (lf 1279055281669775372) (lf 8523735143) (lf 11677761582) (lf 1279055281669775372)) (node (lf 1080961229026328744) (lf 9445854497302812360888) (lf 131953878499386) (lf 1080961229026328744)) (node (lf 109964519030918) (lf 3375437) (lf 16643981402) (lf 109964519030918))) (node (node (lf 10403029131) (lf 108203214782563297027211302) (lf 16107217008) (lf 140753059471464)) (node (lf 1384489) (lf 1153054011731607728) (lf 95665968021550) (lf 1384489)) (node (lf 1107986675349635222) (lf 141304224719037) (lf 102260353433658) (lf 1107986675349635222)) (node (lf 13758980291) (lf 3473755) (lf 112158642487372) (lf 13758980291))) (node (node (lf 9731956877) (lf 1117020816129196200) (lf 819228) (lf 140748495421476)) (node (lf 3959775243) (lf 2023651) (lf 639028) (lf 3959775243)) (node (lf 1548349) (lf 3195139) (lf 13690896460) (lf 1548349)) (node (lf 62127843434573) (lf 3457393) (lf 8456454228) (lf 62127843434573)))) (node (node (node (lf 303109) (lf 1558312547387064394) (lf 3506559) (lf 140752723214348)) (node (lf 10805780629) (lf 8389533805) (lf 11543756844) (lf 10805780629)) (node (lf 846771849111306380) (lf 8523800679) (lf 126450683035700) (lf 846771849111306380)) (node (lf 1564847) (lf 3375413) (lf 16643981396) (lf 1564847))) (node (node (lf 1253509) (lf 17248755921) (lf 8456142853) (lf 124809335062566)) (node (lf 1564823) (lf 7449731119) (lf 138550143057966) (lf 1564823)) (node (lf 1466419) (lf 1024123) (lf 918836583800078394) (lf 1466419)) (node (lf 7047094345) (lf 3457359) (lf 16107044964) (lf 7047094345))) (node (node (lf 42334217805837) (lf 1908841) (lf 1089662) (lf 140747421614092)) (node (lf 11879653543) (lf 958547) (lf 1080959575597465646) (lf 11879653543)) (node (lf 136351858360472) (lf 1153060609606975676) (lf 102261292974138) (lf 136351858360472)) (node (lf 12249124497688531386436) (lf 3514795) (lf 6040502350) (lf 12249124497688531386436))) (node (node (lf 10134659219) (lf 893027) (lf 16912449564) (lf 140750642905156)) (node (lf 12550758563) (lf 2007157) (lf 15435874356) (lf 12550758563)) (node (lf 33539064438813) (lf 3383707) (lf 131955086458956) (lf 33539064438813)) (node (lf 5839167571) (lf 3506547) (lf 131948912263254) (lf 5839167571)))) (node (node (node (lf 1351813) (lf 12765696388194831515674) (lf 1035922481221517356) (lf 124808529608784)) (node (lf 1269787) (lf 7315693645) (lf 11677368366) (lf 1269787)) (node (lf 8781505959783715651726) (lf 2040055) (lf 126452293746740) (lf 8781505959783715651726)) (node (lf 14161633475) (lf 3440955) (lf 15435874390) (lf 14161633475))) (node (node (lf 1384593) (lf 1892579) (lf 13691297868) (lf 140752723574840)) (node (lf 11208532131) (lf 1974385) (lf 918829989951537198) (lf 11208532131)) (node (lf 1532083) (lf 2072827) (lf 102260219166778) (lf 1532083)) (node (lf 15638077641) (lf 3490133) (lf 136354877866086) (lf 15638077641))) (node (node (lf 7527046280383705464964) (lf 62129454243881) (lf 1135033558861054054) (lf 120956615032858)) (node (lf 15637749925) (lf 974899) (lf 1116988373153382446) (lf 15637749925)) (node (lf 94905178124558541550600218) (lf 14093884496544902529086) (lf 102263037804602) (lf 94905178124558541550600218)) (node (lf 990906280989769924) (lf 3457381) (lf 6711623758) (lf 990906280989769924))) (node (node (lf 83572884127876) (lf 909355) (lf 95669054717996) (lf 140753058824296)) (node (lf 26941055131661) (lf 8121131061) (lf 112156226453556) (lf 26941055131661)) (node (lf 68723570810925) (lf 3244303) (lf 704590) (lf 68723570810925)) (node (lf 48933972369477) (lf 3219847) (lf 126450683117654) (lf 48933972369477)))) (node (node (node (lf 581639) (lf 2105565) (lf 95665967710213) (lf 17181728916)) (node (lf 12550627467) (lf 7315497005) (lf 11677581358) (lf 12550627467)) (node (lf 11215841098488869093392) (lf 13872496543863466164312) (lf 12482936890) (lf 11215841098488869093392)) (node (lf 112163408068740) (lf 3309887) (lf 1032278) (lf 112163408068740))) (node (node (lf 1646761) (lf 107598678076773038304280612) (lf 1089622) (lf 120960775381080)) (node (lf 94569275629700) (lf 13577312605488510992464) (lf 1135002771931119662) (lf 94569275629700)) (node (lf 11363716799950966136882) (lf 14020088513050675347516) (lf 1080966172667134010) (lf 11363716799950966136882)) (node (lf 6107537483) (lf 3473751) (lf 16644030584) (lf 6107537483))) (node (node (lf 9961448974183116652550) (lf 136905372803241) (lf 639004) (lf 792723704303190052)) (node (lf 1400875) (lf 111830139851395718072385586) (lf 1116988373556199470) (lf 1400875)) (node (lf 103916399648923) (lf 141304224751857) (lf 102263037837370) (lf 103916399648923)) (node (lf 12322920481182758551622) (lf 3457387) (lf 136347898544206) (lf 12322920481182758551622))) (node (node (lf 1237015) (lf 109412288176133264657432618) (lf 11543363628) (lf 1153018272367902752)) (node (lf 59926672416781) (lf 7852564565) (lf 131948912164916) (lf 59926672416781)) (node (lf 16912982202) (lf 3375389) (lf 16643981390) (lf 16912982202)) (node (lf 48934106488855) (lf 3441021) (lf 131949851967574) (lf 48934106488855))))) (node (node (node (node (lf 1335443) (lf 66526426882133) (lf 3408255) (lf 131949851967578)) (node (lf 5972893719) (lf 1663147) (lf 126455380754476) (lf 5972893719)) (node (lf 103915460010125) (lf 8523817079) (lf 136347495612468) (lf 103915460010125)) (node (lf 12819325103) (lf 3440941) (lf 819284) (lf 12819325103))) (node (node (lf 79791760605869320014184452) (lf 2105505) (lf 8926167092) (lf 124809335013408)) (node (lf 1319067) (lf 7449927759) (lf 126455514972206) (lf 1319067)) (node (lf 1080961229026328720) (lf 9445854497302812229816) (lf 136351925076026) (lf 1080961229026328720)) (node (lf 1035937878814244998) (lf 3440973) (lf 16912449626) (lf 1035937878814244998))) (node (node (lf 11476770955) (lf 9076870068535266394310) (lf 16107044871) (lf 738671712144752652)) (node (lf 3288670245) (lf 1153054011328954544) (lf 95663552118830) (lf 3288670245)) (node (lf 1107989974287171734) (lf 141304224522429) (lf 102260621869114) (lf 1107989974287171734)) (node (lf 112163810721930) (lf 3490139) (lf 5772050510) (lf 112163810721930))) (node (node (lf 11879456909) (lf 9150666052579047833768) (lf 15435874332) (lf 120958091427888)) (node (lf 11745468587) (lf 2023603) (lf 688180) (lf 11745468587)) (node (lf 33539064504365) (lf 3416479) (lf 13690912844) (lf 33539064504365)) (node (lf 62127843434569) (lf 3482023) (lf 126452293746772) (lf 62127843434569)))) (node (node (node (lf 565253) (lf 1558312547387064346) (lf 3539327) (lf 124805576818724)) (node (lf 12416393365) (lf 7584194637) (lf 94566456393772) (lf 12416393365)) (node (lf 846773498580074636) (lf 8523800663) (lf 131948912263220) (lf 846773498580074636)) (node (lf 4765294659) (lf 3424565) (lf 1032276) (lf 4765294659))) (node (node (lf 1384581) (lf 1153042465383121056) (lf 12483338298) (lf 120958091026480)) (node (lf 855771900466610318) (lf 16175194343) (lf 11677974574) (lf 855771900466610318)) (node (lf 3959857203) (lf 1040507) (lf 918836584336949306) (lf 3959857203)) (node (lf 15638012103) (lf 3375445) (lf 16643981412) (lf 15638012103))) (node (node (lf 80999653353768227677749252) (lf 62129454243941) (lf 8926298190) (lf 6493992581253686394892)) (node (lf 12416524455) (lf 958515) (lf 1116988373153300526) (lf 12416524455)) (node (lf 1531963) (lf 1153060609606779068) (lf 1080966172667199546) (lf 1531963)) (node (lf 12249124497688531386380) (lf 3375461) (lf 131948912230478) (lf 12249124497688531386380))) (node (node (lf 10403094675) (lf 893003) (lf 1032220) (lf 120960238911568)) (node (lf 12550758539) (lf 8389599349) (lf 16107044916) (lf 12550758539)) (node (lf 68723570860077) (lf 3227913) (lf 136353133035596) (lf 68723570860077)) (node (lf 6107603027) (lf 3252619) (lf 136347495645270) (lf 6107603027)))) (node (node (node (lf 1613957) (lf 16980353229) (lf 11677319173) (lf 124809066479704)) (node (lf 50029725442067) (lf 7315693613) (lf 95665967759406) (lf 50029725442067)) (node (lf 8781505959233624260750) (lf 2023655) (lf 131949851967540) (lf 8781505959233624260750)) (node (lf 1613893) (lf 3473723) (lf 16107044950) (lf 1613893))) (node (node (lf 1646737) (lf 1859779) (lf 1089614) (lf 140752723673156)) (node (lf 55528894341157) (lf 62129856716849) (lf 95663149400110) (lf 55528894341157)) (node (lf 12550824099) (lf 2056379) (lf 102260353384506) (lf 12550824099)) (node (lf 15638143177) (lf 3539285) (lf 136355548954736) (lf 15638143177))) (node (node (lf 918828891447050372) (lf 66528037642341) (lf 136347898544133) (lf 140747824332826)) (node (lf 12416589993) (lf 811091) (lf 95665968152622) (lf 12416589993)) (node (lf 94905178115550791936065562) (lf 1720444884832141374) (lf 102261293006906) (lf 94905178115550791936065562)) (node (lf 990906280989769868) (lf 3424615) (lf 136347495645262) (lf 990906280989769868))) (node (node (lf 83572884127876) (lf 811083) (lf 11543150636) (lf 990888685379911706)) (node (lf 33538393350181) (lf 8389566565) (lf 112158642372660) (lf 33538393350181)) (node (lf 68723570810909) (lf 3211543) (lf 737358) (lf 68723570810909)) (node (lf 12544308436063486623812) (lf 3375485) (lf 1080990361923141718) (lf 12544308436063486623812)))) (node (node (node (lf 1171591) (lf 1810593) (lf 102263507337268) (lf 124809334931478)) (node (lf 18143888236557) (lf 8523751535) (lf 11677630510) (lf 18143888236557)) (node (lf 11216124826914660876304) (lf 13872496543863466164280) (lf 12482953274) (lf 11216124826914660876304)) (node (lf 1630279) (lf 3350935) (lf 819290) (lf 1630279))) (node (node (lf 7379454317793767374980) (lf 107598678076771388835266596) (lf 1089626) (lf 124809335472216)) (node (lf 1368103) (lf 13577312605488510992432) (lf 95665967972398) (lf 1368103)) (node (lf 855785096216887446) (lf 1711436586065756220) (lf 1116994970222968890) (lf 855785096216887446)) (node (lf 6107553867) (lf 3359067) (lf 16912466044) (lf 6107553867))) (node (node (lf 783705509597364358) (lf 1117024664621465800) (lf 688156) (lf 846766899831734308)) (node (lf 3154485291) (lf 2023669) (lf 102259816349748) (lf 3154485291)) (node (lf 9224227824150620029098) (lf 17249050873) (lf 102263037919290) (lf 9224227824150620029098)) (node (lf 12322920481182758551566) (lf 3506539) (lf 6040502356) (lf 12322920481182758551566))) (node (node (lf 1252013892092182534) (lf 1958115) (lf 11543412780) (lf 6936768495413189017636)) (node (lf 90673421238059478307651620) (lf 7852564533) (lf 8456355892) (lf 90673421238059478307651620)) (node (lf 16912982188) (lf 3473693) (lf 16912449614) (lf 16912982188)) (node (lf 12618104419557713788998) (lf 3473789) (lf 136347898544214) (lf 12618104419557713788998))))))
set_option maxRecDepth 524288 in
private def p11650 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8fe14a823e8ddb061c075816286fb0efc1be41498186052235dc2050d751bae01980768dd302dc17f823c8dcf039c14446e583de083a11fc199047d1b8e0df82ad03c11b8613b820c89b30aac26c4275813209d2202c2fb080908061038200859b081c0fb426b85f609ac16643e1855a0f822e0c1bf037a170236fc17705f60cfa1f6c1ed07d91b7618382ef04e51b6e14982f706751b36034804707bd0f360f783cc84e709ac106826f04e60cec35583528d7b0c041de43cd85f20f34135820d080e09cc1a946bb849a0c8a123c24d033e091a359c6ab06791a9617881f1040e0dc234ec217038d1a46360820c880b05dc19e43fb85f20fea1f6c20703fd0dc60cc83ec836f0c0c1f981b7064d009e1b8802687cf0a541f343ed87da0f421c1c38306790f36360836707990fee14c833a87eb0eb41e240d3837a083205ec0d301790fce181832487e306fc10643ed83ee0fa61cf83c2823f009c1b8811e87cf066402743e581c605621f0c0df07950f76103831c87a306f43454215866608521d2c3310749090e1198242874f06f41d34275866609d21e6c32d0d990d5618886ba84770ccc3484155865e0d5203fc33302a9013e118823a8017002c027405d803601fa00cc01900b9068e00e81a286af0cbc1ab43b987f60f421b2c40506c90e8620283b887030e841c043b5879a0ed21e5c3e707b90ec61f383e487470fcc1f8438f87e60e3a1cfc3f307610e761cf83a287170f2c1ce437187960e2a000c3f500010b761f682dc86cb0fa416e427d87c209f2013c371004d00061b280008d2f060c155832f0132038c34e439b87360e8420786ac87830fec1e0821282a30ccc0a84159866605620a9c33302a5055e199815686770cb419d4341865a0d02108c33104210836198820c841f0cc410742138662084a11ec231047908fe118823e86d30a741b4411581ce0452028c06700a119e607486bc8ca70cd435943ef85521ad21a8c0130d4901d60098074834f00940d341a5804a06920b1c33702c5015e008805680a700440294079802601e202fc01f00bd092e11a824a80db004c03640558022015202cc01100b101de0098076849308d41244247846a091a05cc015017102f600a80bc8177005405d419d802e06720cdc01703350d3e1968696869b0cd41a8434b866a0d3a0f9c3350699071e19a834a815b02b40a04195832a071c00281f2865708d406183ee81ff0a5c05b80fe865319e404f8652845f0ca416f832a814f029c11743cf8d120f3a36cc2f705260cf6196833c8daf08d41f7438987ce0e2236ac1bf0d150cfe196833e8d23038c34843ef84b20c4c1f746d384b20abc161435583e2083a065c0cb06a90eb61f383ac83b3076421a43d38022005409080e702150e1e1e983f3070d0e561ca82dc8da300ac017812287df0abc12443d587ce0f521b7c3ef06de009a1b9c3d307e60ff2175c2eb06e50fae010802302910ef61f983eb05b9090e18881ff077a090a056c0ad02891b3e1d781f8878f007c08b435b812600fa13ac30f03e2083c1e383cd073210340aa827506b5045609082b102290216042808b04011b3634582f904de0cea10ac155042a100e1cd83a107910eee1f983ba874f0ccc04c83a687b30e841cd439187ce0f621aac40307220b56197835505aa0542122c23304891b2e18682a506a51aee0d08242859b0b3435d426184c2035c0a641d1809a06640e846a783e208021b6c36d06a50fe614f835287bb0f7413e436786ce0fe21b6c3310806101c1b6836707ee0f04353826f06811b2604a81268d8f03ac14446c581d2057a1dfc405077d1aee1988211041e09cc35d4359865e0d62166c32d0806101c1b6836707ee0f04166468f866e1a3a166c211041e09bc166833a8d6f03bc04e816183121ada0afc337026a057a093c337026a06240b04125824e00d409243db86da0f6c13e436b86d60f1a361c32f05920cec34dc3f706da0efc201869a859306fc154832f05920b341a986a104191b061fd83c08d7f0d4c350c6a107811af60bc810887af0f5c20446bb85a60d4a35cc2370472002235bc337026a058a35ac30f06a50ea61f383a88d67085c1a746b1852207940dd804d039d1abe14f86ad865e0d52355c0cb08050f5e1f983d6848b068412243bd87b20f9c1de46a984fa0f141f383dc82bf06240af469d8d3a0d6a353c331041a0b3419f4353865e0d4a1d2c20d039e0efc20283a487070efc065c40507ed02d600a80cb016a02ea028c011020a0142175c3f5070501c6039807105d501ee009807a8d0f0c5c343407580de01d2352c06f011e01d21efc01100a10d0e196839107320db41b583f7078e083c10882cd04de0d0a1d3c15705b6084a1b4c0b702e60da20dac1b5007d0e561f583f3072901b6036807886d3066417e804d046208fc1e98369070e0e9c349827b03a10eae1d5827d06d60f7a351c40507211a861b384068d270a74349469f865e060c15580e306b21a7634a81548d1b08c417f82970d191a6e19782a9037e0d4c169820c8d3304d4175469785f60a6c0ba833c8d2b101c1c9c3fb07251a4e02681028d2304bc0a8468f826a03ac0af468d816e08fa135c32f077e0f041b6836707ee101c19d826b06a51a2e19881ef04191a2620284028d0f08d415980c30495098601980390255097e12f803d04c1) (ReplayFast.packedGroup 6 0x7c05743df87fa0fdc1de83bf0dc106d619980e1037606d21eec30707f10f3e0aa83958d421ad21adc29f0d69074e198835308120d6c203416d82da038414881d2870f1a54382431f8516046c374838701fd0a4e185829285bb060c15580e30e010a4e17981ed040e0d94367413b84ae0a2c18382f30816102414983d5074608f409d831e841b0f0c10642ad83f20fa4106429384ae08c4183832f05e6102c20483d507460a4c1de4277837e0ab20f1c1ef05e604bc04c816905ba084c13d8277072a055a0efc1e303bd0ee61548352876b060c37843ab88021b7a1d3c0e302ad0b7609782f307860f241b5839f071e0f640fc813d02ae0c6413c82dc874b05c419f42478616081c0f683bb074607fc123822a87170a2c1e5437d80d2019c162437980ae0114077816086e31afc1e8422d8e0a0f3c116436f831a03621adc3bd0d821b821aac665068e198a1a6c6a107e10c8615886c686370ac43734215813208520a8c39302a1002e00586e681630eac05840c983de0322100c1ed040107f60f681fc85d708cc15381bf07950b3617281350312058404e83eb01361ae20e9c1d302ad054613c82d902a10b060cc80b0855b0ab41e542b5813206ba149c31d03ea0312012c023004a092a085c28702150a0604a86f280e301c403c427d87220232121c297009d09060fb8239876a0b7211bc40300fd08ae179822a82970bcc0a5423583da0b32116c1990189069e04c81a6828b0c5c061814481ab0efc35180d484570c2c1ee4229834e0df4051422187160de210ec2a104ae0a2c0cc81e5018a0ee415e40bb8176069a0acc1ef0546038c199828f034e06dc16882d902b1080610381f882b30ccc1e183c9077a0f6413c8158836f06f40db410f802a004408741fd861608020e9c2d907950736026829d020106de35481a6836b0a741e541af83de06b60df8212834f07bc0d2c1bd042506760bc86c480cf019c02c419b850207520a6c1870d1d052e185820706410526061870282830c5c0a4412383de084a08fc307061e178208ec1bd04fa0f2c1ec83c5074d043635a81f10d22101a022c04500ad0426061831705ce0504126814b063d041e14982f70479036e14a8231016e037c0b983db070a1a4a06cc2b101ce048408980b50211035e0d781a4819f06f41d24075860e01d2064c2fd06e103161458122811b0a9c1aa406186be0232021c04300c102ee201815681671a84356408781ae0d6a034c06900b1006e00d808706dd010606c8040816306ec0e6408d86061a72044c04507bd01d617786b280cb0684128824280a7010c03280528093036c1324047808e012414440638362066a030c06507bd015603481d300920152020c06b036900f600a80110219002e00582e103e608741a6400b8016088400582e10432071a005c00b007a023c30e403d801608d411b835f0082069c01d803d02990106005834706be0d8431c80b10c7e01840fe861b0cc2190c0678041048218b2030c61f00da186a020c2350bea17e412b85f6803b094c2d5400b80160b8400e821f038d0076113800a801b023403d400b8016003431a400f849e16d2006c3470c65002e078800f003a032400582390112010418d8061023e02cc1a38075020e041430786110c2e00341168615035a0aec22380628167002c30e406184fe0b841b082c1038e08a42384041801601041b0861c8083002c00782e505c2018434e8325008101861a3835f0239002e00e800b0c520d1c1af8361023a0c6c37a862480170074044800b068e0d7c1b0806080df01bc03c4061823a1bd4239400b85c203c434e807b00f200cc002806f00a6188c306809f0015010611b819d0b5e15bc309858c803b003c322800f068e190a005c0610082002c17580b2801f08d4007835f06c2097a007c1b7017609fc11a823705c203c40e3860b08ce097c13282b50072031406c807b0456003c31481a7011218dc320863b0c6206ac00e806288cf0b941708219064d06de172846706be06da233c03b046a097c1b08718847318a41a38626816308d406d82650076053203ac0b100ea11ca08fc2350472094c233406380c6047a239c63f063618ca238c6450c820c6c31a4239846a11cc128847081ab055c13d8212817708e406a80ba8c270664309460b846e066a08ec23504be16d42d7811d0b6d023e047807a80eb189c305809f0c3601d4310411d849e190a013c02702391c6603d861c858704841614717846a00ec01c826282a70f241ec81528e2b06fc1084705853e0c1c35646d780ce0f7a0a1c135062e050a03ac09100e9048e1788704819b1b5c3698713019a048a389c2af04b20b02139c30f03e209ca388c36b081a0fba359c6b306a51c3e0f582c086ab08cc1aa470d862a1a62385c25706391a6619b8698824701ac091470987aa0f12383c3610d390f8e1f8836b08020d02102c14b040a0c9a1dcc3b907c51bfe37f84088e0b095c02747038566044a1cec28703ad08ae115822905890dee1ce837a872f0a040eb42e7862e0acc0618248828f074c144413f828e0b9c09f42d587960e5c20582d48e031ab434a81508dff0e8c18f4661811e0532007c00f001a198237ec1f103da179237dc6fb0a320c042f546fb85e60bd428246f98746102237bc19f04051bd6048807a8de704d437646f185561ab2377c2ef067d)) (q (ReplayFast.packedGroup 6 0x1aec0644093878a0f241ec80fa805f0eb40ef4025860609643698713004a0fcc19181b3012600ba0bac3af071a0c04010820503f105be11b81ae80af015c02c80050dd505b61bf80a282cf02341eb83ee807f0c3c1a64011802200fa011c0110045052600882cc801300440044139855602ca094c32d0389002e18b800a82470a5416040b3861e02ca08ec33104ed043e15582d2820f0bcc11a40218602008207fc29f054503ee199816c81ef0cc40db40f18542111a010c12f004103ae19881e2810f09ec13c833103de064c106406b87a21c24137404180ba08840c2403d806e00d4133402f802201ac0208087064900b617c838302450046008844c80570c0c0f940178662047200ac29701fd004e0c180e304290046197802d0056005401781070556004409c8129088a004c0c1842f0cf2005a009c107002204e422282ab065e004c00bc41301be046c220802d005600bc0948015084602dc00b867f02e6104200bc165002d004e083801102721114016802b005e04a400a810f0cf2108c0b2842f04760f6420783a4802303ac22580f1007a004c0088015029203dc07d86468293110401e8423016e0d3c1aa40f1807a108c078802d00260054368825c825b04bc16e401781e200b40088015002e1b442118441052e02dc07f867f0d06193c34081b9068e072c0ec403d825a052401e84128293041c0a48423089204bc18382dd02d210420a4c12d01d6112c084c303021104b6075812d089504e6075844a825b104c0bc842f02ca041c0c182ab06b2101c36083930476109c21286d5085104261ae81f2820f00b420c403d807a03a421740eb81d60fdc34483c681d71b6c22040298d5600a2073c29f057d02460758187029100b621180e70882104c05b80910896041c1c2802d002a005c21a819906be1a12048c413089a05d436c83ff07ee0f543448091049a0b9c3658442820f018401640e7805a11341e984450882039c21a810700c2112a083c28b086e1b0c21f40e787a611141c28013002e0664073844b027219ac1a3866c81cf0e141b9824d049e0b9c2214075853a0742016c38502ce1134016844901ce16ac1fb868901ae01d412682e708a101d6226802d08920c1c07383f70d120d5c0c083fd07460ffc1ea816705de16ac118807501e20ce41978243063a07d41de812d0212041a0b3c449089a039c1fb868901ae113a073c02d00ea0a6c22482ef067a05940a6816e80eb104c1e9844501ce11340168449053e0a3401e816500e900c614f828d0d6500b6224844d060e112c0b3832f005a00ac017803108460b3c2098327087e10440f1842e82cf112c2208423016e03c4174814f02ce05ec1aac013002a197a174c441084602dc174834f802600541aa416f869e0cf40b7841e878f10dc1f7843c873706f4086410788aa105421580b7020d0d060f883e2841f0a341a0415382a6083a1c2c02d005600bc01882ce864f05e409c40ff84620f6c1c280fe85d30534217428586ba12f209cc0e70079026e04d81390dd909fe0238472813b07b40fd4091888209b4209403f85ca0b841928327012200fa011c09d004609fc142818b078e0276174809c81a30e6c2dd409d8dda026c04e86b8815b0344056416b8b7e05ac295439b895e046c24641df8562077a18fc0df063d0e6618385f8871706f40df856286f7128c08d8482856705fc0a6425d8cba02dc220425b83e21b7201fc25b04ba00fa06bc2a909f9030e0df810c80170acc06180d70015077e0908115058a016c0ef42fd86061c32167c439087600fa09ec2fd0279092e1b386de849306fc1ef83f503c106b60f881ac848b0c44122419383de1af209bc231071503b60b7829b01c20e642008099067a0b3c0ab40d7849609240c980d680a304dc0768162808f011c0284245854e091214cc29908090b4e16d82d303060e6c1f241a383fe1a9c0d1837b00b90196153806484a3095c12885b287f7094404643e184620f821b9c37304dd075614381d487db0c2c1f6437386e60fea2fcc6d50d420ee21f0c29707c116ae2d586ca89330aa4155849887f306ec1fc43e9860e0f7437c83e881630664058427781c609da16ac32f055206ec16a437f87520dfa2d5c5ab080d0f3618783cc874b0a7c1ac40cb8556038c0c1817101960e92059c0b302a917de0df85e08beb0c1c37f83dc85470a8415184be84c7169412b859e845f162c2c382570b1900ee01d803904c608ba081c389020504ee09d83dc847f0f44384823e8bc30aa408645b5853e0432067c29d009a033a2d5c3670db513f61838352897b0c0c0e343e78332180a1efc1f107e1041e08383730db505ae0b584f286430cdc19043a585f20e921cbc30f048d08fe17e823e80170cd400542cd850a0b32137c2fd07cd09b614b86e884d300d413441db82d213ca0e2c1ef07be0cf4136826f077a0f0c345406383d6075c0ed8397038a018c387447383d60b12238c3c307920ef41ec827902ad119e0f781ed0be502c60dd80b085870ac416142bd853e0af2223c1e903b90fe6118829507d70ccc15580e307950fa6178870a869b0d34123411381ce0ac40908112834b02640d2433b855213f2123c2a90d59090615582a9097904f61188199048100860b4813c8007000c0104201855e091a03bc2f3040100a6146833a804300a403b401f8042) (q (ReplayFast.packedGroup 6 0xabc0cd81b1009202b413240a1860e03aa046c017014205940b484e5011a13a40c1830f03da0e5c1a6840b0ad20fe42cf408d8b16042404640a181e2004c0c1830f04ea03cc0c18397081613d41fc850a811b060c08f808d0a020264087834c80ff060c03f83d9081e091a046c1830b9202342e3403f86c216ea00bc0ff002e00fc25780ff01c900fe01f81db00c203b42de403f80c2060c01f80a1013202cc08e816909d1028603080a102d213aa050c0d3060e03cc275403f80c2047c2c2869702d2139a00bc017007e028426484dd09a6131418580eb092d028607f8141014202c40d383c506d60ea420680f703ca048c1ee84d481ef0d6c25c40b1899e12ec10e84ca814312dc26184c10376043201fc0ff0666038c01f8571051e02c201fc0e301fe060c08b803f051e028407b812881430a3c0c1811f0ae61abc0dd81e5014103de04c8159059603da094c28f030604a40dd81e501421c141cb85ee8143060c205840707520fac1c981cf05b202841f241298bae08b42ea403f830615942b485630ace07bc01f411d842a060c071813902de174200bc0ff06be0c0c08e81db002e12fc26484b5083a134c26286fd034e00641df84db062605d424b401781c615c414785a90b1e026400b411d823a04a20a0c4b3030e12c2094c3030946126c20b849d0942127c0f781a700320efc253831302ea125208ec303022e05940f941178306038c0788013061e0e5c08e8407051e054416a40f181e215d2058c5710b02163c2d881e5046202c2076c0e10b010396251849d04a21282070c59d01ca16a206cc30b0451034e34f80990b4902fe266812d0a1d023604c813880630c1c1878550805300a4018808d017e16fa03ec68700fa050205fc5a701a603642a0405b834208cc0f883f1049208f41e2805b01ba0e4405f811681b306fc154810d0aa5034e2d3859b0afe1c440d6408d811a04a4290851f04b6149c1958523054a030c187824f06d90236069808d0b3a05c42c083df06d6100407686d902fa0dbc24240d38b520236046817101a6078c2ba40d3813205c40aa836b08021b640f18578811b16440c6857702e205f4070808d05620cac2d0823301a615a40b3870e81a70aa4275829901b20ffc0da8482811b05c41b180e0806302340188528805b07c4187834d034207c401680d2806302342df80310b360c3c2bf81ad06d610341da84ac806317c4268830f00620ed2088c24502221b8a0b5c2d705a20b6412640e5861608a427940e181ca1692046c08d01c204a62ae85550a860f7c1b5840102d61b642af40e1811a147c046849901c10236046859d0b0205c42d48099035a0d0c1b584010db2135c04c83a7019704bc279408d82e204a404681e3098e032c2ef40138b2212842c181bf03de004a046c08d097104a6187817103b2128c24a8129093d0766079869709d504762b48697093503c618785770d2e1272072c0d70d561bba046c0cb0b8d006e0978292803306841538311046607c40df81ad078a0f0c1d68391077607840ee80f1011a07fc10182b903ce095400d811d03b20dd4072801884a30e540d642058d420f72016c3c504920e440888244805300a410285550be602642e981bf0c0205c42fe828d005a178a102c59b040a17b42a785cf02e2078a102c28d040a152c3618536840b05c42ba81e30b2100a601485bf02d616ec2c0828d068216a2014c0290a520c3c2dc829f06a600c620386c10afe06b42d34029806200a429240e18d6a094420386c101c100a628d851d07de0be401440e187be1482018c171061e03842d182050061095e17c82fb09f108a60f88099045206b2128c535079a14e2070c30f0132061c13580e0849f05dc0b884de848707c412183f0849b0884109424386d60eaa11ec1bf0d520f7a11dc4070d82084c04a816080fb01f437b423984ae09b211bc2fb04e5061618a818482cf09340b3423583e208840aa4229825e0bd4110c33308e106b604c81ac834b07c40d240bf817e091210ac183070e01fa106c3290cf9003e00785ad04a216da105c03704d1081617c82f705f6140a0fdc16909c901563668054828f0b24139413f828e0b1202ac05505110306060813e83eb07bc15641e9813205ba0f1c2c90d360cfa094c12f0251072e17281ca83b30cc417541a385b6068a0e8c2e1038d07361458291090906be32d81af0cad072e1708717064904a617c8128838b19a433a82bb0ce1019e0828066836f06dc32c41b9806e00cc10541b78caa027c3254027804e129200ec1b70915003e007801d0b5d003e12b800e836f046c25541b3890a046c25241af813e1932066c32b019906ae18081fa804b0c4c01240cf83ca033a043c30f025e021c0ab403b8dea00ea0abc09902ae100c0aa4193849a09f207dc0b70cc5038614f833a81ab013414880e1037a069c04c83c507920ea41c483d9039e073415b80fa813b04bc0f7809901aa05d2038c1ed0472027201dc071011e01ec189803a830f02641e7418586ca05d2079c1690259031e20381f1037e0f0203fc0e3030601fa045c04d0451005e00b82d90175013e152829f09b1009e12b828b05e208c420d8417093a0a84257832f060e128c0df83b908160fa42fa83d507620f2c045804f047a0af407381ab018e03cc0f4802682f306f42da40c9861e0c342ca406b80d6) (ReplayFast.packedGroup 6 0x8f2012c02906f6046c01240298b2e168c1cd856c804f12bc25484a1094605e424d4025891a12041cd847a804300942df80010052062c0118021066e00bc15980270226048408a831b00a602d4085402f804a166c0178025000201c4014407d826a01f2038c5f70bb60a7c14083ce8053009401780290b7d01260f5828301de012202ec1eb0d6e05841418049873a1b5c23940298052166a01fc2f5003500a612080c30afd00960178029005e00fc01281e302ee13a2012c025005d00fe2fb825704e500c60d08110805f169c2d485910aee13ac1f7824b080d009e09082b108e500860008021005e009c2df817f0b3615fc0f883ef037e101c36086c9042500be0008027004203a42df859b0afe07c41f781bf0475009e010802702ee1394279814709d1009e01080270053160427982430b39009e0f1802589ca08dc2ba40218042169c0bb84ea8043169c2bb85a9004a008420383670dde1b7c288402586c6009436f820f0a1d00961fb868900430fbc2c8401b840e07d200cc0270955002e1b4859e8003002c01480010a8615542a481ed0aba1b541e1839f003201dc2b0401980c214cc2af819903561382000c019001600a400d80210a3a000429b83990aa10006014800b0032006c010851d0bee0cbc29e8433086214fc1b082f3040e009410b865309be0594031804b03ea01dc01f81c303820ebc1db8131026600041d0838106ee07f4052808300b9009629686a50a7500862a58539066a14740f6855906c2008410b865303a2156c0318557040e019429182af04fd00860f6855b0a620bcc10383ef08120e7c0fb81990aad006e290851f00c200842f0851a8033002c29580290016006400d80250a6e15142a882050da90096018829f0d6a101c36080250daa1472012c29f0d6a101c360840907460eec1cf81f10a6a14fc179820702960fb41158155020e074c04281a9031e094c04b81a2804306fc0de852c8037002c290401980c200642a185330a9207942ae86d5078a0ea4091855e8033006414f806106060d7c00d81bf021a15142978371060a01ac2a6401b8a9601841f7840b0752151c29881e50246155a00cc29f00c214dc296839b0a71005e148811b01be0402005c00b0051004e1b081c68017004c0058019002e1bec00d85d30bc617fc2f9850908ce03ac15a83c3073e0e3c0fc83190041006e37d80bb0092076c2d48099056a06fc0b583c30776006c28c83ed033e0684343851480370ccc00d85bc802f004c0058019002e02842c18591013207bc15a836b081a009406b8506804b00941838598804b05a409783010441005e009800b0032005c27384eb0132055404383c3077613c41f6819f03421a1c2764017861e004c0058019066605a40978025060207b4017857700e21694103808d0696167c0bd8065002d023610b81ed0b4a15a4103813d0b3d01c61b085a2807f081c14986190dea18f2017c30f013208d2012c169061e15cc2c282290b1900661af830300c2006401285d30bc617cc01f8508804b006401785050a2e13fc28982b10212009415a817b0a2a0f140c982c2805f006437e81db06060ccc097802f013a0c0405886070b8a0ac4012860504660c441f38070805f1bf40ed85e50b9617a40d68099037e0ac40848025078a054c0bd85e7075a060415381de8033006401784e9060615d42c8803f82d207bc058402f80320c3c0f6803f010e0aa427784eb02120ad40df834d02f60f140c0802e807f00640f6830302d2021c05880ad0466168c2d082b1004900662c184e702d204bc2b982a90666162c2c282b1004a09d40ab8589030209c402d400b8026023400c803f0ba6178c2ff85f30a120a840758099056a06fc18480930bf6002c248403f8df602ec02484f305420ccc0b485a901320ad40df816b0126006c01f8492817714142f585e50b9605a406c401986be0c0c03081db0032174c2f185f30a12119c058401983b60c0c37e80bf013a02ec216851309ee006406a8515001611e205dc30303b61bf404e85a901630c04097809901760ad204ec5d909fe170c04c809d025e0c0405881a4817f17942e58453013206fc0d682a10032024c2f3800b091d0236009808d017e032c2c18591056a0dac20680d387ba1662065c08d053e032c0c385a507ba10241d182630455032e2c281ad06d610341ee858c817f004c046829f0142061c2bb40a18b8e13ec2e880a10b9902361af8061060602342c184e90b22159c1808169025e02640f781a701770274058c30504410236046817b00550236043808d09d6108400c800b09d9023618181f302ca04bc04680ad04f208cc0ab8016815b0c040f6812f061e0ccc0c2408d825e0c3c2c28099046a0bfc2c3408783f615cc2728577010e15d203fc57309ca11f42b183690af100fe22b80190016182200bc00b0b41004e00984af093a0aa40724013802e004c2c7803f00fe01843298165009203842de40498ba601242ec407f8b1e038c0ed85710b52026406580ba8093177427f830b01d5004e0718017030602340308049015a1a7432982df02ca01fc0f4818300260c3c1cb80bf025a102c20485110a160e441fd82010a1901fe08f807f013203cc28040ad83060d842db83070de2101c360858b056a168a024c061042e15ec1b081eb0e0e0d2c16f82e302f6018c0828473058e)))) (q (q (ReplayFast.packedGroup 5 0x15a42b586d503de0aa4180830f01660e2c11981a1078a0f0c0fa83bd075a0e441dd8209026600c40208202800b02540b2800b000a008c190819505f9001601383c90702007c02680a2800700840008003043e0012007c56509c6159c2b4856f06020e2c00d4005842e00d40d7806d00f601e401980050136017c007403580b201a4033837d006e00d416382af04c900ee2d780770b2500be23b848b090200fc23f40258aea13942be803f0ae5004624185910b4a161402682070c91000e10f80210002085c012807b00f2023c001803300e6004417e400b890613ac0058584805b161c27380db093d007e23e848108ea121c154802c803b085c0ce801502ca007c014801d012a00ec01383c506d60ea420683dd0afa122c358856e803b00a410f801c805313bc2cb85a30b16170401f85b6803b007402c805700d2019c10581c4803b007404d8079035d007e1a48217033a0cdc00f8029012a059410b803d005e005201ec5a3091215b4045858a807715dc24185690d6201340b6402f853e086c338802f079e15d40f28566805f15dc0f285688053087c19b801f004b0de40d7401f80f6023c0e5803a803b0494012820c802b1604279859d091a16c405b82ff0b5206fc00a8571047e163a00ac0610b1e006c2de4009800200840048127033a0d7c1b08015012a010c027819d029a101c360840b0762025402181cd053e006400e82bf04c61b94117401d823600bc1bd40158b0213cc2d4848d0b76057c0a682a1037e05cc19880dd01a200542d84009844e0022007c189015d0026014800100420d1c1af8361033a002404a815b02ba010c00e801f00a20d1c3338261015603040a2812b007a003c339405180420d840928666809f0d6c069401f853e056c0368351028603241a9840b039a003c1d880e6803b0084000802906c2002404a804302320074048806f068e0d7c1b08223003e19ba00ec02900420d840008009012a010c14f835f033a0dec00e830706a6101c360802f02360062021c5970b4615ec06383ee805f11f436a847e804f0e2c108401f8576097c3394009805200040108347068a0d7c1b0819d066e06240a486b70de60584028801f024a0a0c143802700860de402a80af03aa01b404081970cce00240c88699060a0c5c027835308160f5401784ef0b5a1a34244402f803a03140d9402786c204941a38053005e0096012802680a719ec33b809f0ca10096155802480530004010834706be0d840ce8028805f0d1c11181d680531604279859d0b5212342dd85bd037e07c4014809504260f141ea82390b6100a624685bb05220cc415086f302c2049406880dd0c5e) (ReplayFast.packedGroup 4 0x2240dc80a6802706fc154832f001e00bc14e80130b06047c01681f107be062c158805b078616241dd807c802706fc36a83c507860ea41cf80228023004c17682850aea13942be857308fa01fc2bc820700c60a5c05b81f500ee012c13d81030765003619b85770b2216942c2859f0016081c0f6804900c601942d082af008e04fa003c0210012000c000819d002a0594003809500de12f4008801f055206fc00c8715078a0f0c1e4836b073e0e04206801b002e003402580a2802f165c03b85b6801b0cbc1ee84f10b5e03ec09b864b017a03d4333400b801615a2003c32f02ca12f4002800f0d3a0b8c37681250022007c15481bf0032009400b86d500960f1400e800d00f601e40298039000e03f407c80f5017218ac1e5401988ee122c244847f0276121200bc1bf065e009436a83c50712005c2d683e10951005e00b8018804b08bc2c584e7093e0c7c2c3401f8af613942be8573027615e200ec1b7015208941ce8162802313ac2d185a50b0a04ec2cf40058392002c03f838b005e00a406781f103de160a001c021000200240ce8015042e00740018095008a01bc002800f00220e2c0138025005e0f141e1836b07520e7c206801f004701d401d401f8552006e08f8352802308640084005812a0cbc0a780cd000a15942b184e30ace)) (q (ReplayFast.packedGroup 2 0x2e000845e8013000422d40078002118a002c00108dd000e22c8001800e002c00480210006194c000819d002a003400780130009003601580208017002401080030ca600040ce800a800f002401080030ca600040ce807e8007008400081650012067400a800303a2001c142800d0022004c0f5806300ba) (q (ReplayFast.packedGroup 1 0x1400080070016000c1cc845c8007000423580610012000422f800108ca001c0018303062a01aa001c00b06c20d7c0028003000211a4232813b08d5) (ReplayFast.packedGroup 0 0x21184001846f08c60f3422f400388da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11650 : (runProg 5 (evenMask 217) (s11650,get4 s11650 0) p11650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h112 h114 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11650 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2212 u47 47),Z3878,(R (R Z5816 u107 107) u127 127)⟩,⟨(R u91 (R u79 Z531 79) 91),(R u117 Z2744 117),(R (R (R Z5118 u32 32) u96 96) u107 107),Z7504⟩,⟨Z1100,(R u57 Z2956 57),(R (R (R Z5374 u90 90) u106 106) u109 109),Z1100⟩,⟨Z1553,Z3458,(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127),Z1553⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u112 (R u111 Z2486 111) 112),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z6278 u46 46)⟩,⟨Z660,(R u53 Z2809 53),(R (R (R Z5238 u32 32) u96 96) u107 107),Z660⟩,⟨Z1212,(R Z3075 u64 64),(R (R (R Z5513 u32 32) u96 96) u109 109),Z1212⟩,⟨Z1782,Z3620,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1782⟩⟩,⟨⟨(R u1 Z180 1),Z2623,(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z6686 u64 64)⟩,⟨(R u91 Z948 91),(R Z2906 u118 118),(R (R Z5268 u106 106) u107 107),(R u91 Z948 91)⟩,⟨(R u91 Z1389 91),(R (R Z3182 u46 46) u64 64),(R Z5540 u103 103),(R u91 Z1389 91)⟩,⟨(R u53 Z1888 53),Z3735,(R Z5659 u103 103),(R u53 Z1888 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z2714 u114 114),(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),(R Z7087 u10 10)⟩,⟨(R u53 Z1032 53),(R u121 Z2932 121),(R (R Z5339 u90 90) u127 127),(R u53 Z1032 53)⟩,⟨Z1496,(R u112 Z3304 112),(R Z5585 u127 127),Z1496⟩,⟨(R Z2003 u47 47),Z3809,(R (R Z5758 u106 106) u107 107),(R Z2003 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2246,Z3883,(R Z5867 u127 127)⟩,⟨(R u4 Z563 4),(R (R u117 Z2752 117) u118 118),(R (R Z5123 u32 32) u96 96),(R u4 Z563 4)⟩,⟨(R Z1124 u118 118),(R u57 Z3001 57),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1124 u118 118)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3531,(R (R (R Z5612 u32 32) u96 96) u106 106),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u68 Z161 68),(R u112 Z2491 112),(R (R Z4282 u90 90) u109 109),(R Z6346 u64 64)⟩,⟨(R u111 (R u79 Z741 79) 111),(R u53 Z2820 53),(R (R Z5243 u32 32) u96 96),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1233 u96 96),Z3103,(R (R Z5519 u32 32) u96 96),(R Z1233 u96 96)⟩,⟨(R u4 Z1828 4),Z3675,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u4 Z1828 4)⟩⟩,⟨⟨(R u65 Z208 65),Z2661,(R (R Z4458 u32 32) u96 96),(R Z6743 u10 10)⟩,⟨(R u4 Z990 4),(R u57 Z2914 57),(R (R Z5284 u107 107) u127 127),(R u4 Z990 4)⟩,⟨(R u91 Z1393 91),Z3203,(R (R Z5550 u106 106) u127 127),(R u91 Z1393 91)⟩,⟨Z1924,Z3741,(R (R (R Z5709 u103 103) u106 106) u109 109),Z1924⟩⟩,⟨⟨(R u68 Z373 68),(R Z2718 u114 114),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z7117 u10 10) u64 64)⟩,⟨(R u117 Z1058 117),(R u121 Z2943 121),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u117 Z1058 117)⟩,⟨Z1506,Z3333,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1506⟩,⟨Z2040,Z3833,(R (R Z5785 u106 106) u127 127),Z2040⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z2319 u46 46) u47 47),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z6122 u10 10)⟩,⟨(R u68 Z587 68),(R u53 Z2757 53),(R (R Z5164 u107 107) u127 127),(R u68 Z587 68)⟩,⟨Z1146,(R u57 Z3013 57),(R (R Z5394 u90 90) u109 109),Z1146⟩,⟨(R u65 Z1694 65),Z3589,(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),(R u65 Z1694 65)⟩⟩,⟨⟨(R u68 Z167 68),(R u57 (R u53 Z2512 53) 57),(R Z4377 u103 103),(R Z6490 u64 64)⟩,⟨Z758,(R u117 Z2836 117),(R Z5249 u107 107),Z758⟩,⟨(R u57 Z1244 57),(R u57 (R u53 Z3122 53) 57),(R Z5524 u109 109),(R u57 Z1244 57)⟩,⟨(R u68 Z1860 68),Z3710,(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R u68 Z1860 68)⟩⟩,⟨⟨(R Z275 u78 78),Z2668,(R Z4534 u103 103),(R Z6825 u46 46)⟩,⟨(R u68 Z1006 68),(R u57 Z2920 57),(R Z5290 u109 109),(R u68 Z1006 68)⟩,⟨Z1469,(R Z3209 u118 118),(R Z5556 u107 107),Z1469⟩,⟨(R Z1949 u46 46),Z3776,(R (R Z5722 u103 103) u107 107),(R Z1949 u46 46)⟩⟩,⟨⟨(R u65 Z421 65),(R u53 Z2725 53),(R (R Z4890 u78 78) u114 114),(R (R Z7162 u10 10) u64 64)⟩,⟨Z1076,(R u57 Z2948 57),(R (R (R Z5349 u32 32) u90 90) u96 96),Z1076⟩,⟨Z1510,Z3357,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1510⟩,⟨(R u57 Z2095 57),Z3860,(R (R Z5794 u107 107) u109 109),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u112 (R u111 Z2481 111) 112),(R (R Z4202 u32 32) u96 96),(R (R Z6153 u10 10) u46 46)⟩,⟨Z609,(R u53 Z2761 53),(R Z5224 u103 103),Z609⟩,⟨Z1182,Z3062,(R (R Z5416 u90 90) u127 127),Z1182⟩,⟨Z1729,Z3595,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1729⟩⟩,⟨⟨(R u68 Z171 68),(R u121 (R u117 Z2551 117) 121),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z6638 u46 46)⟩,⟨(R Z911 u90 90),Z2871,(R (R Z5259 u103 103) u107 107),(R Z911 u90 90)⟩,⟨(R u121 Z1280 121),Z3158,(R (R Z5534 u103 103) u109 109),(R u121 Z1280 121)⟩,⟨Z1871,Z3716,(R (R Z5648 u32 32) u96 96),Z1871⟩⟩,⟨⟨(R Z280 u78 78),Z2697,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R (R Z7078 u10 10) u46 46)⟩,⟨(R u68 Z1015 68),(R u57 Z2927 57),Z5303,(R u68 Z1015 68)⟩,⟨Z1473,(R (R Z3235 u47 47) u64 64),(R Z5562 u109 109),Z1473⟩,⟨(R Z1975 u118 118),Z3789,(R (R (R Z5731 u103 103) u109 109) u127 127),(R Z1975 u118 118)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R u53 Z2732 53),(R (R Z5087 u90 90) u127 127),(R Z7342 u64 64)⟩,⟨Z1088,(R u57 Z2952 57),(R (R (R Z5363 u90 90) u103 103) u106 106),Z1088⟩,⟨Z1535,Z3428,(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),Z1535⟩,⟨(R (R Z2159 u10 10) u46 46),Z3874,(R Z5808 u107 107),(R (R Z2159 u10 10) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2215 u47 47),Z3880,(R (R (R Z5827 u109 109) u114 114) u127 127)⟩,⟨(R u4 Z551 4),(R u117 Z2745 117),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z7511 u64 64)⟩,⟨Z1101,(R u121 Z2973 121),(R (R (R Z5376 u90 90) u106 106) u114 114),Z1101⟩,⟨Z1568,Z3470,(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),Z1568⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u112 (R u111 Z2488 111) 112),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z6290 u64 64)⟩,⟨(R (R Z677 u10 10) u46 46),(R u53 Z2810 53),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z677 u10 10) u46 46)⟩,⟨(R Z1229 u96 96),Z3099,(R (R Z5516 u32 32) u96 96),(R Z1229 u96 96)⟩,⟨Z1788,Z3651,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1788⟩⟩,⟨⟨(R u65 Z202 65),Z2634,(R (R Z4450 u32 32) u96 96),(R Z6694 u46 46)⟩,⟨(R u91 Z961 91),(R Z2907 u118 118),(R (R Z5269 u106 106) u109 109),(R u91 Z961 91)⟩,⟨(R u91 Z1390 91),(R Z3183 u46 46),(R (R Z5541 u103 103) u127 127),(R u91 Z1390 91)⟩,⟨(R u53 Z1891 53),Z3737,(R (R Z5662 u103 103) u127 127),(R u53 Z1891 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z2715 u114 114),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R (R Z7091 u10 10) u46 46)⟩,⟨(R u53 Z1038 53),(R u121 Z2934 121),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u53 Z1038 53)⟩,⟨Z1499,(R u112 Z3307 112),(R (R (R Z5587 u32 32) u96 96) u103 103),Z1499⟩,⟨Z2030,Z3827,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2030⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z2292 u106 106) u107 107),Z3884,(R Z6014 u46 46)⟩,⟨(R u4 Z566 4),(R u53 Z2754 53),(R (R Z5124 u32 32) u96 96),(R u4 Z566 4)⟩,⟨(R Z1125 u118 118),(R u57 Z3002 57),(R (R (R Z5391 u90 90) u109 109) u114 114),(R Z1125 u118 118)⟩,⟨(R u79 Z1593 79),Z3550,(R (R (R Z5613 u32 32) u96 96) u106 106),(R u79 Z1593 79)⟩⟩,⟨⟨(R u68 Z164 68),(R u112 Z2492 112),(R Z4294 u90 90),(R Z6385 u46 46)⟩,⟨(R u111 (R u79 Z744 79) 111),(R u53 Z2821 53),(R (R Z5244 u32 32) u96 96),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1234 u96 96),Z3104,(R (R (R Z5520 u32 32) u96 96) u127 127),(R Z1234 u96 96)⟩,⟨(R u4 Z1833 4),Z3677,(R (R (R Z5638 u32 32) u96 96) u114 114),(R u4 Z1833 4)⟩⟩,⟨⟨Z228,Z2665,(R (R Z4462 u32 32) u96 96),(R (R Z6744 u10 10) u46 46)⟩,⟨(R u68 Z999 68),(R u57 Z2916 57),(R (R Z5286 u109 109) u114 114),(R u68 Z999 68)⟩,⟨Z1394,(R Z3205 u118 118),(R (R Z5551 u107 107) u109 109),Z1394⟩,⟨Z1931,Z3756,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1931⟩⟩,⟨⟨(R u68 Z379 68),(R u53 Z2721 53),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z7148 u10 10) u46 46)⟩,⟨(R u117 Z1064 117),(R u121 Z2945 121),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u117 Z1064 117)⟩,⟨Z1507,Z3337,(R (R Z5593 u32 32) u96 96),Z1507⟩,⟨(R u112 Z2070 112),Z3837,(R (R Z5787 u106 106) u127 127),(R u112 Z2070 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z2320 u46 46),(R (R Z4138 u32 32) u96 96),(R Z6138 u10 10)⟩,⟨(R u68 Z592 68),(R u53 Z2758 53),(R Z5191 u127 127),(R u68 Z592 68)⟩,⟨Z1177,(R u121 Z3027 121),(R (R (R Z5396 u90 90) u109 109) u127 127),Z1177⟩,⟨(R u65 Z1698 65),Z3591,(R (R (R (R Z5619 u32 32) u96 96) u107 107) u114 114),(R u65 Z1698 65)⟩⟩,⟨⟨(R u68 Z168 68),(R u57 (R u53 Z2518 53) 57),(R Z4379 u103 103),(R Z6518 u46 46)⟩,⟨(R (R Z780 u15 15) u48 48),(R u117 Z2845 117),(R Z5250 u109 109),(R (R Z780 u15 15) u48 48)⟩,⟨(R u57 Z1245 57),(R u57 (R u53 Z3123 53) 57),(R Z5531 u127 127),(R u57 Z1245 57)⟩,⟨(R u68 Z1862 68),Z3712,(R (R Z5643 u32 32) u96 96),(R u68 Z1862 68)⟩⟩,⟨⟨(R Z276 u78 78),Z2671,(R (R Z4585 u106 106) u127 127),(R Z6828 u64 64)⟩,⟨(R u68 Z1008 68),(R u57 Z2921 57),(R (R Z5291 u109 109) u127 127),(R u68 Z1008 68)⟩,⟨Z1470,(R (R Z3232 u47 47) u64 64),(R Z5557 u107 107),Z1470⟩,⟨Z1954,Z3778,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1954⟩⟩,⟨⟨(R u65 Z422 65),(R u53 Z2728 53),(R Z4894 u78 78),(R (R Z7168 u10 10) u46 46)⟩,⟨Z1077,(R u57 Z2949 57),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z1077⟩,⟨Z1517,Z3373,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1517⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z3861,(R (R (R Z5795 u107 107) u109 109) u127 127),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u112 (R u111 Z2482 111) 112),(R (R Z4203 u32 32) u96 96),(R (R Z6154 u10 10) u46 46)⟩,⟨(R u79 Z637 79),(R u53 Z2762 53),(R (R Z5235 u32 32) u96 96),(R u79 Z637 79)⟩,⟨Z1186,Z3072,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1186⟩,⟨(R (R Z1762 u106 106) u114 114),Z3596,(R (R (R Z5623 u32 32) u96 96) u107 107),(R (R Z1762 u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z172 68),Z2581,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z6650 u64 64)⟩,⟨(R (R Z914 u90 90) u114 114),Z2878,(R (R Z5260 u103 103) u109 109),(R (R Z914 u90 90) u114 114)⟩,⟨Z1290,(R (R Z3179 u46 46) u64 64),(R (R Z5536 u103 103) u114 114),Z1290⟩,⟨(R u53 Z1874 53),Z3719,(R (R (R Z5649 u32 32) u96 96) u127 127),(R u53 Z1874 53)⟩⟩,⟨⟨Z281,Z2709,(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z7081 u10 10) u64 64)⟩,⟨(R u68 Z1016 68),(R u57 Z2928 57),(R Z5306 u127 127),(R u68 Z1016 68)⟩,⟨Z1476,(R Z3237 u47 47),(R Z5563 u109 109),Z1476⟩,⟨(R Z1976 u118 118),Z3801,(R Z5748 u103 103),(R Z1976 u118 118)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u53 Z2735 53),(R (R Z5115 u32 32) u96 96),(R Z7430 u46 46)⟩,⟨Z1090,(R u57 Z2953 57),(R (R (R Z5364 u90 90) u103 103) u107 107),Z1090⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z3430,(R (R (R Z5604 u32 32) u96 96) u103 103),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2161 u10 10) u46 46),Z3875,(R (R Z5810 u107 107) u127 127),(R (R Z2161 u10 10) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2242,Z3881,(R (R Z5831 u109 109) u127 127)⟩,⟨(R u4 Z554 4),(R u117 Z2748 117),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z7545 u64 64)⟩,⟨Z1116,Z2999,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1116⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z3527,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u112 (R u111 Z2489 111) 112),(R (R Z4270 u90 90) u103 103),Z6330⟩,⟨(R (R Z678 u10 10) u46 46),(R u53 Z2817 53),(R (R (R Z5241 u32 32) u96 96) u114 114),(R (R Z678 u10 10) u46 46)⟩,⟨(R Z1230 u96 96),Z3100,(R (R Z5517 u32 32) u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z1813 u103 103) u107 107),Z3671,(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z1813 u103 103) u107 107)⟩⟩,⟨⟨(R u65 Z206 65),Z2639,(R (R Z4454 u32 32) u96 96),(R Z6710 u64 64)⟩,⟨Z970,(R Z2909 u118 118),(R (R Z5276 u106 106) u127 127),Z970⟩,⟨(R u91 Z1391 91),Z3197,(R (R Z5542 u106 106) u107 107),(R u91 Z1391 91)⟩,⟨(R u117 Z1903 117),Z3738,(R (R Z5686 u109 109) u127 127),(R u117 Z1903 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z2716 u114 114),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R (R Z7094 u10 10) u64 64)⟩,⟨(R u53 Z1043 53),(R u121 Z2936 121),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R u53 Z1043 53)⟩,⟨Z1500,Z3319,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1500⟩,⟨Z2033,Z3829,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2033⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z2316 u46 46) u47 47),Z3885,(R Z6026 u64 64)⟩,⟨(R u68 Z583 68),(R u53 Z2755 53),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u68 Z583 68)⟩,⟨(R Z1127 u118 118),(R u57 Z3010 57),(R (R Z5392 u90 90) u109 109),(R Z1127 u118 118)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3563,(R (R (R Z5614 u32 32) u96 96) u106 106),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u68 Z165 68),(R u112 Z2497 112),(R (R Z4309 u90 90) u127 127),(R Z6434 u46 46)⟩,⟨(R u111 (R u79 Z750 79) 111),(R u53 Z2822 53),(R (R Z5245 u32 32) u96 96),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1235,(R u57 (R u53 Z3110 53) 57),(R Z5521 u103 103),Z1235⟩,⟨(R u4 Z1837 4),Z3684,(R (R (R Z5639 u32 32) u96 96) u114 114),(R u4 Z1837 4)⟩⟩,⟨⟨Z248,Z2666,(R (R (R Z4466 u32 32) u96 96) u127 127),(R (R Z6747 u10 10) u64 64)⟩,⟨(R u68 Z1002 68),(R u57 Z2917 57),(R Z5288 u109 109),(R u68 Z1002 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z3206 u118 118),(R (R Z5553 u107 107) u114 114),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z1945 u46 46),Z3763,(R (R (R Z5717 u103 103) u107 107) u109 109),(R Z1945 u46 46)⟩⟩,⟨⟨(R u65 Z415 65),(R u53 Z2722 53),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z7151 u10 10) u64 64)⟩,⟨(R u117 Z1067 117),Z2946,(R (R (R Z5347 u32 32) u90 90) u96 96),(R u117 Z1067 117)⟩,⟨Z1508,Z3341,(R (R Z5594 u32 32) u96 96),Z1508⟩,⟨(R u57 Z2086 57),Z3840,(R (R Z5792 u107 107) u109 109),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z2321 u47 47),Z4170,(R Z6146 u10 10)⟩,⟨Z599,(R u53 Z2759 53),(R (R (R Z5195 u32 32) u90 90) u96 96),Z599⟩,⟨Z1179,(R u121 (R u91 Z3029 91) 121),(R (R Z5411 u90 90) u127 127),Z1179⟩,⟨(R u65 Z1703 65),Z3593,(R (R (R Z5620 u32 32) u96 96) u107 107),(R u65 Z1703 65)⟩⟩,⟨⟨(R u68 Z169 68),(R u121 (R u117 Z2544 117) 121),(R (R Z4422 u32 32) u96 96),(R Z6530 u64 64)⟩,⟨(R u65 Z840 65),Z2859,(R Z5257 u127 127),(R u65 Z840 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 (R u117 Z3136 117) 121),(R (R Z5532 u103 103) u106 106),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u68 Z1863 68),Z3713,(R (R Z5644 u32 32) u96 96),(R u68 Z1863 68)⟩⟩,⟨⟨Z277,Z2673,Z4702,(R (R Z7064 u10 10) u46 46)⟩,⟨(R u68 Z1012 68),(R u57 Z2922 57),(R Z5300 u114 114),(R u68 Z1012 68)⟩,⟨Z1471,(R Z3233 u64 64),(R (R Z5558 u107 107) u127 127),Z1471⟩,⟨(R Z1971 u118 118),Z3780,(R (R (R Z5726 u103 103) u109 109) u114 114),(R Z1971 u118 118)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R u53 Z2729 53),(R (R Z5060 u32 32) u96 96),(R (R Z7172 u10 10) u64 64)⟩,⟨Z1079,(R u57 Z2950 57),(R (R Z5355 u90 90) u109 109),Z1079⟩,⟨Z1518,Z3385,(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z1518⟩,⟨Z2138,Z3868,(R (R Z5802 u107 107) u114 114),Z2138⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u112 (R u111 Z2483 111) 112),(R Z4249 u127 127),(R (R Z6166 u10 10) u64 64)⟩,⟨(R u79 Z639 79),(R u53 Z2763 53),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u79 Z639 79)⟩,⟨(R Z1203 u32 32),(R Z3073 u64 64),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1203 u32 32)⟩,⟨(R (R Z1763 u106 106) u114 114),Z3611,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R (R Z1763 u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z173 68),Z2582,(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z6673 u46 46)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2880 u64 64),(R Z5266 u103 103),(R (R Z916 u90 90) u114 114)⟩,⟨(R Z1311 u10 10),(R Z3180 u64 64),(R Z5538 u103 103),(R Z1311 u10 10)⟩,⟨(R u53 Z1879 53),Z3721,(R (R (R Z5651 u32 32) u96 96) u127 127),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z302 u15 15),Z2710,(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103),(R Z7083 u10 10)⟩,⟨Z1023,(R u57 Z2929 57),(R Z5311 u127 127),Z1023⟩,⟨Z1479,Z3301,(R (R Z5565 u109 109) u127 127),Z1479⟩,⟨(R Z1998 u47 47),Z3806,(R (R Z5751 u103 103) u127 127),(R Z1998 u47 47)⟩⟩,⟨⟨Z493,(R u53 Z2736 53),(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z7433 u64 64)⟩,⟨Z1092,(R u57 Z2954 57),(R (R Z5369 u90 90) u103 103),Z1092⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z3451,(R (R (R Z5605 u32 32) u96 96) u103 103),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2198,Z3876,(R (R Z5813 u107 107) u127 127),Z2198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2245,Z3882,(R (R Z5834 u109 109) u127 127)⟩,⟨(R u4 Z555 4),(R u117 Z2751 117),(R (R Z5122 u32 32) u96 96),(R u4 Z555 4)⟩,⟨Z1119,(R u57 Z3000 57),(R (R Z5387 u90 90) u107 107),Z1119⟩,⟨(R u91 Z1590 91),Z3530,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u91 Z1590 91)⟩⟩,⟨⟨(R u4 Z158 4),(R u112 (R u111 Z2490 111) 112),(R (R Z4274 u90 90) u106 106),(R Z6334 u46 46)⟩,⟨(R u111 (R u79 Z735 79) 111),(R u53 Z2818 53),(R (R Z5242 u32 32) u96 96),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1232 u96 96),Z3101,(R (R Z5518 u32 32) u96 96),(R Z1232 u96 96)⟩,⟨(R Z1814 u103 103),Z3674,(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1814 u103 103)⟩⟩,⟨⟨(R u65 Z207 65),Z2660,(R (R Z4455 u32 32) u96 96),(R Z6734 u10 10)⟩,⟨(R u4 Z982 4),(R Z2911 u118 118),(R (R Z5277 u107 107) u109 109),(R u4 Z982 4)⟩,⟨(R u91 Z1392 91),Z3200,(R (R Z5543 u106 106) u109 109),(R u91 Z1392 91)⟩,⟨(R (R Z1919 u103 103) u109 109),Z3739,(R (R (R Z5708 u103 103) u106 106) u107 107),(R (R Z1919 u103 103) u109 109)⟩⟩,⟨⟨(R u68 Z372 68),Z2717,(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z7114 u10 10) u46 46)⟩,⟨(R u117 Z1053 117),(R u121 Z2938 121),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u117 Z1053 117)⟩,⟨Z1505,Z3331,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1505⟩,⟨Z2036,Z3830,(R (R Z5782 u106 106) u127 127),Z2036⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z2318 u46 46) u47 47),Z3886,(R Z6114 u10 10)⟩,⟨(R u68 Z586 68),(R u53 Z2756 53),(R (R Z5156 u106 106) u127 127),(R u68 Z586 68)⟩,⟨(R Z1128 u118 118),(R u57 Z3011 57),(R (R Z5393 u90 90) u109 109),(R Z1128 u118 118)⟩,⟨(R u1 Z1663 1),Z3566,(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R u1 Z1663 1)⟩⟩,⟨⟨(R u68 Z166 68),(R u112 Z2506 112),(R (R Z4370 u32 32) u96 96),(R Z6477 u46 46)⟩,⟨(R u79 Z752 79),(R u117 Z2833 117),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u79 Z752 79)⟩,⟨(R u57 Z1242 57),(R u57 (R u53 Z3116 53) 57),(R Z5523 u107 107),(R u57 Z1242 57)⟩,⟨(R u68 Z1854 68),Z3707,(R (R (R Z5640 u32 32) u96 96) u114 114),(R u68 Z1854 68)⟩⟩,⟨⟨Z249,Z2667,(R (R Z4530 u103 103) u114 114),Z6794⟩,⟨(R u68 Z1004 68),(R u57 Z2918 57),(R Z5289 u109 109),(R u68 Z1004 68)⟩,⟨Z1447,(R Z3208 u118 118),(R Z5555 u107 107),Z1447⟩,⟨(R Z1948 u46 46),Z3775,(R (R Z5721 u103 103) u107 107),(R Z1948 u46 46)⟩⟩,⟨⟨(R u65 Z418 65),(R u53 Z2724 53),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R (R Z7159 u10 10) u46 46)⟩,⟨(R u117 Z1069 117),(R u57 Z2947 57),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u117 Z1069 117)⟩,⟨Z1509,Z3353,(R (R Z5595 u32 32) u96 96),Z1509⟩,⟨(R u57 Z2089 57),Z3854,(R (R Z5793 u107 107) u109 109),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u112 Z2388 112),(R (R Z4201 u32 32) u96 96),(R Z6150 u10 10)⟩,⟨Z606,(R u53 Z2760 53),(R (R Z5207 u90 90) u127 127),Z606⟩,⟨Z1181,(R u121 (R u91 Z3040 91) 121),(R (R Z5414 u90 90) u127 127),Z1181⟩,⟨Z1712,Z3594,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1712⟩⟩,⟨⟨(R u68 Z170 68),(R u121 (R u117 Z2550 117) 121),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z6626 u64 64)⟩,⟨Z882,Z2869,(R (R Z5258 u103 103) u106 106),Z882⟩,⟨(R u121 Z1279 121),(R u121 (R u117 Z3149 117) 121),(R (R Z5533 u103 103) u107 107),(R u121 Z1279 121)⟩,⟨(R u68 Z1864 68),Z3715,(R (R Z5647 u32 32) u96 96),(R u68 Z1864 68)⟩⟩,⟨⟨(R Z279 u78 78),Z2677,(R Z4725 u127 127),(R (R Z7067 u10 10) u64 64)⟩,⟨(R u68 Z1013 68),(R u57 Z2926 57),(R (R Z5302 u114 114) u127 127),(R u68 Z1013 68)⟩,⟨Z1472,(R (R Z3234 u47 47) u64 64),(R (R Z5560 u109 109) u114 114),Z1472⟩,⟨(R Z1974 u118 118),Z3787,(R (R Z5729 u103 103) u109 109),(R Z1974 u118 118)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R u53 Z2731 53),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z7339 u46 46)⟩,⟨Z1087,(R u57 Z2951 57),(R (R Z5362 u90 90) u127 127),Z1087⟩,⟨Z1519,Z3424,(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),Z1519⟩,⟨(R Z2157 u46 46),Z3873,(R Z5807 u107 107),(R Z2157 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u112 (R u111 Z2484 111) 112),(R Z4258 u90 90),(R Z6218 u46 46)⟩,⟨Z654,(R u53 Z2808 53),(R (R (R Z5237 u32 32) u96 96) u106 106),Z654⟩,⟨(R Z1208 u32 32),(R Z3074 u64 64),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z1208 u32 32)⟩,⟨Z1765,Z3613,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1765⟩⟩,⟨⟨(R u68 Z174 68),Z2585,(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z6674 u46 46)⟩,⟨Z917,(R Z2881 u64 64),(R (R Z5267 u103 103) u127 127),Z917⟩,⟨(R u91 Z1388 91),(R (R Z3181 u46 46) u64 64),(R Z5539 u103 103),(R u91 Z1388 91)⟩,⟨(R u53 Z1885 53),Z3733,(R (R (R Z5652 u32 32) u96 96) u127 127),(R u53 Z1885 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z2713 u114 114),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z7085 u10 10)⟩,⟨(R u53 Z1027 53),(R u121 Z2930 121),(R (R Z5329 u90 90) u103 103),(R u53 Z1027 53)⟩,⟨Z1495,(R u112 Z3302 112),(R (R Z5576 u114 114) u127 127),Z1495⟩,⟨(R Z2001 u47 47),Z3808,(R (R (R Z5753 u106 106) u107 107) u109 109),(R Z2001 u47 47)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R u117 Z2742 117),(R (R (R Z5117 u32 32) u96 96) u106 106),Z7502⟩,⟨Z1098,(R u57 Z2955 57),(R (R (R Z5372 u90 90) u103 103) u127 127),Z1098⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z3455,(R (R (R Z5606 u32 32) u96 96) u103 103),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2210 u47 47),Z3877,(R (R Z5815 u107 107) u127 127),(R Z2210 u47 47)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11650 ok11650)
