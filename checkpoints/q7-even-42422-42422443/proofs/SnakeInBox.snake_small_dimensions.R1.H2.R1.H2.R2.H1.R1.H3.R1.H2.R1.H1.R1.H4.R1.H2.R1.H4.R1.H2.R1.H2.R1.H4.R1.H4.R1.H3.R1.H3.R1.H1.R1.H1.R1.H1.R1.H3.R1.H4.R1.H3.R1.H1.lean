import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s23801 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138550948364346) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 6789122472035066576908) (lf 3959791659) (lf 3959791659)) (lf 44535523106831) (lf 8121147495)) (node (node (lf 3288473615) (lf 139654889193596) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 8117414147233648443406) (lf 11879702697) (lf 11879702697)) (lf 972895731106496662) (lf 1153061709118619838)) (node (node (lf 6107160603) (lf 1130524463084568602) (lf 6107160603) (lf 6107160603)) (node (lf 1548349) (lf 8117504225823265783834) (lf 1548349) (lf 1548349)) (lf 1099005867797004452) (lf 3293509)) (node (node (lf 88521290481808) (lf 140752723574840) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 8560118009296671146032) (lf 127007486173379) (lf 127007486173379)) (lf 1958095) (lf 95668115193886))) (node (node (node (lf 1253521) (lf 138552827412566) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 1153018271025725452) (lf 33538124849165) (lf 33538124849165)) (lf 1712209) (lf 66527500640313)) (node (node (lf 14027071633) (lf 1022431474018287628) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 7010483406417541988374) (lf 33538930286629) (lf 33538930286629)) (lf 16711885001) (lf 3260681)) (node (node (lf 4093911067) (lf 1022438072430329888) (lf 4093911067) (lf 4093911067)) (node (lf 138551150198956) (lf 8560081971703559094304) (lf 138551150198956) (lf 138551150198956)) (lf 66527500754985) (lf 3293529)) (node (node (lf 10773348927599102173218) (lf 1022435875420307518) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5973352521) (lf 7231970454783723536440) (lf 5973352521) (lf 5973352521)) (lf 17248690353) (lf 139648580960286))) (node (node (node (lf 13624270987) (lf 9298086866831360507980) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 8117459182130410602508) (lf 846773498580074636) (lf 846773498580074636)) (lf 1728707) (lf 136904835801273)) (node (node (lf 1482899) (lf 1022438071222370318) (lf 1482899) (lf 1482899)) (node (lf 4228177943) (lf 8117414151631694954518) (lf 4228177943) (lf 4228177943)) (lf 68725718605901) (lf 3244321)) (node (node (lf 2214846487) (lf 1022413883576811558) (lf 2214846487) (lf 2214846487)) (node (lf 139650796044462) (lf 1153025968949411872) (lf 139650796044462) (lf 139650796044462)) (lf 909421) (lf 3457383)) (node (node (lf 10847144907794660253730) (lf 140754334302278) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13758980291) (lf 1153025970828460092) (lf 13758980291) (lf 13758980291)) (lf 2056437) (lf 119858310889516))) (node (node (node (lf 43433863553039) (lf 138552290541646) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904783) (lf 7010456380421731205134) (lf 105015105904783) (lf 105015105904783)) (lf 2007237) (lf 14020088513050675347516)) (node (node (lf 5972893719) (lf 1044959918186889238) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 8117315074638915878938) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8523538463) (lf 3424565)) (node (node (lf 88521357582479) (lf 1022431476434206768) (lf 88521357582479) (lf 88521357582479)) (node (lf 1459221259950293061) (lf 8117504231320823922724) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1663147) (lf 3187075)) (node (node (lf 3825606697) (lf 6124994649384040972300) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 8560226106682844512324) (lf 114912724082885) (lf 114912724082885)) (lf 8389599349) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 138550948364346) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 8117288045344570212364) (lf 12550774955) (lf 12550774955)) (lf 114912858300559) (lf 8523800663)) (node (node (lf 5435957261) (lf 1130488178260787212) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 1153035863346249742) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108003719927611542) (lf 17249067261)) (node (node (lf 120407194820755) (lf 1022407286104293408) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860077) (lf 6493992592248802672672) (lf 68723570860077) (lf 68723570860077)) (lf 108203214782563847118798886) (lf 3227975)) (node (node (lf 10805772432) (lf 1130517868296405052) (lf 10805772432) (lf 10805772432)) (node (lf 1035941177416278210) (lf 1153024870511509552) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16040911023) (lf 102265185058846))) (node (node (node (lf 1646745) (lf 138553095848026) (lf 1646745) (lf 1646745)) (node (lf 103915728511147) (lf 8117396131735627300876) (lf 103915728511147) (lf 103915728511147)) (lf 1513254010118275088) (lf 141303956299993)) (node (node (lf 1812127763) (lf 1044959917515800588) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 1153009475603660822) (lf 101716973740197) (lf 101716973740197)) (lf 6241869851) (lf 3162383)) (node (node (lf 6241624091) (lf 140754333990944) (lf 6241624091) (lf 6241624091)) (node (lf 4228341791) (lf 7231952427191074488352) (lf 4228341791) (lf 4228341791)) (lf 15638257893) (lf 3473755)) (node (node (lf 99517413499043) (lf 140752723623998) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 8117423177522647384120) (lf 14027399367) (lf 14027399367)) (lf 140753461969072) (lf 95669054717996))) (node (node (node (lf 1155085) (lf 126457528238156) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 8560280119092047478796) (lf 34637904994319) (lf 34637904994319)) (lf 14430134419) (lf 9187586568371679461560)) (node (node (lf 5838725143) (lf 1022405086409916438) (lf 5838725143) (lf 5838725143)) (node (lf 11511308765289616048152) (lf 8117504223624242528278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14832853197) (lf 3309861)) (node (node (lf 17044242358287) (lf 1022424878693253158) (lf 17044242358287) (lf 17044242358287)) (node (lf 1597507) (lf 8117504229121800667168) (lf 1597507) (lf 1597507)) (lf 909355) (lf 3359083)) (node (node (lf 1035923583082487970) (lf 140754334384208) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14698537163) (lf 1153030368875036732) (lf 14698537163) (lf 14698537163)) (lf 2056439) (lf 102266258800686))) (node (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 7010483402019495477262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5973401671) (lf 141304224719037)) (node (node (lf 1253527) (lf 1022407285701640218) (lf 1253527) (lf 1253527)) (node (lf 105016045559963) (lf 7969822186842263846938) (lf 105016045559963) (lf 105016045559963)) (lf 827491) (lf 3309881)) (node (node (lf 105014032031895) (lf 1044959919931719728) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369576645) (lf 8560081975002093977638) (lf 15369576645) (lf 15369576645)) (lf 8389501005) (lf 3416479)) (node (node (lf 11879653543) (lf 8117243009348296425484) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 1153035867104346182) (lf 121509793849485) (lf 121509793849485)) (lf 8389566517) (lf 119858847760436)))) (node (node (node (node (lf 1597603) (lf 126457528238156) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 8117306059743079727116) (lf 11745452171) (lf 11745452171)) (lf 113813078204559) (lf 17114800375)) (node (node (lf 9731956877) (lf 1022408384273760268) (lf 9731956877) (lf 9731956877)) (node (lf 483379) (lf 6789095455934860443670) (lf 483379) (lf 483379)) (lf 1549304248486510616) (lf 3195139)) (node (node (lf 120409073868947) (lf 1022420480244023328) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 7010510433512864399392) (lf 8389107765) (lf 8389107765)) (lf 128108608413863) (lf 3178833)) (node (node (lf 11476983971) (lf 1130524465366270012) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8117450194722365145136) (lf 1646665) (lf 1646665)) (lf 17248936169) (lf 139648580960286))) (node (node (node (lf 1006739467) (lf 2031736) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 7969840193544191967244) (lf 103915728511141) (lf 103915728511141)) (lf 14027448465) (lf 136905775325369)) (node (node (lf 1728659) (lf 1022401787338113038) (lf 1728659) (lf 1728659)) (node (lf 103916265447589) (lf 6936804516513626652694) (lf 103916265447589) (lf 103916265447589)) (lf 121510733373595) (lf 3326223)) (node (node (lf 6241624077) (lf 1022420480512458788) (lf 6241624077) (lf 6241624077)) (node (lf 69823216705567) (lf 1153022670414479392) (lf 69823216705567) (lf 69823216705567)) (lf 15638257833) (lf 3244383)) (node (node (lf 125906229502117) (lf 1022435875822960708) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1153040264211398712) (lf 14564270277) (lf 14564270277)) (lf 958515) (lf 113261241024556))) (node (node (node (lf 112711552835723) (lf 8043744299713359953998) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 6789077437138304417806) (lf 97318524510375) (lf 97318524510375)) (lf 1810643) (lf 1040507)) (node (node (lf 86871620378770) (lf 1022418280549646358) (lf 86871620378770) (lf 86871620378770)) (node (lf 136351858458792) (lf 6789122479731647971354) (lf 136351858458792) (lf 136351858458792)) (lf 6107619407) (lf 3457325)) (node (node (lf 4228112411) (lf 1022438072832983078) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 8117315080136474017828) (lf 13624729795) (lf 13624729795)) (lf 1958115) (lf 3285391)) (node (node (lf 1384489) (lf 140754334449752) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 1153042463503122492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056419) (lf 1425454))) (node (node (node (lf 783713206245908618) (lf 125358956118106) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 8560009904213916385294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441748167) (lf 9445872513900345000124)) (node (node (lf 1319065) (lf 1022420479841370138) (lf 1319065) (lf 1319065)) (node (lf 105015911276699) (lf 7969840201240773361690) (lf 105015911276699) (lf 105015911276699)) (lf 1859779) (lf 3473723)) (node (node (lf 720663361889681550) (lf 1022421581366280248) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 56630687948871) (lf 7010609516003201613862) (lf 56630687948871) (lf 56630687948871)) (lf 8523735143) (lf 3383707)) (node (node (lf 12416524453) (lf 6789095450437302304780) (lf 12416524453) (lf 12416524453)) (lf 121509793800333) (lf 2040053) (lf 139650057355316)))) (node (node (node (node (lf 598033) (lf 138552290541646) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 8117315066942334484492) (lf 1417261) (lf 1417261)) (lf 8781587041621250719886) (lf 17114783959)) (node (node (lf 10805715085) (lf 1130506869958737932) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1153006177068728342) (lf 12550824099) (lf 12550824099)) (lf 14564384969) (lf 3383707)) (node (node (lf 981886983952621714) (lf 1022424878290599968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 6789194540624220913696) (lf 139100906021037) (lf 139100906021037)) (lf 9076870067985174806694) (lf 3342673)) (node (node (lf 1351717) (lf 1022424880303865918) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1153035865627951152) (lf 7047028807) (lf 7047028807)) (lf 16040730801) (lf 119857371365406))) (node (node (node (lf 11476770955) (lf 139654620758136) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580123812) (lf 8117423153333391573004) (lf 846773498580123812) (lf 846773498580123812)) (lf 1728595) (lf 136905641238713)) (node (node (lf 12013756563) (lf 1022420479036063758) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1153022669743390742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1126020867820175514) (lf 3277079)) (node (node (lf 34636831121435) (lf 1022438072698765348) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 8560136014899087638560) (lf 140200551866543) (lf 140200551866543)) (lf 136904835899593) (lf 3375461)) (node (node (lf 1026919682631049378) (lf 1022431477910601798) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638143177) (lf 7674701321951836094524) (lf 15638143177) (lf 15638143177)) (lf 811059) (lf 138550008840236))) (node (node (node (lf 918828891648401546) (lf 119860592590926) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524477583) (lf 8117243010447808053262) (lf 97318524477583) (lf 97318524477583)) (lf 1777861) (lf 2089211)) (node (node (lf 117658348609682) (lf 1022431474689376278) (lf 117658348609682) (lf 117658348609682)) (node (lf 34638710399003) (lf 8117288053041151606810) (lf 34638710399003) (lf 34638710399003)) (lf 6107553823) (lf 3211569)) (node (node (lf 4228112399) (lf 1022418282294476848) (lf 4228112399) (lf 4228112399)) (node (lf 1613893) (lf 7010609514903689986084) (lf 1613893) (lf 1613893)) (lf 1859787) (lf 3539315)) (node (node (lf 7046766631) (lf 140753059471464) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 8117540274411494113342) (lf 51132727140421) (lf 51132727140421)) (lf 1859763) (lf 9150503890549486485550))) (node (node (node (lf 927837191354310794) (lf 9150612001129799385178) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1369121227708629008) (lf 1153018271159943182) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 135804250415255) (lf 141304358953151)) (node (node (lf 14563942553) (lf 1022425977399590938) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 8117423161029972967450) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076771388835266596) (lf 3547567)) (node (node (lf 855771350710796430) (lf 1022435875017654328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504854519879) (lf 8117504232420335550502) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 8523735087) (lf 3539327)) (node (node (lf 15637881001) (lf 8117261023746805940236) (lf 15637881001) (lf 15637881001)) (lf 990904631520952460) (lf 16980549813) (lf 119859250413626))))) (node (node (node (node (node (lf 548875) (lf 139650460008506) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 6936696424625011425292) (lf 3959808043) (lf 3959808043)) (lf 5436465167) (lf 8121147479)) (node (node (lf 5435957263) (lf 1022395190134030348) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 1153024868229808142) (lf 11879702673) (lf 11879702673)) (lf 1108004270019068054) (lf 1153061709118554302)) (node (node (lf 6107389979) (lf 1044959918455324698) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 8117540254620284813338) (lf 4094124085) (lf 4094124085)) (lf 1099004218327990436) (lf 3342661)) (node (node (lf 10805821592) (lf 140754334187576) (lf 10805821592) (lf 10805821592)) (node (lf 127008023044291) (lf 1153022671488221232) (lf 127008023044291) (lf 127008023044291)) (lf 1958063) (lf 8412499010814847860766))) (node (node (node (lf 1384593) (lf 139652339056726) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 6936804511016068513804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12396576851988690042896) (lf 13872496543863466164312)) (node (node (lf 14027202705) (lf 1022435872064864268) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 7969714098252183502870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711884953) (lf 3293449)) (node (node (lf 6241394715) (lf 1130524463487221792) (lf 6241394715) (lf 6241394715)) (node (lf 138551150149804) (lf 1153018272367902752) (lf 138551150149804) (lf 138551150149804)) (lf 13282128667113555558440) (lf 3342681)) (node (node (lf 10773348927599370633253) (lf 1022438074443595838) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 7047094345) (lf 7674692312553558081592) (lf 7047094345) (lf 7047094345)) (lf 140753462165712) (lf 8486529181489698734110))) (node (node (node (lf 11476885643) (lf 117661435084876) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 8117504218126684389388) (lf 1433647) (lf 1433647)) (lf 1728659) (lf 9445854497302812360920)) (node (node (lf 1482905) (lf 140752723230734) (lf 1482905) (lf 1482905)) (node (lf 11437512784544570687526) (lf 1153024868766679062) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 6241869901) (lf 3277089)) (node (node (lf 34636831121423) (lf 1022418281623388198) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044446) (lf 8117450185926272122912) (lf 139650796044446) (lf 139650796044446)) (lf 893027) (lf 3211625)) (node (node (lf 96218610196643) (lf 1022435876628267088) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698520779) (lf 1153029269363392572) (lf 14698520779) (lf 14698520779)) (lf 2007267) (lf 138550008840236))) (node (node (node (lf 9961448981879765196810) (lf 139651802185806) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015105872015) (lf 6493974567954688507918) (lf 105015105872015) (lf 105015105872015)) (lf 1098999269854691524) (lf 14020088513050675216444)) (node (node (lf 3825475609) (lf 140752723296278) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 8117360110635189665818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523472927) (lf 3424567)) (node (node (lf 105014166282391) (lf 1022435874480783408) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 6789194543922755797030) (lf 13758931139) (lf 13758931139)) (lf 1126030763894587562) (lf 3219847)) (node (node (lf 7046832169) (lf 6789077436038792790028) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 1153035866970128452) (lf 121510062301387) (lf 121510062301387)) (lf 8121131109) (lf 139649654702126)))) (node (node (node (node (lf 1597579) (lf 139650460008506) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8560009903114404757516) (lf 11611234443) (lf 11611234443)) (lf 131405666967751) (lf 1040503)) (node (node (lf 3288604689) (lf 1022405085738827788) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1153042460416114702) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 17249067257)) (node (node (lf 102815008776331) (lf 1022408385615937568) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107771) (lf 6789140497428692369440) (lf 8389107771) (lf 8389107771)) (lf 108203214782563297027211302) (lf 3260743)) (node (node (lf 2617548835) (lf 1022435875286089788) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789314) (lf 8117423173124600873008) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17114718415) (lf 1294366))) (node (node (node (lf 1646761) (lf 139652607492186) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 8560117989505461846028) (lf 97318390292621) (lf 97318390292621)) (lf 14027448525) (lf 141303956299961)) (node (node (lf 1237139) (lf 140752723214348) (lf 1237139) (lf 1237139)) (node (lf 12416622771) (lf 8117315072439892623382) (lf 12416622771) (lf 12416622771)) (lf 104576584816600607743361050) (lf 3244303)) (node (node (lf 4093911053) (lf 1022408385884373028) (lf 4093911053) (lf 4093911053)) (node (lf 8523341883) (lf 7674674284960909033504) (lf 8523341883) (lf 8523341883)) (lf 136904835916005) (lf 3490139)) (node (node (lf 125905692565667) (lf 140754334236734) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 1153025970560024632) (lf 14564270279) (lf 14564270279)) (lf 140753059315888) (lf 98967589650476))) (node (node (node (lf 5167751181) (lf 138552156323916) (lf 5167751181) (lf 5167751181)) (node (lf 34637770711055) (lf 1153042460281896972) (lf 34637770711055) (lf 34637770711055)) (lf 14698569923) (lf 9445854497302006923448)) (node (node (lf 10256777031044749778962) (lf 1022407285433204758) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 136901614280873) (lf 1153035863883120662) (lf 136901614280873) (lf 136901614280873)) (lf 16980353243) (lf 3211559)) (node (node (lf 34636696870935) (lf 1022425978204897318) (lf 34636696870935) (lf 34636696870935)) (node (lf 4765294659) (lf 8117540257918819696672) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3391851)) (node (node (lf 126455112851618) (lf 1022438076188426328) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893197963) (lf 1153035866433257532) (lf 13893197963) (lf 13893197963)) (lf 2023651) (lf 112161863598126))) (node (node (node (lf 113810124972175) (lf 138552827412566) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 7674566188674247294990) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973401623) (lf 141304224522429)) (node (node (lf 10805780631) (lf 1022408385213284378) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 8117396139432208695322) (lf 103916399648923) (lf 103916399648923)) (lf 843875) (lf 3359035)) (node (node (lf 105014032031887) (lf 140752723509296) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369609413) (lf 1153018272770555942) (lf 15369609413) (lf 15369609413)) (lf 8389500973) (lf 3441021)) (node (node (lf 12416524455) (lf 1153003977374351372) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 8560262142076933308496) (lf 121510062301381) (lf 121510062301381)) (lf 7852564533) (lf 1474612)))) (node (node (node (node (lf 106663500726410) (lf 138552156323916) (lf 106663500726410) (lf 106663500726410)) (node (lf 12550758563) (lf 1153011673955860492) (lf 12550758563) (lf 12550758563)) (lf 131405532684431) (lf 16712130791)) (node (node (lf 10805715087) (lf 1022413881831981068) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 6936669408524805292054) (lf 12550840499) (lf 12550840499)) (lf 12691900403601495359512) (lf 3326211)) (node (node (lf 120409073868939) (lf 1130506871300915232) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 8117315077937450762272) (lf 8389107757) (lf 8389107757)) (lf 131407143297191) (lf 3211601)) (node (node (lf 12013854883) (lf 1044959920737026108) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1153029268558086192) (lf 4899528773) (lf 4899528773)) (lf 16040927441) (lf 113260301500446))) (node (node (node (lf 1812062219) (lf 2064508) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 8117414146134136815628) (lf 97318390243469) (lf 97318390243469)) (lf 14027432137) (lf 141303956283625)) (node (node (lf 10403111059) (lf 1022405085873045518) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 7010591492808599076886) (lf 12685090997) (lf 12685090997)) (lf 120410684874907) (lf 3162391)) (node (node (lf 1302559) (lf 1022421580024102948) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 7010609512704666730528) (lf 8523341871) (lf 8523341871)) (lf 136904835915977) (lf 3277151)) (node (node (lf 810742502202319010) (lf 1022438074846249028) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15638012101) (lf 1153042463234687032) (lf 15638012101) (lf 15638012101)) (lf 974947) (lf 119858310889516))) (node (node (node (lf 112711552868493) (lf 117661569302606) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155307) (lf 6936651389728249266190) (lf 105015240155307) (lf 105015240155307)) (lf 1728709) (lf 1007707)) (node (node (lf 963857191877664914) (lf 1022420479572934678) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 136351858458776) (lf 6936696432321592819738) (lf 136351858458776) (lf 136351858458776)) (lf 8523571287) (lf 3408175)) (node (node (lf 34636696838159) (lf 1130524463889874982) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 8117360116132747804708) (lf 14161600707) (lf 14161600707)) (lf 2056431) (lf 3482023)) (node (node (lf 2751782949) (lf 1044959922884509788) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1153049060572987452) (lf 1679437) (lf 1679437)) (lf 2056403) (lf 136351119769646))) (node (node (node (lf 927828394321764490) (lf 138553095848026) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 1153009475066789902) (lf 1450033) (lf 1450033)) (lf 119311441748119) (lf 1139548161054572732)) (node (node (lf 1515673) (lf 1130506870898262042) (lf 1515673) (lf 1515673)) (node (lf 105015911211163) (lf 8117414153830718210074) (lf 105015911211163) (lf 105015911211163)) (lf 1859747) (lf 3506491)) (node (node (lf 855771900802187414) (lf 1022424879901212728) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12027664488512367419458) (lf 8117414160427787976742) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 7449927759) (lf 3408255)) (node (node (lf 15637749925) (lf 6936669403027247153164) (lf 15637749925) (lf 15637749925)) (lf 990906280989769924) (lf 16712114357) (lf 117659824472116)))) (node (node (node (node (lf 598041) (lf 1753174) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 1153012773467504652) (lf 33538393350181) (lf 33538393350181)) (lf 1071971074416656526) (lf 16577781975)) (node (node (lf 11879456909) (lf 1022421578413490188) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 6125039690877872898070) (lf 12550824083) (lf 12550824083)) (lf 16711885015) (lf 3178761)) (node (node (lf 981886983952621706) (lf 1022425977802244128) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139100905971885) (lf 6936768493214165762080) (lf 139100905971885) (lf 139100905971885)) (lf 1908841) (lf 3178841)) (node (node (lf 55528894341157) (lf 1022425979815510078) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1153040263674527792) (lf 5436416069) (lf 5436416069)) (lf 17248886993) (lf 125354929586206))) (node (node (node (lf 13624254603) (lf 139654889193596) (lf 13624254603) (lf 13624254603)) (node (lf 792728653582860428) (lf 1153025967607234572) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107619411) (lf 141303956185305)) (node (node (lf 14161240211) (lf 1022424877082640398) (lf 14161240211) (lf 14161240211)) (node (lf 4228325415) (lf 7010609507207108591638) (lf 4228325415) (lf 4228325415)) (lf 9224362949183415074970) (lf 3293463)) (node (node (lf 2214846491) (lf 1130524463755657252) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 1153024869437767712) (lf 140200551866527) (lf 140200551866527)) (lf 16712016073) (lf 3457381)) (node (node (lf 1026919682631073957) (lf 1022435875957178438) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5302231115) (lf 7969849227131725791292) (lf 5302231115) (lf 5302231115)) (lf 679987) (lf 139649520484396))) (node (node (node (lf 112161729912970) (lf 9298140911126400680014) (lf 112161729912970) (lf 112161729912970)) (node (lf 131403519221927) (lf 8559964868217642598414) (lf 131403519221927) (lf 131403519221927)) (lf 2007257) (lf 2056411)) (node (node (lf 1253401) (lf 1022435872735952918) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1153009475872096282) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8523571231) (lf 3244337)) (node (node (lf 88521357615255) (lf 1022420481317765168) (lf 88521357615255) (lf 88521357615255)) (node (lf 1459208065542299714) (lf 1153024869706203172) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1859755) (lf 3252619)) (node (node (lf 3288670245) (lf 5903597691702104670220) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1153042463637340222) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 113261375242286))) (node (node (node (lf 1187857) (lf 9298185953719744233562) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 6936804512115580141582) (lf 97318524526761) (lf 97318524526761)) (lf 118211661586583) (lf 141304358887615)) (node (node (lf 14564139161) (lf 1022431474957811738) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 1153025968546758682) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 134705812644005) (lf 3178821)) (node (node (lf 1318945) (lf 1022438074040942648) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 1153035864956862502) (lf 118210990497987) (lf 118210990497987)) (lf 7449731119) (lf 6420241643651337650206)) (node (node (lf 8560118009301034123428) (lf 8559982881516640485388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 990906280989720716) (lf 2007269) (lf 1523770))))) (node (node (node (node (node (lf 1161964990027153418) (lf 117660227125306) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 11745468587) (lf 7674566187574735667212) (lf 11745468587) (lf 11745468587)) (lf 5302181903) (lf 991351)) (node (node (lf 2214731789) (lf 1022399588180606988) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 1153025967741452302) (lf 11879686313) (lf 11879686313)) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (node (lf 50031738707979) (lf 140752723329050) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860085) (lf 8560280126788628873242) (lf 68723570860085) (lf 68723570860085)) (lf 57731273252903) (lf 3162439)) (node (node (lf 10805821584) (lf 1022424880169648188) (lf 10805821584) (lf 10805821584)) (node (lf 127008023109831) (lf 7010609521500759752752) (lf 127008023109831) (lf 127008023109831)) (lf 17114718439) (lf 9297942726354516951070))) (node (node (node (lf 1646737) (lf 1785946) (lf 1646737) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 7674674273965792755724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12396576851988690042896) (lf 13872496543863466164280)) (node (node (lf 7674638256168252850316) (lf 1022438071088152588) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716799950966136882) (lf 8117288050842128351254) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1117012018962432152) (lf 3326217)) (node (node (lf 4093861901) (lf 1044959918857977888) (lf 4093861901) (lf 4093861901)) (node (lf 1564735) (lf 6936804522011184791584) (lf 1564735) (lf 1564735)) (lf 13282196222757367775272) (lf 3359067)) (node (node (lf 99517145063587) (lf 1130524465500487742) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159881) (lf 8117414170323392626744) (lf 7047159881) (lf 7047159881)) (lf 140753462165680) (lf 9298185920734395400222))) (node (node (node (lf 13624369291) (lf 119860458373196) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 1153035863212032012) (lf 34637904994343) (lf 34637904994343)) (lf 14698602707) (lf 9445854497302812360888)) (node (node (lf 12080840850) (lf 140754333843470) (lf 12080840850) (lf 12080840850)) (node (lf 1515577) (lf 1153025968278323222) (lf 1515577) (lf 1515577)) (lf 8389369947) (lf 3195173)) (node (node (lf 2214846479) (lf 1022420480646676518) (lf 2214846479) (lf 2214846479)) (node (lf 1144019321196232862) (lf 8117459193125526880288) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 892971) (lf 3228009)) (node (node (lf 127005338427555) (lf 1022438075651555408) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 7969885255928744820796) (lf 13758980235) (lf 13758980235)) (lf 2007251) (lf 139649520484396))) (node (node (node (lf 9961593097067841052682) (lf 119861129461846) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 131404458745999) (lf 6789122473134578204686) (lf 131404458745999) (lf 131404458745999)) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 5972959257) (lf 1022405086678351898) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 1153018271965249562) (lf 105016045559987) (lf 105016045559987)) (lf 1576309353374924830) (lf 3227961)) (node (node (lf 105014166282383) (lf 1022438073504071728) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369543875) (lf 6936768496512700645414) (lf 15369543875) (lf 15369543875)) (lf 8389501029) (lf 3375485)) (node (node (lf 7046897705) (lf 6936651388628737638412) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 8560262135479863541828) (lf 114912724082829) (lf 114912724082829)) (lf 8121131061) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 9150611983537613340730) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1153009474932572172) (lf 11745452195) (lf 11745452195)) (lf 114912858267791) (lf 7986798679)) (node (node (lf 5436088337) (lf 1130491476795719692) (lf 5436088337) (lf 5436088337)) (node (lf 434227) (lf 5903651740395191353366) (lf 434227) (lf 434227)) (lf 1549304248486510664) (lf 17249050873)) (node (node (lf 120407194820747) (lf 1022413883174158368) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074925) (lf 8117306070738196004896) (lf 4094074925) (lf 4094074925)) (lf 131407277777063) (lf 3293511)) (node (node (lf 11208532131) (lf 1130522266342981692) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865450695) (lf 1153025970023153712) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 17114718383) (lf 136350046027806))) (node (node (node (lf 109962438312080) (lf 1867876) (lf 109962438312080) (lf 109962438312080)) (node (lf 95119232770189) (lf 1153022669072302092) (lf 95119232770189) (lf 95119232770189)) (lf 114912858316945) (lf 136905775456473)) (node (node (lf 1269907) (lf 140754333827084) (lf 1269907) (lf 1269907)) (node (lf 12685058227) (lf 8117360108436166410262) (lf 12685058227) (lf 12685058227)) (lf 121510733439179) (lf 3260687)) (node (node (lf 6241394701) (lf 1022413883442593828) (lf 6241394701) (lf 6241394701)) (node (lf 34638576082975) (lf 7969822190140798730272) (lf 34638576082975) (lf 34638576082975)) (lf 128108608659625) (lf 3539291)) (node (node (lf 125906229436579) (lf 1022425980218163268) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 1153029269094957112) (lf 15638012103) (lf 15638012103)) (lf 974965) (lf 102266124582956))) (node (node (node (lf 9887797121270329483274) (lf 139651667968076) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91277957943850287122169894) (lf 5682272792713718054926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14698569875) (lf 9445854496202495295672)) (node (node (lf 118208171548823) (lf 1022408384944848918) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280857) (lf 1153042460952985622) (lf 136901614280857) (lf 136901614280857)) (lf 16980353229) (lf 3309863)) (node (node (lf 2080595991) (lf 1022431475763118118) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8560280130087163756576) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 3457387)) (node (node (lf 126455515512999) (lf 1044959922616074328) (lf 126455515512999) (lf 126455515512999)) (node (lf 14698504387) (lf 1153040264479834172) (lf 14698504387) (lf 14698504387)) (lf 2023635) (lf 117659421818926))) (node (node (node (lf 113810124955787) (lf 139652339056726) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 7969714093854136991758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 48934106488855) (lf 1153060609606975708)) (node (node (lf 12416393367) (lf 1022413882771505178) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 1153022670011826202) (lf 103916399583387) (lf 103916399583387)) (lf 1876195) (lf 3391803)) (node (node (lf 105014031999119) (lf 140754334122032) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649893058) (lf 8560118003799113007142) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7315497005) (lf 3473789)) (node (node (lf 15637749927) (lf 5903651734897633214476) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1153042464845299792) (lf 114912724033677) (lf 114912724033677)) (lf 16980582645) (lf 136351522422836)))) (node (node (node (node (lf 204817) (lf 1687630) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 6789149493632830849036) (lf 12550758539) (lf 12550758539)) (lf 1071971074416656582) (lf 16712130775)) (node (node (lf 11879456911) (lf 1022418279878557708) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 7010456384819777716246) (lf 12148170915) (lf 12148170915)) (lf 12691900403601495359512) (lf 3416479)) (node (node (lf 837756402512576650) (lf 1022421579755667488) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399665325) (lf 8560036935707285307424) (lf 103916399665325) (lf 103916399665325)) (lf 9076870068535266394310) (lf 3244369)) (node (node (lf 12013887651) (lf 140752723607612) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 1153030368069730352) (lf 5436416071) (lf 5436416071)) (lf 17248936145) (lf 8043744273325080887326))) (node (node (node (lf 9597722763) (lf 2080894) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 8560136003903971360780) (lf 103915728511117) (lf 103915728511117)) (lf 14027432081) (lf 141303956283577)) (node (node (lf 12013723795) (lf 1022413881966198798) (lf 12013723795) (lf 12013723795)) (node (lf 12416622757) (lf 7969822184643240591382) (lf 12416622757) (lf 12416622757)) (lf 1126020867820241098) (lf 3211543)) (node (node (lf 18144022454295) (lf 1022424878559035428) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 7969840204539308245024) (lf 69823216607263) (lf 69823216607263)) (lf 136904835915945) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 1044959921273897028) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14564335817) (lf 7231979464182001549372) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 1409068))) (node (node (node (lf 94567664820362) (lf 8412679181188222074958) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524510351) (lf 7010438366023221690382) (lf 97318524510351) (lf 97318524510351)) (lf 14832836805) (lf 1007675)) (node (node (lf 117657945956498) (lf 1022424877619511318) (lf 117657945956498) (lf 117657945956498)) (node (lf 136351858360472) (lf 7010483408616565243930) (lf 136351858360472) (lf 136351858360472)) (lf 6107619359) (lf 3457327)) (node (node (lf 2080563215) (lf 1044959919260631078) (lf 2080563215) (lf 2080563215)) (node (lf 14161633475) (lf 1153018272636338212) (lf 14161633475) (lf 14161633475)) (lf 1958091) (lf 3359091)) (node (node (lf 3288670247) (lf 140752723869788) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 8117459209618201296958) (lf 44535388921925) (lf 44535388921925)) (lf 2056371) (lf 138550143057966))) (node (node (node (lf 927837190414786698) (lf 139652607492186) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11215841098488869093392) (lf 6936723447322287325198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804250415303) (lf 2089087)) (node (node (lf 1777817) (lf 1022421579353014298) (lf 1777817) (lf 1777817)) (node (lf 102816351084699) (lf 1153024869035114522) (lf 102816351084699) (lf 102816351084699)) (lf 57731139018789) (lf 3522875)) (node (node (lf 855771900802187406) (lf 1022425979412856888) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12027736546106405347394) (lf 1153024869840420902) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7449927727) (lf 3441023)) (node (node (lf 12416589993) (lf 7010456379322219577356) (lf 12416589993) (lf 12416589993)) (lf 936861435992506508) (lf 16980549861) (lf 9150611980239078457396)))) (node (node (node (node (lf 598057) (lf 126458199326806) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 6936768482219049484300) (lf 26941055082509) (lf 26941055082509)) (lf 1071971074416623758) (lf 1144050661371723990)) (node (node (lf 14026940557) (lf 1022424876948422668) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 6789122477532624715798) (lf 837768498751226002) (lf 837768498751226002)) (lf 136903762043081) (lf 3211529)) (node (node (lf 981886983751221386) (lf 1022431475360464928) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916332548268) (lf 7969786161343779700768) (lf 103916332548268) (lf 103916332548268)) (lf 66527500755045) (lf 3227993)) (node (node (lf 10773132750418941878306) (lf 1022431477373730878) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5973286981) (lf 1153042462697816112) (lf 5973286981) (lf 5973286981)) (lf 17248886961) (lf 126454441230366))) (node (node (node (lf 10403045515) (lf 8043708269816829296716) (lf 10403045515) (lf 10403045515)) (node (lf 846773498580123788) (lf 8117450174931155845132) (lf 846773498580123788) (lf 846773498580123788)) (lf 1761491) (lf 141303956185273)) (node (node (lf 12147957907) (lf 1022431474152505358) (lf 12147957907) (lf 12147957907)) (node (lf 4228325399) (lf 7305757412386998288406) (lf 4228325399) (lf 4228325399)) (lf 1126020317460381850) (lf 3326231)) (node (node (lf 18144022421519) (lf 1044959919126413348) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551768223) (lf 7969849211738563002400) (lf 140200551768223) (lf 140200551768223)) (lf 16712016041) (lf 3359079)) (node (node (lf 1368103) (lf 1022438074980466758) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 8117423179721670639676) (lf 6107537483) (lf 6107537483)) (lf 111830139851395718072385586) (lf 112161729380396))) (node (node (node (lf 112161729937549) (lf 125358150811726) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015240155279) (lf 1153003977508569102) (lf 105015240155279) (lf 105015240155279)) (lf 1810629) (lf 2056379)) (node (node (lf 2214797335) (lf 1022438071759241238) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 8117306067439661121562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523538511) (lf 3260721)) (node (node (lf 88521357615247) (lf 1022424879364341808) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940561512800755778) (lf 8117423166527531106340) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 2056395) (lf 3424633)) (node (node (lf 3825541157) (lf 6493893502061884063756) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 8117459212916736180292) (lf 51132727140365) (lf 51132727140365)) (lf 9224480056518695862450) (lf 8486430111093989425198))) (node (node (node (lf 1140973581) (lf 139653278580836) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 1153022669206519822) (lf 97318524526737) (lf 97318524526737)) (lf 135804116066455) (lf 1153061709118619886)) (node (node (lf 1269787) (lf 1022435873004388378) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 8117450182627737239578) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 128108474179749) (lf 3195205)) (node (node (lf 1297054836638023696) (lf 1130524465097834552) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 118211393167559) (lf 1153042462026727462) (lf 118211393167559) (lf 118211393167559)) (lf 1958119) (lf 94568603549726)) (node (node (lf 1400875) (lf 1153006176397639692) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 16443547829) (lf 126456320278586))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 7969714092754625363980) (lf 11611234467) (lf 11611234467)) (lf 114912858300615) (lf 8523800679)) (node (node (lf 3288473613) (lf 1022401787203895308) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1153030365788028942) (lf 11879686289) (lf 11879686289)) (lf 1108004270018969750) (lf 141304359002361)) (node (node (lf 102815008776339) (lf 140754333941786) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 1153042461221421082) (lf 4094124077) (lf 4094124077)) (lf 108203214782563847118798918) (lf 3211591)) (node (node (lf 88521290481808) (lf 1022431477239513148) (lf 88521290481808) (lf 88521290481808)) (node (lf 963883583378350274) (lf 8117414165925346115632) (lf 963883583378350274) (lf 963883583378350274)) (lf 16040911055) (lf 98966650126366))) (node (node (node (lf 1384601) (lf 136354072559706) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 7969822179145682452492) (lf 97318390292645) (lf 97318390292645)) (lf 1513254010252492816) (lf 141303956300009)) (node (node (lf 1204243) (lf 1130524462145044492) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 8560009908611962896406) (lf 103916265447603) (lf 103916265447603)) (lf 1794139) (lf 3195149)) (node (node (lf 6241345549) (lf 140752723378208) (lf 6241345549) (lf 6241345549)) (node (lf 4228341807) (lf 7010591498306157215776) (lf 4228341807) (lf 4228341807)) (lf 13282196222757233557544) (lf 3440987)) (node (node (lf 125905424130211) (lf 1044959920871243838) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 1153024871048380472) (lf 13490512069) (lf 13490512069)) (lf 130857454665904) (lf 95669054717996))) (node (node (node (lf 7453250302387237781643) (lf 125358016593996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 8117540246923703418892) (lf 26941189316623) (lf 26941189316623)) (lf 14430134467) (lf 9445854497302812229816)) (node (node (lf 1237015) (lf 1022401787874983958) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 8117450180428713984022) (lf 8120639541) (lf 8120639541)) (lf 8389369933) (lf 3227941)) (node (node (lf 4228128799) (lf 1022421580158320678) (lf 4228128799) (lf 4228128799)) (node (lf 139650795946142) (lf 7969930276531855818784) (lf 139650795946142) (lf 139650795946142)) (lf 909411) (lf 3309929)) (node (node (lf 95668787273890) (lf 1044959922079203408) (lf 95668787273890) (lf 95668787273890)) (node (lf 13893198019) (lf 8117459208518689669180) (lf 13893198019) (lf 13893198019)) (lf 2007219) (lf 98967723868206))) (node (node (node (lf 9961593105864873607183) (lf 125358687682646) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 7010555477762724118670) (lf 6936696425724523053070) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 48934106587207) (lf 114852565098911132447113276)) (node (node (lf 5973155865) (lf 1130491477735243802) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 6936804518712649908250) (lf 105016045559979) (lf 105016045559979)) (lf 1576329144584224798) (lf 3277113)) (node (node (lf 87421577519247) (lf 1130524464560963632) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758963909) (lf 8117360117232259432486) (lf 13758963909) (lf 13758963909)) (lf 7315693645) (lf 3391869)) (node (node (lf 11342766245) (lf 7010438364923710062604) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1153042464039993412) (lf 112713566560397) (lf 112713566560397)) (lf 8389566565) (lf 113261777895476)))) (node (node (node (node (lf 1597587) (lf 1671244) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 6936714439023520940044) (lf 12550791339) (lf 12550791339)) (lf 131405666967695) (lf 974951)) (node (node (lf 5436219409) (lf 1022407284762116108) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 6125012669280108625942) (lf 3959857203) (lf 3959857203)) (lf 1549287205854838808) (lf 141304291885304)) (node (node (lf 120409073901723) (lf 1022418281220735008) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570810925) (lf 6789149504627947126816) (lf 68723570810925) (lf 68723570810925)) (lf 135805324288167) (lf 3342663)) (node (node (lf 11476967587) (lf 1022438074309378108) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442498) (lf 7969876242132420296752) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040714415) (lf 138549069316126))) (node (node (node (lf 1138699) (lf 1884262) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 7010609501709550452748) (lf 103915460059277) (lf 103915460059277)) (lf 14027448521) (lf 136905775456441)) (node (node (lf 1466515) (lf 1022399588314824718) (lf 1466515) (lf 1466515)) (node (lf 12148170917) (lf 1153018271696814102) (lf 12148170917) (lf 12148170917)) (lf 121510733439131) (lf 3293455)) (node (node (lf 6241624097) (lf 1022418281489170468) (lf 6241624097) (lf 6241624097)) (node (lf 69823216705583) (lf 8117396142730743578656) (lf 69823216705583) (lf 69823216705583)) (lf 16712016103) (lf 3162463)) (node (node (lf 99517413531813) (lf 1022431477776384068) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 1153035866164822072) (lf 14027399365) (lf 14027399365)) (lf 958563) (lf 112161729380396))) (node (node (node (lf 95117487743115) (lf 9150621000632472748108) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 5903633721598635327502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1777875) (lf 1024123)) (node (node (lf 118208171532435) (lf 1022413882503069718) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 6493974574551758274586) (lf 101716906541208) (lf 101716906541208)) (lf 138553297944780) (lf 3375405)) (node (node (lf 2080595983) (lf 1022435873809694758) (lf 2080595983) (lf 2080595983)) (node (lf 13624713411) (lf 1153042461624074272) (lf 13624713411) (lf 13624713411)) (lf 109412288176133264657432618) (lf 3539307)) (node (node (lf 126455515504802) (lf 140752723837016) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504331) (lf 8560280145480326545468) (lf 14698504331) (lf 14698504331)) (lf 2023603) (lf 119858445107246))) (node (node (node (lf 113811198828687) (lf 8486529212276024311894) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 8117288046444081840142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5839052823) (lf 1153060609606975676)) (node (node (lf 14563877015) (lf 1022418280818081818) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 7010609509406131847194) (lf 105015911276715) (lf 105015911276715)) (lf 1892579) (lf 3440955)) (node (node (lf 7010483411371519295630) (lf 1022420481854636088) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 1153022670817132582) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3359103)) (node (node (lf 11879653541) (lf 6493947545257412608012) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1153042465382170712) (lf 121510062301325) (lf 121510062301325)) (lf 16712114405) (lf 138550545711156)))) (node (node (node (node (lf 335889) (lf 136353267253326) (lf 335889) (lf 335889)) (node (lf 6862972516324592599178) (lf 7010510422517748121612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 936862535504150670) (lf 17114783975)) (node (node (lf 14026940559) (lf 1022420478901846028) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 8117261029244364079126) (lf 12148170899) (lf 12148170899)) (lf 1549304248486395928) (lf 3514795)) (node (node (lf 981871590588432522) (lf 1130507970812559392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139100906021045) (lf 1153012774809681952) (lf 139100906021045) (lf 139100906021045)) (lf 9076870068535266394278) (lf 3260753)) (node (node (lf 8338730055520019054755) (lf 140754334220348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 8117504237917893689392) (lf 5973286983) (lf 5973286983)) (lf 17248936113) (lf 117658348077086))) (node (node (node (lf 10403029131) (lf 126459138850916) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 1153024868095590412) (lf 103915460010125) (lf 103915460010125)) (lf 941365585509941392) (lf 136905641238745)) (node (node (lf 14161207443) (lf 1022418280012775438) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 8117396137233185439766) (lf 12685058213) (lf 12685058213)) (lf 1126020867820241050) (lf 3227927)) (node (node (lf 18144022454287) (lf 1022431475628900388) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911243935) (lf 8117414157129253093408) (lf 105015911243935) (lf 105015911243935)) (lf 16712016101) (lf 3342687)) (node (node (lf 1026919682362613922) (lf 140754334285892) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15638077641) (lf 7305766440476973973564) (lf 15638077641) (lf 15638077641)) (lf 811091) (lf 125355869110316))) (node (node (node (lf 112159850864778) (lf 8486466157483194499150) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015240155303) (lf 7969669057857863204878) (lf 105015240155303) (lf 105015240155303)) (lf 1810649) (lf 2072827)) (node (node (lf 117658348617879) (lf 1022425977131155478) (lf 117658348617879) (lf 117658348617879)) (node (lf 1116994424494424216) (lf 7969714100451206758426) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8523571279) (lf 3178801)) (node (node (lf 4228112407) (lf 140752723427366) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8117396144929766834212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958059) (lf 3424627)) (node (node (lf 3825541159) (lf 140754334482524) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 8117504245614475083838) (lf 42336231399437) (lf 42336231399437)) (lf 1859795) (lf 139649654702126))) (node (node (node (lf 927837191354318991) (lf 8486529214475047567450) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369121227842846736) (lf 6936768483318561112078) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 119311441649815) (lf 14093884496544902529086)) (node (node (lf 12416458905) (lf 1022424877887946778) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 7969849208440028119066) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 855771900802154638) (lf 1022431476971077688) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027736550504451858498) (lf 8117450189224807006246) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 8523735119) (lf 3473791)) (node (node (lf 15637815465) (lf 7969687071156861091852) (lf 15637815465) (lf 15637815465)) (lf 990906280989769868) (lf 2072821) (lf 112162668904506)))) (node (node (node (node (lf 1188989886728962064) (lf 136353804124246) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 33538393350157) (lf 8117360102938608271372) (lf 33538393350157) (lf 33538393350157)) (lf 1071970524325265550) (lf 2039929)) (node (node (lf 11879587985) (lf 1022425976460066828) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 6936696430122569564182) (lf 1482805) (lf 1482805)) (lf 136903762043033) (lf 3227913)) (node (node (lf 2214813709) (lf 1022435873407041568) (lf 2214813709) (lf 2214813709)) (node (lf 138551150198964) (lf 8117360113933724549152) (lf 138551150198964) (lf 138551150198964)) (lf 66527500755017) (lf 3277145)) (node (node (lf 10773348923201055662114) (lf 1130517868430622782) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047028805) (lf 1153049059767681072) (lf 7047028805) (lf 7047028805)) (lf 15638077617) (lf 138549069316126))) (node (node (node (lf 11476787339) (lf 113263388508236) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 1153029266142167052) (lf 846771849111306380) (lf 846771849111306380)) (lf 1794259) (lf 141303956054201)) (node (node (lf 1253523) (lf 1022435872199081998) (lf 1253523) (lf 1253523)) (node (lf 3825524759) (lf 7969840199041750106134) (lf 3825524759) (lf 3825524759)) (lf 1810525) (lf 3178785)) (node (node (lf 34636831121431) (lf 140752723410980) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015844126878) (lf 8117423164328507850784) (lf 105015844126878) (lf 105015844126878)) (lf 9150634525732254580904) (lf 3424615)) (node (node (lf 6912598055) (lf 140752723689542) (lf 6912598055) (lf 6912598055)) (node (lf 13893214411) (lf 8560145037491505184828) (lf 13893214411) (lf 13893214411)) (lf 2023669) (lf 117659287601196))) (node (node (node (lf 1171471) (lf 126457662455886) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 5903651735997144842254) (lf 131404458762415) (lf 131404458762415)) (lf 2007261) (lf 14020088513050675347548)) (node (node (lf 3825410071) (lf 1130524462816133142) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 7010510430214329516058) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5839118367) (lf 3309873)) (node (node (lf 105014166282395) (lf 1022425978875985968) (lf 105014166282395) (lf 105014166282395)) (node (lf 1459221259681833026) (lf 8117450188125295378468) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 2056363) (lf 3449251)) (node (node (lf 7046766629) (lf 7674485122781442850828) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 7969930296323065118788) (lf 51132458639373) (lf 51132458639373)) (lf 2007157) (lf 119858445107246))) (node (node (node (lf 2214731791) (lf 138553901154406) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 7010609502809062080526) (lf 11879702701) (lf 11879702701)) (lf 1108004270019068102) (lf 9445881521099734106302)) (node (node (lf 3959676955) (lf 1022438072027676698) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 8117459189826991996954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1099005867797004484) (lf 3260741)) (node (node (lf 88521290481808) (lf 1044959920468590648) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393151171) (lf 8117396151526836600880) (lf 118211393151171) (lf 118211393151171)) (lf 2089199) (lf 6641611579735509680158)) (node (node (lf 3154485291) (lf 6493974566855176880140) (lf 3154485291) (lf 3154485291)) (lf 5436465223) (lf 2007221) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p23801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14222b3c64f0acd1a6634c86ea9307179c2b286618c9e198239cc4ef0e711d3630889b68da31d4c36846638c9e198a39cc52f0c26260a2f5c52f0b6b15f42d245678cc2317c2da43d7977e13d45da43d588e21772147c5670bd613a432a8203051e0b6c37586f10ee21d4c39c874d09ee153c1eb83d51141335e14e85dc999b1954101832705b5319e2ab85a88dab1b5437849d183a625524e4c25504ba0bfa4dbc57f0cfd260e2be8516918b13b42f7853709fd22b624d847e8e771d4c39d471d8cb2197412e83448e2b15c4283469f8cb2197412e83408b831d6c34f801e893f109c24acccd003d121624285c10b923384633853d0aa633ec2d48cdd12521254320849f19fd1afe00f8cd70339127e4c180e31392023404d8095050622b44628031093e0194354c6a90ec21afc0be449f8cb219740998143068a26aa24ac9c90b82172466e8929011a187c4e883a101ca109c38a875b0e3a125a242c5c10b923384633853d0aa633ec2d48cdd0a5e187c1fe89c91252023424f864713a20394242838d1a0202546234485939227441d083fd0ba6172423284950e3a1d6c38a8429136e34042428095138303b401649b787a60e24286800b136e0f6c60b88ac893f27244e0849f005a025420188c4938327241fe838d07fe2702672c17d19ca125266eccdd19b2191a681c71b0d671d843594cd981ee3362680c9c9138210044624cfb98ce14f46708cfb1a0217242e08c470c8d1b6e00f869f0eb61b6c13b4d01813a028421a865b125222b409684cf13ad33ee6808431093633ea680c53d19ff128c0164cfb8cb233ec67eccfd10c613444364cfd89a6135c4294cfb8cb6196467cc87519ef216426e886499eb20d4679c82509a6206a617c659185d33c607780d099df21cc269886a99db0e2c20f46e38ebe1b8a3abc75f0eae16f2675c6ab19d31d6c38e4ce78ec21aa2672c71d0eb61b02410c82109ba2182389c7130d4f1d8c3534ce3812a00b266ec0f919b1319e67085c90aa617042d285a30c8a33746334ce18b92154c2e0853b0b46337e1da864299bb17242e0864301f6191266dc0a10059336604f802c99af1b1434e4cd581420622669c4970d43007c350871e999b333434f4cd18742039424b8429199f1c74666c75b0e29332e143802c99931aac363c75b0d8d331e04b802c998b03ec016411b8936120a08cc11b000e0462661c27f1983160c1364cbf888a0d4c1c34cbd86a60d342314c638cb6132c6314cbb813e061a65cc0fb18cf07d460cc0a300591be632a81030986306237ac6f90de91d063a987408edf19541958c668cef0a2c2ee45b58ede1bac32886770b6a0b6a65bcc110ec932d6637856286e313ac1b84cb38ab2175c25d4cb188c632be1b18012995b07d416b4cab876600b2654c3c3087e132425d4ca78d42007a372c75b0dc932961dc802c8e431c84374c7350dd1328e32e83390d053286288853e8d331a643674c9f8e9a153a64ec57f0cf9326e1e48c8298f3186433e47678cba176c14c829b18f212f234ac6950ecd32661078562992f197410783390b1a1a142e782fe992b0efc649c06f0835324621e84828e4b1dc43924c8f804a00a40c04c8d8afe1a0a645c581187d315e00f8c570591322605980d8888311042218012990f197419d8684890f197408782d28903121c2e68480990b15e4328860b066619da641c5810ac532061e583c7002531fe32886070ae219da285c4eb0a151da61df8c3e8e9707b40f385008e9313bc27981c88da7153c126874b0ed21b4a395c6670a9e1d943b887488d2f1a5c3954c7d879e31e263dc045022231e61e6801298ef0f141e0801298eb003c08b4c738bba0d5602283550176004a638c73f0ee931be27884f3002531b6328867698d713b42fa850098d3317c3b7473f8ebe1cfa1b8c3710a15319e14882da98cb080c14882e298c717dc3364c618e4a317e3b887648dab1d4c36a4c5d8daa1d4c3bb4c5b838e16240e54c599896031262bc6e70d431d44350450d869a0e2212dc50d04b6072262ac1e7031a06da629c09f031131460f48257038d313e11a8054989b111425b4c4b816202bc2ee4c4985260bda623c0f3005930ce28883ad1865144e27785130ac531160c681b498870d441df838698830e9c1d483f2987f19741048562987b07ac0164c3b815a031261cc0ad186f03cc0624c358786158a611cc2304e930ce0e58011071530c61d6802c985f19741a14c2d89de196430b85dc985702b415a80c4985308e402a4c2785d20452612c09902fd308e36c86c58ec61b1260fc1e7183d308607b8186983f06340e54c1d84ae306e0f481cc8e0b1d843824c1985c216ec2554c178136015a3aac3b70059150e2a186670eca1a64375875505b6152c2de45438a8615142de82db0eae1d7c3774c018cb6300260ac58f083d304e084810d002530463b886ea981f1944148860b05c62ff433b4185830a12f2606c37f002508962b68224981705cc12e8170981313b427f4c078d6e1d6c3554c058762190a601c65b088a30061e484b497f7196c5fd4bff836213b41b5850297fb1dcc376c7690dd9089602582248e231aa43b0871097f70f24169c44509790b46169802705a12fe62f085690cc12fde14882e097eb1dc43b74bf38bee19ca0c2c44b089a004a0c1c183004206125f8c351071d) (q (ReplayFast.packedGroup 6 0x1a7e2c0842b0d3d37562c0842b077e106c02881f51b8230fc12e868b0681374e07982b305ad33ee1068340971f00cc03242a987420e6c5c74051877e10ac2c084ef09da014431e81f90a7e0eb420a40518b96174427784f30b8610ac1df85810b4e33ec67f809504ba01b40b684151b9e0aa40284d338b02106a67dc3bf1a6633ec20d4dc78742271a67dc5cb09de0efc04a825d1b8e01c43b1803507e91c7604a825d0e3a348234fc69f19f5372e014802b05a90d4e0118dca855310ac2c0868b0cf20b441548dbf0b4d0aa63b181f9075a14fc2fe83530552140a6e8c1f91b99373e68c84828e2b181c63f8c710e29373607982d49b97008416a4dbf83ea0efc32c8679083609746e08dc70ec60fd411580350ac601c46df8dc980520b523b1c3a70ec5371e0fa837d005a03b46484dc58ac6094c1a08c3f051106760c5819c9b8708cc0da4dc184ba02541444051877e0d041a3865d00a236fc2b182ef05ce0bcc6cb83529b7f13c42eb838b083605b4241405183ea009401483a705120b3c1fa8c3f04120c54149805118de02b417e4d6b85fa35ac17c4dbd84120bea6ddc5c705f936e601b81169b6f024402e4db58bf20c5c3374db383be329a6d8c5e10cc536be10782fe9b5b329c38f84929b57346c17b47138e2601326d4c5ff0bb9369e2c3861b070a14526d2c28d0ead368e2fc866e8c0318043ab4da1840a08f26cfc20504d9367610285629b37163419c86849b3332042b14d979a360bf265ac6810d06173c65a4d958c3617726c9c5fd1811361e2f4856b1b0d364601a80129b1f03a40684d8d836214026c5cc710dd5362630d85169b0f0c3c3334d8585260be26c1c21505f52ffe2fd8bfe9b03158411e4d7f85220b726bec09907e935ee0f581cc996b155c17b4c73822604441798cb48cf719ec33c8c73187d35e607f82dc9aef0ba408c4d758c321a126b9c0eb01a135c60d885029adf082417b4d6d852617726b5c20f068d35a624a84248cbf15942f3865e9acf00fc03c4d65841231226b1c2131ac308542204d5f807201526aec1a90471356e30b85850cf9356621f846298d331a43304d57869a0e1a6aac5850c2e0eac1dc85149aa710f42314d5183da071a6a7cc4b05560312381c35b0e06007a2fac5f50cd914e61d583ad0c8513fe29c84fe9a9b00f40384d4b8bda309c1dc86468e570eec3954d49816603b40684d47801e0e226a2c1f5059d350e136826f041a072a6a0c20f05ed34fe01e80789a7b0dac2314d3b8d661a4a69cc5f5181134de01e80729a6b02cc08a4d33877e1052698c6110cf934be2648d2d887e12d2695c58d18f134a62b4865e9a4f17ec1b58c089a4b080c18586671a4732dc16f4ce1812e01da66cc58b18f13346266866c993f02840c0472b8c9e080c185872a98cb29cc09f8a5c984f17b43224c0f81660342602c69d0dbe09e25fbc445096927262c5867c8ee3025403b44178aaa105a3b1c34d0715150e32785428ec313b460246f9877a1be23afc0f118b1061632d818489ff13b427f475d811a33423adc32b181d142627585088eb3196c67047538cba272238ac4eb0e291d460fa8cd88e9f03b41674747864e319227bc037184d0b7e32a82de89d313a427b450789d6141a3a2c65517ed1cf63b8873c8dff1d4437f46dd8ea21b72356c7510d591c5e3a887168e171d4438547378eb61d1235bc75b0d6d1c263ad87088e6b1d4c64f472f8ebe1d72370c75f0dc11bde37b87368e071bdc38147238dee1c8a38cc6f70e311c3e37b870e8dfb1cd43a346df8e6a1b7a366c7350d991b2639a86c88d231d8c34846a58ec61bf2351c7610e5d16f63ac85bc8a9f1d3c2a7401f8d4a007a34ec6a3003d1a6e34e801e8d271a6c00f40058d260012348c69100090b6e32a82da85c7195417142dd8caa0b72170c65505c1197e327865e8ccf193c33346658c9e19925fcc64f17f112ae32984aa89f313a427c474d8cb21d3267fc42b19fd121632b8484998708146614c8d8cb2323264ec6591939328e2c68ca298f3196463c425b83d2096a627c09b189d2fce32b8bf28e9713b43a542d38cb60b4a626c65b1899312632e8c48988b079c6224c3383da30ca615c0f318551a0632c86808cff196433f46838cb21a0a33ec6590cf91a1632c86848973196c25c44b78cb612da17fc65d05fd12f632d84bc896b196c25a44bb8cb612ea338c6570ce1065e279819686af13c41ab451989de1462280c4ed0a01145e27785168a2b13bc28a42f78cba0bda17cc65d05f10bee32e82fa85fb197417e450389da140a339c6570ce519be32b866e8cdb195c3364ca98cb632a2659c65b1965284e10f821b14253486038803f1a3f01042b14d1d973e2e6c3108b8286a70e2c27883530bb9346e2ad82150426177468cc4470892004a68bc55b0ab2011c6374bc7978e14145b945098ae2142262ec0970812317268ac4071a270d441c44d118b86172c3214c5d808201ca127cc5d049d343e2f785370c853016279855b036e08ea27fc5ef180a13fa686cae51a17047c5104d098c2a17c4683c49b0c8d33b600583cb19d9193630a848109060d4c1c4464b8c9616fc3264d0581f20622680c0ef01da191a67fc58119f70efc20d4ce18be210fc2ee4c5f8b0210ac2d44bb58b0210c42d449b78b0214ec21785a28dd713ac2ba860f037e) (ReplayFast.packedGroup 6 0x3a9e15a87609d4b03cc751c1f505a93a8601a8074928325044b481d512a925060f181d912813a7639a86f105c13a3e01a88b29cfb15442ac8421082a175c25a88d707fe11a442888c71ceb12a446e4d038196340c2474e6f8e3e125a72fc4f50fe9367e0748e5e85af339c031428f87fe35a207dc31b0bae13b427785c301f6187c1478e6f1b3e249416b853f07720ecc493866b08c50b5e1478e6f06360b5c6cf8925121e009c0f6890b018a02ac6a54e6f81f613b42778e6f105d0b5e277882f051e0c6c73a80fb0c3e0b5c49284ed1cdf147441642d789da13bc0fc853f00520b5a3b0c4ed09e639f233fc97b0c42272a147c28f01f613b4277882d105e1474747849c851f03ec30f831906360c042e585510ab213b4277851b1d3a1d8429f83b707663a7c33585a9046a09fc1fa828f0cfe0c9441687eb105e1fec4078e6f0fa10a3e27684ef105a1fac41787fb106a203c3e88571065e0a3a74fc5d70b86118a3b0ce9f03ee00ac07d861f0aa219ac3b085a89d3f07dc0fc81d11d3a03ec18d85c3043219b42cd87eb058e25e44bb895901ca0e847494e9d86363a2407d861f09de13b42ac855b0b860ee429f8023004e07dc11d84570cda166c22c80c507e63a6e00380569d0f1fec74388349d3310341c44e9789ea246274ac0dd01953a4e0458c048ec30c6c3b0855b09da13bc2cd8e890a7e07dc668802704763a4602b800701893a3e33589d89d1b172c2eb8482930327644e786211301013e016804f18dd3a2e035841a9d1313b427981f3036d39e60fc8c468ec3008c04e80a30ec11bf637e869c9cdf15d41474e6787d60ebc1b64e63850a07e42d24d9f9cce39a26a5c2bf1191340624e892481f720c4731868d01f5309e6138921114a047c72488fe984f309c44581231c92221a613c12d024e3924472449d93a6048c73740fb81f608d424e8e790b8619b42a884ef09e616a404e83ef00ae00d46cf81cf1d0d14e62e08e5881f70c6c2e58539063603ec01182870ec103ee6a58e79093a156c27784f31d1603ec74485cb184e127473c81ed1d0d03ee07d802d03ea3402745c5cb09de13cc2e18d110c8e07e4744c1c91d0f13bc41787d1065e06fc4a34d4b893a0c6c13f85510ab613b411d8c5504d134060f8823a99bf027421b4539805200ac1678d4a893b0c6c2e585510ab234040158d4b0e9e127429c8cdf082a3a1266fc5cb0b860edc66f45398b96170c29c449d8b96175c24e84829d0b15642eb8cf7097a39fc74087971d0713743c94e81821a04246374e7f89c239ee27188529a0319d418c8343063613b42798e7b1a0239f60f881b69a0339f473d85c30cda19d418c831b0aa2156c11d8e750b52172c2a885c307de027421b80570b4a36fc73880371a0205c273ec3191cf933de33a8cfd19ed39f633a8e769cf7170c2e5864708ae19b273cc3190ff539de13f83409ceb399c6fd4e7384fe1692738c1f9059d39be48189d3025a22a4736c0ad1cd700dc6374e6981e20622733c023013e02643b04e6580460622731c8351062172c2a886870cf939863448c9c9b1b17f46c64ca1875a3282350c6a1091d378e0778de29cbf02ac0624e5d8bfe11ec1558d08994307b465046ff8dfe1c7a72dc3c9083511ee23d847d0bb93966360817c9caf07ac0e54e55815603a406a4e53831a06ca668c5f719a1394604d805496cb092c5b24e4f8532084c17b4e4d81e203126a8c5191aa21452725c50303e63022724c0f51875391e04d80a307e9391631586350bb935f60508d7c9c8710d404c83f68b3316642b14e3f821e1d9c71f4e419c7a0bf271fc10f1c7a0bfa3b3c5db0ecd38f62b08e3b842608540c24e39813e34120ddc1f1037538de277861b1b5310f46d44e3581d6034a630cc61095538ce2c58c868e7b1cf43b24e31804203423b3c4bd079e1d9a717c44508fd38b62668bf29c57132c5f947798dea1de46364e29821e373a713c6890cdd1b660f782888d4f1a9c36c4e2598da152416d4e238afe31e2710c36b1189387e0fc82d49ac3176c7028d6105f938762e782b89c3703e464f4e19848208f40d4820b0025385e2e686489c2b043c6544e13879234b2708c53d005918de31b862d0bb9383e06a80b5816e02d42ee4e0d806a024402a80571bb201c41df858f1b39382e38786b08b1308340e2858904d13826049815d02fd381e2aa83f487d30fa42b14e058532084c17e46c98d921c02652c1f91949380e28281c0994b03ec65245938b26158a20ec70f0d79105e20b841c9c0316143424dff804e12922f9c3b7076a00ac01482d5059e17cc3214dfd804212926fdc0f7031137e61d6838c9a5f0f0c6974df7804a06226fac58d067a1a0a6f9c55507ed33c60598cf09be302646824def8ac208e22fcc5f90ce50f961f285629bdb077406f8ca69bd712942f886130bb937a62068074817302e42ee4de7855e03126f2c1e7038d378e23b80d49bc31ab43994ddf806e015a6eec043022d376e01084369bb300d404880729baf16cc2dc8dd598da2ff65fe82da9b9f0f2425e4c0d9a32373c23f80cf181937460f781b69b8b04f406e8b8f01521aac35b80ca9b7f0d04037834298a3111424140518b0210ac02885a70c7a374234fc4d310e101462c0842b077e106c20a80510b3a07d404a8dc11baa1a7c2b182071b8a314433c85171b7d))) (q (ReplayFast.packedGroup 6 0x1721b0c39f09ea015c02a83d304320d84364819e8e871a943a1446187663c42229c45308c217726c9c1671a6d347e0d98d930369067e0ec84f50316067a2f7c5ef0a01305e04a8075182e347a288c51107113db60f6850f0c4e14fa7b5c5810b4d3da627e81b69ecf100c2114f6581ce17027b1c0e70c42125a7b0c09b1e553d7e03e803108063b3c7aec71108453d6e2ab8561083d3d6604e83ef1bbd3d5e2ab82388dbb1b743614f55814234127a9c09700e91d560fb87549ea3011402185629e9f17ec2804f19813a3c627a6c29500253d2e05184369bcb06346f24f49812e10da7a3c581077e158a7a2c1851e8704440094cdb81d6336a37fc6ff06b53d063458c9c9adb19746b64f3f852a0a5c6404f3d89e213bc2eb85cb08fe3cee1d483889e7303c40bf4dfd80fe3962137c0251bf9099e137855704cd3cde0d581969e6b31bc2f8834d0bba3cce14c80129e631db439d84f89e5f0c0c16e4f2d81323cae01b80548eb7080c3ad482190422202776c39b06960ffc77640bb9c6e031205cc0bb017139960138e649e5308b42b14f0386963c0a793c4a909c93c961f280569e470e6c6534f2181ea3c7e1da802c9e3b0eac0164ecd80663b3278dc3a9081a0e1a78cc3ed00ad3ace04e8eb29e2f100c0324f1588ca3a52789c0f90e253c4627e853e8dff1bfc2474f0f8a22072a786c3ad07153c2e1dc84a49e13026402b44fb8bfe13ea783c3ed086d3c1630c8ebc9e070e541b94f0183f200b277fc0f91dfb024c0c34efb80623be603e80649def14dc2d2474d8d161d3277ac3ab070d3bce05980d49de300d404880569ddf0d2c776c46f06e53bae055816d01a53ba66ec83371d413b9e0558de29dcb02ac06a4c07980e3b2a771c43f096d3b862c586829dbf0ed42524c29806e30a276ec39507fe108a1a7c34f06d91c0e1a587029db707e429f4ed9856630da76bc0bb087e047276ac2b3187100e601c803b0ac53b4e24b87218e420b22768c4fd06d93b3e201814500c9394e0f38e529d9b10040324ecb82922e3a1bac34b0a0a0dd2764c16b1a993b1e2fb86709d8b024402a4ec1887a1222389c099005910961cd808307b600c438984248813102420785629d7f0e4c1a5837306b61a943834ebd8b161a1275dc5e10cc13ac618d85f89d5f104420985629d5711b4065404d843a013227dc4fb18a936ce07083a51b653a4e00580748343074c0c581a09b93022c29c4dc587f210da60bc03f04aa01d23aac0a30ea927461ce8ca6928b25140958121110d24f611c8c17047d1d3e0fa874e91a700f4637487980fe37123ffc55b0ffd203619587fa81f701fc45e404f8b8603ec337868d009d1ffe11f8dd104791fd675789b50736271a150ceb113a224f2027ce931d560a8402747d9812200d4038404f8ab603ec11c87d9035e030c060804e8fb303ec27684f3036e008c01387f485433aac2ec855b01f6234c17e84f109da170c3398e930ffe3aec3ec8dc904663af41508457132623c44988985131613d4310880d0206132c43c4eab91a63aec3ec8dc90b8603ec339855b047a0a844a2c8f1023e225a469c0fb0ab6234c4a2823f03de08f24a2c0fb11a6008c2e18eab0ce5234e27685c301f619cc75d87d91b92156c2798ebf11a6025404d823f036e0a7c22b8ec301c6315c4c9898b074a3b02469c0fb0b8619cc749802d1d56036c07d8dc909da3aec3ec855b09de13cc11f81b7053e02b407480f518de00bc01e8ec318ae264c44b898b1172234c1d281e5010a04f43498ce700c6090c15f81c91289315e09588a91146220c1d281e518ad3b0e4b7812b11293a4e75d87d91b92170c07d867300560e447498ec3132625bc7368ec181c607942ad84ed09e608fc44b81b7010a0a7c7604ec38ab613b4279812b1cda08fc4548895036e02b40f280e3053e31bc22b803d1146220c62bc62100fe315a75fc55b1cda08f2749c39100563aec3ec8dc90b8603ec339855b09da13cc10c8ebd01c63afc11c81b7053e3a4c090890311da079404584570dce23f2749c0e30722264c4ad81e51d253b0622b898b0dcf329c31086e705913afe07d87d90052009475d8dc90b8619cc2ec82a111e2047c44b823305721fd606280071c5a015a150cebd0bb213b42e1812b0242221c481823308ba0ae447488f708ae0a8427a88fd0c421fd275dc7d91b92170c07d866f0ab613b427782190b3a08f411c81f30a7e0e447368ebb1d7b25bc09088ee9d773aec0f0895b024223b275dc0e31d760484749895a9d77038c74988ec9ba313b42798dd08fb3170c07d867308ae1f6275cc0291bed3ade26686728fff13341b647d981f6170c339845d1b92170c07d866f0ce6156c2ec821909963adc487891f1232039c1ce87d9047a24340f08e6d05fa23943ff89250b3624740478c048fff188441381030ffd1f662ce82850b4209fc3ec4eb79d5a03c4629823c9cbf027c734484f867a1a123ecc4f309de07242ac84ed121e247c48c8925123a242c3108e5f1b86222c1fa83db109e06fc3ec4e5f9222243c2ec84ed0b86242415c82a11cbd3ab607880990311372675684ef09da07e46e4853e9d6b025c01a8eb387de015a756c5c301f619bc2a88ead1d4a169a758c1df03b224aa757c3a3073e26ba35fc18b0d7d3ab62ad85a11d4e08e2755c4cd1bbd3aa6042808d1141) (q (ReplayFast.packedGroup 6 0x40c79746e1831a3baa2a3c30b0a8d18962f28624854b1dd43708291058e179418182a4a053195c8144f69868205d22c7c0c3005910e62c78438844b0894180854710651de6102858304fe09a2378c4830da3186c28645e380d210da2efc58304d5151e30285e10edd10e6037826a844b08942a384388ae3132c7714439887217943f542258872178c2ef822486d7132c709422586023da437886d104021de42b8882d105e14a46048c6b06d60664112880e88730c0419582910c0a16f43708439058e0a9221cc4390fd6151e18d87b488730c0410087790ae215dc21c87eb0602181419582910a8e375432b88250fa22054417843b09b6206c3c58e37070a01bc79f8c1488731814265830106560a442a38439096a0f24100900d0ef140d60818f9f89863e7a819c385091140c610085770ef140be25b85c50cd91dbe148832b0a93150433085490edd2b9e5118b25023e2b9a816c20504d540ae2aa85a49b2b089c2b1475b824a28322bcc5790eb50e0e222865b0c3636541c1847e98d30824144476f8a8231a22a4c7650a9230443b750298b1e3f526cac4ef1b29409e0818798a04b197417e85d91e8d401e16d8cb70ccd3ee62be90068b0b161430b8fb885471b841514f959f2a1462811c1f5188d40861bf8356a03f0a6c08882f887070a547c08383182536562228d94a03b0c1c7b446ef837e1bbc37182c2a037008c0348d42a033099c0f68d42a02f0edc21b4faf983e09a21ddc65504020eec7d7424f8afa186c1c28da70a32166c0de824f082d40560f681cca02718647d150119ea20472784c0371e113756197857904063752807cf51022940362bb8814a01735d42aa8bf6a013051453f50078a521692802c06f02ed400e2ab823ca0033dec7be84b49fff2fd46088e249ffb134c3cb424f80be01bc3e8832f0af2080c1278c6c9a47348c3314e9d89d63a727fdc10f18993fe630c85dc9fef1a243364fa38afe1a126a8c10f1f46121a2c3c3850c36161c6a846d389d615d40df86d29feb13844324e83821e1ca2285c1bf0a1519462c0842b0b4d151e32885469cf739ec2708e829cf739ec3cb45bd8dde3fd22a3c5470b7a1d5c37a8ff58eea38922a3c54b0a8d3fbe7f78ff509c6136c42c4ff590ea13644314ff382ee05cc01e80749fe32a0c0a28b3a9fdf1e843cc84d70f2532662c18c989b3b160c6ce4fed83d20a22340c6190d013fae19d86829fd32a0c0aa8ac29fcf0bb42b14fe58a52169a7f1c619190d3ed62158fb4992b15fc2158c949fc310ac7efc3bf07e93f762b488469fb70cf475e4fbf9ea23efa7ecc3531bf53f5e07c81869a830ce46a04fd5809e36727e9c619109f1634427460189d618027e8c583068d3f3e2ac85dc9f9b0e946d64f81852a3e027e5cf4d0bb93f2617f82fb05260c8a70bc5c51c2d3f1e107833705f53f1614987288a2b184c28a472b8b8e173c324457b8ad215ec3954fc38ac208ea0e4c02b03913ef62758fbc9d37008474d4cd7801e004466b4c938792324a7e0c04b1465153622285dc85bf12ac2a682de9f7f02e408e4fbd8c1a1d5a7bbc2951eed3eee2c286170a2d2a9e5388155154d3dde1038f769f7306f428b4fb78016003c08a4fb5877e0fda6d2c6051b49088e025856d04453ece013802105113ec604d80589f5f15b439a4fad83ea0a22536caa302aa29b27d5ca6702aa2a7a537ca6f02aa2a92529c141028a294a528ca51153a05545324a51828205145284fa995a2053454e4fa784120a4c18a82fc9acb0c546b24e3d9c7a1d9c17e4fa5896e12e42ed8fa38ac20bf21f3c3e70ac536be19c8dae9f432bac597811f14513e7e1de84aa9f3b00e402b4f9b927a00dc11f4f998136017263ac00b18e93e5e19b8f889f2b0e0c0094f93813a3caa7c8c045006e0fda7c7c2991ece0bfa3a5c74b03913e3671e876705fd392e2818e4b0365324e2c78c928e53083c19b82fe8a9f0ef42a787350dea1ca437c4f8b806e016a70ec5bf1c3935761038d5c9f13083c6244e41821e39027c3c0e901ad3e161e18c729f070f0c25c4f818bb60a5c63e84bc9eff12dc25c844d1efb0f3c0094f7b88960f3425a4f799b9a0ae27bbc1a9032d3dd610482389d3b080c2ba86551d393dce28e86ea9ee30eb41c34c8b8792322a7b3c009001a045a507c04b061a283a634cc6918d9189616386050c493a1e1a08e869da7039c7694e118a7638426f5c4ef1bd5365e32e8d969b5719746d54c738cba31ca37fc39d0dfd37f60a18dfc8e070e4c3814d1b8cba346a3bcc60b0ef1375e1d08f669b1f02ac6c745478a8e375a7b4c2911ee11236077848c9ec70e947b14ecd81063b32026c08700993b3e0418ece86eb0e7c1ba4eab81c23aaa787c0f1193d380e0ec8e02892303bc248446183e61182288c3ad0a213bae0f98f688bf30c5c2fc4ee981f23b7a768c0911dd13b160748eea9b870ecc768474783da3c3a0cec1d303391b5e0f78dc28a13181c28442d78caa1d1a13bc08104ee0b5c36b4ea1806a3b12700c0911d4135c630b8e008bfb17f46b84d57874e355a68ac3a91a2914361d3850c8ef30cac3bc876e9ee3080419582da9e9b0a5c7a64f4184fe36826d1c6111e81151618d8da28a8315042a28dd49edf0f0c5fb4cc583ea3312788c1ef0365124623c80d4891b11cc06a401b891a006c24846c9813a) (ReplayFast.packedGroup 6 0x26d48698949057e0aec46a899901d205a4068474982be060a12cc1e904b21d2265dc25d1d91257633583208c8307e43209090830f061c48c46df88ca13bc278846b08de26c477b89ac8d8f0e4485d87f484e308dc750426d82ca32ea125c035189d018e45d8049026613bc279824b04e205a40af88d512321abc355826d1292073c12180628d5f00c427784f11d9e3be44d783fd080a3cec4d6426d8d8e0afc136897284e3029c68b426d9daa26146158c39126a0a7c110819c80c704cc45d807d00c61abc36f84ef09e6072c60f90e103a224d44ae821d04e9092e2a8855b049609c4870826c849722ec4cc824b014e012468b89990b9615443428835218e43ae19587c8849713bc27982430496073c4a450e980fe022c45a50dd83da4242457d0dd026a04dc45750e78182004a872c2c111a1438e0b2817ea1c313bc27981e90395352e6a5890ea197176486550df81263ce286ec8c9029222ca86dc5510b49436627984f1007a435e0568012a1ab0ba418f50d389de13cc868c1ed0395238646688e10a0a235a6a5cd4b12153b0e4878e6d1d85433e014802b059d43360118dfa9b8f433448d49cd939a0e941d189c2939b371c4e64e6789da13c473350cd921614144924f318aca179c798865ea10f03cc84350cba18e1ca2864ce971249431e083810b18dd4316401830b1075430e62f8ed0a18305946104cdd8c7a07e42e585c319ba42d285fc3b9217542f60fc9090a17707dc5fe50b989da13cc84a50b7913a0f744d750b58aa2169c31e85a8a167225c4c283db130d42c6445890d043a2422158c1b5056208f2458c8c7116204f44724fbd9f7a1daa857c3b917f942b6012802317f942ae4b28939043a2292854c5e71a49429e4ac892f043a2252852c1dd03c224b2851c5cb0b8619242cd864684f307840458278a1430fb41b6509f89de13c423b838a92df262c310896e9d2f3a5c484509d80da106a84dc88511b20f6c46a5099927e25ac10e88aaa12f11ac468507189de13c4838423189da13cc118909583de06d2849c93909ea26ca469c0b311a542461db8bfca11f155c2d2508da11a2b6c0938a0ca11b048c09689fc998f0ed4663508b961a2c7c10e8a08a113126c321508785660b3a5f4c119022a10fc004900095132a242028be898e30f246384f7f9ef6304c7bf45158a5e14526f1c3ab1bc611dc0078386a10b0aac71b4fbd88763ef2126c575049936ee18c82091b7619ca835c4c11a513f3e2b583130ccd31c62c5841e8a1331fc63885088c1b0ea41c543718c1a0dc27e5c5ff0cb615641e78fca98db196c7e784bc8ddf183c37743cb879601b420f45438b6e16bc2d985b90a852ff627784ed0a7d16b683587648acf159c2d685b117f916b663685ad0acd38963058e248dab146428b83511ee109361938547037e1b5412650838bfe37940e381eb057142060f981b485330a6410982fea0ff00e4627507d8782326283dc1eb1b9941e63448db486e315cc1b85077879a0d5a639c31518e5153632d854ca0eb05cc01e8176996f10b474542a5996e0a9279fc3bf1e7d41ce2638d2498e731cc7d35071875a0e22837c18f042d31ce6398d649e97168c7a585a4a0db2e4c27a8b549fdb025412c8feca0d72fd464250698096292a833c37f08294196104823ca0c714fc2d54f579eae16a21ebc3d716b115ee263857a8edf182c3b750618b0630d2639c2f318e63e6c0d48c7a8dfb0edc29f45258dfa149282fc58b0829417620a8ef787560e2a687c03d022932e630a864889ff14dc77b8d0f09fe168c65c86449e030edc780477587921dd282dc6110d0e272282cc1950539415e07c802d07560ed420b44498892047208dc43d02354156004800d023909460f4819104a2071a829c6110d091afe0e986be80c700c40315051846a3d82827c5dd017212bc08e504d8462394a825c5ed0cd9412618c8bf2a08f03c461d5045877e10ac1f95043852619741078f9705fa3d4408b5041800e40fe01080c49b0f0d1c624430f87021872151cd87061e066c151876aa07b10ac2c085a2a077016c75086c90076106a819c22510694036102827f047a3f5615b823a8e6b0ef439a4c998cba326271fc33b1c7d3e3e1098f8e986b196c61a4dd78106375a246c6571fa902de05b848c8cf7197433d4c5781c6315a3abc5291a4d1cb610087a68ddf0a4437785468e4f16fc73046f5876a10da2a5cea10ec63f82170c7270e5a1d5c37a854b05c13cfe21584149af3095c7f64ccd9f16016c1e782d28eeb01bc60a473d996e151a194c291065235e22dec65f0e7a3dca2a3c29119990a9610182da849f186c81942258eea16f42a3832b0c0a0a9463f82250bee19bc412882f09a6136c40d824f0f151dd6152832b0c0a403463645bd8a8e089471544398dc616f2171c27f0b4d0a9615287730dda40743da42a5844a151c5f984cb054a1dcc376832b05223cfc081857905c6134c3e881fd1036136c26b827f0f16205411c84390eea307a79fc2250a8e2fcc6d3c4cb10491dd62c086570c3638dc6d383850a320a5479f85312052071a152c7730dda0cac14882a50eea1faa152c2a50fd1151e2a38832a073081c0e35037869a0db27f2c5cf090539ce2c18e729e5f10fc6e746a78d4e09d2775c57d1fc936662c08d989a070384681458f8bfe118c1b3858e8eeb)))) (q (q (ReplayFast.packedGroup 6 0x32ac0fc81ed121e0afc48548658b361ea643287a9108121e6324862110611ea612c890b21b2156c2ec84f309e21ea44458035002602ac46482c1057e2454487825d03ea03cc8438ea31c020bf43458dbe8f531ea447248658f26222c733892121b2217e09388e490af215c493485b856e3a2242cc36d0ab2390a42bc049033211642e585c31d72215442b8cdd0c8d215e2a890bb0b5121562a885a284ef00c413b485187fa33da425c5510ab2106a420c5510b4d20f62cd88aa8e7702846104719872e3d9220cc9cb08da23720dfc0991e71006e02485590bae06fc00d88e510821e4c48e845d124212ec20c83d30e761c6448d473b80be20f220cc793123a017c2a8855909da13c41b68025074e017420c891b009e1cea420c8e511161ea6093845d1241006e024801b08ba1ea241ec5510ab213bc41e47a98f5237dc420473b88021cea420c55909da13c41b6819907ed1ea627684f10052009c01087a906d9006e02f80490aa215642778793003620f620d850c803706fc00d47f390b2131443047a986ce03c4016473b8e762104262883c8e77130c263885a8037156402487930aa2017c20c87a90b96175c2ec85c318da116422e847f10961fcc1e9873b10a2012427684f106da0ecc0a78ecd0d561ac467486f70036272c2548858803713b427784691e4e215442b801b0a3a274a39dc73b13791fce2eb85cb08fe17642e18c6d0ab2154402f841910be26e44dd87f30e22375a42fc71910a3270c4e284690952214238cc14f01063b3435887191db9212e2eb85cb08fe15642a8805f083223f447c846910a51fce0418b8f1d9604cc7c38e7c8f531e4c27783fd0a1a1b7a3c9c4ed09e20ebc8504755937a11bc46e442d885a11a423588d6885b26ec23788da837f012422e81bf124206642ac845d00be1544277841b0a1a1b7c22c85d70b9613bc286847f015a13b427984f1139626f4234885718de3e441b6802b0766274c28281cb12a106fe73680490fe61164277842d0a1a06fc2028199123510b61d784ed09e20db422c805f0b9615442ac85d70ab613bc20f842d0ec6119424180e91b3e00b40e88793123e222c03e813112223b5415b890f01ce1a841d289250eaa434c486823b216209ac48582470f511e4e0ad8180837f15642eb84bf096a3cf42e5855109de13cc4298cf710be216426a88350f261a14427815f0fb6073c0df890a8fe715642eb84bf096a012402f855109de106c1fb850d0dbe1cee41f84c310b11b7e201840513711abe1d5909e8d5308ec19146679b6639ba27cc0f51dbd13a60558c6e89cb1314261884a830f0fbc36440639afa0622024c0631366012447b8187024e22720c3c0631366012447b84a90ab2175c25a85cb09de13cc2788187006a3bc400983f30156235436f886509120ea474c4187809223dc03185cb0aa215642eb88bb09d20ff420d841f013a0ea4306846509f22354272848310f203d40c344f98bae170c84f846289d322ec03185d70b8613a423184f9080610144d789ad076a427a27cc0631366012447b84a90ab2175c25a885889d3012447b88bb029e018c4d984a90ab2175c25a879909cb0124756817080930124736889c8093436402484e50ab2018c1fc88bb136615444d7841b216e100c41f44e580c626cc27280a1025a2462272c4e501ea018c4d9812d03122462272c0631d3d125e04e83ef00ba013c267419981e23352031c06308ae26c427485cb0bae17642e18199094e31b47ac889d21b222ec272802b0046009c7408181123213240a284370d5e0ff424b44e988ca11a430689ac89cb13bc27884e51e7a214c1c784051359139602f85510ab20ff420f83a90c1a3a3466d8919028a1abc24bcde109c9066622b89b100c6172c2eb819909063cf423f80e9081a0df445d8497099a13a4218802c89d3013c364889d00fa03a40118189123203940a286a90d5d125e22b85d70b96018c0cc847f1e7a103467f84ce833326c425f84ed0c1a26b42348867092e21ac26783ef09f21efc27481991e6113a627688670aca179c27788690ab608fc11d83010cce1db439d84e90a36147441885a11a2113e627688670aca179c27788690b96170c1898fcf130a1db439d84f909d2066c28d851d0fe620c41598648892f013c26686c9092e2272306c4ef09e2183224bc7bf0096210a031c5cb0aa215642eb84ef09e2125c48c80f100c604cc6478181012622ec20d814f02aa0e2447b88d5015a115c23f8e3480c7125c48c89af0b96175c4a488f7015a115c4d883a1126a25cc46a84831a061e5c73590d900c622724b9c9af0aa21564469815b1176106c2018792929326bc07e8457136225cc4a4871b19ce1acc4da88d5015626646378035005e22ec0418f16936b02a436f80ca933303c40558d1702c23bf24b9c0e101ce23544b98d9f0566261475681251139125e24b80e51331125e4d7849711ee04ec046817d0d8233a44a4899988ae26c24a4c9af0742123c36f89350156235249ac5510ab213bc27884650dbe11a446a89ad1f0e0e3c84e8c6e892f02342768457136203941d08ef902fa1b043728ce921da0a7c4cc89731d4e24d42e08497091e074c0ef861f08d225244da8ca1135943b66cf88d50dbe123a77cc141028a235446988ba9333039427784f3133207440eb81cb1291266605682c90c42) (q (ReplayFast.packedGroup 6 0x41607d81050112006448e80871c722582082c07b1a0a03ec043807d003222cc48681050032167c12c8dc7124a246c464801b06b2172c2eb84ed09de1224237886f1d2e07bc07a8cc6846311ac054814d1a0503ee00c888b017f03c403d818880e31a1463688511069006600c801b010a01fc05f80711d52220c2cf825911522244082889f0696141407d888521b2221c054813504620ddc20e8e9484630414237889e81f70214038807f1106234c0388085017e01fc441825911223aa42cf88a9020a227c282801b0b96175c2ad85d909da13bc44380e901f6225c17e87fd05b2226c0b68ec508fe331c09d81ef0f4613d444740fb80e2021405f807f110609644488ea90b3e22a4082889f0a0a006c27684ef0462223c27a883680e339b40468071017e03ec1258987024223ea158c1f70b96175c27784f104ba22747868c3101ea120a00ac01500320ac2038c0bf00fe01c42d088c2820b103438340719cda00d463780bf04b2167c27984ed0dae01ec2ec867f00e201d41218753065e1c1c35380a7003615642eb84ef118e232c46688d711c23acc0c5834b1c061ff425d81050d951c1e27784f11e751a9e01a84e8865f02fc2cf832e80e302fc2cf8071065f16844ec407189e602fc27686d7006a19fc1fe840d00f61a9c12c801b0b9615442ad85d909de23ac47488c711f20dd40c580710a0a1c3434282ff11ea1ff43668835065e380a353c4f3017e13b436b859f006a19fc20685d90b86172c2eb8c6d04b201ec38386a700e305b412e80708e0f006c27684ef1196238475984f51cea21da353c0bf07fa10342ec85c30b96175c63685510ab61a1417f88350d4e16844df46a7806a31bc05380bf04b213cc27686d70d4e16844ab46a780360d2c277850506ea1ff43838105065624ca082c01b09da13bc0c584f50d22041443b467f828202fc01a8c6f014e3acc33f8259002a006403d801b0d4e01d41fe840d0eaa252c1a5846f05630ac40654755818e029c05f807b0eaa3a5421682bf1e4207d423789748eab006435c870b0246006c77788f88d770d2c1b946a7817e00d463780a71d6619fc12c824304ba1d5435d81230d9a1a9c4754755814e02fc12c807b1d2a1194306875505820afc4cd89711d5607d40798cc713411d56053894712960af47558943129e07d479046a789e613b436b801700f60b0415f893312e2062c0fa859f01e6070401689a7075214144cd467f817e096403d895111fe04d433f807504ba0b044d1467f818e005400c801b07fa10343aa89bd01960d2c158c6b90e160dca05fc08b011a43a447b8961006a02fc7598964817f022c47b81231cda23b2024c1d103c607940ef80bf12b1006e0248459003506de27684f312821b5c15040bf8ab613b4279892d05621d82018c0951975006e024845d003602fc042812d023e04ac4e588ff131e039476a897b0062274c1d2804d8c4207946694031803604b402481b7075e047c47f90d9118200c4095898f1daa25ec04284ed09e20db41e9859f21a6216c4b28951214a24e4123821d0d4e013205fc1b7017e006c4528123025e221c44b8ed5107a225445185cb0b8621e44544419872e1a820dbc0bf003606dc4e5812d114506de00d81b7011a012427684f1017e15641fb836d07660e4401480e50832123c38f867f0f2604b4091812f110e225c61d82b712311e4e452811f025623fc4c78ca71daa07944bd467f8036012427684f10ab20fdc1b683b30939106600d804909da13c405f855907ee0db41d3846906cf26f4096889e836f012427684f1017e15641fb836d074e0ecc1c8801b138622844e389b901ca02140db84690d4106de0f281df12ee3a9c49b40bf803601243c981b700f6023404580fb12c200d46378419006a31bc05f8366883307dc05f8caa836f39b40db8049083223c433f801b0566199e33381230242263a33fc93d083201243c9801b0aa2176427684f30b86169c36b82b9046a3e6424e83d30cfe215c09189c50eba272a49ec419036e0124478c3670189199e47f812f11e10d9e00387930aa2156c27684f30b4e199c62786d71ca20d9c49e4667800e15442d38e5101360a1401641b780921e4c20c89cd0bae13b427984f10052009c01080db06da163c05f8d9f186e39b40db866690af23f447d88570eb9199e00d817b1a0219fc4a4812311fa23a433388c69293272c49c866711b919fe42b81230cfd106627684f100920ecc1b683d300361e4c277894901ca106428687631cda0ff42328973138a048c47d49738742108c667848e8833006c20c89bd1cda048c47c4419929213b4278804907660db41e9801b0f2610644bc89731cda23ea4bcc39701ca07440fb8e6d11da3724350813308ca11b47c388c6883325241cb801b01ca13b4278804907660db41e98793024627144b981d1194e1a843618465083205f40998f8692e72ff430f875c929339b447e801b0246272a49ac1371d9909d636e8274923322a4451888f01ca077c35048f78116021444948d581ca037446d48bb81c625e207dc08d01f522762a88559082a3802432c94321ca25c242bc8fd10ae240a42cc0930311215e31088ee8037012400d845d1cd213b4278802510b11ea60548d028037215c00d8049116613b427887a907660db42ac84f308ba21941fb8091006a004c05580bf1192) (ReplayFast.packedGroup 6 0x128c24d80d494270eac23b80ef0949283e71c85a6941b15641fa4a0788023b3470586ba939b05b46c749cb82d2363a4e3ca07024a2b5a4dfc1631b1d0abe2ff82af0bb926ee4dd8b7f03b62d5a4ddc1dd03c22d4a4dcc9b91376078c0ea8b6c937726e45b181d9170126e60eb81e503c22da24dac1e9038d26ce6c1801293630d9400949af82760cbe4d7814f065d26be52f8155151926b64d689af14960f6451f49af87b60f745f349ad97c629141ef8bec934f29e42008b949347100c1ff8a8690f307740f08b54897712ec509887893431a1c3088c9c933b090c19f499b98ee0fd24ccc11d20ee004a4c2c2ab187125e65a78131141925de63b8c3e86c308041b0497598222fd4148832b1c4925c66c58c8492c702b46dc49618d1215124afc18f03651ea61d087a8929f171c2ed8462929b08a4757494b875a39e227ec09d075e3c1a12dc18d04b60ecc27e8c451b2a31dc1a741938326072a3dfc7bf0f811e26265902e81ff03fc080d0270f1103fe07f8101100d1e663cc87a110da135443a494982f205cc049802c928f065410b8007053907b60f6802c906f038c41b47bf89a61efa4a0c2590dc51e664a08ff50f31250626d8ffc8d331a643a24221844224f627a87b68237185408d446d860e11b249bc8d910160c9c3f142c38c160b0a499ccfd19f111b6100856d08d924661308c5d0ac5245684082b88e7f160472d4603879a3f2a300c5dd08c60d6400d450780420b3a233c6030e7e1cbc300850708ce188a14dc29b020e0be2285c5750a15242e50a812b161d23ee512812b165523de21882830b5123d62948c0891e3081c79b48ed840a40e2475c2b9052a071a116c09d045a238e01c8f2491c3039437f48d9866643aa46bc0a908d61c3a469c33b1969233e0b98dbf02e123360f782b891970ea42068f488b7716ec16e48c79b4620c23d1c103098a1e8a461c3bd20d6130463048bd8cae15f42b148b588623a2a456c03900b11cd63298734913f0f041ab489d8022226e2208356912314dc6c6488583e20b3a439c209062a3e9c0d88bff1f35139627288729107197432d811890f7087c6024879946e08745ad48778afe3f42388c04507a116d632c8ff882a70ed460c414398ca054c0a18aa88847100c0aa84230e223bea27fc4ff1bc90a8e2f482a2866b010c2da40fb866a03ea36ac5550da921be1df8cb68ddf0c9c377470d812e1c3235dc3930d752196278907c888f111c81048578bfe35b215cc5ff057117962f28da490a317fc625483d856e413241bc1e11b911f5e0ad8d8e8f5708cc7b047a586260c443d547a38616348a3cac6151b5116b62d68d2886530c2c19447938bda19ca3aac3db16851d4e2638d288b6b084c7a1453184fe3a8227fc583183e184c2978e731ca631142ff84fe816702cc7188d4c80e714c42da403f98ba01dc039803f0b06158a387c1350195000e356870b00ca000c1b9435f86960e4c1af470d881a01ca371c43d0c2a22b2312c65d052638da271c4dd09c61e522c2c72f0dc6181416386250586146c2c24707898e2202365c6150be24222353c00b001e0472348c0971bd119fe697811c8c8305a46a445ef81c2032a2b3ca65161e091c58c454f8a6e17ba28ac1ff060e088c34c85468a2729c41238b1489772e24510822116a90936101824c88db194c2a7441d8bda1a3433743778afa14521b0c3090acd0cc606a81768337066c507432f829a293a158c61918a109d6346904a84db09d40be4259874e40da0e4c0750016002401f80410a2607241c4424b820e0a6c39441c1812e0ea42068e93071104163eb80fb86621f2205fc6570cba0c7a038c44f08b6177202ac22b1abd001600c8005017e232200bc01b06b23a7a002c0bf00e2006403d801b09da13cc07d801904962394054810500e201ec002800700aa005c0e083b71cf20064038810504962394054800500f6001c02a80170382434c6a541c18032006c1ac90c90381005e0038eb3124208dc00b41c1803201c42eb8559000e3acc25d892109da01862628870802f04a4488400580322394038807b09da13cc07b88b3010200cc48686d70b3e242487080050c1a0ea47468cc51a95001600d801912360d2c49280171216371c0c580050d221c3c365837500c20702125ce6d00e104160388e6d00e2006400d835909da13cc2e18105049603dc4598081121a1b5c2cf90c904b2013c36483ef0b4219b212cc8e5115e13b40b887a48497175c2ac8071020a001c75984bb0032248403d8055009e239400d835909da170c23180c11e42092c12c8ea718aa352a12cc01900360d64864864103da352a125c4ed095221ea082c01900e201ec00d84ed09e603ee48e8083011e22cc486803504b21b5c485890906c2249415882c1122903de27984f11b2101c607d8087020a092c746860d01ee257c467808712c611b400d834b00fa22d400c890d00f6172c2a885d70bb2170c86c80f111da0604054813302ca01c400a40f784960414746860d0032006c1ac84ed09de167c13690e101ee232448f89251b8e246c236886f1d4e3a5a07bc59f01ee16846888ea284db092c07d807d003243846a580f104da168447182bf12ad09b687088b704da2192125c0fb010e01f4044801900f6247446c88bd12c209644a6824b057e25da125c259129a236486082c11339))) (q (q (ReplayFast.packedGroup 6 0x1c1e383884c9d1b03847464d5f813a357c3644e8d81ce2a7255ac0e301ba2ad26afcd5f07c9311e2178431188d3a2e2e684629b1709646c5497992f204ac0978a4a8c6718cc31385dc9d1302746ef495f92be09aa373c0e70dcd2a8e06f8aa29cfb41bc10b8195057138d61d783a906ad37be0d282b89a5315ac694419183d606422bbce351bdd0c4641983110fd50d8673e856b06c215dc263883e9cfb131c3de4d4399ea1fbe40d883509ba384c40a47a59a5e203a166c2cd1a850c363d287b9061a1fba5bdcb7b0f5a0c4c4004e75859a0b2c735472b8e560ae2737ce110c8539ae21a84330059376e0148dda915b16544564e67840e004a71bc0ad17d138d61168d809937196c64d4e3190660c4c3da48ad813a22b2712c0c10186004c1428d5c9c17379c418430590661fec18287ea9b6736cc4044dff812e1bd26fbc5550b51297e52f86849bd3133c6eb8ea119fd379e81987fa9bc32404453c923023e229a6ebc4cf08aa3f826e4c77119c216a26e3c825098a20ca6dccc811169202e819880a8dbb20d43fc8225104d09e613c808b0db936ce11288809afb15f46be4061930601826becd7d20c536962ca85629b2b006c1ef83d9114100fe04b803e9b230964775850c97bb3f0c11d820b11350e661cc839f17b936362c190190b49362e2c0841e9b07360c58f80871411360e0458085143d35f61dc83b50b551f9e16387e68ddf0b1c3774d6d8ab23a0416947a38afe3f8a140c281050600b2101c2030f45332e14a8297042e3662142c2851995352e0bb82e902e115e640485790fc1352670385a89a870b2c0164277849209da694c5650f6d2a1649288a9023e240a4d6c459135a203a406c80d106929be1e2807484bf268c40a425384a6097c2b14803900629ba2aec55d07e926be1cd86be865f26bc1978141150929ce16984ce8e1f02a43874a5d94ba29ca529ca531f5517562e385d4998b35ec6624be3820e2f8a4d7c0fd135d22d62c088b491af039446b48f78b0623da387c0dd0e1d138e26b84e2917b13bc45e44478b023cfa059c16701650f1e1e384468cf70bc433d4d2381c21a82688c65d1e69296630d8f94870717fc1c148038282051452c432d8246047c452410589de0e2207dc10501f60cb44014d03812637ea680c835102a135c4124cfd811602345cb4cf98b8619b267bc4e513a92c265c68aaf057a2e0a43ec3ab0711219e01b8f2b063204723e2c561032e32022eac5d50bb22db23dfc7bf0f8907a60f48b0903ba2c6234fc8670d3e21f23eccdd90fb23bc475083bf20510f9e1ac801b04ca09841f3452d84b214b43b14cd789e213bc2ac855120b9333e426884509a6210a36ec6dd02f909f6248817084f709f413d802c999330645b6855d07e523ce4798121025e2402479c991024623ca662cde5039e0a5415c4cbb931e048447f4cb7815a3924149811c996b31f425c47558eaa2822657cd9f02dd32ae655813b02822a5a655cad9029a2a9254cca9915b605345544c8f812e353254cc13b15312c1e8468b4f1496047c5834c65815a0472260c7cf09821f52630c4cf151310fc25e4a5d828a050452e49a393462a22628c083011e29e2553cddf02e1280e5018aa694e72aa40aa8a729863021c0448b98947f28fc2fb831e947f19b418f41a39992068a4eeca3f13b92a660a08a989843383c0b84b7b860e0c2c3dc4acb95962dec15f8bae97c7042c7994b1796622aa415f8b16832306440e348b197c62e7a457c8af116128fe0458a3e97c72dac2828b94960b2c1c0928a4a8ee309743b84a49969e2f440908b0693f729244fd812d1609292608f812314912da622d8b6c96c717fc1598644963708d47cc4af3a0da2e7a29ac5350059296e42b89b0943b287452d812f17c5296e4ff8131163d28765c38b1b025a2872501c1450282296a4f9c03700b1011e1e2804693db27b45b489f31466047c57949ed94062d8c094813113d92da6090812f16d130662ac83f297eb15641fc4be798ee32bc44d49b39c9e0a6c4d94be38256287a5e7c2e906412e0632c80b91f7e0cec08b4b7f805637fa4f9c12d024627ca5b6c071055a26c25b4c12b13f12d8e5018a09024a2b625a6c9450a572484488812911c9139629584e49673156c11f4b2b85d2404258ac22b0ac52c3e2ad823c946b03d46258de700e1280e5018ad3024e2cda505ca0b161e28d40978a48961f04ac0968bce9417282c59c813116992c2e1f9805695af0eac1c649b181ea31622c6cd710b1a3eba4b4c0371dad256e7798176834f34e40d389b09137226c009492d8c763c2a077c0ef1de5224e1c5905e8f3f0bc42ee479da19242c43db478180360904449895b12d2088449645bd90621e043cf85bd0f392a462788cd68297052c5694a25812200d45128dd8802b11bc0548014950b05145264a6b882e0f1c1c54a639ae216346a14a0582762a420f4c1db03c22c2a0a1c1e9005904f60a18a85168204f456246e783ca1b9a4efc5ff059619224eec9dd14c601f44ff49db93be2814044808313b52816502807d14d5277e042808d00fe277a3eec5050fb92a1e048802c93bb021403f89dc8a57203c260882487670ecc1a682590a560e22538c55d07ed297e0b18488948b186c60f421d843a1eda49ec21d127928fe040808713b5289642780748dcf0e943734a158c92) (ReplayFast.packedGroup 6 0xb0e39c852f0c2606f432482c5052210e4161472f8c2613bc15587588b1b1dd41c0858c8bd30c2c3b785e90fd51c1e3058706844b0894418470786161f441488dd48ddf1f044228bff10e11a9e40588308c4720345e0458d9826373a077c33b01dd025604a85f70f12115c7fb425f901e040c1de825e84df1fec3f5882f0dde1f4212fc7b5101e20bc3e882910ada3a72077c689191902563c48623012a15fc2c680ef0cb2097c353826f1bae13e407a89ed19ae3c2c5b486790b4509be137880507560ed42238cd71f391a9e2c684d08c4703bc12f8e5502e5163607784571dc503be3c4809501fa03bc71f826f1062163479586231bd23ed4412881b1066230c40746238f1203bc302ce3f09a1163619d8d651c91122e2088bf081df1e2404a848b01de05ac2c68d55100916363538ef709a213e420b44d190362094268881481df03bc245825f20ea3192245c095106218143c480951062122c19e88330ff617841928d2f01fa203c3e8856920e5122e2c683210f1221347d188330f1235c404a80ef04de34bc740843f1062097c24588f1200a2b5c4cc820d0c4612fc38346238bc235c42bf86591b621dac39786230a3620bc28e8a43183e2f1c2588562948716fc280882c91e33fcc22b8e128b1b20cc3c4825f012a20c413780fd109a3a0401d80ef0b1a0cf42bf8b7f16da356c33e81cd0b9e23c47098a43193523c6697843f04de2dfc37a85a315ae0ee429f88f113312db621f884d01fa196433c8b6d1a5a158c521c4bf03fa290a5b6c6031c9116362c68ff31c26326c25f81fd1066290e6d8876518221d143fd458d84fe08142c6823a8f131e2467a480581ea12923c4c805012a097c3c48e2b0d1e3b14521884c8f13201404a8ca904de2dfc12f8bdd16361e246108319062e0a2407a824b01891e26402809519522f7458d8f2f0cb609bc5bf825f18421e24265859719662da45b6827f068231a25b6c5cf0972158418e8289056e030465a8b6d032d31a613f831b182e32ba610c68f08ae2c1a5eec805012a32a41378f2f0dea2f722a1c5430af52f7607a84571c7212e259bc20f18d1201659b880508ae2fca59bc805166e0c5c7244b6d838a187259bc0951c15230e2f0843b1185296e1f18da4900b025422b868f09f2116407a88051e16394c1f949ad9afa16a2402c68f04de377c27c89ac89a7089440284d3100d290e1888fa71c6128d63148b06943b2d24580811f1485282e32e8a5a90d3160c13f85a88c0f1824303886892b73434591492d8ff60c1c3da484d90661fbe18587fa8e0f1ed47c5880f098e3f02251ca37109a2f4204acda301290e66828809b1c5a377a04accf50732097c3df87071a5e12842518f2f1512155404a86290c5a3d2a04aca89079e156479785f10cb63aa4610809504ba01d23dfc68d18c51c1e3f7810f01fa0e6469784a3094212fc22a88c510661fec41682810aca179c3e889371a4915de2eb85cb1d3d0e6612f839919ea17c4251865b1e5e2a2469785591c7237fc0b88e0f0c5218b481543998946097c1cc868d19a215dc2f58bb51c2117ae40d883509bb137440a4577883a1a342d585a50b02160c6ff857701de0d040bb457781de352a1ccc3990aee38c42f587bf125a1c1c62f8932925b37a449947bf87321214086843f1d02115c7bd8d2d205639247a686368bd73b2c2bbccf50bd60e642428e810f7e34b42aa85771bed1efe7408d2f021e0e6424280fd097e115425888c51b3a20cc416880d0fa21fec2b290a88bd70e642f587bf08b2392405682b7062a4154353811d1dee00dc5ee47bf890a12840878d2f087e3a0418f8457055a384c69686370aaa3d2a1ccc4a3125a18a44ad8e31146a0e6422b87070ca224ca383c4e51f161efc519439984be18fc314895b146a38c4251892d026634bc7c584571c263dec50e8a0b1dea11643838399174a20dc59b4a358be20c8432e90c716d9256e31485f11dae256c70c865d1eea431c51a4e198d4e3924056811d006e38624adc62908ae256c7244ed799ea18a42f8865b1d022db2765c321021e33d2762caf51676048c755c45717a115e62bc888092b7113c3018d2c82eb256c0ba4ea9887e3a7c32d8e0f02e500ee6978ddf00ae00ec5444e9f8bb23a046364e998b060d0271ccdf7125a1e42667c4e51739097e7aa825e8f7f333c02587be84bf38e4682809304de106c74c85ab0a5e2b5c12f4e999c723414049826f0836368c07c892d12661e4421f84570969394e2aa85a28e0f208438384c7107f210c26e883e9aaf070c1334999821a04247bf84551331087610e8b8498ab320444d4c438bee19ba5acc93717812c3e5ed8acd057a2eca56ac65b0aaa0f0c7ce4ad395a6053454f4a8d99622b540ab8a8c941b006c1ac8a0c94d72c3c157824092bf170c2ec85d70c0106ce0f881b287af170c2e58648843b0f5c5ac821d145d21ee0f0887a90db063c84a441b883621b47b547918aaa169a20dc58108363dac2978a6a8e97394c4af42fb9c0a0bec10a8be687f3355c62183f881f703ec46c879089f7400c1208f410b4a13ec62a818d1f721d2a74bc5810b4918e6386800b1e3518be31c862f0bb9362e2ab85a6996305340a88aa088831104658434f869e362a749c03718c921b61d684168f4339ec43687a110c7137c43145658aca3f72426c12d1675)) (q (ReplayFast.packedGroup 6 0x28e229acd9f02350f5623a83d48893112426b8834874b14d41d28beb073e2f7a29ac3a10a6917960728e8c8b732cd42dc8af08bc73f7c53783f4842f01d410b8eae8a6b0e6c1d18be4874b0e741d28be08a6714cc29a43038fd60c0c3fd45bb928a24422dcc11f146113760728ce48563092453a410583d6316a035c0610c321e8c3448fa300d604145fb8c4d079e05a472482b0820b1a2403580610c3211142d9406b8b7201843d183050afe368c30c8fa31fa60414030843d05a20c7c26e85bb00c210f46cf8ec102e2120c035806d0822103422c8b0b13d91376732816502c633fc12784e5039a1372269c4d315810416030843d0c323e8c08285bb82d23924241410580c210f418f86191f4619640828061087a186432c8d9f02e2120c512845b169a26c2082ceb902c6297c241845b13622a4408245b980c218642dbc43d0b67367c2d8c457090516be1d086a088931f9c40b42b18c32120c15884488b1b393c82a458596ca29da2bdc45d07e9015604d805507d115d61688b248ae706640788c530b5115a66cf80f110b205e2283c0230a0d15966ed8cd48a97132c2a4ca3f1d8d150e3448cd0871f2b5c1c7424b866e083c087824b1f9115063448df48a1f0cec3448ee089d710ac2c082090ed2431c5068235204911a6234846f157d13765608ba509a70afc5b9405b80b6410402e44d189a2134c096812313dd134e571811f143d13465678b1f024e27fa263cfa1098e04b409189f0898f2b440938a008957367c0b9446d8b023a8467f903a88cf1fa41638826887717c4324438f997a0e3a21cc5690f5d0eee08787671c81088e10082230d9e1c9460886f884bf0ef423683070b5e097a1b0c12715dd0b8659d8a37023e2bd214cc5ff05310b7e609818485330b34323428d84021a64111426f81da383a12fc5b70b6616e417084aa835706ac28041c58bce0c2c2638542837b31041c640ef978a11ac55e4061838a018407781bc844b0d4438841bd80c2071434481bd20b627246ad8df5106216fc3378301012a1fec344826f104a33444b0825e840709fc66187791b3a3bc460f8fc2837b071403084d1012b1a2463140619066071410185cf00c20c04426833b1ade38c2030c81b012a080c2df85cd038a184441885e1037a38fc14680610eca1c943b6876b044a0a6216bcfe10ec6111a14cce3f0676193c412882f087613ac2f287eb1aca1ed42b582990fa2325c64a80fd1f3e203a14cc4eb0e8207fc2ba86eb1ee61cd428d882d1a4e203a146c1c50c0a06f60e282030c2220c42f085cd0b7e089404a81bd0c9e1fec412882f103601841488fbc80c3198c25f84e51a7a01820dec1c50406184441885e10b9a06f460084bf0cc61d9460885cd1b9e03f41e485cb0cb21fec16b87450fa207f46fa8da5192506f60e282030c2220c411285e10c9e1fec417881b102a0a6469784eb0ae60cf4148880f06c22fe4416876d037a0eec13f87b4840707141018e3305bd080e14681c5118e178416f8ebd1fb60c943fd882504061f4216fc28d09a10b762fd8c08851b07141128e3f109e231c7d1828d05ba0f2445a85ff0afe19f44278e3f0cb210fc797803b021a05ac6388e5b0c1a16842ee8ccb055a29aa16ec5e105331fec41788150fa234bc275857b101d0a36112884d04dd089641981c50c2e15fc64381c51b4620c42f0884d044a0a3416e81c51b4620c430b884d044a0a342688ebd064a3f6c3b287fb18221c9414c8103098a16ec16f42dd8cc2198c5fc89830ad61314377428d8c2e35c419285ff0bc210fc3018c2d151234b414580fd097e198c3b28c1105ba1fea112c1c50c2e21346d188310bc20a342338ebd1fb60c94112843888cf07146d18831109a0a3426844398cc613943ab8060851b17840e28617109e35c419282250cc2198c25f8e131a5a34bc36a85651bca14a47a742258ed61d94608828d044a1f92146c28d0b090a662a387de838b20d40e28cf3021e3cbc26e881a8497043c32e90cb04960cdc6ce829918f90dde0418f5d171d0dc65e6846b158508962a387c6838b1fec11281c50d4d08960e2822485c319541704369887640d20e2c1c50d1a318c67a42c399fe152c22342678b96257a0e2c7fb0586220443580951b6620c41958cef06d20714133887f18fe1dcc376901d0f8608144108f2f1d02326a0e2c43f1b6620c42f888810656025418281c510fe31fc3b986ed1afe03f4797882086d30a4444086090fc221346ea42c3858620d2133c5f10a5e184c3978648838b196c39c83770a5e184c0e28649152216348678386837b15cc2fd85830eda1dac3a0846706e2146c0de8d271812169c13383690bc50d862f089830a3a119c3b542c385860d841128607064a0c2c3b785b10bce15047ff87650cca10e434f8e2109c910e618583250c0e16c42a08fff0eca199426384bf1a5e384c41f42c386c20254112860b064a0c2c2f882c286c317a42ff860b061610e440683611062187434785e109a626ac4d48549087e19da1b0c80d087217a4383830b0ede179c1b0869f1122388419084cf09ca2ef21b0c60b06161dbc2d885410a1e22444628e210ec61dd41b0866512ea1d92287c5e7105910e62f485ff0c161c1c185809509de203421c88310d1e178426989ab1782152421f832105161de4739850f0bb910e62ff860b0616) (ReplayFast.packedGroup 6 0xe9436742b180ca003c158831918850ac616782b085a718542f68d06859f0194007854a85630ac4007806119b2342470542b19a0201840078e2284f309e43ad8ada84f3048409589fc84532cc4576811f145907061078cc080cb367c03240bf811a3c8a032c061001e34240328e5f00c2019415880bf063e0c8c6a5827f050e08d411481c104f21bba0e0c23508ae16dc24085cb0c3625340e08c1708ba178c2aa8487099d0ac60078311084902065768ab9010229f2032c06100ca003c68440818152100c5c786ab0d621adc37b85ef1e4e2ec422b8bb280cb003c0308e2300ca02fc18f83230412020473282b102b6057c0ae810f218e330c1678bb520ae0d44641840709010b3e2248b8317560df453e42b1810215a4032831f066e02040b28061001e388c2b981990aaa160417b82d308922dbc5c18a7d048e1a7a040c06506460c7c1048061017e020413cd0d5218e043c6cf8e4918760ac46a58467090200a4010861b05da3abc1c48ff310ca133a040c06506460c7c00780611b3e05cc6a5833701022c1c2db84570c3612040e08df7059e29ca040d0c31de1019613c904700c2003c13c8465026610ec1868ba717122bd42b4816302ca2b0c54180df0152020401980cb0d721ab40328403093f06645e5443b84f215a4007806104f210f421d8ba71d7239940b18ac3057e2dd427d80f10e2510ee03083050d4e08246de8df105fa058c7f24279801e09e41868425891a2e9a13cc3110432003c0998b3b174e2e24071827887330e645cc43a589de186c3af428d860e0a32167cc67059d0e665ca8a791726281c572437d84921a7a127c24f038d07ee0fd8e6a86a316042d442f78b5216ac2be9014859f16ac6a484610475093e03981ce8357047c523406b959a2df415f8bb280ab334402d400f80c201ac007805503ea0b3c168868d0c9d0156275904709d63924030806b09d6015417b824f017e003c2ce859706a219a46cf837d0902354c6978ffb1efe09640d5831c86fb02b4176826716550d462ce85a10b2e1a3c18f83230c2a385c1eb810f020e042c61f847f1a22120c1a883fb019a0f441be828485ef0184035800f073213aa02acd9f00c2046c22b806109020dbc035868f0cd6195c02a84eb001e16742d0859708ca04cc61d80ad0b6e132c22e8029004e008406d85cf0b96186c8088b3705ee158c192816b183a0cdc68989db1f660ff410c843b074a2e8c53d8ba1084a288a1d2c9db074a242c47d849f0256289c51589e303b2348a24fca0114ca1094594443b874a1a640f288310c42127c29c8b4680ab13ac007806100d6165c2ce8f610876195c0278054873314d41cc868e89d7003c72f80610a0213ac29a86ee89d7003c0358d9f09d514060078e5f0a01015604d805489d7302c0b984eb02e114060078d9f181605cc035834100c205c4275845708ce1674327866b0aca38142e782fd04123c4428084cd0337203c3f587b5033620b2275c5311d423bc427583408a6314c4700443b8d1e185424d843a80ab01547ce42b196d23242127cbf30ced003e1278061001e1b54626424f849e411c300824f0562195c007806117e619a4176cd9f015a39240bb9075087a31bc2408483023a173c1768eaf082d180612786eb0562195c007806b00c2057c0b5816917e619a46a5831d0682013c2c1902d040a3efc522823a849f1bac158868d001e1bbc2b4806b001e0ac434686eb0dde018421e8199064a058c0b2824f1a01105e21e860108c61b44240424f882e3dac127836f0c151bbe16886ed891a131a375cead0dd60ac43768d9f0562003c035817102e63a846dd8dbf1a011bb661d80ad0042219a375c2b1001e2fca36acf6f1806367c61d8e491bb612042338d911ab11a9e182906506191a7e3ed87df09ae1f8a13bcba5170e2a0451981e104ed16ce04e88e28acb120c23385db1b2d0e165d28aeb024a28a2136c08b04d9003e1c2800e891b20c416387ea801f0184246843d0cd6195c007806b1b3e115c056845d0b6612042e5861b06de15942c083c720223d4400982131c9e158c1928d150b4e182e28d86988b0f0f6c4b9456580d63402246c60b099d003e007838589960ac6030806b0ced003e2b2859b0c16018400785871cca3ae4267868d091a105c1c2853f1b3e0ac2246c1650ad10ac633585f70b221a7c0358179091a117415845879b3e1594007851b0c1601ac030817102e601bc1928dbf099e19ac70284570b0e12041b78699906a1c54417400f9b3e159400780611d72115c34c42b18a06392c3a582b08d3310f4241861b0d9d003e2c880611b3e115c0b8817309020eb48388c910b92186c68983890ac6002c0078261207e01d232ac6a70caa2802246c7ff1b0212322b2c60b00c21a642b281991ed515962678eb90aca1e446c588bd0d9f367c22b8e4d1a8e120234cc60b099e1a64305806b00c219ac255816d08ae10f424184810b9e232c6c585a705fa3a62353c121025627c2246c48d187e0d0234fcead0c163bc434ccd9f02e119de6cf864e8cab0494568464f82361a3a305c4cd00d6018434786150b6d0ac67028340848b0914158460985a635b456a460796e22e141238a7e8c0b19747f345e98f220fd22e2cbe31b550cae43a832b100d119e2df85c509050fce63b83f28893112423342cf819a0b3a2f3cb3f023e))))) (q (q (q (ReplayFast.packedGroup 6 0x414c49941cd8aee133a0dbc01700360d642e585510ab2175c2ec85d109de13cc27882a1076a07340f481b7065a02b486c845709360d7c31f863b0b420ae45358d1f0046004c6768dc486bf005c0e681e908ae04fa0f4c1cd002e115c73686670a55073600b80f509360c1c0db80c101aa006c27784f1002e126c77b82a108ae0c1c1b38393036e0adc15983590ab613b400281cd03d218ec2d0823b0f3a107c02483d70d361a941af441f915204b44e943d780360d6484984f5025a223a0f4c017060e06dc15981cd09de13c424d8ef7000a006c150845706ce0e4c15b829f0c3e172c5b1859f07ae07a44dd90a5025a22521b3c36712350f5e34e86e9059225648538c04860f39b400b849b08ae13bc2788ef71966368c2a8855912661e6420f800f018203da150c0170936005c00d83590ab20f5c1fa82a108ae34b45f984e5131e248409588a48543018400b83d70ab2115c18385d7096a15446bb9053054220d21ebc01700360d642e585d70bb2170c7368c6d07ae115c60c87930a56139465d43d7802e15441eb85a700360d642e585c31636115c66443d7802e006c1ac85590c76115c696904b183233da150ccd71cf506de22b8c26802f005c0cc81b6845307cc15c41b7802e172c2e181b70c9237ec04f90b4836f005c00d83590b9615642e885c30452191c0c1800f036e0fd42bb8267099e077e2ec84ed09e6077a114c0171bf6009466e41df809e19ac48a41b79d5a005e00b81b721b2077c1eb90a300360d642e585590bae0fd4425907108fe01847c3842d0f2e214c42186df2136050445941df836e005c30f84ef09e63a9c61c8ed50596144c72b81df04520a8424b801b073a172c2eb8483000a14c4306842c8453077c27784f3036e30e472b80171daa144c1658ea70c3e18f42cf8229092f39546238f3c845308a4280896a83bf06dc86c84ef09e6395c00d80171daa144c1ce8ea71672187c27689db1096077c1508cd301ca2424488888b044224920efc5cb0aa2175c31e90711a6211fc2f541b7802e172c2eb85d90b8631b4183832d036e19ac2678a0d03be428a114c01b073a172c2eb84ef09e2120c0028f0d085a14c20efc55b01e63a9c1598584836f172c2a885c31a62191c159800f0a6a1e6200bce6d0b96170c00b864707ae166c2e585d7005e018423f848320e213a4036884a805f172c2eb802f09d23e1c01a847f109641c2017c5cb0aa215642eb84ef09e2120c7868415085a37641978796802f17642e185d70b9631b400b849709c608a4753861f00360d642e585d709da13bc27981df00c211942418e5709d206dc01780351096152c2b2891d219222cc201885c83bf156c2ec82fd0b86175c2e58c6d003613b407f88e511fa23a448180190aca077c27a879b10e213547e644e381e617642e185d70b9631b42ac84ef09e218f40fc857b09c6018423f8177075a22d41c444e39b1e138a114c017056608a47598c4f2169138e2eb85cb090615442ac84ef09e218f47868d31082a10b441a84e310a5165e0f982b91875144e289891e8a6336b407285308b0b0c8c6a2823a8af70274780456981ce03944874567a14a2562089c55909e613c40898f448acb039447e81211315152e00d83590fea152c48f8925123a22cc0418fcc8a9700642e086a10d56270c76788be8a73247c298c0e11191144e451812b131514060ed81d512550cb64a285bb111604944724307865a222c42f892082ff003c0bf4223860e088a27dc4fb16421b9c58c44fb93721b6c28986e70acd13ae479892311ce04a448944ab8232377462441c78aa2071c2d2432d865a23fc0968886839b073448780df1191073606e80e311a1071e85e85a8801b07340e3800d0175128e1068288890f2bec5a0811f1475112607180e7163910ee08f8a18884b241c494812313ad104e2bd84ce80b738b402d44118b9e1752163c00f05a20b1c48788ef023e2252203c8ab124e047c482414b82960af415d89e1151e047c54d414b82960afc50b8b11023e2b7a170c2e115d10e9632a8ae6858f1e1c163878c82972a844f3811f152904fe4bc84a28273309c1334135826a04e40a58a9e800f0024003820b1b3104e609f8139152504d65998abb026a2bba0d5c1ab16950df61f78cde863316f43cd43118bca2ad45518b2c85ff008c0138e9085ef027c79c42ed8b72271c095812113ed0b86596811f144d091612284ce84f309e417042cf923e23f408f88a2856331041c442459fc211747da4229800e30da0e5cd1b05fd05de08d86cb0dc60eb44e040db9366042c0094065848a161202acef1154d003e030800f00aa019408d86cb019a39c2040c45b141501961688055801e01846848055208e018402a8e65001e019432b8465026617dc6cf80f103320bb41d280c503120594006807b03962b2c246808080ab0154007806101b60ac40328c63087a195c6cf8e49015a1204241837f0b9608a483a8177023a004c20984110426158a114cc4305d20c7206dc0db001e01940308eb90cae17dc167866c81b7003c0308d09001e018411482b100ca12ac6cf843d01b508a602a8169056201940078061087a342406dccd11f1611947248c3b0902120c01480db1bb6186c1c4850d091a0d245168baf17622eb41ed86fe80ab003c0308d090562019402a848d04510bb68238568859f) (q (ReplayFast.packedGroup 6 0x15642eb84ef09e241143338123056223e42448ebf0e0613a4055840501c600d476c88b6805f0124017801b009e013402d888b07be034a02dc049005e013c0268005003615642eb85d109da034c1ef84c3027204bc44b82b707ae12d4438404f805e01240278d9501a5013e002851b0aa239b465984e5009e3e642d3402f805e2494002849c809b001473686c91966021a017c017003e001401784f9009214ac2cd901719f2300c272402f803e01240268925003e016c0f980170036012448e83d9217e156c01790b104761ef2026c005093a016c0f981d109da005c27783b91db642fc017855b0476365400c801b0f7a04b485388a101c60e6c24a804c805f14ac017805d010f013c2724049803e001400b801b06b2248400c80f5010e274c1cf804907a630645fa83b509f202747368465005a23fc0e880f711ba037469d870e81ef1194002801b0d5e13a44de80351d7e10144604049800a007c07a808713a6248407b83b5022604dc0244113800a16844ea4049800a229400d801f01ea021c4e9839f1242006427684f312ca01240898ea712f6038c602887b0432138c4c741378032001400d8359013a3a2466f8ef10d9200b447f83fd118208640e882ff035e04dc5c7829f2126068c49c4113800a006c1ac9093048d03de00f800501ea021c4908005138a274c00d85510b4e034c1ed88a51cda2c6c33340d3802e20c427684ef108e14744244087800a248400c801700360d6427684ef217e14ac1dc805b12ca3b6c0f681d103e625ec4a880e301a6301436d80872156090c11090451c01034e002801b072626f435782bf11b9021e0028965180a1b6c10c90ab1b6e088202dc017215d01361ec8428805f0014659801b06b230642a88ddf013614ac2d3401f8ba2099c002c01f1cbe007c017804f217200142e585d9009a0ae42db80611cc2132c3cc404d83b2007a017c05b003e1684002802f08ae007c00b883103b20134718896f1325013602d801f000a115c0ec8087002e006c1ac86c7005e15642eb84ed09e609fc0698dd10dae0a7c20984bd21b2276c02682ce81a7172c2a88685000a156c2ec82b9167216dc736806105fa0cfa043c0170d1d016e002802f08ae005c2e1866f10aa13ec10f805a800b007c72f8017003e14040178457000a168400b805b930220c2002c017003e14040178457097e172c2a885d709da13bc41889810cd61a3c342805b06460c845e78c871b36363c7d980c10906001407b80d30631016e00b801f0a0200bc2e5855108ae20c44c0866b0d1e1a142ac85c3046a104c298827f062a15dc19f402f88ae007c00b85510ab216742cf90bb075a10542e585d708fe154433e8e851069007e00f8199108210b400fc02f003e013c27684f308ae016c0c381130cd6021c75381b9188a0a7c0db801a822700bc86d405b908200be22b801f005e170c02d866f0b3628342e58e61009e14ac2a885590bae044c0ef894b099611fc20a8932822713cc27690810335016e00f80170aa219ac2d49091004e437401785cb1cc2156c02d8317080e43641358e8680b7172c2eb85d90b8616dc61d800f18da1e62017c04f0aa2061c02d866b0b51007e00f8199003e00bc2e18a0d0399021e2ad823d09da1e0420f821b0f69007e017855b010e08f400f801b09da13cc22b81131d4e06e4622829f036f144c1ce832c8227156c11e84ed0f0238c420f4087802e154400f90db0b4e00bc2e585d70bb2170c3478685010e0adc6cf831f21aa321c6cd8c6d048a338416340878b961544342802f06ce169c2eb855b0bb213bc27985c304760c8c1908bcf1b3631b40e784cf018607ea00fc02f0ab2175c2ad8087047a007c2cd8a0d099e115c25e81b721b2044c5bd82ce803f021c00b8551038e16a48488497003d021e01785590bae156c42d823b010e166c50684cf097a044c190408790b6005c01780870aa2071c2d490dd08ae07a42ad823b00360c8c14f9099139e0e741af402f9d5a115c27d85510b4e39b42e585d7005e01842db847f018241c407b884a8a63013c00b85cb0aa215642eb8a0d0b46133c34784bd21aa3e8a27dc09d09f514ae00b90ac89f70fbc01d84ce865b07a4043832d0a26436476186e709f6315c4c9405b8b8619bc027801709da13bc02d81df1db60094266805c885b005c75c8e6517f9087e753821e860f05846c7404d83d2144c7618c57009a2492167c01b06b224444c3889721663d7c45c42a19d460ae20ecc0171d49007e493899502422412002c1b7002e0c1c2ce850121c2076454282a1000a007c39182cf0d423d8c84b42c7802e345c19780c1058d0c1e0db855106ce169c2eb85cb09060a8400284ef09e2216c7868307085a1a4c35086b3123e236c38788fc8a0307d46e9436785660d9a27ac551141d07360e68182848f156c276823b21561eda110c96512a2091c46041d9844207940ec8942844325fc0eb8954843f2ce400d84ed132a27644558221127d034e09980d3115d086e10d821f111d138e15b81b8892f17640138596883f006c2768897126224f44c9408780322434043888a86cf156c3b086a886bf24fc35f8956860f159c85281db125d0a8646a853883d315a445d891e836f006c1cd839d1385005e0db8199060e06dc00b849b0aa215642eb8d0508ae060c04984b5001e212c0608d1702be) (ReplayFast.packedGroup 6 0x2e4a0cfc085172a0e540c58d68802b0f4c5ca805b07de0fc45cc8b93002a2c8c071808d00e500565ca834b00b604cc16c8aaf01be062c0398c5102ba0054572418b87fe2e52039c1d10e05016e013802300562e0c61e81f103f22dac5aa8b9f031639945918585073e016c5cc8073172a067c1e984f707e22e4c579834b06ba1c0437d86cd0e0a380c1ba824307fa38044d3419f973207e41cf84f703a2008c6ef8ae5033e03940d0c4571735067e046869319ce24d42e8407397063994591805b173202340fc8585073e07c4011802b004e30f45b581d100e61a6c36284f7034211745cf8b551726067c10c805c83432e0c7328b2303e207e42c284f7173e06841f8906c83432e0c0fc8585073e07c45aa80230056009c61e8b6b1cca2c8c02d8b99011a0744039869b0d8a068414f800e80e703740728aaf1dce2e6a02dcb8303f216141cf8e65164607c4011802b004e30f40e885bb17262bcc1338cdf06fa0f4c2d280730b06380453c807f0a463cec02d834908ca0d7447086a517361a6c23b80dd155d148e5cf8b9511620d2c291874306b9099e5c185850b7604cc7328b2307fa07c40fc8af317260e7c011802b004e30f45b58b9f03a2317c2c08e6313e6099c6db8ae514f22e3c35587090e6e17041ba852701ba03945ca861f155e284c5cd45bb89fa16042dd439f973e0e8c1cf8b9917263a5c27e4585970639941edca211646256c0958ed517110dde22b8b9c85b30ddc2c28b89137e2e343eb8ae505b2176c2e785c701d6066c3fd43778fae2b9407585d7173a115c22e8b9b1b1e2e4c0998161073a29e40c4819901322e64510840307b60dda2ebc96d0fae2b9405580eb0bae17fc6b98e5503120664099816106b202645cc8a79172a268c51083dd072a0dda2ebc0ab01d603120e3c1c71055175627b8b2284cf021403f8a211b6e29e2132c17302e23804130826504cd17467788a7889ef2e740978123025a2e245728a211daa02b42e88d8f09ee2c222e8cb9d025e2e240918ae5025a28840bd8ed51706174453c807f01c602b42de896d001e17fc15682b710f2175455789cb01d205f436085c102ea0d641998b9509220e5c5cd45d5973a048c572812f17123b540968a210baa0ba4749806117ee3dbc2aa8e890b5117560638b088ba325b418c816702d6172e55785c3857a2e322dec5bd02822aba2dec1331b1d16ee4b6809d07da10a20c3ceb3030e00141be45b9815a00dc7968f090992359408e45b78e4e389a2dac34710ee09aa01cc3bf0b02317c01c84f31ca116ce24d8cb881b3434472b8648816b02d406c459f887a17dc22945998c2a107a2cbc58b1fc6018203cc15f1f4d01066b3804100f1164e30a85f1087a07ea2acc1a90ab116161568d9e8af70aac0fd45779ae23c141c5420b8416399a1f0c3e10435000e0418401000515ae0b88173067a01d221cc56b087104de5a08141158900be09b802e81a739fc06945698bfe3de2150cfb3212a0a822b3c53f0b45159664090670025158e43483e518ba330a2add0950571156630a8d1906cd0106020821a8aa300f47a94469896231d438840ef88d203ba2a6c31f201a0c822a5cb3706bd14e6670826508f5034e4318822800f1b2c68481f901a5001600280068a6b00142d94531800a296a295c0050c090f5600283d4842f001410b4081800a0202137c00504dd144e0028c58840700141014501800a18ba157c005055d13ee002906089eb001431944f3800a2c52278c0051abd13be0028da489db001472244e9800a22b2271c005201d094e0028252893b00145b44497800a2e0224ac0051e511226002897688f7001448c425b800a096a116c005045900fe002803e88a700142da442d800a1e52038c00500e110a60028f9c8847001483f441f800a153220ac0052085104e002904e881300146cc4407800a32621fcc0051ea10fa60028c3487cb00146ce43df800a322a1ebc00508a50f360028c16877300147a34367800a215a01cc00500710d9600284088173001405c435f800a16621acc00508f50d3e0028e5c866700146d440b5800a02d2196c00510a10c660028e0c85c700142c942cf800a0fa2163c0050c6d0ac6002871c84cf00141f2425f800a19ea127c0051a41091e0028758844f00146254221800a1d7a10fc005187d086e002856283f700142ee41e98bfe06b428141cb8bfe0a4c0e541df8aae168a0ecc1571539073e00286590cf21e7a081c10304bd07362c182e2838f0ccc3e741bd86ca06d20c2c00b00220f340c240db9c9e036a0dccd6510ee31ca0dbc77d06261e3a0d3c0f3056a32b20d1c00501e6353c317419b800a197442b8c5882ef29b40a2814114ad04e6569813b02822a4a017c02f151a050454a4137828e2a32089c7671f020c7a07bcef1065e035c74d80d881a705dc6844087936a093a02dcbf10379013e7da83f8809b33fc1a740498016227200bc3dd002d00be09d8cb0803f089c436401b834e31aa00cc5f11429005e0448422800b007c0028f55002e007c27a8004802f007c002852b1a09001600c801b06b200140178bf518320f4c00f80170ab213bc278904509f20ac4232891b1d7e246c2e585d70912101474784e88033001400d8359005e30645fa809d003e0ed4024801701ea13e4736802d03a2119400c801b06b200145fa83d30b96))) (q (ReplayFast.packedGroup 6 0x16dc6ad868306020c9411186f30d2e0da440e824d0f99088e14885470e5a0b6a100c027003a1ee440982231051009e6d18831004e10e42f082011fa60182100c2910fa21ed419382a4804f165c3fd401d8b2e1fec6d1883105220b5c21c820104e6178401382e10fa20c9c00e40279e0a009a16bc2d91065009e0378a63004e0b5a100c2d90b2e2dec10042e185b2165c5bd4201867a0c9416c85971b460b843ea87d30f921f2c3d384390bc20a441009007097e384c26042e185b2165c41988c705c21d9460885470ff50b8621c8eba85b31a2466c806085af39940ba42c199fe0efc2c58659207a1a0c62f8cd903ee370427982d685531cf433142a58612007211bc3bf043507b62ff8f4d03f5074e103821a839f00247a682cd1bdd07262cb880083431204233843d0de2354a0cfc03d14a5040e29584e281ef136c41a40b78cae102202dcd8f065d005602d800d0f16060c0818119002a3ac4266831b016e03dc7c3802f065e0cfc12e8da0816f186421e8d8f0b610056081800d023202dc2a1878b104a1ed43fd80ff0232203c02584c3002a15bc26a84d91036205463c903b0cd627e205bc1830f1624b405b4103a0f2016e344805b19a2123416885b7191a060c3c582e905ca167c07b84c71b1e115c7d482e1140a11ac40d405b801a04643c581830606016c6c781390cd62a6202dc183001a04642a4805b0f16060c2fb86571b1e089c61b832f0fb21bb205bcd8f0271016e3c586790067363c017400d899600cc824800c806738ac0198317001900ce715831d006638ac2658d2d07923b8c2fb865705d61e847248d8f082d00ce3c58c631c56060c2658d2d079210fc77185f7001a0c5c0e7848d05a2402c6448c3b14a2008469b401d854a198200ac4c3020500362658e370ae1002e2df8e8a800f002c59180070305002e2de878b000f00340058007155e0f6c05b400b8342016c53c8ef100161af439186b9002a2e6c0068b23000e2abc06e84f700660074247400b80b629e404880151736001c557800d1646002c099819f0bde1c3c5c68b090582029c5728b6b1db230ac61488ed1d4106860038aaf002a11ac5cd419f802a2e6c0038aaf00b629e40068b2302d6235c57240b7816e2e0a0c5c097081a0722003c05b14f2059c572800d1646342c02d8a79012205b40b380611d42367c34080071f4e382a02dc05b15ca0034591807f026613dc007818b155e05a45c68015173603940308465033e2e647ac8a2107b604ac5c18b8908ba05f415b8b930d8621e44e8419f81ca0e842478ce91bf9005600680148317016c57280b71706003c005896d00c226142168dcc816f0b1406382bf016e2daa07cc4b1099d02de00785ff001a2c8c27b845700c2046c24088311a3a1d1c650845d031a140a02dc00d164601fc27b805b016e115c22e8b55170601845cd844917260774232839d0d4102fe15681fa816f0034591800f02420acc5c440738156116c02fc0b7092207ea02ec0f31109016e0068b23001e048415b8b88801b0b64557800b001a2e6c07c805b15ca017453c8093198e3c740168b99172a0ec42378b931dda1c24398807306ed017602e846500c1017602f805b001a2e6c099805d076a0ec41d5839880bb016c572800d1736002c7898a21024e0dda02dc00d173603e416c8aaf0016057453c805b1732115c5ce8459172601841cd8499002e1c4c510405b801a2e6c07c800b01423c7a006c0f100b62b9416c8aaf08d603840068189033201ec2d78b9880b70b64557813300ae06645cc405788d61ea2006c15f05b22c24823815f02ba002c4b68c2b130a2d540e98b6b00c242146c6800c8017015c5cd800b15ca074402d815f02d205ac5918aaf09ee29e4235845d00fe2e4c1ce8d2280b7015c5cd800b15ca009c5c68e65164613dc22e8c3b17260e7414f80571736016c16281d1004e008c0158ed31a3a07b415d8b6a80af009c0118189002b2c8c22b84f68017062c00a800b00ae0fbc27b405780b6038c00a800b03a22e64030846509ee0fc401984570e3e2e6c154848e80670fbc1f88b99017e2e4a00ac0fd1cca256a005c0fd002a016c011802b026625b40cf8a791cca002c133895a80172c8c03f80e301fa0744011802b173206844ad800b07fa2e3c2e086aa80172e6459180e30066017402b800b070e119411b8aaf08ee2e6c7678ceb091d08de03f80a91d2a1ae40908ded171208dc5aa426799be102c21441a187460e6c1d08b9f17262e6c296825908e211542fa84b7199d067e0138023033e0624591419f9de2342a00ac0150317399459140158316343427b80150342067c26741a18316008c3048060833f0054011805d0a8a0bfa0c5c05b058a062c0cf82670ba9067e0c58015172a008c6ef819f06ba2c8a0cfca21010a016c0e88133034205ac53c8405033d06862e5805a831700545ca805b03a2008c09982d902ce2c8c53c807f080a062c6ef8a21033f3bec35587190341062e16c85d4802b005473285d480e704cc0c58f26802b2e5402d81d102660054510819f16460b6455780df00e62e6461883950d260d746738ae51d9a0dd2039c05b033e2c8c16c8aaf01be005451083d3172a0fac5c9807300fa0dd653c81650b850d7602d82d9058a099e0af8b08833f005451083d3172a016c0e880e3010a067c5cc83eb0e06) (q (ReplayFast.packedGroup 6 0x109a040c47308f2000c0688ec5045e02040b4862281a3000c59d878b027633c457a40cf880a2a0a041c3fd0156363c041845717a2018423b830917922a0c1ff816d02ce2f2c5e0868115ea3b8c6ff84a905f60caa041cd9f1caa08bc2ff843d08ca2f34074899701062f2423e834f0336382a041c003167603946c78133072e10142478a8319d2059c3608af504b609e2001c1991796000c20183071505000e6c789970fae2bd40558003179a06645e583a11caa119409981611506020c5c786ab0d621c2467486f71e4e2f4422f8e4d08ba2f0c2478f0301ce2f245d382ab06b102866cf85ff1aa5000e075830b000602840678c9e8143000c1da8cdb01421f5c57a830b08ee03ac068816102c61a0422b8bd1189a12a48668bc1174e071c0a182bb16e9071e0e38d01182a355c64040038fae2bd41858477179211945e5839507fe363c09981611506281c0018bc30e663c9c22a8bd0861703ac772430987fa10146f18bc883af2e9c0ee81d716b508ae6db899704560d9413f8e0084b705f4091808d00fe2f445e58eb5150507965e68b3b08ca07945e8812315ea354c01b848f1e320e845e541e588ca2f34247899707220e840c38bca83af2e9c4cb81d703c207945ba8b8917a61b84060825a85ff0d2c1c9835a85e32634489875d13110bbe23c8332837b00440de42eb813a00b2173c48f19d2396216fc3af014627020a7c81b09c220d20a6c2df029e053452a42df94c2055454a422fa0260aa46d1843d0f16186432c822f06ce060c168848d05be0bc46c78071090508be154822e85bf363c00e422f933a1f4411782a90c32366c3c588c70bc20b7c3a982e1098a1fbc6d842e18f4a209216fc76518220ca43fd422f8552186416f822f1a550b7e73087e0845f08bc41942a9801e3f4c30c86590fa239843d188c710661fec2f0830b087a0ccc1548297052a12fc8008dc685bb185421e83671b3d068e2f886151a12068c365427b84f6081411e823900a606bc01642d987f2125a16bc29b01b50b0e1b1820a854309fc102823a85230a8414842c19c860622150c317001d0a461488bf3188617dc713841d1c0a3584007829306ce0bf42ab821508ba0b7447a859b0c3a03042b28d0085233f1c007841d05422fcc2fb8e27083a38146b08e2d05263e9c1b382c105fa08541528d8b036a00ac011843708ba030462a829100250b067028d6105263e9c1b382fd21020a92150ce0505263e9c15042a5842a15841498bf30bee389c20e8e2d05720d4c6e58e7908ba03046c5889b002610dc148c3c7061d0a367cb800e84e7003c3cc424d85de346a11bc5370b4d08be3438014844710c416641f391ee38420f7c299005239ba023c57f008d045e2c18f89052617fc107865d043e09fc7a08f751aba32041aa8ed103f6291413540cd8b0212041e580cd019e15946dc842f005902d62ab8097049d011e6b28fa70bfe196401383f90372125a013c047004e366c2bf8c870cb20d9c21f8d6308860ee410d8c7700823d9c0c18087865e1e2a023c0270afe321c14985ff0cb20ccc05a4027808e34bc04380270cf218642bf865900c21e2c0c18f8f1caa030404f802f1bba0b3a04fc45d0182266a023c0270cf2359430b861905861a242ff857f0cb20e3c6978d650182011c10d8fc9078a018408b4087804e185c30c85cd0cb210ac219838d010e0fac1f1853106ae085410990e6810f10cc30c861708560e3401385cd0d1617fc2bf8659008e0f8427c8462808f085410980c117cd009e2bf8659004e011c698867d191a388c173821b07c20f8c27c800a808f009c18a857f0b52168c0fb8047013e328c14440478afe16a42d181f7004e0c54646833b0f16388c19c82e91b823ecc06b832e804f009c7118c8d0afe317c2d285a9076e10d46d182931a8217fc32c833b1b92021c6168df91cf20edc14982b903e61184735853f0bfa227c05e81ad002613c41fc8215008d021e2e68c9c804f368c1498d410afe088c7028fa705fa021c7d982a10ac23a8c01382b903de0a247358e4708c2168a111cc8d0bfe15fc32c83f91f0a088c30b8496844719642bf82f304360f041fc82931a8233141118f77015a1222111cfb31d460ae405681ef00260a2473581ad004a159a10bc247099d08060a08a6883ff01843c541d38afe086a0e4c63d1c3d01b66c78a9880a3183c285401d9f5205045024005800a1a240284005888e19642c583bf003a074c002806d001e111c00e83bf0b16196411b8005045e13cc32883ad03920d3471241c98cb20074002858b077e074c223800f092a08dc11781c909e619441d68da3208a17f476d8e1d08ae303403041c98cb2185c1c0832d002501b67f08fb5069a0b7c12240278a523eea00ec01d0d12009a00ec01d00a3356c1604027803a33fc03684470cb20ee464a8da30b1621bc2cb82170022065400780271f5a372c3288c5f0aee32940284027a0de0c8415c401d804e08040e48201003a162c0ff87f70d123faa0ffc54106d6162c28787ad0ff21f24344856d0ca60ef40ff8d5b0d061ff419286d28403009c00e82010792088c7ed85cd097a03f41b58813051a1ee2111c201004e00741b588130f7214543ea42018402088c3448cd8844708042a08201003a093411187b30a2a1f3a126c7cb0d1216dc6ad8301049a2042111c58b0d12) (ReplayFast.packedGroup 6 0x184232870e809f000c7788091006a00fc0b28ea1001e05b40028fa709d6237c159897d057e0d041318952807f30bc18c4017800600d40488ef112020c640b2816d002e0016002856a802f000c480831902ca2b640b68a9701ba3a840078fa702663bc41a088cf1816098c1f3826515c633f45708f7715fa0fcc58081d5014e3c8c03086b91e29000e01f8017000624044e68a97064a033c56c800f13da0acc57580e3056e2b740ee89f9010a0a7c099817d0d821b942e082c9057e003c15685ff00c2030c060843d08a602ec41a882f0a3e142201fc003019e2b6400b800f13da0acc57582b715ba077415689f9010a17fc57c80e312020af454b8e5506b201cc2328aff08322c0a00bd0df1b1e00fa001c00300fa27b44e680170566003c01fccab0f15005e03e84c7002e06ac00189cd1956013c50e81ff139a120420688a7007e05b403d848101420afc0c58082809f01ec6558056802f01f426388a713da000c24e8459139a01ec05480df00fe005c02780b106960e4c04484651956032c35a86b90d4a1c2c17f837307a60ff46ff408980fa27b4453849d146a13e2027c3b508ea013c4654017889e000c03e88a713da127420880f5002e02c423a83ab1bd60e3424584b901a1005e03e8003139a01ec263846f143a27b422c807f0736037c06a8a090eaa022415f8083002e0a3a06ac0df13da023438782bf0d72020c00b8f2281a32c1c33c86290d1e09cc7858b7f0b02169c7588dc081632d1408f8a408143098c15f80828133103c23d80b506c901f6001809301e2438a001c07d060e000c03e8d9f05660ab415b85ff0132028445380d1098e01cc0d580d501ce39541ac8593168a02c41cb84d11b06422c60240d5823e01f44538d8f0266000c6cf82b3098e028404c80d1055a17fc0d580d50162036e2c9806081ab038c6c1817d0d8233a438c8f63148227ec1ac8c328163367c0588eb11fd901f60018099019e01ec2f3807d03d6421a068c1d1002e421c263407d857a131a00bc1dd03c201f441e84d0800727b418380031a0627b2001c385002e000c09282bd1779026604c80cf81e2216204cc09913da020c15984c70576179a058c0e9015602c2062c43d08a502c63478fa30c32035204ccd9f013202c407980ce8163031405780b10132229c6cf80a1019e13b416840cf8296131a050cb0714960494000809905660c1c587409981e2024c0bf408388762c4a03fcb43023e28f203ecb0d023e284203dc9e9023e2a9200bc9e9024a2b02001c9e914720af451440018002127c000807d002e2bd403d8093150601fc5e680031586052405483710806301c2f7407f800201f404c8a37002e2bd40938eaa80fb39a400040178002019c078800300fe005c1b887970302024c7f44017800201fc0408a3700fa2f440018ac308b22f0c1cd80171dfe2a0a040c0990076258a03fc06700c101f6033806108ae000c1b8800101e206040498a8308ba2f0c0df8a3700062b0c22b8bcd01c201f2033c00103060004040807f00ce411c2ff8d53010628dc0018ac3179a03845e1846502ba2a0c24f807d80fa100c2c34083a08e03c4612815f0b71020603f8bc300ce2f341ce8003158608c457a40678002020457a80671506024c0ae8fd680cf115c5e8807f1786020457a808317960f641cd8001208e116c21e846500062b0c4cb8403002e3afc51b8bc9006e019a041c1990001020622b80fd17a2116c338807f0002127c21e8457096e13942108df107f501fe22c845d0006119c0008bd10ce23ab40d08c031f6a1392000c00315862cec0a0899700021e2c22c845b08ae113c7638bc317a23b14030800f027e02b401b846500ce2f2403f84e5023a0f4c44f80db1d7e05ac067407f807634bc6668f7f01363572033c47507aa07b47bd8cb68003000c1b88bcd15862cec0a080dd132e1e2c030848108ce00040338bcb075211740c38bc3146e0e7404282e680cf000c5618141179a0dc406e808d07420b9a000cb3b179a000c561814101ba2f4409f812315ea00dc6a98f19074e2f2c04683a1091e1c6c38f8ce70d6617bc0008ca71d9e07440eb8a8301e62a1a001ce5501022f340018b3b01ca11940338bc3073a123c67486c1010601fc0508bcb011a25cc1e98ef11fe205f2050c07f01a22f244cb83a9013a099c03f808100ce0fbc050407f80062cec0408bcd01ca11940338bc3073a123c38d8ce701a22f240418a37010a161c5e5807f081a025c6c9827880ff020c0018a831fe23bea033c003167602045e684650106019c1e9807f02762f2a03fc0e5011a25ca033c0d117920d340018b3b01022f340728465010609642fd807f179602341d08973091e1c6c0338ef1146e0f7422e8bd080ff03445e4834d04b217ec0018b3b01022f3407288cb00ce1c6c0f2845d027d019e0018b3b1fe21e2c541807f01a22f2423e84650106339c3518b8f00ce139c57a82430cea05a42e28b5881a3000c59d8081179a0394232808306de0e5c247871b0e0a1aec5e180d1179604ec07586e3106104ee1f683eb027d03ae0688bcb08ca02045e683970106000c59d80e5091e1c6c382837306921aec5e183790e3e03ac653808b010a01fc5c48a3704562a0a075c1d10a42075c16f8bd3000e370c0ed8b5a81a311940418081179a0e5c0018b3b01ca123c38f8717011a)))) (q (q (ReplayFast.packedGroup 6 0x385c015802300ae033420e865d09d210dc0248d6b1c52020a024c2150ac217fc65c8e55053e02b400981991a86133c22e8049077618e44ee80a70f15028629e80050596192c34585ff197200ac0118057083a0a4c32e82fd09de02b463b8c7b010501ae149865d0b2639ac20e82930cba368c03580a3166e152c17e80f91a8501ae735806b01420ad46d18d43052635ac7ac9065083a197462384cf095e13b425d8e7b0f7502866d18e6b083a0eec041c4cf1a8501ae6d18e6b083a0a4c15c806b013a025c6a1906501060eec2674083810611744624083988a06d40c785b51c9d01ae14982b91b4639ac002865d005a38441d783a9085e192c462806b1ad6350c05680d108d213ba035c5950cba0eec03581b508524192035c0110012063c1e884ee800b00141da82930bfe197407a808300d60284016809d09f2116406083d5018a419406880bb05f903462b082150426226a050c29301ea020c03585ff0cba03442b082150426035405040dd83f208a2050c0c1014103561da83d50949034614980f5010601ac1da85ff01a2031425240d1800a361c14980cf01ea020c03580050cba160c1078d4104d635ac62e83e50175033e0f581e7057102ee70d84570bfe3e4c339868f027d020e066815280d7020c1498631057218a427f862d0c2201ac07a8005211e40ac17e80ad10ee0d1c135803d0e1a331c0d280a188b2226a041c2930cba01c2035c2930cba35946248f8900e218c431686290572032c8474005852617fc32e8f97000a35946248d8505ae158410a810f01ea01c422c80490d220f54035862d118a18a48478631010501ae7748174800b033c17983b501ea00141428f75047a06bc17540058cba0a4c03880cf08ae03d417981071f2e01ac05084f90c5218c400280cb0571028619d8f97052617fc32e80bb0c2a331433981970d1e0ad406580a080d7033c22c865d052601c42278457020e042c0b4810f06763e5c2ff9083002603441ea8615078e227c33986f509ca1a3c1a9806a81a3033c22c865d052601c417984f90c5218c4462855b0009033e7aa8f970526197417e8e050ac2085403880c108b2124444d869102e103360fa88cc800b0a4c32e807109f218c4050829305fa0cec00290651eb2350a050c29305fa042c32e89cb015a0ae405085ff00ce06c47bb81af20ca15640098d1903f6186c0668f191d123d6444f83d5197903362d589ad0a7e0dec240406780ce0a4c6a8833b000a36d41a880cd06261ecc3dd84d70f61033641d882909ae2062002c29305720284000800505fa3e4c4e5815f162e04ac51689eb057e286a002c293057219742ab82f3000a066413c40cb81461b6205ec68f16f6000205ac00f0f15006e3c58831016a006c01f8de68037006c412805189963fec030401b9062129c148810b020e018401f800f106a0c5c2fc8625051a20bc3e88971190a146c28e8777105a34043a08c6b1a72006c02881ad08aa0dbc06640b58f1620c4419803f0d1e379c32e80b50fa2083c19b824b104a003c2628d650f6a34041dc846d101e133c83440b5906a178464287730d2a02d4412810f1c2a203c2d68bf9097e0c047d240b5906a178464287730d2a003c2628fcf0cbe1ed4439882c8163095c6bc82511bca08fa054c14d02ae05640a88a4c810308240408fa705fa171c32e85cf04410206054906502be0202054d06500fe36f2053ca0302ee1b9c52840a19f2e3792045cd4d1a7e323c0128892811330e461b80af05f1021632c81d2810703d461d858d196e156a03fd047015a3cb478480371aca19fa03ec2ab07ad01ee156859280ef14647b88516802b00fc00a407380ee1604127406f8bfe07ba02bc011039d013e44184e2807f0aa403040358abe02d200bc2410439001611684f08007000c00b8319000a269448081510cb61974080401780063a8400b823504e2001410c8133001e359401f8307009e00d432c89231276259c15981db12fa038c49b824304d900d60278003007e005c0028ea1001e35942ff803501223bc405582ad1caa10f417784530b1e110449b81c31eed013e0018ef1007e3e0c7508017001e0c1c0028d65046a09c459f8b5d1716022c15982ad03b62ea40718e55134a17fc1e9843d085a0bbc1ac845308c620d436e8bd917aa0fb426b83971ad22f5a01fc005009e05ca00bc0031d4200146de80170632196c07f8900802f000c01f8016809f000c01fc0911cd1005e00b800f00063a840028dbd007e2cfa00bc00f00063a840028dbd02f6005c01fc1731d4202447788e5501d210f401f827b1c023c1449b403f805612642c7401795f204845de400580063a847788035012200fc007816502da3e9c0028341009e000c7788091002e00fc0b28ea1001e05b4099806f04c6097413083e704ca3ddc1f9805704720ad40d780bd005a0e44039807d00f62c4a03ec07b057e2cba03dc121170e20dc5d240739582048455240578006005c01f81651de205b4027806f04ca0f9c12e82630486003c0998ea1043209c402b8073154a2b245638aad073620dc1598ab680e7003c14f8073163e2d0c5a48b0d0736023c35f80df05662cba039c00f053e33f406e807316a62e5c4d78b9080e7003c14f813303aa308c0ce8b6116be0e6c159883716ad015e5a88b6715562c4c5bb8b7903b6022c06e8f230d72) (q (ReplayFast.packedGroup 6 0x196c13785950052086c2d082c5043e101c10a821300e606cc1a381910a9e407c0328013089613b414582f5026a1dfc3c1877b05461e12044c65b0b2a00a410d862b0c6a16640ca8071049a0222038c0af053900a601483c90786141c21b40298c6a18ac014865b0a2500ce099803280df003426740238046239c093888c8047048c0114051801a0c8a011c12d111100860518240802b19741498593002a0084741814f0f150086149865d0b2601841a38f8c802b1974149859300c2197414985930f310036010861f002a003409980210c3e006a006c835001a02fa010c8311342003404c868d0042008c05a89328047185424d806e8043026420e83170d1a0094011802100a2268403880c50502338c629834102e9031604c841d13421a34038800d176a24ca05bc021004a0c9405b40718cae01c416940b7926e160c140901a80a3368c00680991fde01440108025001a107418b811903061a3432b8581176a0a04211834501f6121a028c051016b030c34689b704ea0b3470884570c95026605a8099016e03146d187ec8133136c00680b70fd1025604c8538805f05cc01740519fde003600687fb012a19d43df903310610036028800c812b025441a400d8f7e0032065c4ad0c05031605b87f080d7185403540bb8bfe359412f8fa6816f02dc05d8830817f1e2c26d8824817709d414f800f0f1602ec41a84db1b4d02ee46380b7853e003c30f800d016e1e2c07b8824816f187c00a40a789aa206a051c0cd0ad102860ab8147155102165598141164d020e0b88c0b079901ae717837f00d501c6153859280d711145fd810d03d901960328606805f00bc3c5405f8156017a033c5ff017d015e5dd8b3d02422bda024cbdb04922a2a01bc1851efa2a2201ac03515f228e40928bbc806b00d4517812913e900d60988360805b164410d402b857207e42b4401f81860a4c002801f0b5600ac01a80bb0526001463382fd0b5637dc43985a91eae400c6ae857d08c200dc29f80c1075a226a015c02b004600b473c8228806b001400f82930b56197402b8049000a007c6338c4905260bf401a85ab1b460d1c3c580c303e6034a01ac5ab0a5e14ec0b483510c9a018200fc005006a012400f81df1892019c030887680cf00142d1801f806a030c0248e110a6e0a0c00f8c491b4601841a340578c5a01c200fc2930cba358c00f850105710126149865d0b2500d6149803500923e9c17e89ed042a3942024c0350526033409f87ab0ad100d614980cd006a069c2b44035800a36d414982b9017621a46b28fa7035208cc1438ec91396027c267810f14ba1e2a002c06b0f16001478780571f0e01cc52e40058332166c01a805700920014033806b1f0e01cc3c58a5102ee280c310883909c2207a039c65d18ba025c203807280d7015c03040678b2a00d4024868f00ce38ac0608415068e12ac6c24067806a012434783bb05220ad401a80571a86012434785a1052617fc32e80ad00ce11440fd806b04260a92035c0490526197427783531b9641ec3e2843680cf00d402480a10d1d00d61498d41004e17fc713805700ce01ac71f81b91f0e021401a86790106323c52e80ca806b0214013806b1c7e06e41498d4100ae312401a8f870bfe389c3c58e3114a502160358e3f1e1d01ae0cc806700d619e462482150ac2393c6c28d650b360a4c6a086170b9a009c02b8049010a00d4051842f1eb631d41c540a3a1ae38d421b8023014e15a2042c597053615446ed833080d7234c03582931a82009c2ff8e2700ae3e1c0418c8f099e1e2c27288028107015c7c3806b0526350417e8035010d01ae4698f0e80cf0a4c2ff865d03f6019c6b08d63189217fc2bf82d880cf112c71e83350966021202bc2930bfe0314033829301060bf4061865d00ae0d7c7ba823d035e02747358dde80af01ac03388730526020c17e8c49018601240028555008a028c15c80ad035e045c1a3816900ae06a46f28a590df9028e73182d480d7019c041865d0b2a168429a823c80cf0a4c04182fd1892030c02480050bfe197405b8431086a019c277868f0ce612c4112848102d2303a033c0b70146008c0418c49018601246da806b05aa019a035c049010602dc0518097004631241498877068e15a4035826a816f02dc05dcdb51c62000205bc29301060bf462480050cba13bc05b81690902189468a40b78cba020c14982fd0186012427785ff0d1e19cc2988469085e00b406780ad0f8a069405b40838106083c1a380ba819706dc00040bb8186020c6c28c0f041e00d464f8d85009202b43c584ab1c561a3c09e4083818633542ab865d0412020c27882d705263544061804901761a3c065908f01ba39ac267813e81970a4c05180cd166d02ee10a82131a32158471a82930bfe346c1048db50ce616842cd80a1054a029c011843708ba0f1a053c1bd1a3d02862ff8eb681070a4c6a8820f0412012417980830572032c14880678d1e019a041c5ff0092030c751855705aa07e42d2829303e2346c10982a50d1d01ae14982fd189217fc32e8257031a307c7dc861b036a02e408b40579bca362468a84808093030c00285ff00d60b2c29e864b19721a2c02480570992350a02bc06b059600142ff853d19720a4c06680490ca2192c3458932809301ac05082cb000a17fc29e8cb90c961a2c14982b9035e) (ReplayFast.packedGroup 6 0x136026823c806b04cc13b803502c6046a04ec0f10312399421e8c53001e3f6404e8385015219642bf87a30c323f4c6ba80f9055e23ac0b1892d09a502a60478b050179027600785ff055a114c0478bb51a0102566298199083624ca045c0e30005000600084250939000606280008047008c6f0408590fa0e241d68648806f030401b40819c1601e601f801d009e046203bcfc501a9007e000801f017d016e10280e704fe21a42b180950bbe0d0c27f803080b3185c03b404f80b61864030805b00b21864025843f0afe196403c80d70102013c25b4081867e1e2c014801d030612c41f280b5125a294c0608d0e80f3016c025806d818600a202cc05900b61864036801d00663ae47328e550186252202cc05b0096185c2bf865900f213242588085007e060c02c892d04060fe4040408580f212c432c857f191a016c025895d0992185c10183f9007e020602586190c2e1e2c69a8fb70306022c023404f815a013a03cc06d00b6030430c804b00c22fa2036c05b009600a202dc05b0afe1a146d180291c7e007406480310f16060c057811105a2123405f857501ee05040598ab080b710fc30184bd087e0d9c32c85ff03f60a5c01f857f009d01064ef8e6a803b363c00e8029018201043c58183005e0cbc02d806d0cb20c642bf82b1012a01e4044892d027101e603c8c7703523f0a03cc3f50586086a036c343005d0076020878b030601b402d8799004e368c24682d10039016e037805a80db10f408d803100da18641b38051017e04e2036c08f1531016e0588caa80832a246c7818300da016c1e485550cb61e2c017832f06321dc4020807901a602046d7808f0f2210fc27a40818ac200a47ea808880f304e471e8da1125901b6036878a80b70f2462e83c31bb61e2c64f805a808f03fc04e8a55028a2a82018c047001e011c24682d100621e2c6cf8079208e437c0544079810a051c0ec4031808e0b442468d9f00f21e2c04090df00620072040c0790f16011c6cf82d1091a060c5284079808e003a018c2e90cba0c64018404780f20c540238d5d0176023a023c07904120c54624827f008e0cec047404784120c546248047068d01e607d807905ee0c5404080fb862a007a07bc78b14f605140aa8b251ae62ac2026c55f01f1006630a849b0dc617c400c80f71aa60eb429b804c81ef185424d85930dc617c400c894f197a144439c850c8053003c0c1802880b31e2c07b80ad1a1d00a61818059001e03ec3c58d9f015a00a207fc09d028e056452740fb80b203ec007878b0606367c09c40fb801e060a035c65b00d5011e0258046813b055c04e40f980ce29aa043c171010d03de07b8b3302b2299a019c03302e615fc6ba8e5481ef051c80440318062419207ac04b06763e8a050c0a1026d0146044836700a103ae30985330c8903260258d9a818b2924094812f15b5012e07a80eb09aa03d409980eb0c32173432c80f70b1620941e48dcf0192044464482e107be11b43da80c50096040c4f240f781ea03ac26f881481eb18640ff40ed9caa05e2075c619103503a680a8c1b2055039e2c1820510d214d415040e58c92005c321407980f23592071cee3016103862af823b011102f60478000813b0554100408d801e038400d86150266023405e809d160e2b3400d86150bfe191c320868117b60b74406408d969e2fbc30f846517da02341d084dc81c3006c30a8acd02b6058c340800f039620345ed40bd8bfe0a642f98646803704cc00d4017802e18ac05e40df885e088a05ec2ab048d003600680bc81bb003463040d5801a1532069c00d022503460068244819f00342bc40cd801a371a062c00d1c6102fe006830c816b00345e740b1801a1392057c00d21a9028e00687f281330034862408f801a1a3a044c00d064101ce006888080e300344044065801a218202ec00d0f85005e315805d002e0194172824680cb017400b8ed51f190176006831f002d0166006831e8053067c08a4017987238f432d862b002e18d411340178052016400b807100e613ec2c1858904d207ac0c9805c805301640048071002e13ec2c190cf0a0e00a4345865b0c5618fc1a18c9300ca1d44129827f1f6202c43a787391a2638bc6a184b10105019600b8583005218f42d3405d801a1a2c3158635083e085c6a140598c560a741234017801a01c418290cf00521a2c32d862b0c6a18fc31e861f068224dc5dc8bbf17760e840398b85011e078c00b829d09da107c1378abb01c2169c2c08105197e2dc45db85050a49005e5df8bb9219e141c008800900ba005c2c0857d00ea35ec1c48a7f16e201945db84010fb9005e1f4823700b20db40dd801680bb017411c4073a19e141c81140718a0e00a431e8d8b03ea01cc0388207094501ce00680290c7a362c6a280ed219e1d442b08557060a1a2c32d862b0c6a02e422684ed00e60d0449b894715de2ccc279811f145d01ce2b0825304aa04d40b7878a80e307d4283865b053a13b4225820b0026084414440298d16196c31586350b2a00a410d808900e201cc04c8109021a350c82c8412813310fc01484bc80e7165401480710cb6086c0878e3a80e300342ca802900e20c1410f830c80e30224345873b1a86196c2ca8029043601cc1a1807109da12bc019c0330f1501c60ca807080e70034044868b0e76350c25f86350c56))) (q (q (ReplayFast.packedGroup 5 0x220c002800300020014174801e800b1e2c6c780a08007016c1a34001803a0024007800b05560acc079800108ae17fc002845118da07ec1b3806f01020f4c73a8002800b000422e800f00160aac15a82b301e6001430a8060800b17247518dcb005600440c380050042003413c8679006500463c885ab1b1603741fa808f0afe0b3a005c00108ae003c004800b009e3e0400885cd097a00dc22e855503d20054047801900c237dc2d18383010207dc29f80310e5200941444019897a0f3c2b08dcf001e3e040008eb304f20adc03b81971ea603a40b883831ca9005600580110b9a12f41e785551a5e003c0618dcf1f02013c32d80090002115c2ff829f0c3e166430980151caa2fc400c8171005e0c4402a80831c2201d43c88263201a01dc21b89b9125a03bc17683a507221c842494011801e002c7c080010bfe1144636400b807e003c000845100160d9c22b85ff0022191c0404011801e0004228800b06ce1174061806f0012115c2ff84bf011e2314324853d0a76167470885910b3614bc05b886f0032395437180851a2600441fa80d90122014c7b48051125a06d413582b903fa0a2c011807100e60194818805c804734a4332876518220b6c3fd401982e200bc0348340801717242e780db00350026007800101e23ae4732819918a61c4c005801900de027c228845d002200240f48d491c0e15742f481ed0c4e14fc7b6808f0c36016200cc0f118a606640078001009e2a240658df70f22189c047400b80023cbc06840038c3e19742a98659090a07242d382f1125a02640e68e7711b2015c4cf875d122d00060118ead0002395404380231de2000c65480cc800300d400c808f084a007400c8023006a01ec0b880c7001e0304005808d04fa0002005c023189a01ec21e800f0bfe382c058829306ce00e402f8359001613f44d180a280f73a840188e0a8033185400e800f0bfe008c045843d0936030c6a9807b055e01f4395853d0a762a1c00c408b803a008c275800f0bfe0acc2d982b70a9e126c32e80890186354c7088053128100d601f801c8047007401f808b160e023c00e800f011627b41568023006a3ed42c98ca91265022e078801d001e00d404586590afe06240cc82c10ae6024c1fd83c1078a3d341eb86790c3203b2045c035011606646f98572811700d400e800f01e2314c0cc82c1011e1e4453883fb07820f143138f4d07ad00d600e8035001e27b4159808b0046006c00cc1711caa02ac00c407780ee003a033c65d01c100d677180e301e2022c0078c5300c210f404e8615006a0adc02880670abe08ea01ac00f087a18541b385ff009a24b44c8857b0069) (ReplayFast.packedGroup 4 0x180c3c886271bed001600280011a5e002c21f80790012043432d80810052115c2508f7f1ef634b414a81ed0aaa0b1c3148f4a801b0014000806d087e196c03c8009010200a42ff80610c2a068c08d860301ca00340b38e110b3a0292006c001015a01b4002843f096a1174697800b00f20024086865b010200a42ff80170b3613bc3248cb90c26003421b838d012e226c67d8174801b00a41d48e351136082c10680891cf9002e0028079001202040148e1308ae01ac0304005800202b40368081005217fc08e8045008600f4002800b09de0b8c365800d0b0210c421780df01d633b2006c005000202b408e80450086002c27782e301021b2c03c8932801700140cc806d010200a42e485d3090a166c2d0800b009a24b44898899025a264422b804100dd002e15b8066800b0004056811d007a0114699800d000202b408e804500160fdc04080290bfe00142e485d30022126c6a98cb9076611fa008c07900c20022002c00d000202b408e8045008601e404080290bfe24cc30a8d0909360012006c001015a0474022800b07ee02c401e804300f2020476a8c2b130a08fc4968d331322164c499400b80024154014809f00dd00260c1800380060d0c0018001015a343c6c780470f15000e001808f0f16363c08d814e800b00b432440038002)) (q (ReplayFast.packedGroup 3 0x13c3c58825045e029a000c00100360014149865d0b260184000c5ff000e001432e80010f16000c027804b004e3d9c63a80b900de02c4009803d1f46272c401400780021d24004800100fe03c40028e090306043c07a800b18a6066404781c1000e37dc1fb87d101620122005c005030603d4004808f001615542b9400b81e21174031800503060004087806e801300040788005208e0a4c32e85930e9a060c087815d0129001600080051d26196c253896900f2020401480fd1a5e00ec7448ef11f16026c39f889100160f9449b80cf102a0b8441687d1038a1fea002c001000a00343eb80790012020408d80608017) (ReplayFast.packedGroup 0 0x1c000800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23801 : (runProg 6 (evenMask 217) (s23801,get4 s23801 0) p23801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h91 h96 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4441 u32 32) u48 48) u96 96) u112 112)
  have u66 := (R (R (R (R Z4442 u32 32) u48 48) u96 96) u112 112)
  have u3 := (R (R (R (R Z4443 u32 32) u48 48) u96 96) u112 112)
  have u67 := (R (R (R (R Z4444 u32 32) u48 48) u96 96) u112 112)
  have u14 := (R (R (R (R (R Z4831 u32 32) u48 48) u78 78) u96 96) u112 112)
  have u27 := (R (R (R (R (R Z5436 u32 32) u48 48) u91 91) u96 96) u112 112)
  have good : Claims4 f s23801 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5519 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z6782,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1984,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5852 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1215 120),Z6997,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2237 u111 111),(R Z3260 u111 111)⟩,⟨⟨(R u14 Z603 14),Z6280,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1500,Z7384,Z1500,Z1500⟩,(R Z2608 u118 118),Z3639⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z6530 u64 64),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1803,Z7641,Z1803,Z1803⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5623 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R Z6828 u64 64),Z1093,Z1093⟩,Z2030,Z3072⟩,⟨⟨(R u68 Z378 68),Z6006,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z7193,Z1299,Z1299⟩,(R u106 Z2282 106),Z3355⟩,⟨⟨(R u14 Z655 14),Z6334,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7432,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2675,Z3730⟩,⟨⟨(R Z888 u2 2),Z6582,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1836 4),Z7689,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2905 120),(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5661,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1128 u118 118),Z6865,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u121 (R u106 Z2117 106) 121),Z3098⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z6086,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u27 Z1358 27),Z7253,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2356,Z3471⟩,⟨⟨(R u47 Z712 47),Z6402,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7460 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2721 53),Z3789⟩,⟨⟨(R Z940 u3 3),(R Z6652 u64 64),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 Z1903 117),(R Z7740 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2931 121),(R (R Z5165 u48 48) u112 112)⟩⟩,⟨⟨⟨Z291,(R (R Z5736 u48 48) u112 112),Z291,Z291⟩,⟨Z1169,Z6923,Z1169,Z1169⟩,(R u106 (R u74 Z2182 74) 106),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z555 4),Z6226,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z7328,Z1472,Z1472⟩,(R u47 Z2420 47),Z3566⟩,⟨⟨Z736,Z6470,Z736,Z736⟩,⟨(R (R Z1738 u2 2) u42 42),Z7553,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,(R u117 Z2751 117),Z3866⟩,⟨⟨(R u4 Z987 4),Z6751,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,Z7806,Z1951,Z1951⟩,(R u57 Z2947 57),(R (R Z5296 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5570 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z6789,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2007,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z347 4),Z5968,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),(R Z7026 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2241 u111 111),(R u120 Z3292 120)⟩,⟨⟨Z638,Z6294,Z638,Z638⟩,⟨Z1509,Z7399,Z1509,Z1509⟩,Z2635,Z3645⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6548,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1814 u67 67),(R Z7651 u64 64),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2845 117),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5630 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1104,Z6835,Z1104,Z1104⟩,(R (R Z2056 u48 48) u56 56),Z3084⟩,⟨⟨(R u1 Z398 1),Z6022,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R Z7201 u64 64),Z1316,Z1316⟩,(R u47 Z2299 47),Z3382⟩,⟨⟨(R u14 Z662 14),(R Z6348 u64 64),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u27 Z1565 27),Z7436,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u120 Z2693 120),Z3738⟩,⟨⟨Z895,(R Z6598 u64 64),Z895,Z895⟩,⟨(R u68 Z1851 68),Z7701,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R Z2909 u118 118) 120),(R (R Z5066 u48 48) u112 112)⟩⟩,⟨⟨⟨Z228,(R (R Z5688 u48 48) u112 112),Z228,Z228⟩,⟨Z1137,Z6879,Z1137,Z1137⟩,(R u121 Z2125 121),Z3102⟩,⟨⟨(R u27 Z512 27),Z6174,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1420 u32 32),Z7279,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u106 Z2379 106),Z3495⟩,⟨⟨Z716,Z6418,Z716,Z716⟩,⟨Z1659,Z7475,Z1659,Z1659⟩,(R u53 Z2729 53),Z3801⟩,⟨⟨(R Z966 u67 67),(R Z6672 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u117 Z1911 117),(R Z7753 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2935 121),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨Z315,(R (R Z5797 u48 48) u112 112),Z315,Z315⟩,⟨Z1177,Z6937,Z1177,Z1177⟩,(R u47 Z2194 47),Z3197⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z6238,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1476,Z7348,Z1476,Z1476⟩,(R u57 (R u53 Z2512 53) 57),Z3586⟩,⟨⟨Z743,Z6486,Z743,Z743⟩,⟨(R u106 Z1752 106),Z7576,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2761 53),Z3875⟩,⟨⟨(R u68 Z1002 68),Z6760,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z7822 u64 64),Z1959,Z1959⟩,(R u57 Z2953 57),(R (R Z5344 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5593 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z6802,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2016,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z361 68),Z5978,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7177,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2265 u42 42) u48 48),Z3319⟩,⟨⟨Z644,Z6310,Z644,Z644⟩,⟨(R u14 Z1519 14),Z7414,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2649,Z3689⟩,⟨⟨(R u65 Z849 65),Z6556,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z7663,Z1818,Z1818⟩,(R u120 Z2890 120),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z5635 u32 32) u48 48) u96 96) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,Z6843,Z1113,Z1113⟩,(R u120 Z2066 120),Z3088⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z6038,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1325,Z7238,Z1325,Z1325⟩,Z2330,Z3390⟩,⟨⟨(R u14 Z672 14),Z6362,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1569,(R Z7443 u64 64),Z1569,Z1569⟩,(R u120 Z2699 120),Z3753⟩,⟨⟨Z908,Z6610,Z908,Z908⟩,⟨(R u68 Z1859 68),(R Z7726 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2918 57),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,Z5717,Z264,Z264⟩,⟨Z1156,Z6906,Z1156,Z1156⟩,(R u106 (R u74 Z2169 74) 106),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z6190,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),Z7296,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u47 Z2412 47),Z3531⟩,⟨⟨(R u47 Z721 47),Z6434,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u65 Z1698 65),Z7497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2742 117),Z3823⟩,⟨⟨Z970,(R Z6688 u64 64),Z970,Z970⟩,⟨Z1919,(R Z7765 u64 64),Z1919,Z1919⟩,(R u121 Z2939 121),(R (R (R (R Z5240 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z5817 u48 48) u112 112),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1181,Z6944,Z1181,Z1181⟩,Z2217,Z3207⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z6254,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1485,Z7357,Z1485,Z1485⟩,(R u121 (R u117 Z2550 117) 121),Z3594⟩,⟨⟨(R Z753 u111 111),Z6498,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1782,Z7588,Z1782,Z1782⟩,(R u53 Z2817 53),Z3881⟩,⟨⟨(R u68 Z1010 68),Z6768,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1968,(R u121 (R u106 Z2975 106) 121),(R (R Z5351 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5606 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z6814,Z1076,Z1076⟩,Z2026,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z371 68),Z5992,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z7187 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u106 Z2270 106),Z3341⟩,⟨⟨(R Z648 u78 78),Z6318,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1535,Z7423,Z1535,Z1535⟩,Z2665,Z3696⟩,⟨⟨Z864,Z6570,Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z7677 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2895 120),(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5651 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1124 u118 118),Z6852,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2083,Z3093⟩,⟨⟨(R u65 Z430 65),Z6062,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R Z7247 u64 64),Z1336,Z1336⟩,(R Z2345 u111 111),Z3427⟩,⟨⟨Z708,Z6386,Z708,Z708⟩,⟨Z1594,Z7451,Z1594,Z1594⟩,Z2706,Z3775⟩,⟨⟨(R Z915 u66 66),Z6630,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1864 68),Z7735,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57),(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5725 u48 48) u112 112),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1161,Z6913,Z1161,Z1161⟩,(R u106 (R u74 Z2177 74) 106),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6210,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1450,Z7303,Z1450,Z1450⟩,(R u47 Z2416 47),Z3546⟩,⟨⟨(R u47 Z725 47),Z6450,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1712,Z7522,Z1712,Z1712⟩,(R u117 Z2747 117),Z3841⟩,⟨⟨(R u4 Z980 4),(R Z6710 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,Z7787,Z1935,Z1935⟩,(R u121 Z2943 121),Z5255⟩⟩,⟨⟨⟨(R Z333 u67 67),Z5825,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6981 u64 64),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2225,Z3244⟩,⟨⟨(R u68 Z590 68),Z6266,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,Z7366,Z1496,Z1496⟩,Z2585,Z3620⟩,⟨⟨(R Z757 u111 111),Z6514,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1790 u3 3),Z7619,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u53 Z2821 53),Z3886⟩,⟨⟨(R u68 Z1016 68),Z6775,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z1975 u118 118),(R u121 Z2979 121),(R (R Z5513 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5520 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),Z6783,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u47 Z1986 47),(R u57 Z3002 57)⟩,⟨⟨(R u4 Z341 4),Z5954,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1218 120),(R Z7000 u64 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z2238 u111 111),(R Z3261 u111 111)⟩,⟨⟨(R u14 Z609 14),Z6286,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1506 14),Z7388,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R Z2611 u118 118),Z3641⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z6532 u64 64),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1805,(R Z7642 u64 64),Z1805,Z1805⟩,(R u120 (R u117 Z2836 117) 120),Z4931⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5624 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1100,Z6829,Z1100,Z1100⟩,(R Z2052 u48 48),(R Z3073 u64 64)⟩,⟨⟨(R u68 Z379 68),Z6010,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z7197,Z1310,Z1310⟩,(R u106 Z2284 106),Z3357⟩,⟨⟨(R u14 Z656 14),Z6336,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7433 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2689 u56 56),Z3732⟩,⟨⟨(R Z890 u2 2),Z6586,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u4 Z1837 4),Z7691,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R Z2906 u118 118) 120),Z5042⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5673 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,Z6870,Z1129,Z1129⟩,(R u121 (R u106 Z2119 106) 121),Z3099⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z6098 u64 64),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u27 Z1363 27),(R Z7256 u64 64),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u14 Z2357 14),Z3472⟩,⟨⟨Z713,Z6406,Z713,Z713⟩,⟨(R (R Z1602 u91 91) u96 96),Z7464,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2722 53),Z3794⟩,⟨⟨Z944,Z6654,Z944,Z944⟩,⟨(R u117 Z1905 117),(R Z7747 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2932 121),(R (R Z5176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5737 u48 48) u112 112),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1172,Z6934,Z1172,Z1172⟩,(R u106 Z2183 106),(R Z3181 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z6230 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,Z7339,Z1473,Z1473⟩,(R u47 Z2421 47),Z3575⟩,⟨⟨Z737,Z6474,Z737,Z737⟩,⟨(R u106 Z1743 106),Z7567,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R u117 Z2752 117) u118 118),Z3868⟩,⟨⟨(R u4 Z989 4),Z6753,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,(R Z7807 u64 64),Z1952,Z1952⟩,(R u57 Z2948 57),(R (R Z5297 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5571 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z6791,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2009,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u4 Z351 4),Z5970,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z7033 u64 64),Z1235,Z1235⟩,Z2242,(R u120 Z3295 120)⟩,⟨⟨Z639,Z6298,Z639,Z639⟩,⟨(R u14 Z1510 14),Z7400,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2639,Z3647⟩,⟨⟨(R u1 Z814 1),Z6550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u67 67),Z7656,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2846 117),(R (R (R (R Z4984 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5631 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,Z6837,Z1105,Z1105⟩,(R u120 Z2059 120),Z3085⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z6026 u64 64),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1317 74),Z7223,(R u74 Z1317 74),(R u74 Z1317 74)⟩,Z2320,Z3385⟩,⟨⟨(R u14 Z666 14),Z6350,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u27 Z1566 27),Z7438,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2694,Z3739⟩,⟨⟨Z897,(R Z6600 u64 64),Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z7704 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R Z2911 u118 118) 120),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5691 u48 48) u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1146,(R Z6880 u64 64),Z1146,Z1146⟩,(R u121 Z2126 121),Z3103⟩,⟨⟨(R Z515 u3 3),Z6178,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1435,(R Z7282 u64 64),Z1435,Z1435⟩,(R u106 Z2380 106),Z3500⟩,⟨⟨Z717,Z6422,Z717,Z717⟩,⟨(R u1 Z1663 1),Z7479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3803⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6674,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u117 Z1913 117),(R Z7758 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2936 121),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨Z316,(R (R Z5800 u48 48) u112 112),Z316,Z316⟩,⟨Z1178,Z6940,Z1178,Z1178⟩,(R u47 Z2196 47),Z3200⟩,⟨⟨(R u68 Z577 68),Z6242,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z7349,Z1479,Z1479⟩,(R u57 (R u53 Z2518 53) 57),Z3589⟩,⟨⟨Z745,(R Z6490 u64 64),Z745,Z745⟩,⟨(R u106 Z1755 106),(R Z7577 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2762 53),Z3876⟩,⟨⟨(R u68 Z1004 68),(R Z6763 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z7835,Z1961,Z1961⟩,(R u57 Z2955 57),(R (R (R (R Z5345 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5596 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 Z1067 117),(R Z6805 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2022,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z365 68),Z5982,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z7178,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2266 u42 42),Z3327⟩,⟨⟨Z645,Z6312,Z645,Z645⟩,⟨(R u14 Z1520 14),Z7419,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2658,Z3690⟩,⟨⟨(R u65 Z851 65),Z6562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z7666 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2891 120),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z5636 u32 32) u48 48) u96 96) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,Z6844,Z1114,Z1114⟩,(R u120 Z2068 120),Z3089⟩,⟨⟨(R u65 Z424 65),Z6042,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1326 74),Z7239,(R u74 Z1326 74),(R u74 Z1326 74)⟩,Z2339,Z3422⟩,⟨⟨Z705,Z6366,Z705,Z705⟩,⟨(R u27 Z1571 27),Z7444,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2700,Z3754⟩,⟨⟨(R Z911 u66 66),Z6614,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1860 68),(R Z7729 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2920 57),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5718 u48 48) u112 112),Z270,Z270⟩,⟨Z1157,Z6907,Z1157,Z1157⟩,(R u106 (R u74 Z2171 74) 106),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z541 u67 67),Z6194,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1443 u91 91) u96 96),Z7297,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u47 Z2413 47),Z3538⟩,⟨⟨Z722,Z6436,Z722,Z722⟩,⟨(R u65 Z1700 65),Z7508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2743 117),Z3830⟩,⟨⟨(R u4 Z973 4),Z6694,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z7768 u64 64),Z1924,Z1924⟩,(R u121 Z2940 121),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z5821 u48 48) u112 112),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1182,(R Z6945 u64 64),Z1182,Z1182⟩,Z2219,(R Z3209 u118 118)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z6256,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1487,Z7358,Z1487,Z1487⟩,(R u121 (R u117 Z2551 117) 121),Z3595⟩,⟨⟨(R Z754 u111 111),Z6502,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1787 u3 3),Z7593,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2818 53),Z3882⟩,⟨⟨(R u68 Z1012 68),Z6769,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z1971 u118 118),(R u121 Z2976 121),(R (R Z5383 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5618 u32 32) u48 48) u96 96) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R Z6817 u64 64),Z1087,Z1087⟩,(R Z2027 u111 111),(R u121 Z3039 121)⟩,⟨⟨(R u68 Z372 68),Z5994,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z7189,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u106 Z2271 106),Z3351⟩,⟨⟨(R Z649 u78 78),Z6322,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1544,Z7424,Z1544,Z1544⟩,Z2666,Z3725⟩,⟨⟨Z882,Z6574,Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z7681 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2902 120),(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5652 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1125 u118 118),(R Z6855 u64 64),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u57 Z2095 57),Z3095⟩,⟨⟨(R u65 Z431 65),Z6070,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1346 27),Z7248,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2346,Z3428⟩,⟨⟨(R u47 Z709 47),Z6388,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1595,(R Z7452 u64 64),Z1595,Z1595⟩,(R u120 Z2709 120),Z3780⟩,⟨⟨(R Z916 u66 66),Z6634,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u53 Z1874 53),Z7736,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2928 57),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5730,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1162,Z6915,Z1162,Z1162⟩,(R u106 (R u74 Z2178 74) 106),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z546,Z6214,Z546,Z546⟩,⟨Z1469,(R Z7306 u64 64),Z1469,Z1469⟩,(R u47 Z2417 47),Z3547⟩,⟨⟨Z732,Z6454,Z732,Z732⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z7530 u64 64),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u117 Z2748 117),Z3854⟩,⟨⟨(R u4 Z982 4),Z6716,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,(R Z7793 u64 64),Z1937,Z1937⟩,(R u121 Z2944 121),(R (R Z5261 u48 48) u112 112)⟩⟩,⟨⟨⟨Z334,Z5826,Z334,Z334⟩,⟨Z1209,Z6982,Z1209,Z1209⟩,Z2230,Z3246⟩,⟨⟨(R u68 Z592 68),Z6270,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R Z7369 u64 64),Z1497,Z1497⟩,Z2601,Z3632⟩,⟨⟨Z758,Z6518,Z758,Z758⟩,⟨Z1793,(R Z7622 u64 64),Z1793,Z1793⟩,(R u53 Z2822 53),Z4904⟩,⟨⟨Z1018,Z6777,Z1018,Z1018⟩,(R Z1976 u118 118),(R u121 (R u106 Z2980 106) 121),(R (R (R (R Z5514 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5552 u48 48) u112 112),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1053 117),Z6787,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u47 Z1995 47),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u4 Z345 4),Z5962,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1221 120),(R Z7008 u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2239,(R Z3263 u111 111)⟩,⟨⟨Z619,(R Z6290 u64 64),Z619,Z619⟩,⟨Z1507,Z7393,Z1507,Z1507⟩,Z2623,Z3642⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6538,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z7643,Z1808,Z1808⟩,(R u117 Z2843 117),Z4935⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5625 u32 32) u48 48) u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1101,Z6833,Z1101,Z1101⟩,(R Z2053 u56 56),(R Z3074 u64 64)⟩,⟨⟨Z384,Z6014,Z384,Z384⟩,⟨(R Z1311 u10 10),Z7198,(R Z1311 u10 10),(R Z1311 u10 10)⟩,(R Z2293 u112 112),Z3359⟩,⟨⟨(R u14 Z660 14),Z6342,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1553,Z7434,Z1553,Z1553⟩,(R Z2691 u56 56),Z3733⟩,⟨⟨Z892,Z6588,Z892,Z892⟩,⟨(R u4 Z1838 4),Z7693,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R Z2907 u118 118) 120),Z5045⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5680 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R Z6873 u64 64),Z1134,Z1134⟩,(R u121 Z2121 121),Z3100⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z6100 u64 64),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1394,(R Z7264 u64 64),Z1394,Z1394⟩,(R u14 Z2358 14),Z3489⟩,⟨⟨(R u47 Z714 47),Z6410,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1603 u96 96),Z7470,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2725 53),Z3795⟩,⟨⟨Z956,Z6658,Z956,Z956⟩,⟨(R u117 Z1907 117),Z7749,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2933 121),(R (R Z5177 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5789 u48 48) u112 112),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1175,Z6935,Z1175,Z1175⟩,Z2189,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z564 4),Z6234,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1474,(R Z7342 u64 64),Z1474,Z1474⟩,(R (R u47 Z2423 47) u48 48),Z3583⟩,⟨⟨Z739,Z6478,Z739,Z739⟩,⟨(R u106 Z1746 106),Z7568,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨(R u4 Z990 4),Z6754,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z7810,Z1954,Z1954⟩,(R u57 Z2950 57),(R (R Z5333 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z6792 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2010,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z352 4),Z5972,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7173,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2263 u42 42) u48 48),(R u120 Z3301 120)⟩,⟨⟨Z640,Z6302,Z640,Z640⟩,⟨(R u14 Z1517 14),Z7407,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2646,Z3649⟩,⟨⟨(R u65 Z840 65),Z6552,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u67 67),(R Z7659 u64 64),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2847 117),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R (R (R Z5632 u32 32) u48 48) u96 96) u112 112),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1108,(R Z6838 u64 64),Z1108,Z1108⟩,Z2060,Z3086⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z6028 u64 64),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1320 74),Z7234,(R u74 Z1320 74),(R u74 Z1320 74)⟩,Z2326,Z3386⟩,⟨⟨(R u14 Z667 14),Z6354,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1567,Z7439,Z1567,Z1567⟩,Z2696,Z3741⟩,⟨⟨Z899,Z6602,Z899,Z899⟩,⟨(R u68 Z1854 68),(R Z7711 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2914 57),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5692 u48 48) u112 112),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1151,Z6901,Z1151,Z1151⟩,(R u121 Z2128 121),Z3104⟩,⟨⟨Z526,Z6182,Z526,Z526⟩,⟨Z1436,(R Z7289 u64 64),Z1436,Z1436⟩,(R u106 Z2391 106),Z3505⟩,⟨⟨(R u47 Z718 47),Z6426,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u65 Z1689 65),Z7484,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),Z3806⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6682,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 Z1914 117),(R Z7762 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2937 121),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨Z322,(R (R Z5801 u48 48) u112 112),Z322,Z322⟩,⟨Z1179,Z6941,Z1179,Z1179⟩,Z2198,(R Z3205 u118 118)⟩,⟨⟨(R u68 Z580 68),Z6246,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R Z7352 u64 64),Z1481,Z1481⟩,(R u121 (R u117 Z2538 117) 121),Z3591⟩,⟨⟨Z748,(R Z6492 u64 64),Z748,Z748⟩,⟨(R Z1761 u66 66),Z7586,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2763 53),Z3877⟩,⟨⟨(R u68 Z1006 68),Z6764,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z7839 u64 64),Z1963,Z1963⟩,(R u121 Z2973 121),(R (R Z5349 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R (R (R Z5601 u32 32) u48 48) u96 96) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z6807,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2024 u111 111),(R u121 Z3028 121)⟩,⟨⟨(R u68 Z366 68),Z5986,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z7179,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2267 u48 48),Z3331⟩,⟨⟨(R Z646 u78 78),Z6314,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1531,Z7421,Z1531,Z1531⟩,Z2660,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z6566 u64 64),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z7672 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2893 120),Z5021⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z5637 u32 32) u48 48) u96 96) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z6846,Z1116,Z1116⟩,(R u120 Z2072 120),Z3091⟩,⟨⟨(R u65 Z427 65),Z6054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1328 74),Z7243,(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R Z2342 u111 111),Z3424⟩,⟨⟨Z706,Z6370,Z706,Z706⟩,⟨Z1573,Z7448,Z1573,Z1573⟩,Z2701,Z3756⟩,⟨⟨(R Z913 u66 66),Z6622,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1862 68),Z7733,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2922 57),(R (R (R (R Z5120 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z5719,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1158,Z6908,Z1158,Z1158⟩,(R u106 Z2173 106),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6202,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1445 u91 91) u96 96),Z7298,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u47 Z2414 47),Z3540⟩,⟨⟨(R u47 Z723 47),Z6442,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u65 Z1703 65),(R Z7511 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2744 117),Z3833⟩,⟨⟨(R u4 Z976 4),(R Z6698 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1925,Z7778,Z1925,Z1925⟩,(R u121 Z2941 121),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5822 u48 48) u112 112),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R Z1203 u32 32),Z6961,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2223,Z3211⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z6258,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1490,(R Z7361 u64 64),Z1490,Z1490⟩,Z2576,Z3596⟩,⟨⟨(R Z755 u111 111),Z6506,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1788 u3 3),(R Z7596 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2819 53),Z3883⟩,⟨⟨(R u68 Z1013 68),Z6770,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z1973 u118 118),(R u121 Z2977 121),Z5405⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z5620 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z6819,Z1088,Z1088⟩,(R Z2028 u111 111),(R Z3050 u91 91)⟩,⟨⟨(R u68 Z373 68),Z5998,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),Z7191,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2276,Z3352⟩,⟨⟨(R Z650 u78 78),Z6326,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7429,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2668,Z3727⟩,⟨⟨(R Z885 u2 2),Z6578,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1833 4),(R Z7684 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2903 120),(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5655,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1126 u118 118),Z6859,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u121 (R u106 Z2112 106) 121),Z3096⟩,⟨⟨(R u74 Z469 74),Z6078,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u27 Z1347 27),Z7250,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R Z2347 u111 111),Z3430⟩,⟨⟨Z710,Z6394,Z710,Z710⟩,⟨Z1599,Z7456,Z1599,Z1599⟩,(R u120 Z2710 120),Z3784⟩,⟨⟨Z917,Z6638,Z917,Z917⟩,⟨(R u53 Z1879 53),Z7737,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2929 57),(R (R Z5131 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5732 u48 48) u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1163,(R Z6916 u64 64),Z1163,Z1163⟩,(R u106 (R u74 Z2180 74) 106),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z551 4),Z6218,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z7316,Z1470,Z1470⟩,(R u47 Z2418 47),Z3548⟩,⟨⟨Z733,Z6462,Z733,Z733⟩,⟨(R Z1735 u2 2),Z7535,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2749 117),Z3860⟩,⟨⟨(R u4 Z984 4),Z6719,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,Z7799,Z1939,Z1939⟩,(R u121 Z2945 121),Z5263⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5842 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R Z6991 u64 64),Z1211,Z1211⟩,Z2235,(R Z3258 u111 111)⟩,⟨⟨Z599,Z6274,Z599,Z599⟩,⟨Z1498,Z7373,Z1498,Z1498⟩,Z2602,Z3633⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6520,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1796,(R Z7629 u64 64),Z1796,Z1796⟩,(R u120 (R u117 Z2833 117) 120),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z6778 u64 64),Z1023,Z1023⟩,Z1977,(R u121 Z2981 121),(R (R Z5516 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5559 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z6788,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2004,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z346 4),Z5966,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1224 120),(R Z7021 u64 64),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2240 u111 111),Z3291⟩,⟨⟨Z637,(R Z6292 u64 64),Z637,Z637⟩,⟨(R u14 Z1508 14),(R Z7394 u64 64),(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2634,Z3644⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6546,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1813 u67 67),Z7648,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2844 117),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5629 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,Z6834,Z1103,Z1103⟩,(R (R Z2055 u48 48) u56 56),Z3083⟩,⟨⟨Z387,Z6016,Z387,Z387⟩,⟨Z1315,Z7200,Z1315,Z1315⟩,Z2295,Z3373⟩,⟨⟨(R u14 Z661 14),(R Z6346 u64 64),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u27 Z1564 27),Z7435,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2692 u56 56),Z3737⟩,⟨⟨Z894,Z6594,Z894,Z894⟩,⟨(R u68 Z1848 68),(R Z7696 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R Z2908 u118 118) 120),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5687 u48 48) u112 112),Z225,Z225⟩,⟨Z1135,Z6874,Z1135,Z1135⟩,(R u121 Z2123 121),Z3101⟩,⟨⟨Z493,Z6170,Z493,Z493⟩,⟨(R u27 Z1398 27),Z7268,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u14 Z2368 14),Z3491⟩,⟨⟨(R u47 Z715 47),Z6414,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7474,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2726 53),Z3799⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6666,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u117 Z1909 117),Z7750,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2934 121),(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R (R Z5796 u48 48) u112 112),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨Z1176,Z6936,Z1176,Z1176⟩,Z2191,Z3183⟩,⟨⟨(R u4 Z566 4),Z6236,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,Z7343,Z1475,Z1475⟩,(R (R u47 Z2426 47) u48 48),Z3585⟩,⟨⟨Z742,Z6480,Z742,Z742⟩,⟨(R u106 Z1749 106),Z7574,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2759 53),Z3874⟩,⟨⟨(R u68 Z999 68),Z6755,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z7814 u64 64),Z1957,Z1957⟩,(R u57 Z2951 57),(R (R Z5341 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5591 u32 32) u48 48) u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z6796,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2013,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z353 4),Z5974,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z7175,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2264 u42 42) u48 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z641,Z6306,Z641,Z641⟩,⟨Z1518,Z7412,Z1518,Z1518⟩,Z2648,Z3651⟩,⟨⟨(R u65 Z843 65),Z6554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u67 67),Z7662,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2848 117),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5633 u32 32) u48 48) u96 96) u112 112),Z175,Z175⟩,⟨Z1110,Z6839,Z1110,Z1110⟩,(R u120 Z2062 120),Z3087⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6034,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1322 74),(R Z7237 u64 64),(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2328,Z3388⟩,⟨⟨(R u14 Z668 14),Z6358,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1568,Z7440,Z1568,Z1568⟩,(R u120 Z2697 120),Z3750⟩,⟨⟨Z901,Z6606,Z901,Z901⟩,⟨(R u68 Z1857 68),(R Z7722 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2916 57),(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨Z257,Z5699,Z257,Z257⟩,⟨Z1155,Z6902,Z1155,Z1155⟩,(R u106 (R u74 Z2166 74) 106),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z532,Z6186,Z532,Z532⟩,⟨(R (R Z1441 u91 91) u96 96),Z7295,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2398 u78 78) u112 112),Z3527⟩,⟨⟨(R u47 Z720 47),Z6430,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u65 Z1692 65),(R Z7485 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2736 53),Z3809⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6686 u64 64),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1917 117),Z7764,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2938 121),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨Z327,Z5802,Z327,Z327⟩,⟨Z1180,Z6942,Z1180,Z1180⟩,(R u47 Z2207 47),(R Z3206 u118 118)⟩,⟨⟨(R u68 Z581 68),Z6250,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z7353,Z1484,Z1484⟩,(R u121 (R u117 Z2544 117) 121),Z3593⟩,⟨⟨Z752,Z6494,Z752,Z752⟩,⟨Z1765,(R Z7587 u64 64),Z1765,Z1765⟩,Z2806,Z3880⟩,⟨⟨(R u68 Z1008 68),Z6767,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R Z7845 u64 64),Z1965,Z1965⟩,(R u121 Z2974 121),(R (R Z5350 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5605 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1070,Z6809,Z1070,Z1070⟩,(R Z2025 u111 111),(R u121 Z3036 121)⟩,⟨⟨(R u68 Z367 68),Z5990,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z7184,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2268 u42 42) u48 48),Z3337⟩,⟨⟨(R Z647 u78 78),Z6316,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1533,(R Z7422 u64 64),Z1533,Z1533⟩,Z2661,Z3692⟩,⟨⟨Z859,(R Z6568 u64 64),Z859,Z859⟩,⟨(R u4 Z1827 4),Z7674,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2894 120),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5638 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,(R Z6847 u64 64),Z1119,Z1119⟩,(R Z2078 u112 112),Z3092⟩,⟨⟨(R u65 Z428 65),Z6058,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1331 74),Z7244,(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R Z2344 u111 111),Z3425⟩,⟨⟨Z707,Z6378,Z707,Z707⟩,⟨Z1593,Z7449,Z1593,Z1593⟩,(R u120 Z2703 120),Z3757⟩,⟨⟨(R Z914 u66 66),(R Z6628 u64 64),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1863 68),Z7734,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2926 57),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5720,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1160,Z6912,Z1160,Z1160⟩,(R u106 (R u74 Z2175 74) 106),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6206,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R Z1446 u96 96),Z7302,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u47 Z2415 47),Z3545⟩,⟨⟨(R u47 Z724 47),(R Z6446 u64 64),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1706,Z7518,Z1706,Z1706⟩,(R u117 Z2745 117),Z3837⟩,⟨⟨(R u4 Z978 4),(R Z6700 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,Z7783,Z1931,Z1931⟩,(R u121 Z2942 121),(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z332 u67 67),Z5823,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6972,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2224,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z589 68),Z6262,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z7365,Z1495,Z1495⟩,Z2581,Z3613⟩,⟨⟨(R Z756 u111 111),Z6510,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1789 u3 3),Z7608,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2820 53),Z3884⟩,⟨⟨(R u68 Z1015 68),Z6774,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z1974 u118 118),(R u121 (R u106 Z2978 106) 121),(R (R Z5509 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5622 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1090,Z6825,Z1090,Z1090⟩,(R Z2029 u111 111),Z3052⟩,⟨⟨(R u68 Z377 68),Z6002,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,Z7192,Z1288,Z1288⟩,Z2278,Z3353⟩,⟨⟨(R u14 Z654 14),Z6330,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7430,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2674,Z3729⟩,⟨⟨(R Z887 u2 2),Z6580,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1834 4),(R Z7687 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2904 120),(R (R Z5040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5656 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1127 u118 118),(R Z6862 u64 64),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u121 (R u106 Z2115 106) 121),Z3097⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z6082,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u27 Z1349 27),Z7252,(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2348,Z3469⟩,⟨⟨Z711,(R Z6398 u64 64),Z711,Z711⟩,⟨(R (R Z1600 u91 91) u96 96),Z7457,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2716,Z3787⟩,⟨⟨(R u27 Z935 27),(R Z6650 u64 64),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1900 117),Z7739,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2930 121),(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨Z281,(R (R Z5733 u48 48) u112 112),Z281,Z281⟩,⟨Z1164,Z6917,Z1164,Z1164⟩,(R u106 (R u74 Z2181 74) 106),(R Z3179 u64 64)⟩,⟨⟨(R u4 Z554 4),Z6220,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z7323,Z1471,Z1471⟩,(R u47 Z2419 47),Z3550⟩,⟨⟨Z734,Z6466,Z734,Z734⟩,⟨(R (R Z1736 u2 2) u42 42),Z7542,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u117 Z2750 117),Z3861⟩,⟨⟨(R u4 Z986 4),Z6725,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,Z7803,Z1942,Z1942⟩,Z2946,(R (R Z5285 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5845 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1212 120),Z6992,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2236 u111 111),Z3259⟩,⟨⟨(R u14 Z602 14),Z6278,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1499,Z7379,Z1499,Z1499⟩,(R Z2607 u118 118),Z3637⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6526,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1802,Z7639,Z1802,Z1802⟩,(R u120 (R u117 Z2834 117) 120),Z4921⟩,⟨⟨(R u53 Z1027 53),Z6781,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u47 Z1982 47),(R u121 (R u106 Z2982 106) 121),(R (R Z5518 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23801 ok23801)
