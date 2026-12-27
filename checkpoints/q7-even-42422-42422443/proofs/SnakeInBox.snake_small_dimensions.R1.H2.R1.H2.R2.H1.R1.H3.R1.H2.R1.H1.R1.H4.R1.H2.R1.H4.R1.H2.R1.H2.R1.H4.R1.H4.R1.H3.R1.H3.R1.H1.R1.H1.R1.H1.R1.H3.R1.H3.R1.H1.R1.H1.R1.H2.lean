import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s19512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896017206044386557996) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 140753059471464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 113813011087502) (lf 3211543)) (node (node (lf 10403045515) (lf 16912449590) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 96766553096206) (lf 34637904994343) (lf 34637904994343)) (lf 51133398229021) (lf 3424613)) (node (node (lf 118208171532435) (lf 138546787385420) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 1153009475872096282) (lf 1515577) (lf 1515577)) (lf 8389501029) (lf 98964972421172)) (node (node (lf 18144022454295) (lf 1022408385615937568) (lf 18144022454295) (lf 18144022454295)) (node (lf 14161600707) (lf 114361960628286) (lf 14161600707) (lf 14161600707)) (lf 16577667257) (lf 94561624227868))) (node (node (node (lf 1335443) (lf 98967723868206) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 6936651388628737638412) (lf 7046897705) (lf 7046897705)) (lf 14698569923) (lf 3522861)) (node (node (lf 96217938927759) (lf 12483035194) (lf 96217938927759) (lf 96217938927759)) (node (lf 792729753094504590) (lf 990876586591076372) (lf 792729753094504590) (lf 792729753094504590)) (lf 1859683) (lf 3219847)) (node (node (lf 10805780631) (lf 1130507969470382092) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 7969840204539308245024) (lf 105015911276715) (lf 105015911276715)) (lf 17181769936) (lf 126452763508790)) (node (node (lf 105014032031895) (lf 1022413883576811558) (lf 105014032031895) (lf 105014032031895)) (lf 8486466157489772093574) (lf 2056411) (lf 786460))) (node (node (node (lf 1171591) (lf 927837187193028654) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 1153011673955860492) (lf 11611234467) (lf 11611234467)) (lf 1108004270019068102) (lf 3506491)) (node (node (lf 5436088337) (lf 17046683724) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 972880879511109652) (lf 3959857203) (lf 3959857203)) (lf 57731273252903) (lf 94566925828124)) (node (node (lf 102815008776331) (lf 124807186710548) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810909) (lf 1153022670682914852) (lf 68723570810909) (lf 68723570810909)) (lf 2056439) (lf 1106016)) (node (node (lf 88521290481808) (lf 1022420481854636088) (lf 88521290481808) (lf 88521290481808)) (lf 14564335817) (lf 1720444884832141374) (lf 1144052852273938460))) (node (node (node (lf 1384581) (lf 126455917625396) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 17181016076) (lf 97318390292645) (lf 97318390292645)) (lf 104576584816600607743361050) (lf 3473751)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 6125057705276382412822) (lf 103916265447603) (lf 103916265447603)) (lf 1908937) (lf 86870344695838)) (node (node (lf 51129237069845) (lf 1022425977131155478) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705583) (lf 104465953177656) (lf 69823216705583) (lf 69823216705583)) (lf 8523800663) (lf 981902375437156438)) (node (node (lf 88255274378863047984037892) (lf 1044959921273897028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 100344827939109294114947140) (lf 3547567) (lf 113260301500446)))) (node (node (node (node (lf 548875) (lf 11543347244) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 7010402336126691033100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027448521) (lf 3375389)) (node (node (lf 13624369291) (lf 117654187327542) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 103363622961166) (lf 34637770711055) (lf 34637770711055)) (lf 68725987057693) (lf 3457383)) (node (node (lf 963857191877664902) (lf 1135024762163822678) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 8117414153830718210074) (lf 12416622745) (lf 12416622745)) (lf 8389500973) (lf 981883683739484212)) (node (node (lf 34636831121431) (lf 1130524463487221792) (lf 34636831121431) (lf 34636831121431)) (node (lf 15369543875) (lf 17181491270) (lf 15369543875) (lf 15369543875)) (lf 15638143161) (lf 11677319196))) (node (node (node (lf 1089541) (lf 95663954509870) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 7010456379322219577356) (lf 15637749927) (lf 15637749927)) (lf 14832836805) (lf 3260721)) (node (node (lf 113811198828687) (lf 139650460008506) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 855771894291628052) (lf 1450033) (lf 1450033)) (lf 1892579) (lf 3441021)) (node (node (lf 14563942553) (lf 16845471756) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1153024869437767712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140753059315888) (lf 963872583764852794)) (node (node (lf 720663361889681550) (lf 1022424878693253158) (lf 720663361889681550) (lf 720663361889681550)) (lf 5973286981) (lf 14020088513050675347548) (lf 17046683676))) (node (node (node (lf 139271) (lf 1035923578652721198) (lf 139271) (lf 139271)) (node (lf 12550791339) (lf 7010609501709550452748) (lf 12550791339) (lf 12550791339)) (lf 1108003719927611542) (lf 3211591)) (node (node (lf 14026940559) (lf 126457662455886) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 140750105313300) (lf 12550840499) (lf 12550840499)) (lf 128108608413863) (lf 8925921308)) (node (node (lf 120409073868939) (lf 124808529051668) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100906021037) (lf 6936768496512700645414) (lf 139100906021037) (lf 139100906021037)) (lf 2056419) (lf 16912523388)) (node (node (lf 10805772432) (lf 140752723574840) (lf 10805772432) (lf 10805772432)) (lf 5302231115) (lf 140754603163894) (lf 95668115193886))) (node (node (node (lf 1646737) (lf 98962489573428) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 990869989521260558) (lf 95119232770189) (lf 95119232770189)) (lf 121510733373595) (lf 3391835)) (node (node (lf 14161240211) (lf 16912449632) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 101165136543766) (lf 846777897163571364) (lf 846777897163571364)) (lf 892971) (lf 783720902088310828)) (node (node (lf 18143888187405) (lf 1022405086678351898) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672799) (lf 7305766440476973973564) (lf 69823216672799) (lf 69823216672799)) (lf 7986667575) (lf 1135024762768031830)) (node (node (lf 125905692565667) (lf 15235334214) (lf 125905692565667) (lf 125905692565667)) (lf 44535523106831) (lf 3227913) (lf 125354929586206)))) (node (node (node (node (lf 1204357) (lf 11543511084) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 720652908340871180) (lf 1384489) (lf 1384489)) (lf 6107619411) (lf 3178789)) (node (node (lf 774698310208405636) (lf 126450683084854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 17181032462) (lf 97318524510375) (lf 97318524510375)) (lf 53332555800657) (lf 3285391)) (node (node (lf 2214797335) (lf 1035953265466703968) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 104463939911706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449927727) (lf 102263507337270)) (node (node (lf 34636696870927) (lf 1022418281489170468) (lf 34636696870927) (lf 34636696870927)) (node (lf 98530627489893313900199942) (lf 120960775323736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135255501242552) (lf 138546787041308))) (node (node (node (lf 565253) (lf 113261375242286) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 6936696424625011425292) (lf 12416589993) (lf 12416589993)) (lf 14765719748) (lf 3473719)) (node (node (lf 7600842271574581174406) (lf 8486529196882861523002) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 140748226035732) (lf 11879702701) (lf 11879702701)) (lf 57731139018789) (lf 3359103)) (node (node (lf 32437673631771) (lf 1022431474152505358) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 8560145022098342395936) (lf 1548349) (lf 1548349)) (lf 958515) (lf 1089612)) (node (node (lf 855771350710796430) (lf 15235072038) (lf 855771350710796430) (lf 855771350710796430)) (lf 7047159881) (lf 114852565098911132447113276) (lf 1035945568885194780))) (node (node (node (lf 79791760605869320014184452) (lf 98962489393204) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 8560136003903971360780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1549291054346862616) (lf 3539277)) (node (node (lf 11879587985) (lf 14362083414) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1044939574134423572) (lf 12550824083) (lf 12550824083)) (lf 1908841) (lf 1105948)) (node (node (lf 981886983952621706) (lf 2056212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138551150198964) (lf 7010609516003201613862) (lf 138551150198964) (lf 138551150198964)) (lf 1859763) (lf 17046683655)) (node (node (lf 12013838499) (lf 15235252284) (lf 12013838499) (lf 12013838499)) (lf 6107553867) (lf 17249067261) (lf 98966650126366))) (node (node (node (lf 7379454317793767374980) (lf 102261024309302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 7010456380421731205134) (lf 103915728511117) (lf 103915728511117)) (lf 1126020867820175514) (lf 3539291)) (node (node (lf 10182836929063844724740) (lf 138553901154406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366442524836) (lf 107762206408726) (lf 103366442524836) (lf 103366442524836)) (lf 614443) (lf 11543814188)) (node (node (lf 51129505521677) (lf 1022420479841370138) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551768223) (lf 104466221613116) (lf 140200551768223) (lf 140200551768223)) (lf 17114783975) (lf 138547525812320)) (node (node (lf 6641602578041397330052) (lf 15235416144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12322920481182758518798) (lf 3162383) (lf 8412643126002923978782)))) (node (node (node (node (lf 1204359) (lf 139649520484396) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 9395404812) (lf 7046766631) (lf 7046766631)) (lf 1728659) (lf 3260711)) (node (node (lf 1171471) (lf 12482871354) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 10066509844) (lf 97318524477583) (lf 97318524477583)) (lf 1585320401323098192) (lf 3506547)) (node (node (lf 3825410069) (lf 124803965157388) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 1153011675298037792) (lf 105016045559979) (lf 105016045559979)) (lf 17248886993) (lf 117656670355510)) (node (node (lf 105014166282395) (lf 1022431475628900388) (lf 105014166282395) (lf 105014166282395)) (lf 127008023109831) (lf 1007707) (lf 622620))) (node (node (node (lf 122887) (lf 125356003328046) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 8560009903114404757516) (lf 3154485291) (lf 3154485291)) (lf 12618104419557713788998) (lf 3359035)) (node (node (lf 3288473615) (lf 786508) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 846767993437601812) (lf 11879686289) (lf 11879686289)) (lf 127558718603460) (lf 3473791)) (node (node (lf 50031738707979) (lf 124805307432980) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 1153042461624074272) (lf 68723570860077) (lf 68723570860077)) (lf 811091) (lf 14362402902)) (node (node (lf 10625756950164884652056) (lf 15235153968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15638012103) (lf 139104999932092) (lf 138546787385372))) (node (node (node (lf 1384583) (lf 113261777895476) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 104463000387596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1794139) (lf 3490127)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 6936669408524805292054) (lf 33538930286613) (lf 33538930286613)) (lf 1908967) (lf 138547391594524)) (node (node (lf 33537319477275) (lf 1022405086409916438) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564735) (lf 7010609521500759752752) (lf 1564735) (lf 1564735)) (lf 8389566517) (lf 138547391594572)) (node (node (lf 8338730055520019054755) (lf 1044959920871243838) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698504387) (lf 3162371) (lf 102265185058846))) (node (node (node (lf 9597722763) (lf 14630469686) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580123788) (lf 6936723447322287325198) (lf 846773498580123788) (lf 846773498580123788)) (lf 53332555817037) (lf 3490145)) (node (node (lf 84022336846697872777953286) (lf 117654187327564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 6936696432321592819738) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 837765197128482862)) (node (node (lf 51131384569877) (lf 1022435873004388378) (lf 51131384569877) (lf 51131384569877)) (node (lf 4765294659) (lf 118759872987196) (lf 4765294659) (lf 4765294659)) (lf 17249001689) (lf 1144039658738401380)) (node (node (lf 8412526040113757855876) (lf 16846127196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 114912858267791) (lf 3195157) (lf 8486529181489698734110))))) (node (node (node (node (node (lf 155653) (lf 810742497369554988) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 639588114242846732) (lf 127005338443943) (lf 127005338443943)) (lf 1712209) (lf 3227927)) (node (node (lf 11476787339) (lf 17046683702) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1153018271159943182) (lf 26941189316623) (lf 26941189316623)) (lf 68725718605853) (lf 3457381)) (node (node (lf 711652314142883974) (lf 139646433230924) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 7010510430214329516058) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7315693645) (lf 12080685108)) (node (node (lf 18144022454287) (lf 1022418281220735008) (lf 18144022454287) (lf 18144022454287)) (node (lf 14161633475) (lf 118760007204926) (lf 14161633475) (lf 14161633475)) (lf 17248887001) (lf 11543085084))) (node (node (node (lf 1597587) (lf 810743596881182766) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 82472767504396) (lf 11342766245) (lf 11342766245)) (lf 14698569875) (lf 3457327)) (node (node (lf 113810124972175) (lf 125356808634426) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780697969082510) (lf 10334978068) (lf 855780697969082510) (lf 855780697969082510)) (lf 827491) (lf 3375485)) (node (node (lf 12416393367) (lf 1022431474018287628) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 8117414157129253093408) (lf 105015911276699) (lf 105015911276699)) (lf 17181769904) (lf 138547391594550)) (node (node (lf 105014032031887) (lf 1022418281623388198) (lf 105014032031887) (lf 105014032031887)) (lf 5973286983) (lf 2056379) (lf 15301640220))) (node (node (node (lf 1237127) (lf 8486430111093989425198) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 6936723446222775697420) (lf 12550774955) (lf 12550774955)) (lf 972895731106496662) (lf 3522875)) (node (node (lf 9731956877) (lf 117661569302606) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 990895278289027092) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798918) (lf 95666437472284)) (node (node (lf 120407194820747) (lf 124807320944660) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570745373) (lf 8560136017098110894116) (lf 68723570745373) (lf 68723570745373)) (lf 2023651) (lf 15301910628)) (node (node (lf 10805821592) (lf 1022421581366280248) (lf 10805821592) (lf 10805821592)) (lf 15638077641) (lf 1720444884832075838) (lf 6420241643651337650206))) (node (node (node (lf 1646725) (lf 138550545711156) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 720654007852498958) (lf 103915728511147) (lf 103915728511147)) (lf 12765696388194831515674) (lf 3211609)) (node (node (lf 12013723795) (lf 139652607492186) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 7305649325995941199894) (lf 101716973740197) (lf 101716973740197)) (lf 1908905) (lf 963857190602063902)) (node (node (lf 33537051025421) (lf 1022431474689376278) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705567) (lf 120958627840056) (lf 69823216705567) (lf 69823216705567)) (lf 8523800631) (lf 117656670437462)) (node (node (lf 88255274414891845003001860) (lf 140752723673156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100344827939109294114947084) (lf 3383707) (lf 117658348077086)))) (node (node (node (node (lf 286739) (lf 113261241024556) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 8117206980551277395980) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14027448465) (lf 3211553)) (node (node (lf 42333143965709) (lf 1035945568885194806) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 104463134605326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 68725718491165) (lf 3359083)) (node (node (lf 963857191810515078) (lf 1026940568519573594) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716906541208) (lf 103364428267546) (lf 101716906541208) (lf 101716906541208)) (lf 7315497005) (lf 1026919680013271092)) (node (node (lf 34636831121423) (lf 15235022880) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026930679425286276) (lf 118761215164496) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140753999036632) (lf 12080021532))) (node (node (node (lf 106501) (lf 102266258800686) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 8117261023746805940236) (lf 11879653541) (lf 11879653541)) (lf 14765719762) (lf 3309873)) (node (node (lf 6420178585566483398790) (lf 9371927876426256826426) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369121227842846736) (lf 990879885126008852) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1859779) (lf 3473789)) (node (node (lf 14564139161) (lf 1044959917515800588) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 7231979448788838760480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 974965) (lf 102263507648570)) (node (node (lf 855771900802187414) (lf 1022425978204897318) (lf 855771900802187414) (lf 855771900802187414)) (lf 7047028805) (lf 14020088513050675347516) (lf 6443073564))) (node (node (node (lf 204817) (lf 1135002771931267118) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 7969840193544191967244) (lf 11745452171) (lf 11745452171)) (lf 1777753) (lf 3260743)) (node (node (lf 10805715085) (lf 138552290541646) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 882809985133166612) (lf 12148170915) (lf 12148170915)) (lf 1108013067185963206) (lf 102263507337244)) (node (node (lf 837756402512576650) (lf 124809065988116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100905971885) (lf 96768163708966) (lf 139100905971885) (lf 139100905971885)) (lf 2056403) (lf 16912539772)) (node (node (lf 2617548835) (lf 1130507972691607612) (lf 2617548835) (lf 2617548835)) (lf 5167996995) (lf 1153061709118619838) (lf 8412499010814847860766))) (node (node (node (lf 1384601) (lf 9298122882434240004148) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 9529622542) (lf 103915460059277) (lf 103915460059277)) (lf 120410684874907) (lf 3440987)) (node (node (lf 945853788618670227) (lf 17046683744) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103366442524850) (lf 7010609507207108591638) (lf 103366442524850) (lf 103366442524850)) (lf 909387) (lf 810742499852582956)) (node (node (lf 33537319477269) (lf 1022407285701640218) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911243935) (lf 7674701321951836094524) (lf 105015911243935) (lf 105015911243935)) (lf 2089207) (lf 119855827910746)) (node (node (lf 125906229436579) (lf 1044959921408114758) (lf 125906229436579) (lf 125906229436579)) (lf 43435743043599) (lf 3260681) (lf 126454441230366)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 846753699786293260) (lf 2751782949) (lf 2751782949)) (lf 1761491) (lf 3260709)) (node (node (lf 79174300680324) (lf 138546787385398) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015240155307) (lf 720658405899026452) (lf 105015240155307) (lf 105015240155307)) (lf 53332555800609) (lf 3482023)) (node (node (lf 3825410071) (lf 1135033558256894048) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 120956614574106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8523735119) (lf 1089590)) (node (node (lf 34636696838159) (lf 1022420480512458788) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217785703672605851654) (lf 17181638744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753059381432) (lf 139646432886812))) (node (node (node (lf 1155205) (lf 117659421818926) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 7010483400919983849484) (lf 15637815465) (lf 15637815465)) (lf 1761367) (lf 3522871)) (node (node (lf 7600842271574514024582) (lf 13825065036) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 846766893925957652) (lf 11879702697) (lf 11879702697)) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 50029859676187) (lf 15234875406) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504349) (lf 114359947362336) (lf 33539064504349) (lf 33539064504349)) (lf 974947) (lf 1105996)) (node (node (lf 1318945) (lf 1044959919260631078) (lf 1318945) (lf 1318945)) (lf 13490512069) (lf 141304224522429) (lf 1144034160575987740))) (node (node (node (lf 1106053) (lf 102266661453876) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1153024868095590412) (lf 1417261) (lf 1417261)) (lf 1777879) (lf 3359055)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 14764703764) (lf 837768498751226002) (lf 837768498751226002)) (lf 57731273498697) (lf 8926101532)) (node (node (lf 981886983751221386) (lf 127558583386132) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 7231979452087373643814) (lf 138551150198956) (lf 138551150198956)) (lf 1728691) (lf 17046757502)) (node (node (lf 11476983971) (lf 1044959920737026108) (lf 11476983971) (lf 11476983971)) (lf 13893198019) (lf 17249067261) (lf 9371756724247253647390))) (node (node (node (lf 1138699) (lf 622646) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 84671925010446) (lf 103915460010125) (lf 103915460010125)) (lf 9224362949183415074970) (lf 3318163)) (node (node (lf 10182836931263069331460) (lf 139653412798566) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772796951) (lf 120956346138646) (lf 31339772796951) (lf 31339772796951)) (lf 109412288176133264657432618) (lf 1026915281966759980)) (node (node (lf 51131384602653) (lf 1130507970409906202) (lf 51131384602653) (lf 51131384602653)) (node (lf 139650796044462) (lf 8560145037491505184828) (lf 139650796044462) (lf 139650796044462)) (lf 17114783959) (lf 139646433230853)) (node (node (lf 8412490009117514285188) (lf 1044959922079203408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12322920480632667160590) (lf 3244303) (lf 8486430102297896402974)))) (node (node (node (node (lf 1204363) (lf 94564443062316) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1044912086343385100) (lf 7046766629) (lf 7046766629)) (lf 14698602707) (lf 3375405)) (node (node (lf 43433863667727) (lf 113262180548666) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 720660604922314772) (lf 105015240155279) (lf 105015240155279)) (lf 1585320401323098144) (lf 3252619)) (node (node (lf 5972893717) (lf 1022401787203895308) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 6936723457217891975200) (lf 105016045559963) (lf 105016045559963)) (lf 17248886961) (lf 119855693643830)) (node (node (lf 88521357582479) (lf 15235055652) (lf 88521357582479) (lf 88521357582479)) (lf 7896134315035445444742) (lf 1007675) (lf 13825064988))) (node (node (node (lf 188423) (lf 126455514972206) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 1153009474932572172) (lf 3959791659) (lf 3959791659)) (lf 12618104419557713788950) (lf 3391803)) (node (node (lf 5435957263) (lf 15301640268) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 855775192826560532) (lf 797232803100295312) (lf 797232803100295312)) (lf 127558718603428) (lf 3506559)) (node (node (lf 85232590831888008332066826) (lf 124805575901204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860061) (lf 17181179936) (lf 68723570860061) (lf 68723570860061)) (lf 811059) (lf 14630821978)) (node (node (lf 10625756950164884619280) (lf 1044959919931719728) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14027399365) (lf 2089087) (lf 139646433230876))) (node (node (node (lf 1646727) (lf 117659824472116) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 8560145011103226118156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12765696388745191374922) (lf 3342673)) (node (node (lf 1543675923) (lf 14630518874) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 84672461881366) (lf 31339638464533) (lf 31339638464533)) (lf 15638257833) (lf 86870344515614)) (node (node (lf 51129505521691) (lf 1022407285433204758) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 104465416306736) (lf 34638576148527) (lf 34638576148527)) (lf 7852564533) (lf 113258758144078)) (node (node (lf 1351717) (lf 1022425980218163268) (lf 1351717) (lf 1351717)) (lf 14698504331) (lf 3195139) (lf 837756398552432670))) (node (node (node (lf 10403029131) (lf 786486) (lf 10403029131) (lf 10403029131)) (node (lf 846771849111306380) (lf 91268994875406) (lf 846771849111306380) (lf 846771849111306380)) (lf 68725987057755) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 1135026961187029068) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 7010483408616565243930) (lf 34638307581975) (lf 34638307581975)) (lf 2056363) (lf 11678031918)) (node (node (lf 51131384569869) (lf 1130524463084568602) (lf 51131384569869) (lf 51131384569869)) (node (lf 13356277955) (lf 120958896275516) (lf 13356277955) (lf 13356277955)) (lf 17249001657) (lf 1144040758250029158)) (node (node (lf 1368103) (lf 15571116136) (lf 1368103) (lf 1368103)) (lf 114363102478534) (lf 3277077) (lf 95669054717996))))) (node (node (node (node (node (lf 155659) (lf 11543167020) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 5903597691702104670220) (lf 127005338427555) (lf 127005338427555)) (lf 53331750412365) (lf 3277079)) (node (node (lf 13624270987) (lf 6443073590) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 101164599672846) (lf 34637904994319) (lf 34637904994319)) (lf 68725987057741) (lf 3408231)) (node (node (lf 7895918115861830975622) (lf 1135020364117311566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405154423310975000) (lf 7010555466210603302938) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 7315693613) (lf 98964972601396)) (node (node (lf 34636831121435) (lf 1022421579755667488) (lf 34636831121435) (lf 34636831121435)) (node (lf 8338874188302428700867) (lf 120959030493246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17248886969) (lf 94564442800156))) (node (node (node (lf 1597603) (lf 11677384750) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 5903651734897633214476) (lf 11879653543) (lf 11879653543)) (lf 14832836819) (lf 3522863)) (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (node (lf 855780697969049742) (lf 140747823333396) (lf 855780697969049742) (lf 855780697969049742)) (lf 843875) (lf 3391869)) (node (node (lf 14563877015) (lf 1022435872064864268) (lf 14563877015) (lf 14563877015)) (node (lf 102816351084699) (lf 103364830920736) (lf 102816351084699) (lf 102816351084699)) (lf 15570960560) (lf 12483338298)) (node (node (lf 105014031999119) (lf 1022420480646676518) (lf 105014031999119) (lf 105014031999119)) (lf 7047028807) (lf 2072701) (lf 15435874332))) (node (node (node (lf 1368199) (lf 981880382721572910) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 7010510422517748121612) (lf 11611234443) (lf 11611234443)) (lf 1108004270019068054) (lf 3350935)) (node (node (lf 10805715087) (lf 119860592590926) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 12616957972) (lf 3959840803) (lf 3959840803)) (lf 108203214782563847118798886) (lf 98964972404764)) (node (node (lf 120409073901723) (lf 138001460477972) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665325) (lf 1153024869706203172) (lf 103916399665325) (lf 103916399665325)) (lf 2023635) (lf 15436128358)) (node (node (lf 10805821584) (lf 1022431476971077688) (lf 10805821584) (lf 10805821584)) (lf 15638143177) (lf 14093884496544902529086) (lf 94568603549726))) (node (node (node (lf 1253521) (lf 139650057355316) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 747675606019375118) (lf 97318390292621) (lf 97318390292621)) (lf 121510733439179) (lf 3277145)) (node (node (lf 14161207443) (lf 15301640288) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 90170020102166) (lf 103915996995749) (lf 103915996995749)) (lf 909421) (lf 1035914784640122910)) (node (node (lf 51129237069837) (lf 1022435872735952918) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638307647519) (lf 17181376568) (lf 34638307647519) (lf 34638307647519)) (lf 7986798679) (lf 117656804655190)) (node (node (lf 99517145063587) (lf 1022431477910601798) (lf 99517145063587) (lf 99517145063587)) (lf 100344827939107644646129676) (lf 3178761) (lf 119857371365406)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659287601196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 78074720927756) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 114912791167120) (lf 3244321)) (node (node (lf 42334217805837) (lf 1135024762163740726) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 1153025967741452302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16980353243) (lf 3457387)) (node (node (lf 1253401) (lf 1135026961187078234) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 1153024869035114522) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8523735143) (lf 1035926879268028468)) (node (node (lf 17044242358287) (lf 1044959918857977888) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 120960238452816) (lf 1630279) (lf 1630279)) (lf 140753999036600) (lf 442396))) (node (node (node (lf 172037) (lf 837765194645454894) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 84671790792716) (lf 12416524453) (lf 12416524453)) (lf 14497235140) (lf 3424565)) (node (node (lf 7600770206283894702214) (lf 1135009369001033786) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 10737680404) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1859747) (lf 3506557)) (node (node (lf 972878685320454294) (lf 124804099375118) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9224218816401005428890) (lf 8117423164328507850784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 958563) (lf 1026922978548154426)) (node (node (lf 855771900802187406) (lf 1022431475763118118) (lf 855771900802187406) (lf 855771900802187406)) (lf 5973352521) (lf 14020088513050675216444) (lf 139646433067036))) (node (node (node (lf 335889) (lf 1144009971320225838) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 8117414146134136815628) (lf 12550758563) (lf 12550758563)) (lf 12691792317210438467608) (lf 3375437)) (node (node (lf 11879456909) (lf 139651802185806) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 990896377800671252) (lf 12148170899) (lf 12148170899)) (lf 1108013067185963174) (lf 1089564)) (node (node (lf 981871590588432522) (lf 138003473989652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916332548268) (lf 1153018272770555942) (lf 103916332548268) (lf 103916332548268)) (lf 2056371) (lf 17046683653)) (node (node (lf 11208532131) (lf 1022425979681292348) (lf 11208532131) (lf 11208532131)) (lf 6107537483) (lf 140754603163838) (lf 9297942726354516951070))) (node (node (node (lf 1646745) (lf 1144013269855109172) (lf 1646745) (lf 1646745)) (node (lf 103915728511141) (lf 82472901722126) (lf 103915728511141) (lf 103915728511141)) (lf 1126020867820241098) (lf 3473755)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918116) (lf 103364159832086) (lf 101167217918116) (lf 101167217918116)) (lf 909355) (lf 94566925910060)) (node (node (lf 51129505521685) (lf 1022408385213284378) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200551866543) (lf 7969849227131725791292) (lf 140200551866543) (lf 140200551866543)) (lf 2023655) (lf 1135026961791287386)) (node (node (lf 99517413531813) (lf 140752723689542) (lf 99517413531813) (lf 99517413531813)) (lf 12322920481182758551622) (lf 3293449) (lf 138549069316126)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 855760899175251980) (lf 3288670247) (lf 3288670247)) (lf 1794259) (lf 3162407)) (node (node (lf 94567463469188) (lf 139646433230902) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318524510351) (lf 846759197344448532) (lf 97318524510351) (lf 97318524510351)) (lf 53332555735073) (lf 3391859)) (node (node (lf 5972893719) (lf 1144052852273938528) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 17181130778) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523735087) (lf 8926101558)) (node (node (lf 88521357615255) (lf 1022421580024102948) (lf 88521357615255) (lf 88521357615255)) (node (lf 118211393151171) (lf 127558113624156) (lf 118211393151171) (lf 118211393151171)) (lf 1024123) (lf 12482723868))) (node (node (node (lf 1351813) (lf 119858445107246) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 8117288045344570212364) (lf 15637881001) (lf 15637881001)) (lf 48934106488855) (lf 3227961)) (node (node (lf 1187857) (lf 14362001484) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 855774093314916372) (lf 11879702673) (lf 11879702673)) (lf 107598678076771388835266596) (lf 3408255)) (node (node (lf 50031738724379) (lf 140752723230734) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 118757993938976) (lf 68723570860085) (lf 68723570860085)) (lf 974931) (lf 13825531982)) (node (node (lf 53328528793629) (lf 140752723427366) (lf 53328528793629) (lf 53328528793629)) (lf 14027399367) (lf 140754468946140) (lf 125351037239324))) (node (node (node (lf 1187975) (lf 837768493180338228) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 7231979437793722482700) (lf 26941055082509) (lf 26941055082509)) (lf 1777865) (lf 3440975)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 140752253059092) (lf 1482805) (lf 1482805)) (lf 15638257893) (lf 117656670355484)) (node (node (lf 18143888236565) (lf 17181728788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1135011022429913260) (lf 104464745218086) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1126035161941164210) (lf 117656670355532)) (node (node (lf 12013854883) (lf 1022431477373730878) (lf 12013854883) (lf 12013854883)) (lf 14698537163) (lf 2105599) (lf 10603642910))) (node (node (node (lf 1812045835) (lf 13825065014) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580123812) (lf 8117288046444081840142) (lf 846773498580123812) (lf 846773498580123812)) (lf 1126020317460381850) (lf 3375457)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 127553416003606) (lf 34638441930791) (lf 34638441930791)) (lf 1859787) (lf 810743599364210734)) (node (node (lf 33537050976269) (lf 1022425977399590938) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796044446) (lf 108864268189756) (lf 139650796044446) (lf 139650796044446)) (lf 16577781975) (lf 1035953267547095140)) (node (node (lf 8412526037914533249156) (lf 15235481688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912858300615) (lf 3260687) (lf 9371927861033094037534)))) (node (node (node (node (lf 1335435) (lf 9298122878036193493036) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 140746883760140) (lf 3825606697) (lf 3825606697)) (lf 14430134467) (lf 3457325)) (node (node (lf 81604190059559036492267526) (lf 117660227125306) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 846761396367736852) (lf 105015105904783) (lf 105015105904783)) (lf 1585320401323032608) (lf 3449251)) (node (node (lf 3825475609) (lf 1022408384273760268) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 101165807632416) (lf 103916399648923) (lf 103916399648923)) (lf 15638077617) (lf 8926265398)) (node (node (lf 105014166282383) (lf 1044959919126413348) (lf 105014166282383) (lf 105014166282383)) (lf 8486430125394151096454) (lf 2072827) (lf 14362001436))) (node (node (node (lf 319495) (lf 138550143057966) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 6936714439023520940044) (lf 3959808043) (lf 3959808043)) (lf 119311441649815) (lf 3440955)) (node (node (lf 2214731789) (lf 15435874380) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 855780690384781332) (lf 1466419) (lf 1466419)) (lf 1044961022799544484) (lf 3539327)) (node (node (lf 102815008776339) (lf 124805710135316) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661785629) (lf 7010510435711887654948) (lf 33538661785629) (lf 33538661785629)) (lf 679987) (lf 14630838362)) (node (node (lf 10625756950164750401552) (lf 140752723509296) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564270277) (lf 1720444884832141422) (lf 1035953265466703900))) (node (node (node (lf 1187973) (lf 119858847760436) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 120955675049996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12765696388745191374874) (lf 3408215)) (node (node (lf 1812111379) (lf 125358956118106) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 6936696430122569564182) (lf 33538661720085) (lf 33538661720085)) (lf 1908965) (lf 10604290078)) (node (node (lf 15944730714125) (lf 1022418280549646358) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 1153025970023153712) (lf 34638576148511) (lf 34638576148511)) (lf 2023543) (lf 1035941172919189582)) (node (node (lf 55528894341157) (lf 1022431477776384068) (lf 55528894341157) (lf 55528894341157)) (lf 981897982089117834) (lf 3416479) (lf 9371783745845017919518))) (node (node (node (lf 11476770955) (lf 15301640246) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580074636) (lf 1153012773601722382) (lf 846773498580074636) (lf 846773498580074636)) (lf 53332555816989) (lf 3375461)) (node (node (lf 87421443301523) (lf 125351037239372) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 8117288053041151606810) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1663147) (lf 95666572099630)) (node (node (lf 85837127663781805736280076) (lf 15234973722) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 17181409340) (lf 13624713411) (lf 13624713411)) (lf 16577798361) (lf 10603446300)) (node (node (lf 56628003282983) (lf 2097379) (lf 56628003282983) (lf 56628003282983)) (lf 114363102478478) (lf 3293461) (lf 783720899605282860))))) (node (node (node (node (node (lf 286731) (lf 102266124582956) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 6124958620587021942796) (lf 783718705347707014) (lf 783718705347707014)) (lf 12396644407632502259728) (lf 3244315)) (node (node (lf 11476885643) (lf 1135020364117164086) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 7010609502809062080526) (lf 34637770743823) (lf 34637770743823)) (lf 53332555702301) (lf 3424615)) (node (node (lf 963853893275631750) (lf 1035945568885276758) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 7010609509406131847194) (lf 12416622761) (lf 12416622761)) (lf 8389501005) (lf 963869285229969460)) (node (node (lf 18144022421519) (lf 1022425977802244128) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 17181425726) (lf 1613893) (lf 1613893)) (lf 17248755897) (lf 1135001672419213340))) (node (node (node (lf 7158066364012550996100) (lf 981880382318624814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 6936669403027247153164) (lf 12416524455) (lf 12416524455)) (lf 14564352197) (lf 3244337)) (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 846764694902669332) (lf 855780147877691534) (lf 855780147877691534)) (lf 1876195) (lf 3416479)) (node (node (lf 12416458905) (lf 15234859020) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 8560136014899087638560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 17181573296) (lf 102263507484730)) (node (node (lf 7010483411371519295630) (lf 1022421580158320678) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436416069) (lf 68727329366077) (lf 16912449564))) (node (node (node (lf 1630343) (lf 1026916379263762478) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 7010555458514021908492) (lf 11745452195) (lf 11745452195)) (lf 1108004270018969750) (lf 3547567)) (node (node (lf 11879456911) (lf 13825212494) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 1044938474622779412) (lf 3959840787) (lf 3959840787)) (lf 108203214782563297027211302) (lf 98965106622492)) (node (node (lf 120409073868947) (lf 124807857881108) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021045) (lf 1153025969217847332) (lf 139100906021045) (lf 139100906021045)) (lf 2023603) (lf 15436144742)) (node (node (lf 88521290481808) (lf 15235219512) (lf 88521290481808) (lf 88521290481808)) (lf 1663051) (lf 141304358953151) (lf 6641611579735509680158))) (node (node (node (lf 1384593) (lf 981883680853688372) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 855761998686879758) (lf 103915460059301) (lf 103915460059301)) (lf 121510733439131) (lf 3359067)) (node (node (lf 12013756563) (lf 15435874400) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 7305658333195195957270) (lf 103916265447589) (lf 103916265447589)) (lf 893003) (lf 1134993976442454046)) (node (node (lf 51131384569883) (lf 15234940950) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216672815) (lf 7231979464182001549372) (lf 69823216672815) (lf 69823216672815)) (lf 7986798647) (lf 1035945570965700694)) (node (node (lf 99517413499043) (lf 1022435875957178438) (lf 99517413499043) (lf 99517413499043)) (lf 1695823) (lf 3211529) (lf 10603986974)))) (node (node (node (node (lf 1138821) (lf 119858310889516) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 693631310173995020) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 3277089)) (node (node (lf 80999653353768227677749252) (lf 125351037239350) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 120955809267726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16913244378) (lf 3539307)) (node (node (lf 1677910037) (lf 8486529214475047567450) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 8117423161029972967450) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449927759) (lf 1144013270325116980)) (node (node (lf 34636696870935) (lf 1022408385884373028) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687948871) (lf 17181573200) (lf 56630687948871) (lf 56630687948871)) (lf 140753998905528) (lf 126450682740764))) (node (node (node (lf 303109) (lf 11677564974) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1153006176397639692) (lf 15637749925) (lf 15637749925)) (lf 14765670596) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 1144016568389992506) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 1044923081459761172) (lf 97318524526737) (lf 97318524526737)) (lf 64328477483077) (lf 3539325)) (node (node (lf 1269787) (lf 1022401787338113038) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 104464342564896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 958547) (lf 1035930177802911802)) (node (node (lf 855771900802154638) (lf 1022435873809694758) (lf 855771900802154638) (lf 855771900802154638)) (lf 7047094345) (lf 14020088513050138345532) (lf 113256140750876))) (node (node (node (lf 335897) (lf 12080037940) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 103363488743436) (lf 12550758539) (lf 12550758539)) (lf 1549287205854838808) (lf 3457357)) (node (node (lf 14026940557) (lf 119861129461846) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 12751192084) (lf 12550824099) (lf 12550824099)) (lf 1108012517094375590) (lf 229383)) (node (node (lf 981886983952621714) (lf 1859604) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1135011022429913260) (lf 7010591501604692099110) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1859795) (lf 17046741118)) (node (node (lf 11476967587) (lf 1022431477239513148) (lf 11476967587) (lf 11476967587)) (lf 5167996939) (lf 140204511772862) (lf 6862999530218191224862))) (node (node (node (lf 1646761) (lf 12482723894) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 6125012664882062114830) (lf 97318390243469) (lf 97318390243469)) (lf 1126020867820241050) (lf 3490139)) (node (node (lf 10182728842672787832836) (lf 139653278580836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103366241173668) (lf 104463671476246) (lf 103366241173668) (lf 103366241173668)) (lf 811051) (lf 837764097616855084)) (node (node (lf 33537319477261) (lf 1022418280818081818) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866527) (lf 8117423179721670639676) (lf 140200551866527) (lf 140200551866527)) (lf 2023639) (lf 126452897726560)) (node (node (lf 125906229502117) (lf 1022435876628267088) (lf 125906229502117) (lf 125906229502117)) (lf 12322920481182758551566) (lf 3195149) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 138550008840236) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 990868890009632780) (lf 3825541159) (lf 3825541159)) (lf 1728707) (lf 3227943)) (node (node (lf 94567664820356) (lf 1135033558256894006) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015240155303) (lf 855766396733407252) (lf 105015240155303) (lf 105015240155303)) (lf 53332287299617) (lf 3424627)) (node (node (lf 2214797333) (lf 124805710831654) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559987) (lf 7010501426313609642016) (lf 105016045559987) (lf 105016045559987)) (lf 7449731119) (lf 113258623778870)) (node (node (lf 88521357615247) (lf 1022425978070679588) (lf 88521357615247) (lf 88521357615247)) (node (lf 127007486173379) (lf 17181671516) (lf 127007486173379) (lf 127007486173379)) (lf 1040507) (lf 1144016568389681180))) (node (node (node (lf 1613957) (lf 11677728814) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 87970325725196) (lf 1400875) (lf 1400875)) (lf 47834326425623) (lf 3309881)) (node (node (lf 2214731791) (lf 14630469708) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 140748494503956) (lf 11879686313) (lf 11879686313)) (lf 128108474179749) (lf 3441023)) (node (node (lf 50031738740763) (lf 124804904730644) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064438813) (lf 120957017227296) (lf 33539064438813) (lf 33539064438813)) (lf 974899) (lf 14362386518)) (node (node (lf 87046200935750735069642768) (lf 1022421580829409328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14564270279) (lf 140754468946108) (lf 126450683084828))) (node (node (node (lf 1253511) (lf 12080218164) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 8117423153333391573004) (lf 33538393350157) (lf 33538393350157)) (lf 1777817) (lf 3457359)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 2097172) (lf 33538930286629) (lf 33538930286629)) (lf 15638257893) (lf 126452897726492)) (node (node (lf 18143888236557) (lf 1022401787874983958) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150149804) (lf 1153025969352065062) (lf 138551150149804) (lf 138551150149804)) (lf 8389566565) (lf 126452763508812)) (node (node (lf 12013887651) (lf 15235268670) (lf 12013887651) (lf 12013887651)) (lf 13893197963) (lf 2105597) (lf 86867861487646))) (node (node (node (lf 1812062219) (lf 14362001462) (lf 1812062219) (lf 1812062219)) (node (lf 792728653582860428) (lf 87970459942926) (lf 792728653582860428) (lf 792728653582860428)) (lf 1810525) (lf 3408225)) (node (node (lf 47832447049751) (lf 113256140750924) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 17181098006) (lf 34638441930775) (lf 34638441930775)) (lf 1859755) (lf 95666437537838)) (node (node (lf 51129237020685) (lf 1022431474957811738) (lf 51129237020685) (lf 51129237020685)) (node (lf 139650795946142) (lf 114361826410556) (lf 139650795946142) (lf 139650795946142)) (lf 17249001705) (lf 1144039658604183652)) (node (node (lf 8412526040113556504708) (lf 1044959922616074328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912858300559) (lf 3326223) (lf 1144001175227203614)))) (node (node (node (node (lf 1597579) (lf 1135001672419639340) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 5903633720499123699724) (lf 7046832169) (lf 7046832169)) (lf 14430134419) (lf 3506477)) (node (node (lf 81605370651179753903570950) (lf 119859250413626) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 855780697969082534) (lf 855768595756695572) (lf 855780697969082534) (lf 855780697969082534)) (lf 12986944727638820388896) (lf 3187075)) (node (node (lf 5972959257) (lf 1022421578413490188) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 7010609512704666730528) (lf 103916399583387) (lf 103916399583387)) (lf 17248690353) (lf 125353251864630)) (node (node (lf 87421577519247) (lf 140752723410980) (lf 87421577519247) (lf 87421577519247)) (lf 8486466154191170060422) (lf 2089211) (lf 14630469660))) (node (node (node (lf 581639) (lf 139649654702126) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 7010501415318493364236) (lf 11745468587) (lf 11745468587)) (lf 135804250415255) (lf 3473723)) (node (node (lf 3288604689) (lf 16912449612) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 855787287454646292) (lf 3691421747) (lf 3691421747)) (lf 125909249589412) (lf 98964972404743)) (node (node (lf 120407194820755) (lf 124806918242324) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810925) (lf 1153012775078117412) (lf 68723570810925) (lf 68723570810925)) (lf 111830139851395718072385586) (lf 1089632)) (node (node (lf 88521290481808) (lf 140754334122032) (lf 88521290481808) (lf 88521290481808)) (lf 15638012101) (lf 14093884496544902529086) (lf 1135033558256893980))) (node (node (node (lf 1253509) (lf 12080382004) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 1153042460281896972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12765696388745191309338) (lf 3424599)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 87970996813846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15638241481) (lf 10604306462)) (node (node (lf 33537051025429) (lf 1022420479572934678) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705591) (lf 120958090969136) (lf 69823216705591) (lf 69823216705591)) (lf 8523800679) (lf 1135020364721520718)) (node (node (lf 88253503491431971867082756) (lf 15235317828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 42336231399437) (lf 3514795) (lf 10603823134))) (node (node (node (lf 13624254603) (lf 15435874358) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 6936768483318561112078) (lf 1433647) (lf 1433647)) (lf 68725718605901) (lf 3391845)) (node (node (lf 118208171548823) (lf 126450683084876) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 87971265249306) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 137454121730218) (lf 1026916381478387758)) (node (node (lf 1302559) (lf 16845586458) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 108864402407486) (lf 13624729795) (lf 13624729795)) (lf 16577798329) (lf 1144001175226662940)) (node (node (lf 56628540203047) (lf 2097403) (lf 56628540203047) (lf 56628540203047)) (lf 114363102445710) (lf 3162391) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p19512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c59e428d8e261bec3a281ff057e14042dd805300c2004c1038559006a0ddc14686f103ba2cfa146c3670ac614542ca8033006a090c13b827b05520cc418d86cd196616c435586a90d261a74311862f051a0bfc04c80f5035132ce244873e8b5b16542d64bab847a2eaa658c9ff18d31d3c2b585c897fb13642b684cc9663098c27f428b95a207ec154828a96572ac451d815d16012b4626c8522947f00cc01a8a3e9597104422e4a5b8b562ff463446578d26195a52ac03314aa12c45688a5b02d22cc252ac033006e2b2c595816914a932be5138a3102ba2be2513c15502d2289a61cc30d0c73315431c49858b2a30e42d5491f8066250c48f816913092d1602e803504920b2415382ed065e065c5ec4b1785a6155255ac59b047a0d6c1864a3f956a2c5c0b48a3e869f0d3c5a24cad86ae0c9a655c033006a32a6158823f04ed329e0ee8992994b084c4d94ca3852a0a6c1974ca185620d5a64fc037085a10bc225847709311a1e2538c9e8cab1a1c34e8654993f137425c4c9d88a61102341c6930d05326e3ec836910dd326628684c28bd31a6c2f480508d03155c28084a305da0bac0ed8331096616ac340869d0d5117fe34f85fe9913049c64446958d4e1a5429f42ab80a217a434d862705550ea61d480ef192f198c2fcc6a10bf10ea61d48450992b036c07d4bf1824a040a2f7cbf10bdd324e1cf840099231a743174c8f8ab61a5e34e86970a7d17c634f85f0990f321c4534c8d98da18fa330c565087219842614c8b8d4217ba644c0d100e1321e1af8880990b034c0384c8381a60722640c4510bd701442f5866498ff152c215477980820a9a3bbc7770ef201c263ec0c900e119ee09580708cdf114c22241518ac2104422e866f0cf6190435d831109da17120a7c1510036053a63dc2b1054531e6188846318ef190c323867098eb166c1af8c4698e7168424685b48cbf1a7432f4c71825608c406a807097a3166c09a848117a131be323864298db1a4c3444c038b360d7c6014c6b8732132a634c6b10c7216fe2cb85bf0a6e0c32633cbc90d453196208845a8ca71acc3294c09894a3022631c55f0a1a16f2630c0c70159317e1c784c2983b19e460e4c5d890e142c0468bc298b717ac02846358d3618d204dc09b152118de33986368877104421d4c598b460db42e64c578bc616f2346c68d09e530861ea84fe980b023453046a58b46154c16782d1184211d22eec5dd0d49178e24185990d621ad42f185dd0d4619a460284e70b5d305e2cc83cd0a0e305a62ac5e30d4616aa629c24909fd314605483fc989f154c2154c4d8d66199a60ec59908be11742758c1c8b87165c2e14c4b8b46093c0a4832c9893144c2e14c478ac6170233cc5950d621ad42f185dd0d4619a462345df8bbe19e2623c45f08ba139c29785a8988b03840854c43966e125c5c64c41882e106401344478b4605145cf4443888e15142214c3f8a2a165c2b183670b7d30f61eb83d3004d30ee2cb85a91873189461bc5970abe14342df44c7894a131a61ac4a9073215d42674c338ba6172a618c4a9095a08221f1c3e31802193429c868b8bc61a2c2794c2f89e61a8c359868a985b177c3374c2b8a0e11fc2cb8c290b522ee635185e30cce1ac45dc4c2987a2144c2cb852b0a5e16f45e2845a984f1a9c3344c2587b63082611c089028e30861ec8026978b2f143344c1f81120e0c0748026981b303435b4c1d8a6a16f260dc4ab095a009a60cc5610b79193e349864e982f1ad42ee86690d62178c351847f0b5214bc22d4c158b2e16fa609c0a9182309241b582a2981f0924151462597fa1ac22f0c5e10c49303634e8686981708f41454c09871e131a330c6890d2619825fcc5c517f20a2a603c4f30cda1a4c3464bc197821712602c5990906116c29785ac98070b0c18645bd8b2e16f2600c45b07c6199c359864c97ff199c5fec6b30d452fee349862297f3188c34986b88bd71a442f54bf786f60e725fac035044607340fa4bf381a20722048c03304e202420dcc11701ba03b40dc85f917e31a843054bef85920c9a5f6c035047e073c26e81f297d7151c2a9844097d312a427f4be7839a07ca5f2c4a709560e2a5f1c225044609d25f0c5a3048613fa5efc045041600941cf4bdd84e62f6e019809097ab01145ea4bd784462f5a5ecc127038d2f5e02281cd04152f56105801300e12f4e2ca86390c82178c2ef86a30cde117422f852f09ce16c25e8c3130a7a11822dbc59d0b6d2f3e2cb856306d217125e6c3c300e12f2e09f8143004d2f263598638978f165c1618563062a2ecc2df4bc58bba1ad25e1c40507920f8a0e2c1c508e90e561ca8026893b101424e4bad8a162eb25e0cbb306212ea6251855b0a0a2ea25dfc2c905dd2ef60d5829b03512eee25384b89773165c28983d10b7a14d422d4bb7877a162a5d0c5a117412ed62ac8509067e16aa5d7c59717692e962cb8baf0bc61a8c5d2863b0bba1ad45dac5c10b8614ac27285aa974b0c3c2988ba497671ad45d8c6a70c752ebe2cb86390d620c3c29b85c0975b023412e4bab85820c325d4c1dd09692e9e2028498974b0c4427485aa9747165c33386690bc6177435186b50b5213942de4ba187aa2e7e20d8474973b1acc3584b9b8bbe1aea0bec08d02f907162108423004d070e0e1806503892e661e4838f07d9) (ReplayFast.packedGroup 6 0x131625284c48c8f1a9c33f46198d221862309c6910c2518a634886288beb1a442fa46458d22192a30bc69b0c2d180e34d86028c67191c31946218c8e1882316c6930d1918ae34e862c8c2b191432d45ed8ce618aa006c6a10019176634f85d88bcf1a7c30a453f8d3214fa279c68f09e501462f680508bcb179c02845db8bca0142006c5db00192f061b085150b2e04d411e8bc08c87190c32386bd182931ee1b18137061e14f42cb831109e214dc2768c150d6a19a6353866908c531262cb8c48861b166c18643158b360c52187c59b061d0c4e2cd83128b5316542d445b18b2a16c22d7c5950b5d117e2cc845e88c71664231445b8b32116a22ec59908b911862cc84608967128c25944b5894612d25a9c04716a52fc60218bf098c301046304c6b847e31ea048c0cd01212fde0238bf6988b010c6224c698a2630625cfc5a1173d2fbe2d18bee97cf088c5f34207808a081a104c0450411082e022820a841f0114107439f808e0e7a1cec04707390e6e023839a8743011c1d045cb8b3e172a2e6c59f0b9917262cf85c88b9f167c2e7420d808a08320f9c03503e511c62d0847088df1684237432f8b460cba23ac5a108e911b62d0846c88e71684239409580660252049c0330125076625681d8870b12ac1c240af808202ba059c0410165133e25484ce820b010c08241078086041a085c0430215042602181088163010405840ab808202aa056c0410159025e01980968207010c08144bb894e12ea25ec4a70979133625484cc899712a426541f1806a07c20fcc03503f107d601a81f483ef00d40fb438b806e0e2a193c5a3064d0ca62d183288657168c195432d8b460cb25dac595176912fe25384be8b7316742dc45b58b3a16d25a7c041169d30c60228c3097cb00dc5f245d98bb2003262cc0ab0106315604284fe98730e7c25583810aa92ff627b824f049a15545dbc41d083e009a1d4c11b00620ea25cdc02300360f7232cc50d098917162cb851307de17145cd8658969f03241fb8b4e96af08fc06480cf05422f5c13b4b5386fe0e725a7c08501592d1e020804505412d1626e858a968315bc25484d918d52b8e571804708852cfe25684f703ea09da59ec2b90d652a36546828316ad12e65db84b8965b15bc229858e87af007c1eb8c9295c715bc221844507020e72570ca57159a05a45964a5b82520722515c15502d228aa52ac58b0b1a04ac1854a3f882a15524d1c9a302da05c450c49a395a605a452e491f94662aa40bb8b2c8e8b005c00c814c8e6f1fb447481b50f4d1ace20585268d63138420485208c73165431c4623894a14442b386228ccf155c11e85ab86c216aa311c1ff098916ae28a834f8b2a296a146c5570a0209562ca85aa81ef12a45fe40538e92165401b868713fe095465580f70e861c0c37885010aae1c4c029872504760ce4146834f0e9e18e4601434f8ad6172a146c2c319561bc419c823b006e1a1c3a185570a0216541ac8c3880a71c4c01b86870e86155c280859500be0174029801500c2018c1248c590592188c3a783310d9a32cc2d886a30d66199c358828d065e04bc3a283690dba051439d8acb0e6e15bc1a784a90a9e2f54153819f01520e74224474584920b2419786cd006a0bb402f805d00c2018c3a2834f0ada15fc5ea8b4514aa28fa1a7c4ff025e15541a7846b0e751d1602f805d00c2018c254891f17aa2d12146cc590e9e0dac36e8bcf0a1a1d14254856d0519256e6578a9c869f13fc2aa83c7081e118207bc25519561d2401b8687006a0b543a186f1067e077407b834e8d130aa429140f784aa03dc62c874e81ef09541248cab05aa27fc07b868901ee017c16a806104aa00dc343874319561bc40ee830b0e26017401a8063168e2d0417a8b3f17aa13642c640f780be0b54030874904aa00dc343874319561bc40ee830b0e2614042ac805d0022014c01a806306d6040c07b89a3095226444ad8bd505f2263a07bc6dd0022017c02981030e26128c02e8015006a0184031856d0ade1d145ea839f0e6e143407b8ae115c62f3c26086b90d0612ca4d1c25506d61b743a480370d0e1d0c65586f10e260cfc28085590b2a0a343a2850d179e3154358461d8d261872344c54719590a3626c84cd052e2b4212ac7490b2a00dc3438035051a12a42a882550d121d0c37d87250e8a268c38185010aae0bbc176871306620c041ad82c303fe159c2d882fd19221aa24d1c54f006e11dc217425580a601841468c310952017401980350df61d1434487030c460d1438982bb0de207fc4d0891d04aa263a344c28d09521d1437d805300c230c402f803505aa1c4c18581ff134624f416d898e8c7705744b44631871e27a2146c749006e1a1c0298013006a01844ff828d18d216ec5a787430df61c9438184a30a2a08f41b082070e260dcc5fe856305861d140ff8b53167a12c426286850d121a9c349863b0c62300c17e833106020bc25a7cc690b2a00dc34387430df61c0c28085570a2a188c38983310ac60d9c3668cb30b621a8c35986b10b89188e01a8bbe851b1d2401b868700a6004c030820717fa32c4311828d0c5f017c02e81c88c4716ec02f82d500c20c2c0298013040e00d41b986fb0e4a1c4c3a2836103fe188a146c05f05aa018418580530026081c01a87430df61c4c3a2836703fe0a34311cb4f1576)) (q (ReplayFast.packedGroup 6 0x26844dd82151365268610f8219134117be4f8849713e9023e0aa897c80eb02f403a808f0bde06da6e8c4a7095a37426f3c01b012525ae4b7896b05b624da4b0c03f00762582028c0bf00a137962a7842a9bc7028c1fe4de1894e12b411781f49bbf153c2164ddd88221172363c2b90a4d1b1636286c700e1376e1dd838a9bb337542d989fc9baf0adc11a85229bab175c2da4dd386920dd23b7c0cf08191d6e0a1813f183518c62a184f50a9e12a40218041008e1dbc22484010eca18c43ad4dd1845a07d26e7c2b106e5373615885229b9708d41854dc980ce07226e3c67118de0c3a6e2c3d108bd370e03c80929b83174c2e4444d8bd611326dfc1d505a536f6113820a9b7707340f84db9819a2f6a5a4c289169136de25f822f177536d62bd85549b6729dc56f8193165d36c60218041036136b60a286a51b5936be6d5832c9b5b05146d5832e8d4b154c3524dab89fa093412781c49b53034452d4da7845a07e26d2c4d90a4136862098554993315842088da097f32fe423f8c989b47333c2de4da188f619da513c4a5144d367e1cc8d191b3a11242678bf10452008410346a588ea0f6c3524441883611026cec3990aea11026cdc3c907d9366603d832a9b2f2e746314d95828a2eda6c9c5d30b6d364611582ba9b1f3054276830c9b1b13542904d8b877e0e2a6c4c38f18d21ae432b83ec9b0f30b435685ae9b0b0f641c54d8383de09d26c0c5450b2135fe2ac833504a935f61ea8c889af7041c6bcc0e501c615526bbc0790186024a6bac247040a0a7a6b9c0c5032e06fa04ec0db013935c6167824d065935be31b85fc8bcf17fc2f380f1040205fc13f80aa9adb02f4015803b01b617942fc8d6b82d203ba5c9c497172535a61e183c10b15002e078800b0401359e09381c89acb15142154d6380d207226b0c0cb14b50e961d285e89abf039c03d831d02a5357607385549ab707440fa4d598446081a6abc0ed000a023a6aac07b0125181e1ce813b8aea111207cc0650819037e06f813b01f2180c3034d5380f2030c05645bf973a2f242df463f8b36354c316863f0d7216fa6a9c5330a76354660a8bb397660c326a1c0cf01252ede1ea8474872b2edc6a1844102020e526a7c22b03e933fe23d8cfe8f5711fc24187aa9a9b0dcc05483749a97106c2224d498a6e0c32447c2c3111d351e30180f0875b0eb44f94d4593ce26bc26089f69a872edc2224d4181d6009a340c3b30d0134fe0e580fa9a7b09bc0f94d3b86821e0a670c32d19c20ca269cc3431a6f14242d74d358c4a33f2699c243065534c606580969a5f048408446018bf21802696c0c3012d34ae28a8c149a530d1c2db466598b61992304cc4d0c111996332844e9a4f0d242db4d258ac21702691c5070b5d348629a84eb08b5347e35d86ad1a3b170c2e084e51a3714ac2d44b998a2a2e6268cc5750732132a68bc1dd0ab612ca68ac3690985344e27883148d270cd43494d11847e09e2687c23f0545343611f84fe9a170c742aa4635987a13fa313c6270c6a0c12684c5a90c4a17022d8c5590a1216c20a8c13502a1330e2ac8cc29a0f0e1c1f24c998a0e32625d1c55917463072682c2c90659340e0f784ba8b630cfc2d84d01894a159c34b4cff8cf2170267ec3410ab216b267dc4fd04f133e60da8b0099ef04940844cf5844e0832679c069071533c6209842a97ff2ffc22f4cef85920baa676cb25165e2bfc675c31b029d33a6090810299cf07bc25f4ce585820c4a671c2c90aa93386124837699bf14042ab85a899bb020c0594cdb84862fba620c24d049e310266cc07d17b5335e240845e99a715b466946779746116c27384eb0b5218942de46758cee19d42ee8b9d0b5213942de4cd5973a116c27585bc82fb11e4099817c99a7135c2654cd1985a1172667c62504a933361bd839a9997121463c8405180330043564cc984aa319c1874cc78d5a16a2662cc2708b5330e1a085b089bf06d459d44b989be12e2660c6950d6932fe12482a68a7f30b429f4cbd810202aa65dc0e11973048c0814cb784620c2a65ac2a3054a091c1054cb3887232c632f866a995b326422f4c7b86c6190c63d4ca3810202ca64ccbff0b61325623c8c93879a19ca644c41508d92fb623c8bec82fb06d40be4c79890a319628385a88d4310143504c59847a316262fcbff0b51316619d85b118ce0c42623c6570cd930ce06981c09803177c24c4bf9882211fc5f6c3cd08b52f461e8845a8bdb0384081405180a217b41564bc7847a0c52058c0c701611a061bd839e87c716641f145958b2a1a025d5c59b18f12e662cb8bf896af16646004b3f80823162157c2af16ad2b2e2538b3e87af005c1eb4661894a198251fc3cd17a105462cd8150837305540dc41c58b420712515c22b17d912e625384b8944f159462f46a786be2f1a350c50f1731196625286588d3f168451f469d82da28aa34dc5a319451a660b58a268d27166c5d5469180763252347c4a519311a361188c888cff165c56546738b32319232dc1230615192e2cf8c328987165c62343118b360c42076c02d01d9078e25284c283c300bc0f041df805e078a07dc02f03bd023e015808e81f300ec07d40f1807603e204ec02d01e100e601c809c813f00e404f4201807a0802079c02d01e503be01680ee872700fc1c94391807e0e422e0c5970b81) (q (ReplayFast.packedGroup 6 0x1ee42de4ea9866e325a753c23b1be5028603380a119693a966bc810a9d4718946344ea18c860c526c1c23f1b052f1633f8bc518313a7e71281529aa30d8428a823d1aa13a76712814a9d372e745e48d8e8d17129434545ab867208ec28485aa9d331ab467e4e57847a0c4a700ce4f0486168462982b11cce0f6c72b82791c02024c15080cf09ab2f5c26a8bf49ccf0ac47334e9789fa0f641ed8de9004d3a567188e6b0a4d176617285548b9f00d417742c78a8e173a162c0a9054903ee16382c50bb2184407d4e7f8196359a420c1450c591ee628a88408f6b1ee466f87b496732f145e8463d8c7a1adc6c748418a26210220fc2250575107622284430a96153c20f841d008e39fa56ac2c110a1297e59c8ad502d2297a5d5c13517553a2e745832e9ce30dbc0a28e709d270c7c27f44d589aa149273fce7f09fd23f628388fc9cf3389473c4e9182ea2892747cca51a1915ce2b9893a897f00dc01a84be87c3193c1f04e8d89ea1552745c24306ad30961658c249d13388c2aa47b3826e04c43d9432b865e0cac16483569d0f057451a4e8584920dac1954e83859218b2265c56d09953a062a38590899f011402384ce8c3313f413b4201840218643024de780ca379a58bc023004a2c5a73fc24b048e009a628c3d518a139f620d85548d17143c3454e7b80f6054a73cc0e902a51fd609a87f49ccf08fc7334b05811a142c12d4abd80d6019415d4a47957a2c140ae8a469cef2b0c526816916452c7611882ba95d305d40bb8b2286fb0df41ee4a8995da061c5444a85963a2a145744e7584860b241a2832c99b70d1466d4e739b561a941964e71865e13f42e7854508e939be2b78444943705ac0b78a1a9cdb37dc0494def9bde01ec13d4e6b819a025a734c4d71cbb15b42664ae186d6397248fcae1123e05b40b88a149ccf09e46bb8d0e9ccb010c02081ae9cc736ac352832e9b6f12fc6db81f0947f0ac4609462d84920dac19744f3879a13cc3168c6f0cda28fa662cc190822331435a4e61985a117a72fc07b012939761248bee9cb7028c1ff4daf828a36ba612c553059a309423a447188de11c421183db004d396621083d908d92ffe1e6847f17fe337a72bc24304e939567268d709ca7140c25181dd04720cf4345861b1759390635184ed1c810a2e14580f69ca309543128d149c9f0f545f04e4d803a00840a64cad879a11fc6564e47803a09046f74a3d811a0cf451e4d99812a01f46cc4ccf999e3052722cd7f18ce1a4a1f1c3cd07c503be08d80ee97fb168c5fe4c39808e30e25abc3cd16ad37ce2b18e4680eb055c03a4d6d822235b26c4c5131b1106e601681b8992f0b0c7224c858086321205dc0bb192d0eae05d8df287270eac1c94d3f842634fa6b5c1171ad51eae23d87aa9a770cfc69d4e33824a38ca725c3470b7138060618e009beb0efc6fa44c984521322513c50f144d34f61158d3c8cb3157c32c4691821e1a42347c55f0d1d020e06380829377030c4dd4ccd876633325fbc3b317ed2f9e01a8be69c9302a41534e4786be190c6014e4584760d7c1864a85830e2a12711c2cd1c45390e1588d109c3315ac70c4e4197920c3271fc13508bd38f61a585b69c77175c6934e3998ee0c4a71bcbc5182938d627284e91aa119ee118867a9c6710fc0834e31819e025a717cbbb03e5315606380af01063152716c0cd1c2532f60638cbc8c53033c6aa460f8c52183a715c56f089138a60698a5a9c4f03240574bcd84662f32712c089010e13fa711c2cb004d388601281f29c3f03542064d59839a356270ec0c90819386e0a38026990b04846424e198baa1722671c5a319c5172e1b885ca9c2f15142c745ff876a0e722f8c5f10bfe027c00280f0896b1aac34184b49c2b0ccc1874e1380f62f6a353c23d0d4d35765ce8c688c03036c30040e981d235726e4c06b1b91384613484fe9c1f0edc0384c9780ee37ca077c0ef192e113a706c5791af11326264820a9c172eec0fa4e098196024a4cec23500e1071e06281c68c03043c300899c9c0f089c1854e0589ba148a305c5d50b9906f630581bc9c0703840834e019aa60dac4dd4dff882a11ba1d2c03f074937f6008801900e107460e882d29adf003c00b80709aaf0b8c2aa4c8b9916355a079cd6f01e537ee1be838a9bf315bc2b6839e9bef01f403f84fe9beb12dc1c54dbb844636ea6f9c3e9013d316e0168c5a87270de4260839287ef068c65e430387ee13fa12fc29509fd085e10b830284b30964274825e83bf084c0e581de9be3104c229842c8c031804077408381060a540574bcd81aa2f3234cc699141e05645094def84ea09ec06680928cb708c432d4c9b993622a4441835d0fdd326e64d835f06c61f526ecc8a106be21ea4c8c3630fa124fe16b899113820b7449f4931816e24c2652cdd913c3175c2db49dd8a9e0e1c216499d81b603c2181c2f506050e9e4ee89e1074e27ca10dc21b194a267269fc2dd1a7d37b608f81171295316e62d85fb01dd37ae1758d4e9bd300d4019827a9a9f129c2568d4e9ac701b46b14941877a0e2a49dc3710b9d0b5e6f4894105ae24ea6f4c2d905b6264a10dc21b0432263a4eec3af075627724b8c97102d6056449b4971928205544b84923817a03044914d578bf2355a5f1c01700aa024a4fac9f3092e27da4ddc079015d26ce5f1820a9343) (ReplayFast.packedGroup 6 0x31b414784c707d623345db88e3079a2302323c4a911e6129c47784ad077a150c2a8858d09a2188c34286470bba11cc40c8f1f0a0a0bb44324473894e23bc27a854f194a39d447a87a910ca14046618477090611cc471477389ee154425684ab065a050409e87530e9e009a2f5c06d00de0c2a1d7c4a709560eba1dec4a709561ddc4a08777094e12ac1de83af87660e2a1d6c3ad07620ebc4f743ad875a27da1dec3bd08a312a447943bd93523d3c6a28987074600fc4d48f4f077a086c3bb89db0a4a26d45f2806d17e6260408f8497018211443b985ea93b7129c2558dda936b27cc26089ac931b049c5f94981930213044c64987877a265c0178f4f13d60ec44d4821b0eee26a44d5803d17ca01a41dd89e51ace261c08f84970182320225acf5914010ef62a185510eee12d41de85490952114c61c8d6913523d3c50089b513b627b26b4c587096b32940ed8777070e3d6c6b488f50a02155c25a8cde9ad3153c23b842a93b7130447949a9895212b46de47779eaa1dda49cc58708591dee49c88ea8eef1dec7ab8f4f0a86129c25484ad0a42148c6b4823101aa3cfc1058ddf02561ddc4d488f30982276c3a78e0e93b7276c25889968ef71dec6ef4f5b894e23ba3bdcf4f0b0e1dec1e085208ef704ac7ab8f4f095212b425585870a42148c2db823101aa082c6fe8d6f00a6009c707877b1eb326d426089ec9eaf3d3c5008f558b0e377a7a9cf510c59278e2a7842e933f28044f184b1133d3d4609e814118353b86770883e9e1322a478488f49dc33b844414f4f8b0a27f27a6c8a906b6220a31dc63b02d2055c49b4f4b894e12b479e4939836a1fba19fc551094e0ba4477833f11e918ee31d89389287155c62c42db932a270c16d89429e93087405f82ac9e8f23ac3d487ef091206d424f433f89ee09d4432833f103110f625484ab087a0e7a4d4c98f096226a27a2c507194f12142d7433f867e329a7a1c1dd10313d064cf89c905b6255279fc4a7095a09b479ec22b03e53cee1de842a9e730ad42914b1996322ac40b88a1c963305b458c4e8b879a0f444594c7d878231f258cc17714750ca67458328956f00cc01a8ab7148205a458c4f37867e0d0c3624f3588a6162a799c4e109c601c2798c807011a1e525c4cb8f17120fa45484f2f87aa10026c4c3c91b113cb61e88cc488e339645e58470899713642654e4783d2391a795c41b0ade3a32738cc1b0d3d0b1e1638e709c1f011c7074d138582344a66bc3cd19ad3ca619c823b06c23c9e28a834e974b0d8c0988ba49b2f365c3514ba586762e921f9c3d11dba311c1f94f2582d2292275fc1831515118e2088ebf08c60c5435a8f2389da3052157c2af081930262b28c089d13168427a83db1d113a362d08e8d08e93c8609a8ce4985f128c2808c2f05193c0e35185ae8c7318e41894bb39e061a8a1a7c34f1e4214c45d94f21982a14ac1a74c978672325a6c7c5631b1d3c7e11781f29e3b0b3c126832e9e3737dc0484ebd950e2c7c0c38aea98332e7462684111d7a3062604c50f18113c661ec83848cef10442b086769e2f122c2838cc29e2b01ec0134e7d8b4239f2720c1dd17592f1e29e853506c2190c5e34cc99c6a332472082549e2706ac04081ae9e2300d41764f0f836a1e7a315c33b0c553c360e782509e1709946dc4f0986761ea270fc5211c3e148a782c3611e093c1e61f88789e0b0d9c4374f03973a30fa66acc4d19a93c065c2818b151d3bfe28a85bc98070ce46014efd819a35526a4c5c30b8213b46a44efb8ac6300a77cc1451ce93bde28985bc9c6f38dc33f4eeb87a23baa77ac56b09710fee1fd8ef3876e0e7a68fc081029533fe2b7859098bf141c23c85350a56317c5f64cc788f231c660b8d1f0b8230b429a8bec897313747028b4509721484638858c983b19e460e8cff0b8630b429584e5198d3bc6283848b0b5d26761e1899c9ddf2a440c38af696af12045ab4eed89023312775c51319893b661ea8ed896af142c0468b56980b3a546024dc18ad63702774c47b19bd19be20182a90a4d185e0eb82d28c07104c3374291844a074c14882068017180c30b800a9dcf09c47164ee58aaa03a423381529dc70424081856f1af1392e2468e4a9dc307fc4794edf8b323254208853e85bf16c419f81dd05be1aa276ec41117a13ade09a8dc588fa3712629c5a318a52ba60b48ae8984316846104d178ac23ada282c5051a2d268e4d18b37155a05dc51b469787821032277c66b0ce21a5c63784ef06253b6e19a878a883f0a5c20f4ed98152100206fcc6f062501de03b80de956b0b0c55a44498aea112231ecc910c793b5e15885249dab134420185249da709041034ed186f60e2a231cbb1184e118a767c4d11b99037e0c680de9d9b02a40d34e15882a2eda6cdc4051b35344e09a8e1488c7344c2314ecb9bee350a764c38b085d3b1e35a8bb11d513a3e2ce8e8e9d8b0dcc0d64b3996723ada761c7a7026a2382760c23f05620a7a75fcc6f0d7a19046168411182a3af627584629bff12346ff4ebb891a35f275ccc9718de1af463a44498732112275bc5131829300e161835f1c6a09546018cc89d6b08fc15046a78a2a1a9a759c24304f13ac612182ba9d5f0cec3d04cc99c6a333a601c6a309da2f24601462b8262332204dcca301350b7e31582de9d5b0b440a383289d57)))) (q (q (ReplayFast.packedGroup 6 0x3184057829b0d36012405580731276263c4cb899500de1304452835f10fd02ae25484ab0bfd01ce024807901ba02ac4a78079009e12c402080331836036414c807305ba09fc4e840ab812225c2039c04b01da17ec30981df1361012603980dc801b12b406e84a71a7a147403c80410066306c06c81b707ce0fe40064031834a0a6c055400d8aa2150c2a78e8d01ba0a6402480b5009e00c427b84a7095226c44cd897d12ce27a44fd81cb037a0de425884c107261fe44878649034a00341978139116106f60bf818501560a6c4eb41b780f201040198c1b0a9e154407a80ea81e3080407840dd817e26e2039c51d13f5013e4ef83bd13be129c2558d8b0c7601cc02789f7043226a44d7404f80e618ec0db807301ba086431d89df13b60fac0de89ad092e013a0dec9a90c75013e027804d0422129c25689a9127a247410d8dd103e60b54129816903790376039804f009a084431d89df13b60fac25384ad13ea254c06e8dd103e60b54173825313a605ac19f892b037b322c0de42d7818e0b5a19fc63b00e606de06e84a7095a34f44d489a081bb26a410d407380e6252c1f58ded0c760ebc26389df13b627bc06083ad01ba25e40db833f124906de03983eb13be276c1d68ded129627bc060863b075e131c01685e50bf227dc4f383a50c1a14440b48d6d1ad606dc4b280d902fe32e2039c5110c76277c4ed83ad075e0fac3238073098e047c3a68c80817705a4493407393be276c1d6863b075e12ac25386470e1e0e2c0368069098e0fac08f833f1aee024c00d8073017600b406e85e9089a25d449785f3086610d41d5895702fe041205dc947126e24b41f480bb0bee1854203464793be276c32383ea8e9b00b40158918898f26a4263470f93be276c4f840dd82aa0372323c0b5093e370c49143af875e277a06ec0dd18b518ee2a185908a230fac4ef89db0bdd02ee0c180ba898f00fc01e89aa893f03044984473818a07221dec42907790fae4c583eb13bd11460698bd887d7129c2558d6307150ef62a784a709563cec1c543658a02155c4c2435580ae072219fc4a7095601ec679809285b7010c07082da864f1eac193847d09022402193c7ab0f4d071e243848911f5066e0cd81c685eb06640e142db895a12ac0198f148533089414c8c3085af0a6c1fb42ab8aa23cfc6f5427f80f20242107c35f1055029e46e81dd101d01be1de82db04fe01bc1ac80a7041e0aac41f82d7194a0fac19f83310a4a100c2a185910896129c47a88ef051a1ab42ef8f4685b701bc1ac820f055620fc0538ca5110613dc2a8829f0fde0d744548ca1064d0aae10780a700de0d6441f82ab05af13dc2548bd71a9e0a7a155cca5014e11cc441806f09ee129c25484ad05b60bd41558993134a26cc16b42ab814e0aac652835085b73294053847305560ef41a889c08557083c41f874f03ed083e441806f06b213dc2a8835b06ca1fbc45487530e9e083a053c88300de0d641de84f70aa23c44053835b06ca1fbc4548753041f3d4419740a7907e01bc1ac84f70952029c5eb829f05623d2a053c3bd0aa20bb2037c883041e20fc0538ca500de0ac41de8f3f0aa20bb41ab427f895212b4112820a83ef0aac02284f706d61de415540a788a209fc2a883bd03ee0b6c053886484ff01bc0fb87a908a213dc5a38551077a0b6c15587ef04fe131c18d88eb038606d41aa8968855715447a9427f8a22134413f845100de0cc410783bd0a86129c477828d0b2223ac3d486ad0896149424485df0806127c7a3836b055514466528551077a07dc16d845100de029c1a842db9e221c3a053c3bd0aa2029c17642ab877a129c25489c3136e088408e80bf11e623bc3a68751055509fe65288f4814f13dc5a3854f0aa212a425684ab17ae0a8414f8375014e06940d18d4083ef0b54652806f08a207dc16d827f06ab04bc2a1854f0aa21fbc3d481331d1a238a16dc1f7025e0b54652806f09ee1544197835083ef0b5427b8451194a01bc1de84a903ee09fc14f8bd705b509fe1b5835083ef0b542288ca500de129c256827f03ee01ac0fa864684ff0b541de84f709520a8c1508bd70a2107de27b8451168e329403783bd04fe07dc1aa427f8952040c31d803517ae306c040827e8c770b6c4b5831b1a3d0d566a982d509ee129c25484ad0022006c0568067041607d4565829f12d60c6c1aa41f785aa114403784f7094e12a425680a50c8e2f5c0fb829f04e6329403781c106a20c6c48d863b0f51191e16a8ca500de0ef416d851192d60c6c1a844d38f661fd43bf44c789ee0a7c1f589d888a3083c41f443d9e3e0bb21f5c4a9095a08a4105406f88a20fac03742d790ca3d0c477406f877a1544175806f10c90aae26982aa80df0ef4254806f134a2f5c49f406f877a270417c895f05aa0ef44e08543094e12b416b8de103ea274c03784c1139a10f42c843eb87d63294239c86511ea0d043d443eb877a1544175427f92da255c17c896e841f12a4256827f041e0fac1b98ee1134d0fae13f84a91dc212a447985670a22129c47784ad04fe083c4d383770ee60c6c1988917077a150c32383eb194a39d423988f510ca1aac3548557057e31b464882ff1a02188c263843709a22364342c4530b210fae25488f30ace144425388ef04fe12b410789170a9e206411c85d711ea0a3461786ab17f6) (ReplayFast.packedGroup 6 0x1c2c38683cf079612cc26281fd01f5004e0dc823d06c2018c2ce85d700ba329425f83310a2a098c27f800f078e18fa007c01300c2003c10481b900be0b046a8855f0366140c3ab405f8e0a140c385405d89b22b442658da504c62fa41fa8e1e80a70cc40dc851506960d1c377823d1be61bb201ac361042d00ce25f80dd00a61cc4007805d0dea1ba437f81dd001e1ba437a85a5006600d436183571479017602980dd00ba1bcc37581df051a1a8c5ce8c3f0dd9017606e805d03962ed43518b9d187e1c7a02ec05f00ba01840318f3704721454398859700be01740308063051a30bc3558683040202341ef8ba90d89080614686a3173a30fc355861d0e6208e4283825d03ba1c0206ec053001e12fc10d820101ba1ba2100c0530e6212fc10d85070a2a0a64379872d04720ce4100429980a612fc10d86f10aae16ac14c83430d950a662ab85ab051a1a8c5ce8c3f0e21086e01a8bbf0662003c3a186fb051a1a8c5ce8c3f0e25014e01a821b00a60d145df40538436014c392803719ce1cc4283800f0e86199c37d40538b4a00d401b83310b9e0bc42a9893900a5086e3988507043606e414c8e450e050a6614c83311bd2090c3924299853206e428a821b0e62141c66785610ac61c6401b8df08533155c2ac81ca8437003c10d86fa84ff15846d1421b86ce1c4a10bc23d1e4d08061b0834e81bb1bfc37c86f70aae03720f0c339069d072e25f870a837b0d8434941b9801e1bea0d9c0370d0e03dc3ba41a5857e06da06ec5631805003e00781b881830aa460940118ada13642c5400f802200dc6f880dd0e3a0304218842f0896103c20a871b001e1c642b081b309961c8463181a50d6906ce38c838d087219740d2c715184e2fb2060c0dd001e00dc6f8871908ee337c39180c10e2a1c6c36483cd0822331428687211956175c3768da508062d5a06ec73f001e158c01b8df10b2e069435a86bb184e177c0d981bd0182072c218842f08961cec207803317da1b4c23e849b01ba055c0aa8a16839700dc6f881cb03c21b4c64a86d483c311dc01b8df101ba04bc019813502660784216844b0936055c0aa86990b6628720f0c40f0aa62fb4393862d0dc106f601b81bd0eda10542178c9f085a11dc201844b0eb21b6424d8ba7036a1d7c62886e6837b00dc6f88769184e32543ac41b3894600dc2ab8cdf051a11dc23d8331085e103c2a984150d2a173c15f8708834b06940078c750ada018439284d90e6200543a485d71a52295200ac55718f1004600a86a3173a00dc6f881e1034a017c0088107001e00dc3518b9d006a130c17b8af115ca13642588af4802b07843518b9d002a069602f805d00c2018c5ea800f0ac616f463181a50a261d720d2c00f0ac631d468a85c118c61b941ac872f0492392200ac1e1034a017c00880371be2041c2b684d9002a112c218858b085a175c0de4015806e018c00a8df109960e6c2b684a9040206ca108c4151b2906ce01b8df10d462f24007876303661d8420a80c10d3e10bc3b482bd08ee155c64b82df0e52338c38341b38eaa003c2b186ad0bbe1a8c5ce8c4d08f234542e0849b01ba1b8c1ac81b3025e3b32100c063002a00dc6f884cb07360e3407b81fb0ada12a400785630d52197c100843908221cea100c00f0ac61ab42ef86a91922105434f82bd05fa0da41af86dd176e31440a28403193e1caa0f0c0371be21ab42ef86a3173a3134007871918d21c5c38a871d192a1c6c20a842f085a327c23b844b0806126c3648c51036a1b6a0efc3410d81072e060873a838310b40dec415091d06e625f87428183105401b80c0836f128c647400f801e1d3a060c48d085d003e2b5800f12761b72007c011001e05fc060814b06da182a060c05f00ba05fc0e080c10b4a182c1b686cd0e4a04c419d81b719560d4a0dbc03312b5030639f805f00ba05fc0e080330022003c3a486cd036a0304246873b029a1cc40998a25011a069665586f081831b3402f805d038200440078037085e105439d814d08fa03020c6c507195904e60c68ade81db154c21640dd88ba117c20883cd0ea903666e3845c818300cc05ecaab1d0e2bf205bca13154e055c54e40b5808a010427e82a681570ecc7684073827a0b44316404d9a1e081a025c04f070e278a006c031016a296c006898a80632774027400d801a02f4493400d81ba030402580b5009e129c25680331a7a003424f827f1332010403c8299139e306c4d680d900e612c44f9804d01da25dc05b8031015625244ea85fd05ba061431b81b9042e27142c485ee81db12b42538d3d1332252469f82531c5902de006849f008200cc03c8c1b0a9e1544075404d8182003402784ad01ba129c69e899900e612c44f9849f053226b40e58041006601e460d80d904fe012c05a854309ee154430886130bf602ac4b1804d13aa0a6c28d83f7015e17241968d4c815702dc4e74073818212b406e84a71a7a00344cc849f053226b40e58041006601e460d80d904fe273c025807313aa02ac30886130bf601344b180b785b625c44a482dd01d90136025804d016a0bec2f340ab839601340f082531b7101ce06e800d093e01040198079183602d42a78551053600c41fb80ea801b037405b800d0a3e24d2006c629001901262b182c308c5003603c80dd053212b42538d3d016a150c2a884a9001a)) (q (ReplayFast.packedGroup 6 0x55c0aa8a1c82731bac09c818114d904de3ca877d026e1e7a375caff027229da372c7d110be06d43c546418c821b8e2eb8e3c8c831e842eb86e30dca0af43c189e104760cc4170830d0c8230b45968c730f321ba63ce8c950f3d1b9e3cc84790f3d1b9616487950dca151c373878d06b624ec3c446e78f1a0d7c3d446e58dc61df41ae878c8dc70b243ca415382a63c6401346e1882232cc76e46dd8ae2192a2dfc5d50b7d0fc61c78a271daa0fc216ec12701a60b7236dc799090a1e820f0c23b03c11b665e48b9d05860d7c6c746d58a123ca2007c041001d0e56209839503ae155225bc1cf03e1027e25b8e211be9000601d85f1013e00042ed40ef886a036c0774139830604e2369c135062631dc33f46cd953e2bec0b48a288417075410546cb86b61e4a364c4d30fb91b160ad815515a51b0e70b842c8d83158c2af856111151afe0ae815715511aa606380708d4b3c4c0a9469b8d36297450c816114591a6e34d8b1302ee2a8a34dc15d02ca2b4a128c1d704a2006c169469582463b8a187c13506663984187469382ea05bc556463f9be202ac12e461f8c3e28cc58f81751551187e31f816b0c3d1a365c98b8e8cfb0d9c3c4467b949e2b140b48b24837306e41b1867a8c0715bc3014053866e014a33dc89506ba22ba333c667115e22541ad884c8ccf199c416836710e1199e1b0835f105119862b182fc801704d4005402380460094169465d9ade37f40a9465595b6061c53940538476142c029429d853a2d3c27f46498ab20cd477d4647866600da322c469029918fe7928abe8c6f120c33b4635859607ca2f2c3d90bc90c2e032830a8c3f2aa40b78a14846b08bc11a82ec8b87102c15a85268b53141c6c38c948a6f0e34265452b847e3b4a1d2c32d1ae2154416885aa842b11f471f420f866a0e92078c505104100e6782820f1049002e66881b6800f06dc2e085c3185a3482002c215001617cc01c8005000e03c2261c3611a55116e1e6848108b506de0db86bb0d5a11ec68e4315876a0fe470e41b78d76170c18a81b70d76144c2e084c30ac218d218ac1b70d7630dc261889686230b0c09a8314836f06dc6ea430f826a0c3a0dbc52b062216cc0db84b98ada16a20dbc52b062216cc19884770d7630dc30f8597117a1e9429b8e3b1a52205443084b90aba15bc60a88d510fe13b42088c95057e2c1433581b70552381447644b98d7630dc3a3861f0c6e305427684b91c8223b229bc6bb186e229429b830e8c6f158c43f45a989b22b446d284cf0b1a162c1e0812b01b90c464f0852a861f1aec320830f0a7a0c42295c4770d761ab431b863f0c8a31242e085c30a5613942d486348c8b1aec692463f8d76130a31dc56d099613641c6858b0873112c21c46378d76130c35d85c308ee1aec35684e50c6e346c2e046378d7630dc44b4635911a2d0444342338ada1364568823314a914de45281350f490c4606c83110a6e3c8a266c40b1bc508ce1198225099918be64a81351c71189e0978e148c2b13742904613879a3312308c4dd1a0507ae0f58d848c1b01ec0a545ff944e303463445fd8a1a0e3c33043cf86ce0f3a2fdc61d04b117de12183451cea07bc6f745f591320cd442b41c7864e071c486400f801e31f20fbc00f03ed17be0078f508bd3003c79945e7801e39c22f2c00f1d11173e0078e0e8b93003c7314471801e11c225cc00f097116fe0078ef48b57003c31a4511801e39ca281c00f17951076007841c89e7003c6d644c7801e3092262c00f1b5d12fe0078c848967003c71144b1801e19ea24fc00f1b55126e007875a88c7003c620444d801e1a921cac00f0729103e0078bfc880f003c60f43f7801e1a321f6c00f18790fae0078c22838b003c0e24027801e009a038c00f00e10f7e2d185a1029d0d2e28a834a879f07fc1e542ad8226189c15643cb9812303468b420d841a33d41148592877b153c2a2854b1d490cfe19f8d588697158471b42df8ab20b7a043c0870695071e23e81c6876714545e3428d81920a320e5c2c903950b1e1b782c6875f15d46cf43ad875a1fb21d5c3ab16750eb63ec83390f890eae5c3818b15210a6614c834306821ffa1d2c5dd17620b046bf84e906190e4e5d98c648723104c229842a8717011c021841b1c550de60c5818914d90db62488b32869f325462386a08697003c1268e1a867f003c5eb856d09b2373425c8be685f70d4c1ab831d05d90b76007899c853334ec3c540098bea191404f800907210a361fc80ac84bb104c2b78c9c83c7078c10dc65507d9085e054836b197d08262bd80e88403080448a84870f810806242848b0f7507f62b78f3483bf2b240b48a5283970d1417441b98fee1f5c1af87da8367068465d40fb801e01c433d82330b19037600780d5179a19ec2c6406389ba12ea030c36f0c15017e1ad8e44801f3864007874e80bb07fc60440538b3213ca019c361047a2eaa007c0330e92003c014c33113c1003e2eb800f0372145402980290e05014e25f8743001e0774366862f156d00de1608d50805327841a387251d4e1c4a007c00f006627843a4400f8066003c3a4401388d2054a007c6f106921c94031859d0de2175c02e8053097e0cc4009852309a200dc00780290ac2157c6f88766805306e41b08515047a18fc2df867d005234ac6a886b90a620b0463687050d7e) (q (ReplayFast.packedGroup 6 0x2bfc0c78ade896f36ec25b8e48911315042c845778aee1552360c6c10b81221e6fb8db8908713fc6fb8f0c8dcf16f463185130a2a210a0e9c22703a516e66c58ddb0a4900ae6f2802a87cb15842b1888880a301441f244878dce121c23e88b6805716e4015484d86662162249cb2f1706124c5c2481b86be1e323eec8e90f420d0442f41e983d2018a3d7c7850a12078428988f709161eba3c2c81b09161e123b9c48b11711d2618487728d9f0a643d38817067a218a19cc3390e92201c1a188a686731e543c183390f4d17d62f4858a81f301b407c44958482009a1f2cc4317210e967658cfa86db122424388be805700ac12bc41508550146028836d166901462498495171500ae1938b7b0056014410fc8e910220d0c3d040518056014446d88eb11d222e461588c680a30f94121802b0b4613fc2d18243074a014472a8407085501462d18243074a04bc09e83ed1c8e236c47488b917fe2392015c32716f60c9c1f285a317222cdc5cb811f092e2e3428f851916be2e5410f83b100563b2c52e402b8056095c0b786cf00a111e66148c9887cb0f9423c88a68b4f30b40db447987ca11e45bd88e111ae3c2476185a688f321341f284788b4f321c024888087cb21343ee85f5113a227c1f285a911310f96454889f113a32642ac88530aae228c208856119aa19342d386870c220e1c44c83cd1e620f922fac7dd16f60cec3d4833b0f3e1f742fa833b0f3a0cec19c86770aae1e0c43ac6110f4517d619a85f518e20d7c427484d909a234446d882d082223ac2b088e919aa1a8c69188b8909b228475788e8905b1c343d0482591d2228419a885e8ff329dc0c98ade8fef032434b47f595ae29840b48b3a83cb0b2c0f2470d91b6120c47441bb8e1a29d205fcf49017e06ea392cacd161e057452b415782ae2ab451b815d15fd1bd637a872505020a1450347258e4a282237ac6f502ba1fd4140828514dd1fd6538828316051bd637a8abb0506299a0abc7f51546055c50c47f582d2055451647dd88f6121445b47d7847618e23e9c4f509362e7a07dc0fb001e149a3e7c7410f65060e547818316250ad615982b500e11eee1a987b3856e0ae4038477f88f616b23bcc1af063606a23bbc5970abe330463147758a0e00d23b9c30700e11db61af88748b5b30a45dc85ac8ed313a466147679bb223aa3b1c7d313221f3a07dc04101f51bc65c488c685270a4c27f46eb9c5206ba348cb3715e6061c5474655951a0a041428a7c8c0b00e47a686f0821f043c32a86ea80131a440048604867f3bbc59d413995122c92087c12f0271004e0448012808b011419f409d821e027204fc22f013d03761e080dc83c7143c0f14275929a09d44c447619e022cda3afc6e70f411d762d18d0a8eb7287c0bb8a928bdf168c18e85ef0aa91d0e502817714c51c961418a448d8b13f40ec83ec8c1f09cc5ee806703e50fee25584a909ea0fea0ddc60f037509d60b6815512f505ce13a86c502e62aac0ac8aa082e705cc0b38a9a8d8b09d43a1816b0e4909d613a8aa702e62b0a13ac7431646055458441d183a209d457f8161155909d6362816d154507465898ad302aa2cda0b2c1d105a6075c13a415b901220344088c95101d02f605e815b02ca28940bb8a9a82cb05940b08a1083f318d40fc472d8e5a2cda3accb3b162a060457b4757891e1d5620a84748ea30d4c1a8827305d91cee58c8a5e853b0a7459f41df83be2ca2376cb2b0dda1cec552474f82de05ac50e474d9af606a23a4c3370676205a23cc479117d0d3e1a788988e8705e40b9816115f1074e0e982068e7f05540b58b0c8d3b09ac27f415b8d3a02f40ad8171141d1cee0b48a2e81630a6c0584327838e0c9a398c2711cd5058e2aa858d05c2295207dc0c701f502f60b180bc8e5f0cac1a9472d96260604579417382da05cc0ad8a9c820f006c083400582260012083c10703511c7e5eb820b05d91c4e38f87128e1b1c34534472b8f3e11ec3d046358c6a0baa379c2eb059a1bca31ac63505e11ca618d83528e4f09040e2472582be2bf2391c2eb05e21544708400585f2001234cc2cb05d9058e34e8aa102ae285a05bc699016e058c7488a9a8e431df43ec833b0fd91c7e50d8a5102d22b1a38ec22b0d510e761998341114d0c9e193879e838f071c244839c8e37105472c8ec88e2f099427f44f789ee09e238ac71b0e2a1c5c508817b15551c6e38d816f02d605cc50b471b9cee1c660b6817114251c5e0bc8ae914691c565188ae9154d1c4e5938aaf02ea28e2388c3b707411c3e13384fe8e1b05a40b68a0a8e17380c0d7447988f223821f0c3e10d551c260928e02807f382c6ad803e8e0f12ac58b43d3831e2be21cfcbbb17e900f61ff83d3073d00ee01d803c8e0b06040c48b10807f12b42aa403d807e00f45734225808a08940384703937e26f42aa46a980821aa20f2c1e505d91c060f982ec81870104061807088ff1f641af87ee877f08ac11882ec873b22e423f88da860b0efc1bd80ab09ae0e72079c21d01e50466404880f0b522032079c11901e60c1237fc20b17ae0bba217cccd07360e0421746fb830e2a6237cc18714451bde70681048deb0a041428a64820f049408346f38b22115c22981068de300e441f46ef8b06149234cc0b702de1a620b1c15f02c6284205bccaf016d001614180048ddb) (ReplayFast.packedGroup 6 0x2eec1c684d10d1d01261128771122a242401e889306be01240498205122630dc35c86b50cae31b45d88ea9103e08fc1e58e15120230821e5c2b1122a1434484890507e20f2c04c81fb1d69024e44982c3122a158442580931aa1089611288ea840b03dc26582050a010bde2d080f7099613642b682050b221c1c17b85eb07350e960fd8c08844b1304212822506b20cec214843b0a6238d474d86a30b5e0c9c19d8359044a14c471a8e9b0d4616bc24584770bfa35f41d2442986b20cec21444c1884a00f41f283590bdd10963b385f309ea109419d843b0aae1304309861106a6123c1938b6e8c27244448585e3186d13061f2833b087614c471a85fd0c22018c26e868706a62f5c3408b7316a23b645b487af098216bc44886d90d4517f62ab88e48be700f43b383e50bdf0cec07b84d90ada07ec2c8830110f60b0c31e86608a03105417b8ccd08590bde76c839705ed13d61f2833b0ece10a62148efb15aa332221dcefb10f510a62ac885e884b0cec1f28667084a0cec214843b1052212477d850d0aae3a9c42386110ff910ee19d80351aa2141c1618884885303dc6ac8063106e00d46a88501111d109621282c105862142212cd511992156441143a591f223fc47b88850bfe0d7c2688d030f5d0bde2818bb68573174c2e641cb83961bb215bc2491d610a6e276863884e70ac429342258ac2157c48341cb817a16cc05b41078a8e35ea063c3491a65030e46d88d1117202fe2408612812723a419d88a0807b38643d08107017e00f44f0873102ae041c6ea84250bae115422b8093017e00f406380c30a8618c406e83fa818727840e585d70b3a09cc2a3857d0a420354112829b0cba1aa4061429b80b208ac1df834d027a0c7c36284fe818f278439885d7018e09cc05dc98b0176253a139c9e10b3a1d7473c410788aa115c13980bf007a1f3c083815684e7024c05f803d1dfa123c4d141cb856e0ae40e587b283db1b3435f8a3302aa28520b2c35106a60b2c0f382ec812702fc01e81b9012605943d0409388aa115c70a80930af2031e2be8e1e81271d541ed84f51c2a1684049874d018e0a6c05741b98bae31ca0b2c145017e23ec22a8457007a05940a2812f017e115c22a847708521a1c3a088e91142239415a81b90aae20dc3338c5882cb1d0447488a10f760cec2f941638a9e150c45641538b6603d6349867a817f1e840a980bf1bfe00f422581571aee06a407a88d111d6236c45c8561082210ec22d41538f4200f405f8153091e07420a9c4570b4238543aa84f511461fdc0d48d7b0af2054a05fc7a108aa115c01e844b017e175c4f08c7315a2058c26884e302ca1acc2f481cb8cba0c6c732416591a223ac46d88e70bfa231a0b1c5d70a4503ee1b981ae81871c243bc40bf818602fc10f8b7d017e030c17b40bf818600f40bf825301f6123c05f85890a4502fe41680bf166e04745b140fb81f6030c4ff890102c632241d2852682c724040a280c313fe04bc23b842908d21a1c68688e911ca1d9c41b88a10372250a07dc0c302c603ec01e81650b1213744d1833104e6357c3a881cb11a2236c47488b911ca217c2ad8bf882cb14a431489a282c7123c07dc03d120227fc0a283510e12184422a871b08d234341b981af01f6054e2be852281f710544ff845508ae058c27180fa818700f42bc80c302a6087c72f867a82a71ca41a98e650bde109438487791a5a268a061c03d02a6030c247871500f6350c37740c382a6160c01e80c30e2a18a429240c38af2240434f813f028a16840a984570b06161c22a803d08d234340b286f305e20dcc33381ed035e030c30f415382a61bac09783450e1a234447588db11d2217c2b08ba28dd7054c2c3803d0dd6268c6af87508dd7054c198831588ee1cea0a9c5790b06115401e85a1028a1054480869f06a20b2c30887090e3611a4686852506e61bac732831502a51cee46888eb11b622843b3815085ef115c01e835305ee109447e873a85ef0c6c732813d0bde160471982f682c716341838162920318c424d48fd9a5a380c3bc41079a5a041c6dc40bf96be2d8c05f8b368d271a4c51b816b143123ee066807e91db2ca439f8ac8835b1c2c0d642f996c20be4577443b996210ea049ce65082a22b42d08d7b035501fe6aa809300fe1d52458c5870b1238a46d4852888c7154c23148ad8aa2126c74648a38dde149a01ece2900790be617c8b54800b2a2c5b08b5b15de2d5405c80048e230a141448b4a8de3123c19387dd16f500f66d48a5b018a00f4451852909b21c4437848a39b521bba17bcaf716ca2e1c17b887a8bfb10442fe489785d622562a3858c82a7050c09f84710852054a382cb07157e0574524418f831e1c14597446388c60cba446c8bf11c2325446b41f1845a07c2346c8d7113a0cd442d422f8d1a2cea0fcc22f03f11c660e78f3c87fb151428e858a807b00f438c8524807b0ff429284d90079063e382818e822b045408d8a969117222c0c28ebe91172c440c58a728e0b222c3828ada911706140c08aee8e4f16841ea872709fd1bee37d8a6a8df328dc37c8a0c8fb72a2c5778187165d1f5e26382ea8e330ee41ff45f396f61c6459245f18ab21f5a2edc613120106e628088fc8093243448488ad112604d40244003837222bc3ed836910e100062f880010bb617cc0018d46831f))))) (q (q (q (ReplayFast.packedGroup 6 0x8e42f985150ac2305435c8c6d10e6188c0ff84d10d122e620edc41113c20cc42eb8c950cda30b430e81b706ce2014285808d16ae08e4337825a82a3278401a8039069a175c74a83310972217445b880f11be02340a881db106a085c6dd8a4083b708e45d6861b173a30dc1b3887882a3076c03180a68073278419884870ac238ec08c822502a2226464a8c2d007206da13fc27f062a20aa13fc5610a2a2f0405f8898844b227c2608834823332942ce85d7167a39b40548e8f0562089475a40df80520c4c01a827f064e1b3c19e829b0d9e0c9c08c888d114e205c3388ec30582037a08cc5610ab2046464c8509113e1184684429b8d9e0d5c193848f08b60a6c42e85a910ad116e193848f11c222fc4468817011a30b452681b706b2366214dc5610ab2046464c8509116e342404683591b32293213fc029062600d413f829b08770e74429833b10c50a6e0148327067a0a6c47088a7062b0b0418a429b8ac233f42ac86a319322e7444f85c10a020d640548c6a84ff00d451f827f05360d0442e88570876208213fc035064e09fc19ec85d10ae16a4431427f947e00d413f429b91c2223429985a684ff09fc47088bf087620f213fc5db08ba17ba01ac5a107aa100413f80350bae278442d816309fe12e446a855f05360f542d0833d1a1a22743238832806b09fc1ea84010b4238540978145093600d2029c52d00a500d646b885b116a227434685590a0e0b0401a8639106608ec686880c84ff3aec13f429b869a051424f427f87aa10042668e15025e051424d8d5506a2116c19c8a4f04fe202442b88bf1132142416085f084ff0ce4798808d102e1ffc283855905820a6c13f445b8ac20f542d08c211a1a08dc22d88571132191c417445b88b6214c431882106761dd222dc561073a116c45386471079116e2838f170ab21a8c13f8bc90a2a3394415433d848605146ca83490aa60cb2189c313094600a443288d91032238c19e85d7118210445ab8c95080619b4290868309a2137428288ee867b2064432833d08b623d2189c02909463aec40c8865067a1d4c1ab88f5098a122445485b1058208ec3518bc90c4e0c4a251c02904a6128c29f88a910ca236419982c10bae12e447983a5094a3aec47188c10c5e3b7c11e855b09de20fa29fc4a30a7d10060208047080114fe0148f0911ea22a443288d909120b0429f88e3026a37745e98c2d06261ab43b4453f91522194160875311ea3c2403785a107aa30846868245107e1c9c0978e5718de1abc78b88c0894738ec251853b8a7623d2251c21111ea219446c88e308b715645fc88c0857f20142b185990ffe20344048813057e1044251855b0a7e116a2f9c8c106ce21ca2edc4830ab233f431b85da8bdf17bc61f88348bdf3c1c41345db8d462e742b4c877187e20ca29cc8830ad214e229dc34110c914e643281a511dd14ce41e8367110114b61a08343100113d61a0885a88bb1ad42ee845d1de2219a22ecf17116d03062cc850f01810cde46b88cb082231a41e88513066d109647a88d711960f442898eed117d030e2418425119a219406188d8884b117442c8425118513160a2844d09890cde27a8cc480a721ac19e881c80930f3402983370091140642e8647106913d635a81670cd1037e11d80de809314b402444db9af6151421642038406136c72e434b86c204d41a544f38e92163a1f9c1231af50e962b0856511e50e1641a887911be07fc1c28ab481830e3c252841117a20fcc060866d013208dc63683a5054d13be40c88ef09ba3732230c35f10f1012629c85330a760124230415180720542260c64717822172245c881079e23c222ec4830b5910a677d887687cb0ac46358ec11a1a35dc5eb86188797174c63940299c3200a2061c41101862f4210fc2550d46313409a848308be1174278853d0c7106362a3858e805300a43d040c3985a3a62014c02911d503061e88c071db900f62ac818c8053030401480c3007a0d1c5708428807b00a406080c3007a0b24193848f0796087c214862d025e23a446888db117230643518d228797336c73a834506b20dac097819900561d943b5834b0df9030e0a28e751c96051410f8e1511d2234445c88c709163a8c69140c180520f941e5842910be234440880c311b622e42b08411067a13b4289848119aa231c30d80c087970f2c014834909820dac73344c187ca10a221dc515017d10a641b8515018502d60fb807306d602d462943e5805210ec1e5c3cb00520f941ab86f087cb0f941ab81451d0a1f7470a84290d6a177426088e90ee634da1e5c4f300521f74193850109de2424425890d0ac214541e544ef89ea13bc35145018486168c0fb836b0562343451f8c6b1d8202146bb837d04ee1a1c5fa44ef89de2342214c7b908523052279c0290fba13cc3b988e889e714c427983e50a0114c60a285a303ee01cc1b58d0d016b3c7405a45019d561ad42ee88e909eb348c67e886889e70514727854f176d13be2b08b9d0b7a1454422841119a9130640f88030f0a33f2060c0c1160902d61ed83d9016910ee0a28dfe816b02d4013442986b20fc2212c4830ab219da1f8c1451b6213ca1e5cc570bb50e166468c08862b04d436984ed178901262cd84ee8053012401480490bae31cc02483151ba908960228618840b0f440f1404980922282049c389070a) (ReplayFast.packedGroup 6 0xb1c0fe425d9be20c1412e42f7959e05a459742c781fe372a15fcabf160e05845b742af84863362152c2a50c090aa6019816f16590a8e314817483bf1cfc0af8b0082eb077c3a78a3b02ea2ac214dc15915490a2632a8b5d169a0a2454142878d2e10341dd842c850b0334736425b8ade1a120b8cad302ea29720b6c17102da280a0b7c16f072200ca0b7c25b00660a1c234816f08021f4c0a185a10ade114c1ca84fe82df0a1c12d813f028a00cc2b7838b0fa605bc142869e850f096c0198603008604045d08f2b02de1134142cdbf01ed09fe24b8b1e84b7175c24742399ac238240188df6842f0a0410b423796a22d641418a86844b08945bc423394862ae40b48b1a843f181c221402f8b463a4a016c02d005e2aca0eec21f15b905566078d58823f0774590411b963e2c1c0aa8abe822f045c553811b1641045e08f81171581087e54a81691441085e1428a7883ef181438241dd958205a4525416f9be22fdc12e415b88862b8c22283b91b0104665bc843515d9037e5a48a7e81872c2c562815d149d0306033830a816b03e4641405380aa0d5201ccabd17e500de1b98b86806b051405a4033805200d401988c3007200dc2e98053058e0dbc69388cf0dba192c406847d11aa151c28788b5080a142c0468c5d07c6193411b8c4d042e0cba029c0350066230c42d8039006e174c2ce8c730b6e233c1a68053194a20cc2e58571018100de0198039006a230c46c89e101b2175c19888d5006e349c45a880d0abe165c289885b0792101462e850b011a19343288b9d0ca61a2c3108c1507de08dc1438359013220cc15182a9054e09646dd81dd00c6234a01bc0d911aa157c4f083310bae216c44e834d006e20cc1588dcd0a4e138415740539a4e16dc44e83310582087a019c02901be00e4019811900a62174061866d18da15ac2e885cb10420364430805d109d0466019802901be00e402980610ad617442e5860b13c203641ac833102b6030c3388c6f1a260464452415b870a227a060c37107c9014e0b780338052037c01988650a2608cc0fb885c8067056c01c8033069a2782019c0df006a00e4014815b0466030424389e10bae0cc406c803300a63b3c2ff4119869e227a019cca50ac2167445e88df114a0f242088b3900660d641f2883a81b3175c25c40c19152238c2cd82c1066611f420880c3026a19ac33880d918de0d647908e5709d220fc08c80c111e5046608c853882b7037c0148039037208e471d8c690d721ad43278c270186056c62e88b6847306e447188c1018619b43278c5d1c7620620b7c3cb0071037e06f803510b200a401c856b0ba2172c41883cb118a22cc64a867118de018444d884d02dd037e01a8233118a10444668561005200e42eb88b3192a19ac616865f0d7618ec06f4233807231cc2eb8038844b2ddc24b8b24843f04d475b8c771cad05be11e8f208073386401c885b0072218c01a802900721224432885910ae31a428386b90d6a1aec32785dd0bbe2f0c691816f0939085e0978dc483ef11f47964151880a362208cc4d719a639a4666839f0979030e23e8edc807300d4014803906da054406180df0d721ad432b85dd19fa232c47886a1117d037e6318c691191030e0a888cd11ea23cc67e86ab0cae1a84460403981be0e7401480c306da00e2061c8d911ae22742ac8428807300d406f80290072030c465851318d21ae445f865703ed030e2b08cfd0d462e7463485c10eda226a01cc035018600e406f802911ea156408c41f78a6e366a08cc415006a23342b684cf1182332c22582f681bf00a41b6803906d6092401a80df018704640fb88cf11ae13d406141f783ee232c77588e083ef156467e86770d46357446241198232238a06fc1450a620caa01cc02906da00e406f815083b723341c788f282a3236446b88d51b2e33f208cc53b018623d206fc03500520db41d2811901be33f435586a318da2e7437388cd110620fc02e88f28233046436086b50bba33f4465848b1079046646688f511e633f41c78118807300e41a8839d01e30dcc3028b70807300e407841198d561a8c32b8b9d1a4a233441f85171b362302078c8d911ae34d42b440df8a6623d201cc0350052132c06f803901e214ec1a0833681e300d406184248073238c01c88e081bf011c2b684a9028a113434f40359c3200d2029c05310ba214c1a5882080a7014c41a882b066609fa029c5610a2a191c44c80bf113d00e62b08cfd0ab21a8c64c8b9d1dfe20d201ac3130b2e00a401a803901be014c2eb89e1090e233c42d88b5101a1ce41198331069a0f3404688d50a1a03c441981f706d601cc609821718a60fb41548dbb1e3a018c09788d308be07742fd866c81e3023428583cd0472394c1f188d308061852029c0df006a014c193848f11ae233c42d88b5101a0d5c2ac8c710a0e02341ac821f149a366444e40df806a037c4f08e3b0232233c45a8331113a20cc1e68135076600ca06fc03511ae233c42d88b509ea15642838c5f18ae087c28a889d147e20ca01cc029062600d42cb856101be175c4f08487066200e41a681510822076c07881f71826085c62982a91b760f1c03186730cda19ac15f861d044a22ec43981a510ad089658284ed017d03c620887fb105e2d5c64a84030cda148434184d109ba03c441c41db8bae12e40ed8809117a)) (q (ReplayFast.packedGroup 6 0x9a021c01700e101065c1849717010066137848e802f014c02b8019002e016c0638041029a1d0473283590e7a331c39940418086011c0208f2e8087010c1c58059018e011c26587350e661ce40a887468087016c02a807f0da2006400b817f0296010402186f9022603d40b4831b1b65031e70c875280b70104021805b02d9016601487e680af1d2c00c80c7002e01640a5805500ae06fc020804302db043c36f40598372016202dc043008206a202cc04100aa015c02c80c700b6197402180530351031e36880c70066054e1a389e0818f2f8c114805700aa06fc06386df0da20104021815302d9031e0638c730e89031e11480570da201540df8017018e2f6c0e5422980ae1b4402a81bf002e27842eb8d2706362f6c37640a59a320f1461a82290aea133c2098449024a01c421f83ff1cb602941d7443f882611240928d190aea133c1e28c350452102c038443b8d4a06aa19dc86f06761e3210ac43b0f4e10ec10a843b0f150e46017839083032bb40c08b24884b109421f8cf680931204024443788d2123a0cdc12103350656070819519d110d60748e7a842b0cd43ca40019a8638c4000876e826b00cc3c5400b826a002c0db85350a7a30b410a84f109d63a82188c35f0ac606dc616821509e213ac321831088533b6c3d341bb819a06ea1b0c3610d950d7623f836906ba22a2212c2c717e10b1665c8e80845715bc1a64199896e36ec11582c48167066473a408599ba021405944019c6a1b6478142db8ade0b6a1fdc0330f110fce12284948257134c3cb812b11550fbe05b877c87db119c11043e9871e1b821f2c51500610f8e0c682ea87af118444f43d384e60aac5a78c6a810b021411641df83be3a52151c2a3031102060408e26823304645ba43cb856e08b214dc79b0f3a0f3c3d2400180020a6a0efc00103bd041e0008106830b00040c2402f800200ba142c00105090ee6000869c876700041f943a78002136a1d2c0011d490e8e0008886873f00042bb439d80021c5a1cac0011b69091e00082468723000474e429380020a4a14ec00105390e260008b30870b00043874371800239e21b7c0010bb10db600086f686d7000474f436780023b2a104c00104110d560008e6c869f000478d434d800239f21a5c0011dc50d060008ee4867b00042d5433780023802199c00118a50cbe0008e24862b000461043138002393a185c00118a90c0e0008ce285ef00046fb42f380020c0a12fc00104bd03a600080e885d300046ab42db80023682163c0011af10aae0008d0c8553000459f426f80021a7a130c00117c108b600084fe844300042aa42178002168c59686950c05078633e878c8323318c2b087b0815b042c084801b00ca02b2024c1350091061e1c481f2803f007c01283d90389027e04f82ec826304c410b87d8812b397c04a410581de170204bc13319d902566bb8095012e043c00d80650209058e3e283430fd904ae09986c8817f02fc3ef41138df62ab2088c2290e3d03ce079888b15fe064453b40f391162cba077c77d06d21e3206ec44d098e0d4205dc2f714b1023e00084670eb901ee3f683410fa101e63c483610f2901be6bb810f0212379c085404f88f611e2025c2610e3100fe16485e6806314240f0400d874603ba005c47d0015002606a83c1096100060188009007e0004155800c8063002425684a91b7a08c401885890256161c000854300de035406e85cf095212d436b4009809600fc4f0803100f2013c1c38df100f6100c23b800880f3148c01f80310aa216241758de100f100fe025803f0062023c23b840308a616cc004c44b0002002425380bb0952318c3de87b70f621efc24c85610aae19d205dc6b50d7617742ef84990f6900fe2a1803f0b1a13440008551094e02ec6f087a3194a16543d340bb807e154417680011e821e2a047c03f0aa201ec15582ed0a8609bc2c680310b6600041ab845508ae1b443d9407b84de149203cc0010a86153c2a8870312aa27247a080f2807f12a4255803108a63bcc2c48587007e00040278387094e26a425a899f0f7901be01885890b0e148201fc04f070e150c2a78549094e08b4173803e801b24fc2a882eb0f15000601880011c5201e400080310aa2129c256800d0b0e36a403d82e900de13dc089407b800200cc0e1407980f601e4025407b800238a40184079800200c40068a5b0b66070c02a8163091d01be0008d610061000605d84a90062114c00083c11a861dbc03c83d6800302ec00080330062154425384ad011e01ec006858705d6183c176400d84de1482000c03108a602ec01883fb095212ac779826f1aa627f42c3808f05b60004004c5d500dd00064b08111001a013c1c383a70942129c254898b129e27c44e389e913f624cc4b383e90442061c0008009086e1fc43f982f3095e1dda047c98b011e253a137c0310b0627f2123ce111085081e070860c837709bc6c8411d8686189469b41139b9207ca088c1111306044c4ac4111822204744ae41939ab21a64103418b848e0aea098c1330262227a0c2c5a3056e13fa0b6c16d123e062c0c9875b0ec105b60dd816d0e8505be0b7818507a62b7214dc01d002e006c12285aa842f04d43f241df9cda033c363418991da077c14d8ab0830b06240c28ad882df2c7c5758181160d037e10b80de806700cc0b782a90c06) (q (ReplayFast.packedGroup 6 0x1ee00081b51a4e278419880d9034a01ec1908815185a143435d8bcf1009069600081b913c20cc40e1887306d2025a054c0d91baa0b5403c80330002370447588e70a1a123446d80a9117106664f0833101b2375416a8079006600046e0819911d6239c450855f0a1a31ec24688da83330b5403c8033000206d40e181b903e502a61908c2d0d762f3c43d407998e601e4049c453086101e63cc87a1012601e43cd8dc10f521e7c2cb82d50f3a1ba420885610cd630b40db835901de02940548c6b0332018c3c681a50f45024e23b85b480f31e7c1f3859d00f23b743ce845305b6024c5f540799b821ea43d0866d185a1a0c63686bb036e31a43ce807901b21e9203cc56f06b237043d484530b162d1426887a30cb214140fd87831d82349c03c41fd8fce22e447588a108be0f3418741f3829e04c457f41e182622c4200dc021003603a402341df8aca0fa2076c33901d906a60d48bbd0615075617082da81bf037c11b418f831e00020b1c16303bd073e1708220838b0cbc322822c8377161c17541b3803e1d540c3c3db004d041e08382ea82fb20fc61b883b0b8231242b08831168220ca025c0090096149a0bac2c90b460b6a025c2c905de00240ba804b065905d616482ef001205d45f7804b8c2a012a0bac009030e0b2417581b305ae08bc0be8187001208bc16482ef15c21e840dd8174830f061c16482eb0b46104c2c08220830f061c16482eb00121624290418785920bac004822f005208bc0d982d702fb0cfc3f3416b8b462d3c06483330551035606a802682c71c4453d8281150103560c38e2e801300241848cee801300241838cee804b0a6c3c640098592168c16d89e100120b242d18e19004a035415b83cb17de0cb417a84370055009670c800919de0094619802b13c20b2400c857f0af6148a012c2c905de0ffc70c89e10012058c02183bb08121a1c012416381a6123c01540258b460ffc01281f306aa3aca012c025003a073c1ee822c82931fec402881910160f3c40a400985920bac00485890b0e148a09bc22f005103b61a98b7c817f11743d440a583c21ea2049c1fd05b6114c18280ec810f00cc000403d90ca238c4758001026606d40e18331010e230401e88f50692053c57f408786622064460807b864218240be40018efa04dc00080870fca024c3f1807b00221fac28680be80f7024c3f180870fca04dc0a485d70fce1fb403d821a8127021c3f281370efa0524209856f02c6175c3f680930b5a178c0524163800210c20a4c77d010e1f9423e87e6826f38643f740018fce021c000816b0fda1f9409b87ef0efa01ec10d877f0bc61f8c052c7e118c6104c052407b8efa1c840b1807b1cea336c0978359183900062eb859d08aa16dc3be81c30fea00043988526826f021c0a485d31b261df40e181370dda33ac2e64149829207143f441498292100c043816b0fda112c3f28c011dd105263f685d5038a1fa42ab845708aa075422987e30fda021c3f287df02922fe20eac3af0a4d05260b1877c81271df4049807a810f3864043409386061c82043c7ef082a06e43f680870fc21f9c3ef80930fc615bc0a483871be1024e0a88c690fd61ad42b685dd012505261e48507080a12141f08092810f1f7c20a85a1010e1f8c22982db174239bc07082c509ba18fa043c7ef0fce16941ea84150b42158404387eb0ada132c07b826f072e075404986a3173a16f42e0851506b21f2415587d506ba0924168802702920caa049c5070b4a31e465380150ab21fa43e8861106060eb2043c5070fde1f9c2d283d50b42318c35c86b518da177463c8ca7002a156419887e90fa2024c308822d075a0b240438ce0814b02943f541bf824e06fa13dc297083e0a446ac827a872316442b6871e82ef05c45628177149d06fe01981be871f0cbc322839080830104597429b8f520a6c3c440378c0a00da1afc35f0586158c200421b8ac2104466a86a30b5e13942738cc480bb0e3c10d805c8703132c1cd838108590a0e0cb81c283bf2d545ad8283151504de2cf81de8237056408d4131826204da03dc03300f5041e2a681068127105c04943b987721c8a23fc5a3069511e631a84dd112d11c622a84570085118e5878b6f02be2b32222c5410a9611120dfc0c1037d00c63c787930f0214340184187804a061a1f9c0cf008505ae3f387e508f61fb20acc3f302b205ac54f44618dda1e8222fc8eb06d221ea218c56f168a18fa0e0c1c10861117640d8794807f312c01f40a5814a36720b8c17116f5116e09984770cfe335c45a43218266335a02cc32100b1113626e85248893102c1e244078b860e2a1f5c40700da0faa221c77b15fd10fe0bc813887e72bec0af8aa887332284475887b0d4e20da14ec0c905390b7629382dd0a4502961cc80a486db114c092836c861b0b0c1864017802e0fca06ec01701b9007e00b801e881f005c3eb4009802e0022203c01709e50b7600b82dc87ff005c26243f7802e118a1f5c0170be90f1600b87488057005c01542b5802e0ad21d7c0170f65021e00b80868717005c2f4403f802e00fa19ec0170bc908a600b85c88397005c23841c5802e16fa0b6c017067905a600b85108297005c74b40c7802e140a038c0170965016e00b844c80b3005c2074057802e101a02ac01707ed014e00b83ea808f005c0e24027802e) (ReplayFast.packedGroup 6 0x168416380e9004208542f58055045a03641ea81a880b3030403f401d8182008c2c2807500ee007402c8ed717b5016600580c700ee01d400b82150bd6008c2ea85a10b0e029c65b805500b2048c116831508d211ac015813b15c5029e7218023089a35d414f8da7044e082c05340598bd6015405b80bf00b21e82063c077003a01d42f580c1004617542d0857b0b0e0dd462880b900aa0a4c1588db904f6196c07b8b53088200ac23481a88173008c057c5850a49029e00585d50af6161c1a681d91c0e049c00c802a80ef15ec169826e80eb008c2c28525001617541b982150b0e18145b6802316d6005c2f580c10b4232dc02a8b1d024608b455f8b1f062a2bac1ed814b01b6125c05781e91d7a36143f38b6700660ea200bc0c100461614292823100ea005c120818a80eb002c01185850a4a32dc091810d0bd6015427e82150baa16842bd858701d2108c1ca807706e61814128816f16d62db45838b1f04a60e7424b8075149101de27e8293052a05bc0d387e7193601665b5827f16d9005e11880c10b420b4c1ca8421002e009c12582ba804717542d0857b0b0e029c11680c10046016403b80b9027e050c6b3802b0c2e0d0205cc415014e11d203bc0a700b216841168145049e093402340598016029c05c85d500b2326c1ba8b7080b3002c2c380230baa114401584770af616841d980a7045a147c18082610666093c126816b03e20ddc0e980631d5a037c0138421072a0af4192816f0f8e1f2c3e182df0f99008e06085a1014e08b42ea84590af6161c219822b0882075c076802308a2016417b828d055e326c1698375150e2db407380e3022a046c583807715d5008e5cf84470046031a02cc45100b103b600580b9842a0984367405983ae036402c82d1064a32e405c40d985a60dd407380e3017305bc1f740a7814e0f54060840c814f161c1dd80918016070203ec00b012209c403e872e813f0e0c2118186812f002c1db847108160064217409580160ce2049c52700fa3c2a046c00b06ad021e2cf810f01e6171c1d24083801603b2034c0d30a49012673a8477008601241648841038609bc2b685a305b6000404a81c31c2a055c02ec79d0f521e843cd87a502a21e62024c2c904de15b42ae85a305b639d40248377045101260148e15004a012403488d91182233441f888311e610141e4851700b901a600580691196235c45f815111e101a608e86e68093052440640438016123a01ec1c30755002e6e080870bae01a40218dd508ee036400581b9012600f422588e311e623340ef88d8807b021c2eb8069008600f429380490716148a024c5d7010e0c242c984d100d20fac2ae81b90086024c06c800b0806238c47988cd02660812021c56f08a60faa01ec08700d2025c2eb89e1008600f402489e1068e175c1c581c90a4206b404181b90b3a08b470f83bb07822e6c1d3843a8087021c034804913c20d1c2eb8373056602341c580430a420f041fe8286811b021c4f085d7007b029c01e4049814e02340248abc80d3021c4f083470bae01a40338065013e370405c812b056a1aa45f98373035904ae06c808713c20d1c04f8dc10bae02a405c800b03721acc09583731e72149c2688403119a238c479813311063a2c2b381e2825701a41d0813316fd02a6032806906b202a205cc59d03aa2cb2054c605056a028204fce19012f06e40f9808713c20d1c0a781c3001604ac221400b810e16ec4f0834700160dd44f0834719360782049c5d713c2029c01e808d8bae1ac41e280430716148c44a83be8093175c4f080a7007a1ac415a84070a4500f61848457034a164c04f86c2801703640dc800b11be021c4f08347113e16ec01e81f3011a21e47638c368017021c4f083471baa11dc2eb81f30092024c014800b036e226444e8c2d1925012604389e1068e175c2dd803d03e6029c3b38049180a2262024c0d903e60c4443f850d009221ca043c097010e07ca04bc0971c3202e204bc1f3006606640e181b9042e278419880a9012d00f60a980a7007a1ffa0a9c153014e204405381b9101e07f40538e19103107f60f980a7100e0c4440241f3807a07f43ce878b082619040f94217837200f442e41fd8bae07f410b83590571085e01e878b03fa34a405f41fd8f4206ac0fe81b7185a32543cc41fd83721e7a0d5ce190f51029e05381c3007a1b8c09a40a7807a37040fe86e3006606644f083490356029c59741ab806637046e9418f8356063a0fec6e30f1507ce2ce856f044107860dc814f03c1076e6bb8ec4834b0b840c6419d88ca0cf2053c0a70ec5066601e86e48267076c46c40a7814e02e601e886481530da401e884e814f0d8c429408d87ae238a03dc44b08ee1244028819d170101e61ad82c3047a1784319828f18160bf417f80b9043a0ab201ec5d70b6a123401e85b508ee0b5403c8033038600046e0814f026233e416a803303fa236a01ec07905aa31cc053807b007a00cc00088db0266349c40885b508ee070c10b88b9012a116c1e6808d0a1628b43368e4d0c9e341c6db40a780f20b5401981c309be000201ec5b50b6e0b540198dc1007901ee16a8079006637046ea89e100f600f6246803c80f70b5403c8033000202a40cc8d2713c20cc406c81b900f6237440780a711be22dc286808d10f22f3c35c86830c3a141412c84d10d11)))) (q (q (ReplayFast.packedGroup 6 0x1be02d80010386010c06f872c80b71d54037805b07aa01d2037c1c300de0f540008071011e02b4079808706e901c60e1806f01120f542d08001031e043c6bb80b1010a01c406e8525082a0e7a038c13302d2344404a405b87b6007c02d800300e2026202dc05b0133070c037857904dd01be2d0806f084a1d64000406f80021d6405580e30b420224000809905b601ba04cc22f08c102261ea8b4f0111023e05580e508de023c04c8048811f05a42d080ab01ca109407183d500020b6c1a5842d1a5e01b407c8d8500de055c3d0822f011e0e7c25d826d0a4902ae1ea810b17e201d204bc3db00e20bb40f58090811f02340b44089800203e4619810f020603e40008c33021e04242d080e305b50176302800480a7168c029831b038601cc02e808901c20cbc0a6408980be000202ec05300e6070c18d80010b4601741b6805e80bb051c02985a3071e095a029c5d50386022402e80e1029a023c130805308d20b3c115802a811f168c1b6405d8112070c2d1808f0af2161c074805d0299022612185a3011208b202ec24319de00042d18315066e328c02f805d06460fb2047c1c30baa090c2d186030056010c0a381c480e70c6c1a282430b4605ac6bb8073055232f46518067089a09dc18a809680e70ac465484d51d81017602e81130f1610fc348405f8fb60de43fc40218086119c2d08220800700840558115164a005402f8001036a023c00180db004217545be400380be005406d80b30ab2000405c82c100e6000c3158507120502e600088af0ab222642838e5110e102ce0008855174a21b2055c05f0385005600a801680bf00cc09a8795002e02ac2b9878900be1e32055c03300aa1e5409a87a90c921e3202fc05500be141c3cc40158ade005203bc37b1bf2164201fc83700c201dc2d1878900661224164803f0d462e740be835901561fec1a180b305b620ca01fc83700ee1e242448033007e337c3fd85f7107102ce030883f00ee086c1f88834800f11ec00340ab99b60fea053c789106a120c03b409d818e0fdc18140998ad6105418140979c9a07d203ecee700f900ee20c803a81170d64152406f82fe01ba03cc56f02b501d62b7825d005901ce1b1808a80bb04e454282d90225016612480730b4605b2018c4fd0541005e00b879c8047060c59b4017802e1e5402a87a900461e2401886d50f0500c601187890f2a015400b87a90ac2130c35a8bb1037a1e2c2ee803119be21d2018c6db00a9008e00b807505621e8400b80310f3e1ea402a8795090e326410d8557004500c600b843300ea08fc18a805d0ada0052011c7a30662360c08e40178baa15ac00b4015802e17543ca80bf00aa008c018801506761e4c3c78365011621f4308878a802b005c2ea8055004600c43d08795013a192463a878b0d6a18442ee87a3002a1e62018c0bf0f421e5404a803100b212143c1823b061a31bc35e8c750f5901661af87a88047005c2ea80230f1213642658079047e3b5c02c831507ea0aac3af809880b3027426580170baa008c3c484d900f23b5c1da820301ee015405f879501161e2c02c80a70a9a025c06783c501cd025e76b8ca905ce0e4412d8096814f3b5c1da82ab06ce0dfc654839b05ce096a04ec0170baa1ea204cc04313f101e600b85d500eb1ea404a87950f1a3ae43c140599c8613642658ed7076a0d9c067854d078a0baa011c0550046094c3ca878d00b20cd405385150ac630fc35e807903f607fc07b87a480b32ad463786af0d7a30fc3d680b91a45008e05f8795012a008c02c879307ca1e0202ccab518de1af461f87a88047008c03a80590a2a3a9a00bc0831c32094c3ca80170f1208f41b080550f1a1ea42b18c3f0a2a192435c86bd17f601e414581ff0f49005e4ff8083056209cc155823f00c6100c1b38e4300420dbc0f3809f008a3ad4760809905e60d6470c80168117083c35a83351a92319c5d7406384e60d9c654403f891234e201dc2cd01d500b62c8800b0b1500761758107024a3a0200dc0b319b5006613e85271bae148c1e183f2802f1e343cd879f0f52158c1e885c48017175400b85a10af6006409580170af6161c005802b08360cf4236400b802e007409585a10af6161c0ce801b055600b41b9860501e200ec01f80411a86147c00582e304f900fe30283730f420564097839880770914116402d859200fa00ec12b002e0c1c16a85a10af6161c2c2841506060cf417481cf012a00b408b842d0eaa397c03180ab0c7e132c1d986ff023200ec3ce88b50e26047c0ee82330762007422786650cc6022c2fc809d142504fe03f8095044904ee204844882670604585412b802e0c242c28d6717e601a200cc415039d002e00580188247002c3ab411d801610a208ac00b0429037600580dc821b002c0b240ed80161b3a073c00b0ea1037e005832681b7002c41240d98016071a063c00b0651030600582fa8173002c10040a780163c22047c00b0e6d01fe005835280ef002c41e407580161e1a02cc00b0f21015600587a68047002c3e040178af6008c00b8055062e09ba02ac023002e15ec2c38229011e095a011c00b06a2005a010c00b06a1007610c82131685005e2ea8587002e02e42f580c1196e08c40c28055024605a41ec83d508d211ac10f802a802f16842bd801d0b0a008c2ea801708460e5402c85250016) (ReplayFast.packedGroup 6 0x74094857d002e0dc42a9833d07720e2430f401d802a006428d80030612063400b4019802a000c18484571d02005e176826d05d5005670c80030612005426c856d08ae164200ac457002a0004001830900d6003400b8029003203840cf81a1196a181401b80410926146400988891d0200741c282ec8033000c184812c802f00342b780ff1a9611141b8401580060c24035800d032a0bd414181c30e3e000c184817f0c16022c0024001802a0dd400b80150002017c6bb8018802f003400a8207002e006664d80ba802f0dd400ac017002a003402983df0002006402f85ed188a0194709802501e9006600a8d771346010c0b5800d07be119c2348019045a1494192839e803300341ef825f1979005e006831b002a014c07a8e5f0019005600683df002e005400680170636018a00bc001075635dc3fa401580760dda006c01f0032003401c801704f2263400a80430045005e00c801f038600cc00d80351c320dcc302801717e636a40908026802f006400f81c3006601240218039001a0c5405a84151ac6005c13b81ef06de1d5420a8d850a4e15e421640498d3600e600f8017047100d600f81c30066003400c82b11ac6005c155823904ee07bc6fd803514b6024201ac0190562003413b801f018a034c150852509b22f5a00bc5a30006153400f8019006a0ac44ff806905d6005c494895102ba25fa01ac59f0a9a168c00f860506e625144b9815f02ba272c00b8920803f007c2d084f90246036413a401f8072016c0198019001a08b401a827904ee02f417281e703de010c04f81b3003e067407580fd020216e41d385790dd900d602d8035001a00e401983671aee149c29282a10b0a136408840359c32006402d80331cea076c01a40398032016c0198e750562386400c8dcf006a181403e811a8033016c019801900fe018401c80490d3500e602d8d3103a20064019807f00c2012200cc039003206240b9800b0085006601c80b71c62006417582f10a9a01541d1852480ab13740fc40398032372401c80cb1ac2359c175863509ba3a0201cce191b92003400c8d0500e200e402382eb0c6a1374740804b9b5238a44514047931a01a201ccdc90032003423c88b1131a359c00880c50dfe0a8200cc03300b5003627d800d003200e405b82851c6233640498525089a019c2c2805b0c6a00ca01cc019011a006400680390baa01fc12682c900b2011c02480bc808f13ec718834f0a4900e600c80391c62024a01cc00d0dd9006600684fd09f60984155801904d6386401ac3730c0a07b200cc4fd04c2000c00684fb016e099413483b906ce0c240578018801b13f427d8e190072098415583730c0a00340918034801b00e412084fd048a011c27d82ab1c32098430283731b9214ac1358263148e010c006872503361bd4053403980b637246b18033009601fc126824f04920b2402a803900b214940698e29097e0f146c080eb01aa0bb202cc58509ba10f2025c05b006601b40258e1900b201bc0388cef001202ba038c373012a07da037c05b00663a0c04a80c280db263401c8da905d60bc45158e8080d3359c2c2806880b3149c16e8e2907c5015612682490592372401c8e0505ba1c02027c3bf0575012e0658cd8807b0c641b9823f00fd00d615f846302ce05e454f402d851200fa012c31d05b5008e0b8817702f205ec50c40179cfe039a00ac00700b6103c019400780aa00540e181ab000e005c011812f0f4200043958043166e3c3c3ce86790ac2041200bc015000200941988007002e070c01683130f36008c029804b066e026c3c4402d802a001c00b802503860cc414c82c90096002c1754025802a001c0d58025005a1a8c5ce8034805b1e847a28798804b001c00a81ab0f420094284806d020a1adc35a865f0bba09547a2852f116a132c26c856d071a10e4016403583220412012c0150002001c00b87830046014c5be831b00e600f200ac0070f3a06ac3d08007002e16ec00a80250e561e7c10d833105322b840528cc70f3100960038017028a084400a81ab0b761e0c3cd8c690d6a17745da878b05923a0c137856d004900563d081ab0ac2001c00b85bb002a3be429880a50f1617042ac86b50bba31e43cc4015800e005c12181ab0f42168c00a879b045a28fc1e380df0f121454662879e802b06ac027879e800f001c3cf87a1083606ac00a856f08a60c0c016878d0f161e6426c85590a0e12141c987a518761e2401a80ee800f00542d181ab0f1a0b6c16780590ac6001a02ccc170f31001e3d0801500de06ac2dd80071dee029402c879a80df06ac3d5806d020a19e4097805a80db06ac2b1878c80c72df402580ec808b0efc11a8528807708fc03182b104e60f4c14e80450541009e006818f00b6048c02183f107b60f64001803b004e01bc0368127012d01be02d81b108e6063a006c60300de00040c781b115de00a45888b85018a359c52d8d631b922e0c03d8acf02c21804006801705f22dfc78e84c917be0fe403b838080df05fc02dc05b008601bc038842b19e20ef2011c05b0046005c038804319e101d603f82ea80e301bc0388424804701c4037842500e2008c6bb81c3010e02f43d08085189e01d404e408780b6010a042c05b00de010c6b2812508fd01d614e80508047016c021805b0386000406f802280e3168c02d813112fd)) (q (ReplayFast.packedGroup 5 0xbc02b80150122115c2c381e5001e06b200ac003001a0c0c0a28141084e0eec1be84490b21004e2a285790856000c005800d028a010a008c003001a0b2418d81bb001a000c00581450086002c001800d0636001403082c90b460b6c015400b800a000670c8000800b003417a8003001a001400580110026034414181c31b9200cc00d82b705760b2417682a717ae36345f34013800a002c2934011801600140068003037e049c45881c3059235cc022801117e632d401f820d02c5002e0698d670006168c00680130a3a0cbc0054013800a000c0068283038637246078033032600b2002c005131a003400185a3065e146c005c1c301a2000c0068033003604f40cb82c919de013c17683bf063e0a9c0e680d4800b000c0068047038600cc0cb8c11007e0b24176815502c5000e70c8005000627fc2c385a1008631fa001ce19000a003400180170026355421a80cd0016149a009ce19000a004c00a80230026386400280151c860254021800b16f9000e0098e19000a000c006813b0c5202d400a87150086002c1514015800601fc1738ca8802738640028019002a000c006860506e6004c09d80810c5202d40d6891f0c3e15bc17080208027004c70c8005001600da00bce19000a006400a857b0ade16042bf813717e614a2009ce19000a00341b58371041215fc29040058026001400b818d0a363a0200bc003002e01d2002c013004a03dc00c8005003a00a400680150006007c01380310716222474082ed05d6149403f82671d820bcc0404031819202a402040278032004c002801d0052007c00680150e15007e012800d0346007a012c003004a138c1118e8105d90096001871f09b20e4200fc37300060a8475a8083007a04fc17585191d010076001800d0ade33fc2c784d90222146c00e83730342068c018841c803b000c67f856f0b1e146428d84d9002a0e2c00680a1003a03840cf80d71cf6168420d833d048e0ee406082f0803b33fc00a838b09b206bc0518078800b004c00c8015001a065417a82831b922fcc0e4817f000600741758e8109b204440548004803b01fc0868c6b009a0172009c04b0032004c229800d002a380c03f810d000600740738d5f04d615342a38553059a05b419e82ab06e626ec0d7401d8032004c006807f134600742d08469055618141b980ba803b010c4d1401983860002009c0130032012c38a401980060bac16582cd001a072c73d401380060bac166854d002a003400984531c06012c00c8e5f1aee0aac07d4019809603d200ac00300d60c2400a807f0c6a0bac26e84571d01005670c8015056218146e780030612003400c851b13fe) (q (ReplayFast.packedGroup 2 0x2c0018009001a05140218003001a051406f8b968013002c00880090a3e004c014800305920014007845708aa161c176871d0359003e0068003028a0014007401382ea000a004c0030592168c16d800b000600a4002800d028a002428c8583001f010c02840098016004c008852500060c0c00680050012) (ReplayFast.packedGroup 0 0x7000a000c01980008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19512 : (runProg 6 (evenMask 217) (s19512,get4 s19512 0) p19512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h118 h119 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5079,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z6710 u64 64),Z938,Z938⟩,(R (R Z2029 u111 111) u119 119),Z3424⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R (R Z6979 u47 47) u111 111),Z1134,Z1134⟩,Z2357,Z3778⟩,⟨⟨Z532,(R (R Z5691 u102 102) u112 112),Z532,Z532⟩,⟨Z1394,(R Z7306 u64 64),Z1394,Z1394⟩,(R u53 Z2758 53),(R Z4254 u91 91)⟩,⟨⟨Z706,Z6298,Z706,Z706⟩,⟨(R u65 Z1700 65),(R (R Z7784 u47 47) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 Z3088 124),(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5195 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z6754,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u121 Z2126 121),Z3534⟩,⟨⟨Z315,(R (R (R Z5514 u32 32) u96 96) u112 112),Z315,Z315⟩,⟨(R Z1178 u119 119),(R Z7064 u74 74),(R Z1178 u119 119),(R Z1178 u119 119)⟩,Z2507,Z3868⟩,⟨⟨(R u68 Z577 68),Z5996,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,Z7448,Z1484,Z1484⟩,(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z4350 u91 91)⟩,⟨⟨Z743,Z6402,Z743,Z743⟩,Z1816,(R u121 (R u117 Z3148 117) 121),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5261 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z6805 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2236 u111 111),Z3595⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R Z7132 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2623,(R Z3978 u78 78)⟩,⟨⟨Z639,(R Z6130 u74 74),Z639,Z639⟩,⟨Z1519,(R Z7521 u64 64),Z1519,Z1519⟩,(R u121 Z2935 121),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6494,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u68 Z1862 68),(R (R Z3234 u47 47) u64 64),(R Z4903 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5347 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,(R (R (R Z6882 u47 47) u64 64) u111 111),Z1103,Z1103⟩,Z2320,Z3721⟩,⟨⟨(R u65 Z424 65),(R (R Z5630 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,Z7202,Z1315,Z1315⟩,(R u124 (R u120 Z2709 120) 124),(R Z4074 u102 102)⟩,⟨⟨Z659,Z6206,Z659,Z659⟩,⟨Z1568,(R (R Z7702 u47 47) u111 111),Z1568,Z1568⟩,(R u57 Z3011 57),Z4590⟩,⟨⟨Z887,Z6622,Z887,Z887⟩,Z1945,Z3339,(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z6722,Z966,Z966⟩,(R u120 Z2062 120),Z3451⟩,⟨⟨(R u65 Z219 65),(R (R Z5474 u91 91) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R (R Z6998 u47 47) u111 111),Z1146,Z1146⟩,Z2364,Z3789⟩,⟨⟨(R Z544 u91 91),(R Z5800 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u124 Z1436 124),Z7358,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u53 Z2762 53),Z4282⟩,⟨⟨Z711,Z6336,Z711,Z711⟩,⟨(R u106 Z1746 106),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u124 Z3098 124),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5215 u91 91) u112 112),Z35,Z35⟩,⟨(R u68 Z1006 68),Z6770,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u106 Z2173 106),Z3548⟩,⟨⟨Z327,(R (R Z5520 u32 32) u96 96),Z327,Z327⟩,⟨Z1182,(R Z7073 u74 74),Z1182,Z1182⟩,(R u121 (R u117 Z2544 117) 121),Z3876⟩,⟨⟨(R u68 Z590 68),(R (R Z6020 u47 47) u111 111),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,(R Z7452 u64 64),Z1496,Z1496⟩,(R u120 (R Z2910 u119 119) 120),Z4386⟩,⟨⟨(R Z753 u111 111),Z6418,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u4 Z1833 4),(R Z3179 u64 64),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5293 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z6839,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2241 u111 111),Z3644⟩,⟨⟨(R u68 Z367 68),(R (R Z5603 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z7136 u64 64) u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2649,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z645,(R Z6146 u74 74),Z645,Z645⟩,⟨Z1535,Z7568,Z1535,Z1535⟩,(R u121 Z2939 121),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z6530 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R u53 Z1874 53),(R (R Z3258 u111 111) u119 119),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5356 u102 102) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R Z6897 u74 74),Z1108,Z1108⟩,Z2330,Z3735⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u122 122),(R (R Z7245 u47 47) u111 111),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u53 Z2725 53),Z4122⟩,⟨⟨Z663,Z6234,Z663,Z663⟩,⟨Z1572,Z7734,Z1572,Z1572⟩,(R u57 Z3015 57),Z4614⟩,⟨⟨Z897,(R (R Z6642 u47 47) u111 111),Z897,Z897⟩,Z1984,Z3353,(R (R Z4985 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z6733 u74 74),Z970,Z970⟩,(R u57 Z2095 57),Z3488⟩,⟨⟨(R Z275 u78 78),(R (R Z5489 u91 91) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,(R (R (R Z7035 u47 47) u64 64) u111 111),Z1156,Z1156⟩,Z2465,Z3823⟩,⟨⟨(R u4 Z551 4),(R Z5838 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R (R Z7367 u47 47) u111 111),Z1471,Z1471⟩,(R u53 Z2819 53),(R Z4314 u91 91)⟩,⟨⟨Z719,Z6358,Z719,Z719⟩,⟨Z1787,(R (R Z7843 u47 47) u111 111),Z1787,Z1787⟩,(R u124 (R Z3102 u122 122) 124),(R (R Z4811 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5236 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z6783,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R u106 (R Z2188 u74 74) 106) u122 122),Z3577⟩,⟨⟨Z332,Z5572,Z332,Z332⟩,⟨(R u120 Z1212 120),(R (R Z7081 u64 64) u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2576,Z3880⟩,⟨⟨Z602,Z6078,Z602,Z602⟩,⟨Z1500,Z7459,Z1500,Z1500⟩,(R u57 Z2918 57),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩,⟨⟨(R Z757 u111 111),(R (R Z6438 u47 47) u111 111),(R Z757 u111 111),(R Z757 u111 111)⟩,(R u4 Z1838 4),Z3183,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5320 u91 91) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z6846,Z1070,Z1070⟩,(R (R Z2268 u42 42) u60 60),Z3679⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z7143 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2666,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z6160 u47 47) u74 74) u111 111),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7588,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u121 Z2943 121),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z6558 u47 47) u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u53 Z1885 53),(R u124 Z3291 124),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5424 u91 91) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,Z6923,Z1116,Z1116⟩,(R Z2345 u111 111),Z3741⟩,⟨⟨(R Z464 u42 42),(R (R Z5645 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z7269 u47 47) u111 111),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,(R u53 Z2735 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z667,Z6254,Z667,Z667⟩,⟨Z1599,(R (R Z7738 u47 47) u111 111),Z1599,Z1599⟩,(R u121 Z3036 121),(R Z4668 u112 112)⟩,⟨⟨Z911,(R (R Z6662 u47 47) u111 111),Z911,Z911⟩,(R Z2002 u47 47),Z3382,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5126 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R (R Z6745 u47 47) u74 74) u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 (R u106 Z2119 106) 121),Z3503⟩,⟨⟨Z281,(R (R (R Z5509 u32 32) u96 96) u102 102),Z281,Z281⟩,⟨Z1161,(R (R (R Z7050 u47 47) u74 74) u111 111),Z1161,Z1161⟩,(R (R Z2475 u47 47) u64 64),Z3840⟩,⟨⟨(R u4 Z560 4),(R Z5958 u74 74),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R Z7410 u64 64),Z1475,Z1475⟩,(R u120 Z2902 120),(R Z4334 u91 91)⟩,⟨⟨Z734,Z6378,Z734,Z734⟩,Z1808,(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5241 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z6791,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2210 u47 47),Z3589⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R Z7097 u74 74),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2607 u118 118) u122 122),Z3884⟩,⟨⟨Z619,(R Z6110 u74 74),Z619,Z619⟩,⟨Z1509,(R Z7485 u64 64),Z1509,Z1509⟩,(R u57 Z2926 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R Z781 u32 32),(R (R Z6482 u47 47) u111 111),(R Z781 u32 32),(R Z781 u32 32)⟩,(R u68 Z1854 68),(R (R Z3209 u118 118) u122 122),(R (R Z4887 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5341 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R (R Z6853 u47 47) u111 111),Z1097,Z1097⟩,Z2295,Z3686⟩,⟨⟨Z387,(R (R Z5624 u32 32) u96 96),Z387,Z387⟩,⟨Z1300,Z7178,Z1300,Z1300⟩,(R u124 (R u120 Z2697 120) 124),(R Z4042 u78 78)⟩,⟨⟨Z655,Z6174,Z655,Z655⟩,⟨Z1553,Z7643,Z1553,Z1553⟩,(R u57 Z2953 57),(R Z4506 u102 102)⟩,⟨⟨Z859,Z6594,Z859,Z859⟩,(R u117 Z1914 117),Z3317,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u118 118),Z6961,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2350,Z3762⟩,⟨⟨Z514,(R (R Z5673 u102 102) u112 112),Z514,Z514⟩,⟨Z1349,Z7297,Z1349,Z1349⟩,(R u117 Z2749 117),Z4198⟩,⟨⟨Z671,Z6274,Z671,Z671⟩,⟨(R u1 Z1663 1),(R (R Z7760 u47 47) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z3084 124),Z4692⟩,⟨⟨Z916,(R (R Z6692 u47 47) u111 111),Z916,Z916⟩,Z2010,Z3413,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5081 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z6713 u74 74),Z950,Z950⟩,Z2030,Z3425⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z6981 u64 64),Z1135,Z1135⟩,Z2358,Z3780⟩,⟨⟨(R Z540 u91 91),(R (R Z5692 u102 102) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1415 u32 32),Z7323,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2759 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z707,Z6306,Z707,Z707⟩,⟨(R u65 Z1703 65),(R (R Z7788 u47 47) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u124 Z3095 124),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5201 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z6761 u47 47) u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u121 Z2128 121),Z3540⟩,⟨⟨Z316,(R (R Z5515 u32 32) u96 96),Z316,Z316⟩,⟨(R Z1179 u119 119),(R (R (R Z7065 u47 47) u74 74) u111 111),(R Z1179 u119 119),(R Z1179 u119 119)⟩,(R u57 (R u53 Z2512 53) 57),Z3873⟩,⟨⟨(R u68 Z580 68),Z6006,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z7449,Z1485,Z1485⟩,(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z4362 u91 91)⟩,⟨⟨Z745,Z6406,Z745,Z745⟩,(R u4 Z1827 4),(R u121 (R u117 Z3149 117) 121),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5263,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z6808,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2237 u111 111),Z3596⟩,⟨⟨(R u68 Z361 68),(R (R Z5599 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z7133 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2634,(R Z3982 u78 78)⟩,⟨⟨Z640,(R Z6134 u74 74),Z640,Z640⟩,⟨Z1520,Z7529,Z1520,Z1520⟩,(R u121 Z2936 121),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z6498,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u68 Z1863 68),(R (R Z3235 u47 47) u64 64),Z4904⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5350 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,(R Z6886 u74 74),Z1104,Z1104⟩,(R Z2321 u47 47),Z3726⟩,⟨⟨(R u65 Z427 65),(R (R Z5631 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z7208,Z1316,Z1316⟩,(R u124 (R u120 Z2710 120) 124),Z4086⟩,⟨⟨Z660,Z6210,Z660,Z660⟩,⟨Z1569,(R (R Z7727 u47 47) u111 111),Z1569,Z1569⟩,(R u57 Z3012 57),(R Z4594 u112 112)⟩,⟨⟨Z888,(R Z6626 u64 64),Z888,Z888⟩,Z1948,Z3341,(R (R Z4982 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5116 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z6727,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u120 Z2066 120),Z3470⟩,⟨⟨Z243,(R Z5476 u91 91),Z243,Z243⟩,⟨Z1151,(R (R Z7006 u47 47) u111 111),Z1151,Z1151⟩,Z2368,Z3801⟩,⟨⟨(R Z545 u91 91),(R Z5817 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7359 u47 47) u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2763 53),Z4290⟩,⟨⟨Z713,(R (R Z6338 u47 47) u111 111),Z713,Z713⟩,⟨(R Z1761 u102 102),(R (R Z7834 u47 47) u111 111),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u124 (R Z3099 u122 122) 124),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5222 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z6775,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R u106 (R Z2185 u74 74) 106) u122 122),Z3550⟩,⟨⟨Z328,Z5565,Z328,Z328⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z7078 u74 74),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u121 (R u117 Z2550 117) 121),Z3877⟩,⟨⟨(R u68 Z592 68),Z6022,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,Z7453,Z1497,Z1497⟩,(R u57 Z2914 57),(R Z4394 u112 112)⟩,⟨⟨(R Z754 u111 111),Z6422,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u4 Z1834 4),(R Z3180 u64 64),(R (R (R Z4842 u78 78) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5296 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z6843,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2242,Z3647⟩,⟨⟨(R u68 Z371 68),(R (R Z5606 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z7137 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2660 u119 119),(R Z3994 u78 78)⟩,⟨⟨(R Z646 u78 78),(R Z6150 u74 74),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1544,(R (R Z7575 u47 47) u111 111),Z1544,Z1544⟩,(R u121 Z2940 121),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6536,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u53 Z1877 53),(R Z3259 u119 119),Z4931⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5388,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R (R (R Z6898 u47 47) u74 74) u111 111),Z1110,Z1110⟩,Z2339,Z3737⟩,⟨⟨(R Z436 u74 74),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1337 u74 74) u122 122),Z7248,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,(R u53 Z2728 53),Z4126⟩,⟨⟨Z664,Z6238,Z664,Z664⟩,⟨Z1593,Z7735,Z1593,Z1593⟩,(R u124 (R u121 Z3026 121) 124),(R Z4624 u112 112)⟩,⟨⟨Z899,Z6646,Z899,Z899⟩,Z1990,Z3355,(R (R Z4986 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5121 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z6738 u74 74),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 (R u106 Z2112 106) 121),Z3493⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5492 u91 91) u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1157,(R Z7038 u74 74),Z1157,Z1157⟩,Z2467,Z3830⟩,⟨⟨(R u4 Z554 4),(R Z5845 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R (R Z7392 u47 47) u111 111),Z1472,Z1472⟩,(R u53 Z2820 53),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z722,Z6362,Z722,Z722⟩,⟨Z1788,(R (R (R Z7847 u47 47) u64 64) u111 111),Z1788,Z1788⟩,(R u124 (R Z3104 u122 122) 124),(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5238 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z6784,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2189,Z3579⟩,⟨⟨Z333,(R (R (R Z5587 u32 32) u96 96) u102 102),Z333,Z333⟩,⟨(R u120 Z1215 120),(R Z7085 u74 74),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2582,Z3881⟩,⟨⟨Z603,(R (R Z6090 u47 47) u111 111),Z603,Z603⟩,⟨Z1506,(R (R Z7476 u47 47) u111 111),Z1506,Z1506⟩,(R u57 Z2920 57),(R (R (R Z4424 u32 32) u96 96) u102 102)⟩,⟨⟨Z758,Z6442,Z758,Z758⟩,(R u68 Z1848 68),Z3200,(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5327 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,(R Z6847 u64 64),Z1076,Z1076⟩,(R u124 (R u106 Z2271 106) 124),Z3680⟩,⟨⟨(R u68 Z378 68),(R (R Z5619 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z7167 u47 47) u74 74) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2669,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R Z650 u78 78),(R Z6162 u74 74),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7597,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u121 Z2944 121),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z6562,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1909 117),(R u120 Z3292 120),Z4951⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z175,Z175⟩,⟨Z1119,(R (R Z6929 u47 47) u111 111),Z1119,Z1119⟩,Z2346,Z3756⟩,⟨⟨(R Z466 u42 42),(R (R Z5646 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1344,(R (R Z7287 u47 47) u111 111),Z1344,Z1344⟩,(R u53 Z2736 53),Z4166⟩,⟨⟨Z668,Z6260,Z668,Z668⟩,⟨(R (R Z1601 u91 91) u96 96),Z7739,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u121 Z3037 121),(R Z4669 u112 112)⟩,⟨⟨Z913,Z6666,Z913,Z913⟩,(R Z2003 u47 47),Z3385,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5131 u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z6746 u74 74),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u121 Z2121 121),Z3527⟩,⟨⟨Z301,(R (R Z5510 u32 32) u96 96),Z301,Z301⟩,⟨Z1163,(R Z7053 u74 74),Z1163,Z1163⟩,(R (R Z2477 u47 47) u64 64),Z3854⟩,⟨⟨(R u4 Z561 4),Z5966,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z7413,Z1476,Z1476⟩,(R u120 Z2903 120),(R Z4338 u91 91)⟩,⟨⟨Z736,(R (R Z6390 u47 47) u111 111),Z736,Z736⟩,Z1813,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5242 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z6792 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2212 u47 47),Z3591⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R Z7098 u74 74),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2608 u118 118) u122 122),Z3885⟩,⟨⟨Z621,(R Z6114 u74 74),Z621,Z621⟩,⟨Z1510,(R (R (R Z7487 u47 47) u64 64) u111 111),Z1510,Z1510⟩,(R u57 Z2927 57),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R Z783 u32 32),Z6486,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u68 Z1857 68),Z3211,(R (R Z4888 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5343 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,Z6854,Z1100,Z1100⟩,(R Z2316 u47 47),Z3696⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R Z7185 u47 47) u111 111),Z1302,Z1302⟩,(R u124 Z2701 124),(R Z4062 u91 91)⟩,⟨⟨Z656,Z6178,Z656,Z656⟩,⟨Z1564,(R (R Z7657 u47 47) u111 111),Z1564,Z1564⟩,(R u57 Z2955 57),(R Z4528 u112 112)⟩,⟨⟨Z864,Z6602,Z864,Z864⟩,(R u117 Z1917 117),Z3319,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u118 118),(R (R Z6968 u47 47) u111 111),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2351,Z3763⟩,⟨⟨Z515,(R Z5685 u102 102),Z515,Z515⟩,⟨Z1358,Z7298,Z1358,Z1358⟩,(R u117 Z2750 117),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z672,Z6280,Z672,Z672⟩,⟨(R u65 Z1689 65),(R (R Z7763 u47 47) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z3085 124),Z4708⟩,⟨⟨Z917,(R (R Z6702 u47 47) u111 111),Z917,Z917⟩,(R (R Z2024 u111 111) u119 119),Z3417,(R (R Z5060 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,Z6716,Z956,Z956⟩,Z2032,Z3427⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z6989 u47 47) u111 111),Z1137,Z1137⟩,Z2362,Z3786⟩,⟨⟨Z541,(R Z5736 u112 112),Z541,Z541⟩,⟨(R (R Z1420 u32 32) u60 60),Z7334,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u53 Z2760 53),(R Z4266 u102 102)⟩,⟨⟨Z708,Z6314,Z708,Z708⟩,⟨Z1706,(R (R Z7791 u47 47) u111 111),Z1706,Z1706⟩,(R u124 Z3096 124),(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z6764,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u106 Z2163 106),Z3543⟩,⟨⟨Z317,(R (R Z5516 u32 32) u96 96),Z317,Z317⟩,⟨(R Z1180 u119 119),(R (R Z7067 u64 64) u74 74),(R Z1180 u119 119),(R Z1180 u119 119)⟩,(R u57 (R u53 Z2518 53) 57),Z3874⟩,⟨⟨(R u68 Z581 68),Z6010,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1490,(R (R Z7450 u47 47) u111 111),Z1490,Z1490⟩,(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z748,Z6410,Z748,Z748⟩,(R u4 Z1828 4),Z3158,(R (R (R Z4833 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5285 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z6809,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2238 u111 111),Z3613⟩,⟨⟨(R u68 Z365 68),(R (R Z5600 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z7134 u47 47) u74 74) u111 111),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2635,(R Z3986 u78 78)⟩,⟨⟨Z641,(R Z6136 u74 74),Z641,Z641⟩,⟨Z1531,(R Z7530 u64 64),Z1531,Z1531⟩,(R u121 Z2937 121),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6510,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u68 Z1864 68),(R Z3237 u47 47),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5351 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R Z6888 u74 74),Z1105,Z1105⟩,Z2326,Z3729⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R (R Z7212 u47 47) u111 111),Z1319,Z1319⟩,(R u53 Z2721 53),Z4102⟩,⟨⟨Z661,Z6214,Z661,Z661⟩,⟨Z1570,(R (R (R Z7731 u47 47) u64 64) u111 111),Z1570,Z1570⟩,(R u57 Z3013 57),(R Z4596 u112 112)⟩,⟨⟨Z892,Z6630,Z892,Z892⟩,Z1949,Z3351,(R (R Z4983 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5118 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R (R Z6728 u47 47) u111 111),(R Z968 u91 91),(R Z968 u91 91)⟩,(R (R Z2078 u102 102) u112 112),Z3471⟩,⟨⟨Z248,(R Z5479 u91 91),Z248,Z248⟩,⟨Z1154,(R Z7008 u64 64),Z1154,Z1154⟩,(R u106 Z2380 106),Z3806⟩,⟨⟨Z546,(R Z5821 u112 112),Z546,Z546⟩,⟨Z1469,(R Z7361 u64 64),Z1469,Z1469⟩,(R u53 Z2817 53),Z4294⟩,⟨⟨Z716,Z6342,Z716,Z716⟩,⟨Z1765,(R (R Z7837 u47 47) u111 111),Z1765,Z1765⟩,(R u124 (R Z3100 u122 122) 124),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5228 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z6776 u47 47) u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R u106 (R Z2186 u74 74) 106) u122 122),Z3566⟩,⟨⟨Z329,(R Z5570 u112 112),Z329,Z329⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z7079 u47 47) u74 74) u111 111),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u121 (R u117 Z2551 117) 121),Z3878⟩,⟨⟨(R Z595 u74 74),(R Z6030 u74 74),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1498,Z7457,Z1498,Z1498⟩,(R u57 Z2916 57),Z4398⟩,⟨⟨(R Z755 u111 111),Z6426,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u4 Z1836 4),(R Z3181 u64 64),(R (R Z4848 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5297 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z6844,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2264 u42 42),Z3671⟩,⟨⟨(R u68 Z372 68),(R (R Z5607 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z7141 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2661 u119 119),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z647 u78 78),(R Z6156 u74 74),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7577 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u121 Z2941 121),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z6542,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1879 53),(R (R Z3261 u111 111) u119 119),Z4935⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5402 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1113,(R (R Z6914 u47 47) u111 111),Z1113,Z1113⟩,(R Z2342 u111 111),Z3738⟩,⟨⟨Z461,(R (R Z5638 u32 32) u96 96),Z461,Z461⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z7254 u47 47) u111 111),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u53 Z2729 53),(R Z4130 u91 91)⟩,⟨⟨Z665,Z6242,Z665,Z665⟩,⟨Z1594,Z7736,Z1594,Z1594⟩,(R u124 (R u121 Z3027 121) 124),Z4642⟩,⟨⟨Z901,(R Z6650 u64 64),Z901,Z901⟩,(R Z1998 u47 47),Z3357,(R (R Z4989 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5122 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z6739 u74 74),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 (R u106 Z2115 106) 121),Z3498⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z5493 u91 91) u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1158,(R Z7043 u74 74),Z1158,Z1158⟩,Z2469,Z3835⟩,⟨⟨(R u4 Z555 4),(R Z5852 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R (R (R Z7396 u47 47) u64 64) u111 111),Z1473,Z1473⟩,(R u53 Z2821 53),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨Z732,Z6366,Z732,Z732⟩,⟨Z1802,(R (R Z7849 u47 47) u111 111),Z1802,Z1802⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5239 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z6789,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2198,Z3583⟩,⟨⟨Z334,(R (R (R Z5589 u32 32) u96 96) u102 102),Z334,Z334⟩,⟨(R u120 Z1218 120),(R Z7086 u74 74),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2585,Z3882⟩,⟨⟨Z609,(R Z6098 u64 64),Z609,Z609⟩,⟨Z1507,(R (R Z7480 u47 47) u111 111),Z1507,Z1507⟩,(R u57 Z2921 57),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z762,(R Z6446 u64 64),Z762,Z762⟩,(R u68 Z1851 68),(R (R Z3205 u118 118) u122 122),(R (R Z4883 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5333 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,Z6848,Z1088,Z1088⟩,(R u124 (R u106 Z2282 106) 124),Z3683⟩,⟨⟨(R u68 Z379 68),(R (R Z5620 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z7169 u64 64) u74 74),Z1288,Z1288⟩,(R u120 Z2693 120),(R Z4014 u78 78)⟩,⟨⟨Z653,(R (R Z6166 u64 64) u74 74),Z653,Z653⟩,⟨(R Z1551 u78 78),(R (R Z7602 u47 47) u111 111),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R (R u121 Z2945 121) u122 122),(R Z4478 u102 102)⟩,⟨⟨(R u65 Z851 65),Z6578,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1911 117),(R u124 (R u120 Z3295 120) 124),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1124 u118 118),Z6942,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2347 u111 111),Z3758⟩,⟨⟨Z493,(R (R Z5652 u32 32) u96 96),Z493,Z493⟩,⟨Z1346,(R (R Z7290 u47 47) u111 111),Z1346,Z1346⟩,(R u117 Z2747 117),Z4190⟩,⟨⟨Z669,Z6266,Z669,Z669⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7751 u47 47) u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u121 Z3039 121),Z4674⟩,⟨⟨Z914,(R (R Z6678 u47 47) u111 111),Z914,Z914⟩,Z2004,Z3386,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z6747 u64 64) u74 74),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 Z2123 121),Z3531⟩,⟨⟨Z302,(R (R Z5512 u32 32) u96 96),Z302,Z302⟩,⟨Z1169,(R Z7058 u74 74),Z1169,Z1169⟩,(R (R Z2478 u47 47) u64 64),Z3861⟩,⟨⟨(R u4 Z563 4),Z5978,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R (R Z7441 u47 47) u111 111),Z1479,Z1479⟩,(R u120 Z2904 120),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z739,Z6394,Z739,Z739⟩,Z1814,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5245 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z6796,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2224,Z3593⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z7109 u74 74),Z1235,Z1235⟩,(R Z2610 u122 122),Z3886⟩,⟨⟨Z637,(R Z6118 u74 74),Z637,Z637⟩,⟨Z1517,Z7492,Z1517,Z1517⟩,(R u57 Z2928 57),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R Z784 u32 32),(R Z6490 u64 64),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u68 Z1859 68),(R (R Z3232 u47 47) u64 64),(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5344 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z6878 u47 47) u111 111),Z1101,Z1101⟩,(R Z2318 u47 47),Z3718⟩,⟨⟨(R u1 Z392 1),(R (R Z5626 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z7192,Z1305,Z1305⟩,(R u124 (R u120 Z2703 120) 124),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z657,Z6190,Z657,Z657⟩,⟨Z1565,(R Z7659 u64 64),Z1565,Z1565⟩,Z2999,Z4534⟩,⟨⟨Z882,Z6606,Z882,Z882⟩,(R Z1919 u102 102),Z3331,Z4978⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1128 u118 118),(R Z6970 u64 64),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2352,Z3775⟩,⟨⟨Z520,(R (R Z5687 u102 102) u112 112),Z520,Z520⟩,⟨Z1363,Z7303,Z1363,Z1363⟩,(R u117 Z2751 117),(R Z4228 u112 112)⟩,⟨⟨Z676,(R (R Z6282 u47 47) u111 111),Z676,Z676⟩,⟨(R u65 Z1692 65),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 Z3086 124),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨Z924,(R (R (R Z6706 u47 47) u64 64) u111 111),Z924,Z924⟩,(R (R Z2027 u111 111) u119 119),Z3418,(R Z5066 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5102 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z6718,(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2055 u56 56),Z3445⟩,⟨⟨(R u65 Z218 65),(R Z5462 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1143,Z6992,Z1143,Z1143⟩,Z2363,Z3787⟩,⟨⟨(R Z543 u91 91),(R Z5797 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u124 Z1435 124),Z7353,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u53 Z2761 53),Z4278⟩,⟨⟨Z710,Z6322,Z710,Z710⟩,⟨Z1712,(R (R (R Z7795 u47 47) u64 64) u111 111),Z1712,Z1712⟩,(R u124 Z3097 124),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5214 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z6769,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u106 Z2164 106),Z3547⟩,⟨⟨Z321,(R (R Z5519 u32 32) u96 96),Z321,Z321⟩,⟨(R Z1181 u119 119),(R Z7072 u74 74),(R Z1181 u119 119),(R Z1181 u119 119)⟩,(R u121 (R u117 Z2538 117) 121),Z3875⟩,⟨⟨(R u68 Z589 68),(R (R Z6018 u47 47) u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z7451,Z1495,Z1495⟩,(R u120 (R (R Z2909 u118 118) u119 119) 120),(R Z4374 u102 102)⟩,⟨⟨Z752,Z6414,Z752,Z752⟩,(R u4 Z1831 4),Z3176,(R (R (R Z4836 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5292 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z6820,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2240 u111 111),Z3620⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R Z7135 u74 74),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2639,(R Z3988 u78 78)⟩,⟨⟨Z644,(R Z6142 u74 74),Z644,Z644⟩,⟨Z1533,(R Z7538 u64 64),Z1533,Z1533⟩,(R u121 Z2938 121),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z6522 u47 47) u111 111),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1871,Z3244,Z4921⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5355 u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R Z6892 u74 74),Z1107,Z1107⟩,Z2328,Z3733⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z7220,Z1325,Z1325⟩,(R u53 Z2724 53),Z4114⟩,⟨⟨Z662,(R (R Z6222 u47 47) u111 111),Z662,Z662⟩,⟨Z1571,Z7733,Z1571,Z1571⟩,(R u57 Z3014 57),Z4602⟩,⟨⟨Z895,Z6634,Z895,Z895⟩,Z1977,Z3352,(R (R (R Z4984 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5119 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z6732 u74 74),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2083,Z3472⟩,⟨⟨Z249,(R (R Z5488 u91 91) u112 112),Z249,Z249⟩,⟨Z1155,(R (R Z7031 u47 47) u111 111),Z1155,Z1155⟩,(R (R (R Z2398 u78 78) u102 102) u112 112),Z3809⟩,⟨⟨(R u4 Z548 4),Z5823,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,Z7366,Z1470,Z1470⟩,(R u53 Z2818 53),Z4310⟩,⟨⟨Z717,Z6350,Z717,Z717⟩,⟨Z1782,(R (R (R Z7841 u47 47) u64 64) u111 111),Z1782,Z1782⟩,(R u124 (R Z3101 u122 122) 124),(R (R Z4808 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z6778 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R u106 (R Z2187 u74 74) 106) u122 122),Z3575⟩,⟨⟨Z330,(R Z5571 u112 112),Z330,Z330⟩,⟨Z1211,(R Z7080 u74 74),Z1211,Z1211⟩,Z2574,Z3879⟩,⟨⟨Z599,Z6038,Z599,Z599⟩,⟨Z1499,(R (R Z7458 u47 47) u111 111),Z1499,Z1499⟩,(R u57 Z2917 57),Z4402⟩,⟨⟨(R Z756 u111 111),Z6430,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u4 Z1837 4),(R Z3182 u64 64),(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R Z6845 u47 47) u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2266 u42 42) u60 60),Z3675⟩,⟨⟨(R u68 Z373 68),(R (R Z5617 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z7142 u47 47) u74 74) u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2665 u119 119),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z648 u78 78),(R (R (R Z6158 u47 47) u74 74) u111 111),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1548 u96 96),Z7579,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u121 Z2942 121),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),Z6546,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u53 Z1881 53),(R (R Z3263 u111 111) u119 119),Z4938⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,Z6919,Z1114,Z1114⟩,(R Z2344 u111 111),Z3739⟩,⟨⟨(R Z462 u42 42),(R (R Z5642 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z7262 u47 47) u111 111),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,(R u53 Z2732 53),Z4134⟩,⟨⟨Z666,Z6250,Z666,Z666⟩,⟨Z1595,Z7737,Z1595,Z1595⟩,(R u124 (R u121 Z3028 121) 124),(R Z4656 u112 112)⟩,⟨⟨Z908,Z6654,Z908,Z908⟩,(R Z2001 u47 47),Z3373,(R (R Z4990 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5125 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z6744 u74 74),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 (R u106 Z2117 106) 121),Z3501⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z5501 u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1160,(R Z7044 u74 74),Z1160,Z1160⟩,Z2472,Z3837⟩,⟨⟨(R u4 Z557 4),Z5903,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1474,Z7402,Z1474,Z1474⟩,(R u53 Z2822 53),(R Z4326 u91 91)⟩,⟨⟨Z733,Z6374,Z733,Z733⟩,⟨Z1803,(R (R (R Z7850 u47 47) u64 64) u111 111),Z1803,Z1803⟩,(R u57 (R u53 Z3116 53) 57),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z6790 u47 47) u111 111),Z1023,Z1023⟩,Z2204,Z3586⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),(R (R Z7094 u64 64) u74 74),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2602,Z3883⟩,⟨⟨Z615,(R Z6106 u74 74),Z615,Z615⟩,⟨Z1508,(R (R Z7483 u47 47) u111 111),Z1508,Z1508⟩,(R u57 Z2922 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z780,Z6458,Z780,Z780⟩,(R u68 Z1853 68),(R (R Z3206 u118 118) u122 122),(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,Z6852,Z1090,Z1090⟩,(R u124 (R u106 Z2284 106) 124),Z3684⟩,⟨⟨Z384,(R (R Z5623 u32 32) u96 96),Z384,Z384⟩,⟨Z1299,(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),Z1299,Z1299⟩,(R u124 Z2694 124),(R Z4032 u78 78)⟩,⟨⟨Z654,Z6170,Z654,Z654⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7604 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u57 Z2951 57),(R Z4494 u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R Z6590 u47 47) u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u117 Z1913 117),(R u124 (R u120 Z3301 120) 124),(R (R Z4959 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1125 u118 118),(R (R Z6943 u47 47) u111 111),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2348,Z3759⟩,⟨⟨Z512,(R (R Z5656 u102 102) u112 112),Z512,Z512⟩,⟨Z1347,(R (R (R Z7291 u47 47) u64 64) u111 111),Z1347,Z1347⟩,(R u117 Z2748 117),(R Z4194 u91 91)⟩,⟨⟨Z670,Z6270,Z670,Z670⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7756 u47 47) u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u124 Z3083 124),Z4690⟩,⟨⟨Z915,Z6682,Z915,Z915⟩,Z2007,Z3390,(R Z5041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5176 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z6749,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u121 Z2125 121),Z3533⟩,⟨⟨Z303,(R (R Z5513 u32 32) u96 96),Z303,Z303⟩,⟨(R Z1177 u119 119),(R Z7059 u74 74),(R Z1177 u119 119),(R Z1177 u119 119)⟩,(R Z2480 u64 64),Z3866⟩,⟨⟨(R u4 Z564 4),Z5994,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,Z7444,Z1481,Z1481⟩,(R u120 Z2905 120),(R Z4346 u91 91)⟩,⟨⟨Z742,(R Z6398 u64 64),Z742,Z742⟩,Z1815,(R u121 (R u117 Z3142 117) 121),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5246 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z6797,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2225,Z3594⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R Z7128 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2611 u118 118) u122 122),Z3911⟩,⟨⟨Z638,(R Z6126 u74 74),Z638,Z638⟩,⟨Z1518,(R Z7500 u64 64),Z1518,Z1518⟩,(R u57 Z2929 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6492 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u68 Z1860 68),(R Z3233 u64 64),(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R Z6880 u64 64),Z1102,Z1102⟩,(R Z2319 u47 47),Z3719⟩,⟨⟨(R u1 Z398 1),(R (R Z5627 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R (R Z7199 u47 47) u111 111),Z1310,Z1310⟩,(R u124 Z2706 124),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z658,Z6194,Z658,Z658⟩,⟨Z1566,(R (R Z7682 u47 47) u111 111),Z1566,Z1566⟩,(R u57 Z3010 57),Z4546⟩,⟨⟨Z885,(R (R Z6618 u47 47) u111 111),Z885,Z885⟩,Z1931,Z3337,(R (R (R Z4979 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z6972,Z1129,Z1129⟩,Z2356,Z3776⟩,⟨⟨Z526,(R (R Z5688 u102 102) u112 112),Z526,Z526⟩,⟨Z1367,(R (R Z7304 u47 47) u111 111),Z1367,Z1367⟩,(R (R (R u117 Z2752 117) u118 118) u119 119),Z4230⟩,⟨⟨Z705,(R (R Z6284 u47 47) u111 111),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z7779 u47 47) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 Z3087 124),(R Z4750 u78 78)⟩,⟨⟨Z935,(R (R (R Z6708 u47 47) u64 64) u111 111),Z935,Z935⟩,(R (R Z2028 u111 111) u119 119),Z3422,(R (R Z5075 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19512 ok19512)
