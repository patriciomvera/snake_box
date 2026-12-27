import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s28885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 10671579275) (lf 7822284265248361283614) (lf 10671579275) (lf 10671579275)) (node (lf 864792845361676440) (lf 846770197963816974) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564270233) (lf 1062953978012991550) (lf 14564270233) (lf 14564270233))) (node (node (lf 79790579942186610048679940) (lf 3490121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 104464745218086) (lf 106115691389105) (lf 106115691389105)) (lf 15638241477)) (node (node (lf 918813498284261508) (lf 878294296514854936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577771) (lf 116011631607876) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 6494019616045590200356) (lf 128106595131529) (lf 128106595131529)) (lf 1067481769849749676)) (node (node (lf 15944596496403) (lf 109960827043856) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995944592) (lf 114358605185036) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523156041) (lf 936852087995236394) (lf 44535523156041) (lf 44535523156041)) (lf 8389615675))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 105564391079976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 102816351084699) (lf 93468420816916) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 1098982775300456510) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 1098994316951322636) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 134151828045866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015)) (node (node (lf 113810124972175) (lf 1597468) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 6493893499862860808200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 846774597486788644) (lf 1679437) (lf 1679437)) (lf 7315726385)) (node (node (lf 99516071190661) (lf 112160387203096) (lf 99516071190661) (lf 99516071190661)) (node (lf 1089973376418857106) (lf 7010528436916257636364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912656949392) (lf 103366442483760) (lf 114912656949392) (lf 114912656949392)) (lf 1711436586065690716))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 7084387492795500675124) (lf 1466531) (lf 1466531)) (node (lf 139100905971885) (lf 7010555462912068419604) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353237) (lf 8781695118660283990078) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 1728700) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 12752191550) (lf 1630279) (lf 1630279)) (lf 128108541313192)) (node (node (lf 26939175837705) (lf 12080930868) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436175) (lf 6494001586253917896712) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323589) (lf 8707800041680603316260) (lf 130306155323589) (lf 130306155323589)) (lf 9224480056519836713138)) (node (node (lf 10268893331) (lf 11543085084) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573477) (lf 1062950676525318156) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 9002866888664269963312) (lf 121510330671253) (lf 121510330671253)) (lf 2023615))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 105565599039546) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516127) (lf 93469494558756) (lf 516127) (lf 516127)) (lf 1925315)) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 116011094556710) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 127556100358206) (lf 57729259970569) (lf 57729259970569)) (lf 1941613)) (node (node (lf 114910844559497) (lf 14227767363) (lf 114910844559497) (lf 114910844559497)) (node (lf 532529) (lf 6493893502061884063756) (lf 532529) (lf 532529)) (node (lf 100949364644900102929465414) (lf 936852087726800934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664330421)) (node (node (lf 101715094446217) (lf 1135020364117164060) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 91268994875406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728711) (lf 1062950679075455026) (lf 1728711) (lf 1728711)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 837756402512576650) (lf 113260301500446) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909034) (lf 7010555459613533536270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007709) (lf 1044949475108126800) (lf 1007709) (lf 1007709))) (node (node (lf 79791760605869320014209030) (lf 3490125) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 138552156323916) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559225) (lf 130853024677926) (lf 12953559225) (lf 12953559225)) (lf 15906676901)) (node (node (lf 918828891648401540) (lf 10939990040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 130856045215854) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560226109437932765320) (lf 7674611236765148987428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999)) (node (node (lf 29139004497941) (lf 864774695634042904) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 134149814779916) (lf 3959857203) (lf 3959857203)) (node (lf 5436465169) (lf 1098981674580869162) (lf 5436465169) (lf 5436465169)) (lf 16980599027))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 87421510402190) (lf 116559507521576) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224227824150620029082) (lf 129752305074196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1044949475376562256) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 1098994317085540366) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 107763951239216) (lf 125907840344261) (lf 125907840344261)) (lf 1908841)) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228259883) (lf 93467615510536) (lf 4228259883) (lf 4228259883)) (node (lf 100344827939109294114947140) (lf 936849888569327652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657385143260479536)) (node (node (lf 810731505810817156) (lf 9298113859841822457880) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 7010555458514021908492) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 1062950678941237296) (lf 1728707) (lf 1728707)) (lf 16980598973))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 7822284277342989189172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 846774596413046804) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 778271) (lf 8707908152260916215888) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 3020251147) (lf 14161576004) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 15839199340) (lf 15503794375) (lf 15503794375)) (lf 7181262891)) (node (node (lf 10035389090457605750796) (lf 864793393975787578) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11142328850567661961254) (lf 846770197561163784) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 130306155323533) (lf 846773498109362214) (lf 130306155323533) (lf 130306155323533)) (lf 7852679221)) (node (node (lf 10671546503) (lf 864793387331960860) (lf 10671546503) (lf 10671546503)) (node (lf 134702859493557) (lf 936852085981970444) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 8560226095687728234544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2064576))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 113262180548666) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 12617809956) (lf 12819325087) (lf 12819325087)) (lf 8929278100447367282850)) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 116011094638640) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527523827993837576) (lf 114362363281476) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7315497005)) (node (node (lf 936845489248256140) (lf 83572547584016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477613) (lf 828743704692031500) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 828759099868315690) (lf 114912858300559) (lf 114912858300559)) (lf 1103514964915290292)) (node (node (lf 972878684850667668) (lf 92369580261406) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 170428463464470) (lf 12617629710) (lf 170428463464470) (lf 170428463464470)) (node (lf 1630359) (lf 1071960077353467954) (lf 1630359) (lf 1630359)) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 1279072873654468620) (lf 94569274638376) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105016045559979) (lf 1044936278150021134) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007699) (lf 1062977067757174888) (lf 1007699) (lf 1007699))) (node (node (lf 110510650499207) (lf 3457359) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940892388331929608) (lf 116010825875464) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 565315) (lf 12349423658) (lf 565315) (lf 565315)) (lf 7047274567)) (node (node (lf 5301739535) (lf 89620801110044) (lf 5301739535) (lf 5301739535)) (node (lf 130304007577765) (lf 1071984268823871592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 846773497975144484) (lf 1663051) (lf 1663051)) (lf 131407344877774)) (node (node (lf 46731190509573) (lf 94568200896536) (lf 46731190509573) (lf 46731190509573)) (node (lf 7717937171) (lf 846766899294666764) (lf 7717937171) (lf 7717937171)) (node (lf 5436416017) (lf 8707908131370195288106) (lf 5436416017) (lf 5436416017)) (lf 2056427))) (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 9297969755648862617644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 846766899831537684) (lf 106115557187765) (lf 106115557187765)) (node (lf 1126020867216195738) (lf 1071984267280367720) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 1062965520469164052) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111747289221) (lf 130853695766576) (lf 117111747289221) (lf 117111747289221)) (lf 860233)) (node (node (lf 927828394254614662) (lf 13087604776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 104462731952136) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114897932) (lf 855787294299766820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1990771)) (node (node (lf 954862087049461892) (lf 927828389891653660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387172460461703188) (lf 828760197366693900) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 64327135043605) (lf 936852088397889584) (lf 64327135043605) (lf 64327135043605)) (lf 16980484317))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 7822320306140008218676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 936849887495585812) (lf 4362592315) (lf 4362592315)) (lf 1990885)) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 102815948431499) (lf 15839420524) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 13154877508) (lf 15503777927) (lf 15503777927)) (lf 15906726091)) (node (node (lf 97316511015053) (lf 12886237248) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 9002812823478508863496) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 7010564480006927826982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533)) (node (node (lf 10330573011789929414664) (lf 927847081589604380) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 1098981672567603212) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 8781695110963702595632) (lf 729111) (lf 729111)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 7822320312737077985344) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028272) (lf 127554355527716) (lf 175926223028272) (lf 175926223028272)) (lf 7852630117)) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 1098994319367241776) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 129757942218856) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639725)) (node (node (lf 10134659219) (lf 7084261372214724771856) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 91268860657676) (lf 4362477585) (lf 4362477585)) (node (lf 131405532717199) (lf 828760199379959850) (lf 131405532717199) (lf 131405532717199)) (lf 2023655)) (node (node (lf 1269787) (lf 7084360459103108497438) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 127552879132686) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 9003074055346641010738) (lf 5973385289) (lf 5973385289)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 10551960965571011592206) (lf 98967321215016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399583387) (lf 1044938477173276686) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 1099008063799459948) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 950349690724188172) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 114360618450986) (lf 1663171) (lf 1663171)) (lf 15638257863)) (node (node (lf 87420906365067) (lf 107214463729692) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 6493884492663606050824) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8707655926492527198244) (lf 13758980235) (lf 13758980235)) (lf 7449944145)) (node (node (lf 83418980840616371454885892) (lf 102264782405656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 837768498751226002) (lf 8560036924712169029644) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912724066449) (lf 8560090987698906873904) (lf 114912724066449) (lf 114912724066449)) (lf 2072701))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 112161729380396) (lf 417827) (lf 417827)) (node (lf 139100906021037) (lf 846770198366470164) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 8560172060188781084734) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 14161412144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7822338331541218279556) (lf 104465550524466) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108608430249)) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 2886000655) (lf 6493992579054663139336) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871749) (lf 1071960076413943844) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147)) (node (node (lf 204823) (lf 954855485616750620) (lf 204823) (lf 204823)) (node (lf 134702591025331) (lf 8707664920497642422284) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 7674701315354766327856) (lf 134704738771141) (lf 134704738771141)) (lf 9335178535360133824700))) (node (node (node (lf 4764852231) (lf 3440955) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 113261777895476) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 1098981673104474132) (lf 4362592287) (lf 4362592287)) (lf 1990887)) (node (node (lf 24740957888523) (lf 3424633) (lf 24740957888523) (lf 24740957888523)) (node (lf 1053936882281627786) (lf 116011094540324) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120453641) (lf 15973449838) (lf 44535120453641) (lf 44535120453641)) (lf 16040943787)) (node (node (lf 114910844559503) (lf 13691805772) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477609) (lf 882808890184990728) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 936849888703545382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576213)) (node (node (lf 1261056275853246472) (lf 954873077803057180) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6936804533563976614036) (lf 8560226075896518934540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777875) (lf 103366442500146) (lf 1777875) (lf 1777875)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 126455045701766) (lf 9298086860234290741312) (lf 126455045701766) (lf 126455045701766)) (node (lf 21475369008) (lf 93469628776486) (lf 21475369008) (lf 21475369008)) (lf 7852564517)) (node (node (lf 112709673787525) (lf 9663963152) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786292748) (lf 14161510584) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 128107132035269) (lf 134156257230956) (lf 128107132035269) (lf 128107132035269)) (lf 130307497500845)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 12349177868) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071971074416656526) (lf 936849888971980842) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 206715971502168)) (node (node (lf 2080595987) (lf 7084387480700872769566) (lf 2080595987) (lf 2080595987)) (node (lf 105565532881064) (lf 828752500919402510) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973286937) (lf 130854501679214) (lf 5973286937) (lf 5973286937)) (lf 3277077))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 105563719991326) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 7674611224670521081870) (lf 1531963) (lf 1531963)) (node (lf 119311240331416) (lf 1071961177267748926) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575609) (lf 114360350015526) (lf 12953575609) (lf 12953575609)) (lf 15638241445)) (node (node (lf 7527046280383705464964) (lf 878296495538143256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 116012436914256) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668971721) (lf 828755800930730020) (lf 128107668971721) (lf 128107668971721)) (lf 1135037413930401964)) (node (node (lf 46730922074131) (lf 112159850332176) (lf 46730922074131) (lf 46730922074131)) (node (lf 105564995911824) (lf 127552744914956) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465229) (lf 1044938479052324906) (lf 5436465229) (lf 5436465229)) (lf 8255332411))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 87421577519247) (lf 109962437656616) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001260109995) (lf 97866467393556) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 936856487249707076) (lf 1810587) (lf 1810587))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 14161133582) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 12349472816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927)) (node (node (lf 113810124955787) (lf 10603487262) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 828743704423596040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 103366442385444) (lf 59928820162629) (lf 59928820162629)) (lf 7315529777)) (node (node (lf 117108257235077) (lf 9298077831044803428376) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 8707628891700623392780) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 855785096081817648) (lf 696403) (lf 696403)) (lf 1711436585663037532))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 864795044787683500) (lf 8707655917696434176020) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16980353229) (lf 9003056047545201262654) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 12751364158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302198343) (lf 13154844740) (lf 5302198343) (lf 5302198343)) (lf 128108407095464)) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228177935) (lf 828753600028393480) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 8781587017975575740452) (lf 114912724033677) (lf 114912724033677)) (lf 2007157)) (node (node (lf 10671562903) (lf 837768490630152220) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573461) (lf 1098979473544347660) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 8560172052492199690288) (lf 134704470204565) (lf 134704470204565)) (lf 1958079))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9298023806540972556346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405471) (lf 96768029491236) (lf 106115691405471) (lf 106115691405471)) (lf 1925283)) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 1044951123167608870) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 129755123646526) (lf 57729796874249) (lf 57729796874249)) (lf 7315742797)) (node (node (lf 792713258540826760) (lf 14228676692) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 401425) (lf 828740406157099020) (lf 401425) (lf 401425)) (node (lf 100949364644900102929465358) (lf 1098981674312433702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135041812513980628)) (node (node (lf 119309428007061) (lf 14227767324) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002857885867424645268) (lf 93468018163726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023635) (lf 1098979476094484530) (lf 2023635) (lf 2023635)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 1279038238836817932) (lf 116558836432926) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909018) (lf 7674638246268285353998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761883) (lf 1062963873617641552) (lf 761883) (lf 761883))) (node (node (lf 79791760605869320014209028) (lf 3359055) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 138552290541646) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559217) (lf 134151559610406) (lf 12953559217) (lf 12953559217)) (lf 16443547845)) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 134154580099188) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 8707628904894762926116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 909391)) (node (node (lf 46731190542357) (lf 10200776728) (lf 46731190542357) (lf 46731190542357)) (node (lf 7717953587) (lf 6272631652368769122316) (lf 7717953587) (lf 7717953587)) (node (lf 5436448841) (lf 8560226092389193351210) (lf 5436448841) (lf 5436448841)) (lf 16980599019))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 104464276209814) (lf 138549740404776) (lf 104464276209814) (lf 104464276209814)) (node (lf 9224227824150619963546) (lf 134150351650836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1062963873886077008) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3490139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 14161182740) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 114361021104176) (lf 112713432342661) (lf 112713432342661)) (lf 860263)) (node (node (lf 927820697673220230) (lf 11274616867) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686607) (lf 96766150443016) (lf 3288686607) (lf 3288686607)) (node (lf 100344237589254090412032012) (lf 1044936279626416164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657385143260282928)) (node (node (lf 954846693886673028) (lf 138548666662936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 7674638245168773726220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1071957878195994672) (lf 1990867) (lf 1990867)) (lf 16980549869))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 105565196386356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1135012671898681516) (lf 7010564470111323176980) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 8781695128555888640080) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 3959775243) (lf 14161674320) (lf 3959775243) (lf 3959775243)) (node (lf 13490512007) (lf 15973417070) (lf 13490512007) (lf 13490512007)) (lf 109412288176133265261412394)) (node (node (lf 10035389090457605750792) (lf 12483584058) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142328842870677880846) (lf 828759097586614280) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130306960629957) (lf 7010555472807673069606) (lf 130306960629957) (lf 130306960629957)) (lf 8389566565)) (node (node (lf 711652314142883974) (lf 954865381221548060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 1044938477039058956) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 8707800048277673082928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 335911) (lf 116560715481146) (lf 335911) (lf 335911)) (node (lf 105565935583390) (lf 104464611000356) (lf 105565935583390) (lf 105565935583390)) (lf 7852597349)) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 950367285326413872) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 129755526299716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68726792233005)) (node (node (lf 936845489248256136) (lf 864770297587531792) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288702993) (lf 846758103201513484) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 846773498377797674) (lf 114912858267791) (lf 114912858267791)) (lf 9298262528114529304756)) (node (node (lf 7969822186296669536392) (lf 9297915704756752678942) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 170427658059798) (lf 104463134605326) (lf 170427658059798) (lf 170427658059798)) (node (lf 2023575) (lf 1098981675117740082) (lf 2023575) (lf 2023575)) (lf 3375377)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 10478164980977407000588) (lf 7379508369780556333096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559963) (lf 1098979473678565390) (lf 105016045559963) (lf 105016045559963)) (node (lf 679963) (lf 1071984267011932264) (lf 679963) (lf 679963))) (node (node (lf 92919001325703) (lf 3490127) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 116011094310920) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 12617859114) (lf 581699) (lf 581699)) (lf 7047274535)) (node (node (lf 5301723147) (lf 92369915805724) (lf 5301723147) (lf 5301723147)) (node (lf 103915728511117) (lf 1099008065611399276) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 7010555471708161441828) (lf 5302231115) (lf 5302231115)) (lf 7449976937)) (node (node (lf 46732801187861) (lf 7084360455804573614104) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319405306755432466) (lf 7010501415318493364236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 9003074050948594499626) (lf 114912858317001) (lf 114912858317001)) (lf 2056379))) (node (node (node (lf 2483200005) (lf 3375405) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 102266124582956) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 9002749779680795328532) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 1099005865044639848) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 14161313828) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840311429) (lf 134152230699056) (lf 125907840311429) (lf 125907840311429)) (lf 860201)) (node (node (lf 1187857) (lf 837764099630121004) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 114358336749576) (lf 7449485351) (lf 7449485351)) (node (lf 114912724082885) (lf 936852087592583204) (lf 114912724082885) (lf 114912724082885)) (lf 7852679219)) (node (node (lf 954862087250813060) (lf 954849988058529820) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447603) (lf 846774595876175884) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632900) (lf 1044938479454978096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980484285))) (node (node (node (lf 2617319431) (lf 3506487) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244511) (lf 1062950677062189076) (lf 35738356244511) (lf 35738356244511)) (lf 1876163)) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 15973638254) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 13960183888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726059)) (node (node (lf 114908697059469) (lf 12885450816) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477613) (lf 1044936277747367944) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 9002812839971183280166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461)) (node (node (lf 1261056275853262868) (lf 954868679756480540) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 134702859460773) (lf 8560145011103226118156) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 9003056039848619868208) (lf 680007) (lf 680007)) (lf 3326211))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 13745036271623) (lf 13745036271623)) (node (lf 92370185240710) (lf 109964048269376) (lf 92370185240710) (lf 92370185240710)) (node (lf 21475369022) (lf 129753378816036) (lf 21475369022) (lf 21475369022)) (lf 7315693637)) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 116011094655026) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 130857453863016) (lf 110514274869385) (lf 110514274869385)) (lf 130307900154029)) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 93467883945996) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405532684431) (lf 8707664936990316838954) (lf 131405532684431) (lf 131405532684431)) (lf 206715971502168)) (node (node (lf 2080612379) (lf 7527082316872943042590) (lf 2080612379) (lf 2080612379)) (node (lf 106115288703129) (lf 129751902421006) (lf 106115288703129) (lf 106115288703129)) (node (lf 729173) (lf 104466222612542) (lf 729173) (lf 729173)) (lf 3490065)))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399830) (lf 102265856147496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 8560226076996030562318) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 882809993186279486) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222823) (lf 950357387305697292) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 127554758180906) (lf 1613893) (lf 1613893)) (lf 15638257831)) (node (node (lf 113809185431691) (lf 286748) (lf 113809185431691) (lf 113809185431691)) (node (lf 6936768500368374268044) (lf 6567671468958578475016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 8781442902787499622436) (lf 15772278987) (lf 15772278987)) (lf 7449944113)) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 1089973376486105250) (lf 6494019602851450667020) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912791199944) (lf 8707664940288851722288) (lf 114912791199944) (lf 114912791199944)) (lf 14020088513050675347548))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 113261241024556) (lf 1351843) (lf 1351843)) (node (lf 106115557138605) (lf 8707628896098669903892) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241755165) (lf 8560226103384309628990) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034123428) (lf 11811938352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 129754318340146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108474212521)) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449436199) (lf 828752500516749320) (lf 7449436199) (lf 7449436199)) (node (lf 112713566560397) (lf 1098981674178215972) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515)) (node (node (lf 188435) (lf 11274616860) (lf 188435) (lf 188435)) (node (lf 103915996995749) (lf 103366442188812) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 8560145030894435418160) (lf 119311307415701) (lf 119311307415701)) (lf 2056431))) (node (node (node (lf 4765048839) (lf 3522875) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 516155) (lf 8560145015501272629268) (lf 516155) (lf 516155)) (lf 1892547)) (node (node (lf 42334217674763) (lf 3449251) (lf 42334217674763) (lf 42334217674763)) (node (lf 8633913990596238000266) (lf 1062965521542905892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 16376103028) (lf 57729259986953) (lf 57729259986953)) (lf 16846250155)) (node (node (lf 97316510998665) (lf 13826023502) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288670225) (lf 936852085713534984) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 1044936279760633894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664576181)) (node (node (lf 84122774184073) (lf 13422362652) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759972) (lf 9003074034455920082956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777863) (lf 855785096216035378) (lf 1777863) (lf 1777863)) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 106115691421881) (lf 96768163708966) (lf 106115691421881) (lf 106115691421881)) (lf 6778560549)) (node (node (lf 112711552868493) (lf 9664225296) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786243596) (lf 12617973855) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912455598217) (lf 6494001601647080685604) (lf 114912455598217) (lf 114912455598217)) (lf 139104127393965)) (node (node (lf 12013756563) (lf 102264245534736) (lf 12013756563) (lf 12013756563)) (node (lf 864788446778294416) (lf 12617613324) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1071971074416623758) (lf 1062950678538584106) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 25233784920)) (node (node (lf 2080595979) (lf 7822257243650597011486) (lf 2080595979) (lf 2080595979)) (node (lf 105565532881048) (lf 846766899428884494) (lf 105565532881048) (lf 105565532881048)) (node (lf 729113) (lf 134153036562548) (lf 729113) (lf 729113)) (lf 3293461))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 1106053) (lf 1106053)) (node (lf 12550627475) (lf 109961766567966) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 828759097989267470) (lf 34638576115755) (lf 34638576115755)) (node (lf 761939) (lf 1098982775032021054) (lf 761939) (lf 761939))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 138551887888456) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575601) (lf 127554489745446) (lf 12953575601) (lf 12953575601)) (lf 16443613413)) (node (node (lf 918828891648401546) (lf 864780748853870616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 127557510332520) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 846770199440212004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9298226494919463764140)) (node (node (lf 46731190509587) (lf 116557896908816) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446778294416) (lf 129751768203276) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523155985) (lf 1062952877561839658) (lf 44535523155985) (lf 44535523155985)) (lf 8255266875))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 105014032031887) (lf 112161460944936) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 12349243412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 1044942878306795588) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 116010825924622) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 12617908272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959)) (node (node (lf 113810124955783) (lf 10940039198) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707709976289488437388) (lf 90169080578056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 855785095276511268) (lf 59928820162573) (lf 59928820162573)) (lf 7047094321)) (node (node (lf 117110136316053) (lf 113259898847256) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 828759097855049740) (lf 29140480991253) (lf 29140480991253)) (node (lf 942163) (lf 936849889374634032) (lf 942163) (lf 942163)) (lf 16980599029))) (node (node (node (lf 13221601413) (lf 3309875) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 7527136372163099492404) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898730676) (lf 9002803822876323872788) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 138553297895628) (lf 8781713133058793504830) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 14161526846) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 13960151120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449976939)) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449600039) (lf 8560036922513145774088) (lf 7449600039) (lf 7449600039)) (node (lf 130306960662733) (lf 846770199574429734) (lf 130306960662733) (lf 130306960662733)) (lf 8389566579)) (node (node (lf 10268893319) (lf 864790088797028380) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 855787292689154060) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 8707746005082144538672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 137455464202430))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 109963645616186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 97867541135396) (lf 12953575611) (lf 12953575611)) (lf 1990851)) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416811) (lf 950357389721616432) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 130854635290686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389501005)) (node (node (lf 936828446616682632) (lf 16912769148) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288703017) (lf 846754804666581004) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 8560145025396877279270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041812513980596)) (node (node (lf 828746454143238280) (lf 16912449564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228276263) (lf 96766553096206) (lf 4228276263) (lf 4228276263)) (node (lf 1728663) (lf 882808893003563058) (lf 1728663) (lf 1728663)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 10478164980977407000588) (lf 9298113863140357341214) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 855785093800116238) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007711) (lf 1071971072872398928) (lf 1007711) (lf 1007711))) (node (node (lf 84122371432583) (lf 3408207) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 138552693194836) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 96768432144426) (lf 12953526449) (lf 12953526449)) (lf 16443547813)) (node (node (lf 2080514063) (lf 13087473688) (lf 2080514063) (lf 2080514063)) (node (lf 103915728511141) (lf 1062965523690389572) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769480) (lf 6567833613938326896676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943823)) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 6493992581253686394892) (lf 3959840787) (lf 3959840787)) (node (lf 44535388905489) (lf 8707800044979138199594) (lf 44535388905489) (lf 44535388905489)) (lf 16980598971))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 104464276209806) (lf 7527082324569524437036) (lf 104464276209806) (lf 104464276209806)) (node (lf 9224218816401005428890) (lf 6493992585651732906004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 1071971073140834384) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 950356288330924052) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377215173) (lf 127555160834096) (lf 125908377215173) (lf 125908377215173)) (lf 7047274537)) (node (node (lf 927828394321764490) (lf 11275624488) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485355) (lf 12349145096) (lf 7449485355) (lf 7449485355)) (node (lf 100344827885064449117683724) (lf 1062950678135930916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657385142991847472)) (node (node (lf 954862087250813074) (lf 837756396002066460) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1387137825643986964) (lf 8560081960708442816524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 1098979475960266800) (lf 1728659) (lf 1728659)) (lf 16980549853))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 9298023803242437673012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 103366442254356) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8781713142954398154832) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 7181131819) (lf 15570985064) (lf 7181131819) (lf 7181131819)) (node (lf 15503843527) (lf 16376070260) (lf 15503843527) (lf 15503843527)) (lf 16040960235)) (node (node (lf 10035389090457605734408) (lf 13087752250) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11142328850567661961230) (lf 8560081958509419560968) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886822541) (lf 8560081975002093977638) (lf 130305886822541) (lf 130305886822541)) (lf 8389566549)) (node (node (lf 1253401) (lf 12482723868) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 1062952875548573708) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 8781587024572645507120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (node (lf 1581121) (lf 107763145932836) (lf 1581121) (lf 1581121)) (lf 7047258181)) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 950373882396278832) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 127557308317776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 110016824868412175078228012)) (node (node (lf 936845489248239752) (lf 927820693310242832) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362477609) (lf 8707529812508821061644) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 7010555475006696325162) (lf 131405666967695) (lf 131405666967695)) (lf 1135041811574325428)) (node (node (lf 972878684850667656) (lf 94568603549726) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 170428463366166) (lf 107761669537806) (lf 170428463366166) (lf 170428463366166)) (node (lf 1108004269683425430) (lf 7674701316454277955634) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 1279072873654419468) (lf 7527082322370501181480) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399648939) (lf 855787292823371790) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 1099005864776204392) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 950340894631034892) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 104465013653546) (lf 1614019) (lf 1614019)) (lf 16040927463)) (node (node (lf 2080497671) (lf 107213658325020) (lf 2080497671) (lf 2080497671)) (node (lf 130304007577741) (lf 5239505895649074839560) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 7231916400593078714404) (lf 13893214411) (lf 13893214411)) (lf 7449976913)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816485367955) (lf 8707601870102859120652) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 828760199782613040) (lf 114912858316945) (lf 114912858316945)) (lf 16846315707))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 105564659515436) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 828753600833699860) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369941) (lf 1071986466303623276) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 14161362986) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377182341) (lf 12349489202) (lf 125908377182341) (lf 125908377182341)) (lf 7047028777)) (node (node (lf 9346855575561) (lf 11543085091) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449485327) (lf 127552476479496) (lf 7449485327) (lf 7449485327)) (node (lf 130306155323595) (lf 1044938478649671716) (lf 130306155323595) (lf 130306155323595)) (lf 13651140117478999998514)) (node (node (lf 1237015) (lf 10603446300) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 7010564465713276665868) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 1062952877964492848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980353213))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 112162266251316) (lf 95119098552453) (lf 95119098552453)) (node (lf 532543) (lf 1098979474081218580) (lf 532543) (lf 532543)) (lf 1876131)) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 16376291444) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 15570796648) (lf 1646665) (lf 1646665)) (lf 16846282987)) (node (node (lf 97316511015049) (lf 13087801408) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 1098979473275912200) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 103366442401830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329169461)) (node (node (lf 10330573011789929414664) (lf 12885426204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702859460757) (lf 8707718963693170966540) (lf 134702859460757) (lf 134702859460757)) (node (lf 581655) (lf 8781713125362212110384) (lf 581655) (lf 581655)) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 3342661) (lf 40134925950983) (lf 40134925950983)) (node (lf 126455112851618) (lf 112163071557696) (lf 126455112851618) (lf 126455112851618)) (node (lf 175926223028272) (lf 130852890460196) (lf 175926223028272) (lf 175926223028272)) (lf 7315693605)) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068262641749675245580) (lf 1062965522482430002) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035271) (lf 134155988795496) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590605)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 96766418878476) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071971074416656582) (lf 103366442434602) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 25233883240)) (node (node (lf 1946378251) (lf 7600869293167915466782) (lf 1946378251) (lf 1946378251)) (node (lf 101716973658265) (lf 130851414065166) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 114361827262544) (lf 5973385241) (lf 5973385241)) (lf 3522833)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399822) (lf 7379562412976084877352) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911211163) (lf 8707800029585975410702) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 1044939579771912254) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 116010825908236) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 129753781469226) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527)) (node (node (lf 87420906365063) (lf 1335324) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486564) (lf 846753704886501384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 9002803831672416895012) (lf 13893197963) (lf 13893197963)) (lf 7449747505)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089970077883973778) (lf 828755799320117260) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912791199888) (lf 8781451916583824146480) (lf 114912791199888) (lf 114912791199888)) (lf 1711436586065756268))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 139101174472885) (lf 6567833605142233874452) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369885) (lf 9002947961154144174142) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 8560081976655523119240) (lf 14161428530) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 134152364916786) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542600)) (node (node (lf 44531361898505) (lf 837768497676632116) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228210703) (lf 846766899026231304) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871693) (lf 7674701308757696561188) (lf 130305886871693) (lf 130305886871693)) (lf 16577880243)) (node (node (lf 253975) (lf 1134999473395925020) (lf 253975) (lf 253975)) (node (lf 103915996995733) (lf 936849886958714892) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704738771093) (lf 8707718983484380266544) (lf 134704738771093) (lf 134704738771093)) (lf 2056383))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 8781587009179482718228) (lf 4228341791) (lf 4228341791)) (lf 1892515)) (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 950356289538883622) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 107764890763326) (lf 57729796874309) (lf 57729796874309)) (lf 15772246187)) (node (node (lf 114908697043081) (lf 14227767331) (lf 114908697043081) (lf 114908697043081)) (node (lf 401449) (lf 1044938476770623496) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 855787294433984550) (lf 1695823) (lf 1695823)) (lf 139104664461525)) (node (node (lf 101715094462613) (lf 13690830876) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424759956) (lf 7674512145478718750734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023641) (lf 882806693980307506) (lf 2023641) (lf 2023641)) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 9298113881832055013440) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421873) (lf 12349390886) (lf 106115691421873) (lf 106115691421873)) (lf 15906709733)) (node (node (lf 112711552835717) (lf 13087408144) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 116011228921918) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 828753601907441700) (lf 128107668906181) (lf 128107668906181)) (lf 1135037413930598604)) (node (node (lf 7748434236364146507923) (lf 7600923328666862616592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944616) (lf 104463000387596) (lf 105564995944616) (lf 105564995944616)) (node (lf 1071970524325265550) (lf 1098979475557613610) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 206715971502168)) (node (node (lf 3959676955) (lf 102265185058846) (lf 3959676955) (lf 3959676955)) (node (lf 101716906541208) (lf 7674584203072756809742) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 936853188446388286) (lf 14564368585) (lf 14564368585)) (lf 3375385))))) (node (node (node (node (node (lf 1138821) (lf 3522841) (lf 1138821) (lf 1138821)) (node (lf 12550627467) (lf 112160789856286) (lf 12550627467) (lf 12550627467)) (node (lf 11584834533905444192282) (lf 846773496498749454) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761931) (lf 1098986073566904388) (lf 761931) (lf 761931))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171377) (lf 129753513033766) (lf 106115557171377) (lf 106115557171377)) (lf 15906676933)) (node (node (lf 918828891447050372) (lf 10200834072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 129756533588076) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 7010528450110397169700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135037413527748780)) (node (node (lf 15944596496389) (lf 138548129792016) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 130851279847436) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1071960076816597034) (lf 5436465225) (lf 5436465225)) (lf 2072827))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 113260972589096) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 12617678868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 1071964476071067716) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 116011094360078) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 104465416306736) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902)) (node (node (lf 711647915559436422) (lf 10603749406) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288686631) (lf 91268592222216) (lf 3288686631) (lf 3288686631)) (node (lf 59928551661581) (lf 882806693040783396) (lf 59928551661581) (lf 59928551661581)) (lf 1657385143260479568)) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 846773496364531724) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 1044936280431722544) (lf 1745107) (lf 1745107)) (lf 16980599021))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 7600923348458071916596) (lf 29140078338053) (lf 29140078338053)) (node (lf 1135012671898730668) (lf 828760197903564820) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 778319) (lf 8707800059272789360708) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 12751462462) (lf 3959791659) (lf 3959791659)) (node (lf 13893181639) (lf 15570763880) (lf 13893181639) (lf 13893181639)) (lf 7315742763)) (node (node (lf 44533509398537) (lf 1135006073083625524) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449403407) (lf 8707610875103090622472) (lf 7449403407) (lf 7449403407)) (node (lf 121510062301325) (lf 828759099599880230) (lf 121510062301325) (lf 121510062301325)) (lf 7852679253)) (node (node (lf 10671546515) (lf 12080021532) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 882808890453426188) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 8781532981377116962864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072769))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 112162668904506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 12349374500) (lf 12953575583) (lf 12953575583)) (lf 1990819)) (node (node (lf 42334217674757) (lf 3375485) (lf 42334217674757) (lf 42334217674757)) (node (lf 24741897609229) (lf 116010826203184) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 134153170223166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8389500973)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416605713) (lf 7674485122781442850828) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967755) (lf 8560226090190170095654) (lf 131405666967755) (lf 131405666967755)) (lf 1135041812513849524)) (node (node (lf 972861642219094152) (lf 7379454321087469649950) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 170428463464486) (lf 12349194254) (lf 170428463464486) (lf 170428463464486)) (node (lf 2023623) (lf 1062952878098710578) (lf 2023623) (lf 2023623)) (lf 3293453)))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1138823) (lf 1138823)) (node (lf 1279072873654468628) (lf 138549069316126) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559987) (lf 936849887092932622) (lf 105016045559987) (lf 105016045559987)) (node (lf 680011) (lf 1098992670636671056) (lf 680011) (lf 680011))) (node (node (lf 92918464454791) (lf 3440975) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 950356287525617672) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 97867943788586) (lf 869299194305118384) (lf 869299194305118384)) (lf 15369543845)) (node (node (lf 43432789811215) (lf 1135014318682636312) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390243469) (lf 1044951125986181200) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 828759099465662500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911055)) (node (node (lf 29139004465157) (lf 92369177608216) (lf 29139004465157) (lf 29139004465157)) (node (lf 7718002739) (lf 828752500785184780) (lf 7718002739) (lf 7718002739)) (node (lf 5436448785) (lf 8781587021274110623786) (lf 5436448785) (lf 5436448785)) (lf 2056435))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 104464276177038) (lf 98967589650476) (lf 104464276177038) (lf 104464276177038)) (node (lf 9224227823600260169882) (lf 828752501322055700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 1062977068025610344) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 116011094409236) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 129754184122416) (lf 117111478853765) (lf 117111478853765)) (lf 860261)) (node (node (lf 927828394321764486) (lf 11274838056) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259879) (lf 12617580552) (lf 4228259879) (lf 4228259879)) (node (lf 100344827939109294114947084) (lf 1098979475154960420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657384043480219696)) (node (node (lf 7822230218758660702340) (lf 864777994168942620) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387172460461703204) (lf 8707655913298387664908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1744981) (lf 855787295105073200) (lf 1744981) (lf 1744981)) (lf 16980549821))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 7527172400960118521908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592315) (lf 882806691967041556) (lf 4362592315) (lf 4362592315)) (node (lf 1925349) (lf 8781713156148537688168) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 15838576723) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 12752224318) (lf 13893165191) (lf 13893165191)) (lf 16846266603)) (node (node (lf 79724190736521) (lf 12885426211) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567661928462) (lf 846774595607740424) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306960629901) (lf 828760199111524390) (lf 130306960629901) (lf 130306960629901)) (lf 8389566517)) (node (node (lf 1261021641035644936) (lf 1135009369000722460) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702591025301) (lf 1071960074803331084) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 8707908134668730171440) (lf 729159) (lf 729159)) (lf 3293443))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 843815) (lf 7600959383852160712768) (lf 843815) (lf 843815)) (node (lf 175926223028272) (lf 114360215797796) (lf 175926223028272) (lf 175926223028272)) (lf 7047258149)) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 1044951123838697520) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 129756331606096) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639757)) (node (node (lf 3422724115) (lf 9663905808) (lf 3422724115) (lf 3422724115)) (node (lf 3288670225) (lf 90169349013516) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 8707655929791062081578) (lf 113813078204559) (lf 113813078204559)) (lf 2023667)) (node (node (lf 972878684850651272) (lf 6862999530218191224862) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1396149972701069334) (lf 114358739402766) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1777753) (lf 8560145031993947045938) (lf 1777753) (lf 1777753)) (lf 3440913)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 7822230227550390878248) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 882808890587643918) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 1071986466035187820) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 14161117196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 107763548586026) (lf 1630403) (lf 1630403)) (lf 16577798375)) (node (node (lf 5301854223) (lf 98966985670684) (lf 5301854223) (lf 5301854223)) (node (lf 103915460010125) (lf 76974940848136) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 8560081973902582349860) (lf 15772262603) (lf 15772262603)) (lf 7449976881)) (node (node (lf 83418980840614172431630340) (lf 7084387477402337886232) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133603213615283) (lf 846767998806310924) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 7010564485504485965872) (lf 114912858284177) (lf 114912858284177)) (lf 16846250171))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 109962706092076) (lf 352291) (lf 352291)) (node (lf 139100906021045) (lf 828755799856988180) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820701) (lf 1099008064067895404) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 11811840048) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 12617924658) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047028777)) (node (node (lf 26939175854093) (lf 11544059948) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228210727) (lf 6125057697579801018376) (lf 4228210727) (lf 4228210727)) (node (lf 114912724082829) (lf 1062952877159186468) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691)) (node (node (lf 2080579607) (lf 1134993975837704220) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 7674647252368028483596) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1071960077219250224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527037))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 9298077846437966217268) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 1044938477575929876) (lf 4362592287) (lf 4362592287)) (lf 1925351)) (node (node (lf 15944059559947) (lf 3408249) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944578930204834) (lf 950356289404665892) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874311) (lf 15839232108) (lf 57729796874311) (lf 57729796874311)) (lf 16040943819)) (node (node (lf 114908697059465) (lf 13423370312) (lf 114908697059465) (lf 114908697059465)) (node (lf 401453) (lf 855787292420718600) (lf 401453) (lf 401453)) (node (lf 8707854109071898132620) (lf 855785095410728998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 112434676543674628493180980)) (node (node (lf 1261056275853262856) (lf 1135012667535654940) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 134702322458773) (lf 8781505939988143390732) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166321254422) (lf 9003074054247129382960) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035920284480454790) (lf 113262583201856) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028272) (lf 134151425392676) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549)) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532859376786292772) (lf 12617973843) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311039013061) (lf 130857722298476) (lf 119311039013061) (lf 119311039013061)) (lf 139104127590573)) (node (node (lf 10403111059) (lf 94567664025616) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 97865930522636) (lf 106114751766673) (lf 106114751766673)) (node (lf 936862535504150670) (lf 855785095679164458) (lf 936862535504150670) (lf 936862535504150670)) (lf 25233883224)) (node (node (lf 3959660571) (lf 98966650126366) (lf 3959660571) (lf 3959660571)) (node (lf 106115288604825) (lf 134149948997646) (lf 106115288604825) (lf 106115288604825)) (node (lf 729161) (lf 127555966795880) (lf 729161) (lf 729161)) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 7822284270745919422504) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610987) (lf 90169885884436) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1062953978281427006) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 116011094343692) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926090784102505085681668) (lf 130853293113386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047)) (node (node (lf 113809185431687) (lf 548892) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707655931444491223180) (lf 78074452492296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 828760198977306660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315726417)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061900174174208146) (lf 846770197829599244) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912791167120) (lf 9002812845468741419056) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065756252))) (node (node (node (lf 13221568645) (lf 3440943) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (node (lf 139101174472877) (lf 828759098391920660) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832804045) (lf 8707908142365311565886) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 8560118005452542083208) (lf 1728696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 1540280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108541542568)) (node (node (lf 44533509398543) (lf 12080021539) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600043) (lf 8560027915313891016712) (lf 7449600043) (lf 7449600043)) (node (lf 121510062301381) (lf 7674728330355460833316) (lf 121510062301381) (lf 121510062301381)) (lf 16846315699)) (node (node (lf 188423) (lf 954857684640038940) (lf 188423) (lf 188423)) (node (lf 99517816152213) (lf 1044936278015803404) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 8781505959779352690736) (lf 134705007206597) (lf 134705007206597)) (lf 2023663))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7822284280641524072506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 91270471270436) (lf 4228341791) (lf 4228341791)) (lf 1990891)) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 116010826121254) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 114361960628286) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234301610)) (node (node (lf 114910844559501) (lf 14228414548) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477585) (lf 78074720927756) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 882808892198256678) (lf 61028331806735) (lf 61028331806735)) (lf 139104664461493)) (node (node (lf 101715094462601) (lf 13825064988) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002839869819446395028) (lf 90169483231246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 1044936280565940274) (lf 1777815) (lf 1777815)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575613) (lf 12617826342) (lf 12953575613) (lf 12953575613)) (lf 16443580645)) (node (node (lf 774698310208405636) (lf 89620398440472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 129756533555308) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 8560036937906308562980) (lf 119310502109321) (lf 119310502109321)) (lf 1135037413930598572)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 97318323159184) (lf 107761535320076) (lf 97318323159184) (lf 97318323159184)) (node (lf 1712209) (lf 855787294702420010) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 10671579283) (lf 7600923336363444011038) (lf 10671579283) (lf 10671579283)) (node (lf 105565532782744) (lf 846767998940528654) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368537) (lf 1044939579503476798) (lf 14564368537) (lf 14564368537)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p28885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c31b87531e893f7e47588d69fbb204445788f09fb718dc0c581b71e8d3f663c08fd78e9e1e7a7eac5ff03d13f4e310862308513f462d18fcf8e9a16da7e6c81d04353f2e0bf820e9f9303841084fc788b211ca7e2c0a51d293f0e74988d69f83026404680209f7f1d4c3bb4fbd87d2102c427885791d6215a426c8f510993eee46b87769f730e246ed4fb7839203040104fb58eee3ece773884c914723d445185d69f631dbc3b886688b9317fc2e44faf8e861dda7d6c6b1198d21a643588689123231c4484fab86e211e27d4c18b03a539662308e589f4f0fcc0f24fa58e9e1dda7d1c44f08e53e861c484269f3f11a47344f9d834a17227cdc5f71f331ac43bd4f978e0632ba7cac1211d013e4e72b80209f2306241074f8f8d0609827c6c5eb1f17118c734481f90d6207a7c4c8db10a13e1e46d88009e7f3cfc10d4f85808206a400b81069eaf16ac3c78740903b20747ab84749f071e4c23487c49f0304842bb4f7f8b4e18fc2e44f7d8b4e17227bdc4a70b893de62ca85150aa53dde6588c8d067631ea7bac8671e8208727b9c67d0dfd3dc628885589edf042c10880d502c53db61b084789ed7169c2e24f6982ea0e627b3c1f7041d3d961078f6390161ffa79dc1f3036e3cec10d4e759cea074a05ac1c9099617b2059c0b3000a02d27b0c35f08e93d7e324810d043d3d162d18f449ebb1e043cf4f5b86e232927acc201023208a27a3c5f50b463d1a7abc8af10cd3d561018e690852071c1ce4f538f023d4632481bd07121174205885711d6205c10d4f4f86c211d27a6c4c70a193d2e47588e89e93192422981fd04352266476889b0b6d21ee44c88eb10f5226e46d889a9e8f16dc0e9889911d61ffa7a2c5b71136236c7a1c80d041d3d06457881c901723ac4054e5d88ae397479fc4731e7b205447a885e9e77083c40a88f510113ce60e18e689e6f0804115424d806e093279ac63f094e171a352c6a50d4617b2799c65f0cc605ec1cf4f318082041a797c8df100b22bc4024f2d900e2082795c68b0b861db2794c67d0d7d3c9e33f86be9e4b19f43804f2382a203fa774c69b1dd104260678630820b041400381089e431b4c16b4f1f8cfa1a6c14f86be9e3b1ecc2234f158d023c52761c2411d853c6e34587649e331ebc3e44f17824e01942f64ec382ea0f0c7614f1589fa1af2789c0cb05b13c4615983829e1f18c472b853b020d21ce45688729e1b19f445a4f0b820e3c2629e854f0c613c1e264850c9e0b05d4781c04103513c0629d86309dff1b1c376448189020e0a77ec4cb00413bee32c86510d7d3be624885b109453bde12086570cbe09e400883a09deb0904007801704f219641d04ef382ea06c2778c5fd0bd93bbe02485c303611b5e02486d69ddb1b3437f4eeb840e08140104ee980ce09e23f2c8e50fc93b9e47a88d48f971f2c0014ee5840a10a23e6c7cd00053b8e34486fe9dc31b6c31844bf892a153425f4edf892219dc2d884a49dbb08ec02383d104cd3b6e2fe85c89087152c29c8630900f238c42147d98fb2201a468c62b0aad1f463e888d09db301a42f64ed7892a12fa036c06d0bd93b5624884a50eae21c4467c8bd119d3b4e11d8043062e097a768c06704ed3b3e1398275001e195c16e48bb8f5e1daa3eac7d511753b3611d804b0d1e0992338c671092200c429384a50eaa1bb245ac6950d7d15ce32587d51169134e24b80690ae61a7c26946cf8d9e1b443184ecb802e0b441cf4ec98f5e1d92763c69b0d7d3b1636982d891a71254025868f09751fee24a804b0d1e12f23e8c7d10ff520ae471882a8ab718fc2a845558ab6187c2aa47e7915a1f9a437c8d310dd3b0e39d839e917308ec025868f04c5208e45c88d310453b0633a803304a13afe36e80d105b51f8e3f1886d01de064c25247078db20b62381c7030c9e1c1a75ec7eb1d7723d440a4eb98d2a39c275bc6810d7904be2eb881911b62292096c12d001e04ba75ac73b07821da2759c3b907f5315e69a83ab18ad3ac616082b90d061af2757c0d10c613ab639d867f0ec53aae06586d305b93aa63bd8ea788ee3a9646c88db10c5279e35886b313cd21fe46e86c3918e21fa360c6c30c9a1b0259fc28504fa2cfa751c5150aed13f627e84f10bd93a8636c87109d3f3a7c39287231c213a7e6d3871f1b513a7621687958f2e1e543344e9b9ce608c474cc2010041143e26484cb04f1142628785db0a111b5e24a85c30d1612fa36ac6d70daa18c274bc60103d53a5630081ec9d2723ac44c4e918402034a747c6370b6a3a36106889b1d17236c4064e898a2614aa743c51d0af931b663682a519513a165b782a516e9224e11d823d057d1f5e3eb88929d070fd40d281ea9d03131c28a85930aed39fe263857a9cfb1e343dc4e7b8c02169c253863f0b8e06945178a5914ba1bec2c985150aa139e636c82dc9cef196432f873f0e221f1273ac81511ea1ff2213c1f7081507be36e863083cb07bc2ef81e4884b109c31784249ce7071c0ff82309ce319fc35e4e6f8dde1bd43344e6d8b1e03840a44e5d8c9207cc72e4e6b8de21bdc3344e69840608aa733c44f1ccb0e241f44e638152142a730c3890761397e2fd87769cbb115c72c4e2f8e321c547174e5b845607fc0d44e59837a086a72bc0c3018e18c272ac6630c9e011c1334e5382ea0e72728c2330499) (ReplayFast.packedGroup 6 0x71c0be4f718d4209e279dc6d50e213c863e788a49dab136c4514ecf8bfa3df2765c883208d3b0631e8f5c9d1f03140834e838d6213b273bc7cb0fed2cfe025868f04cd1df6358877c91eb220c7cc48eb8e1615823e6c5130ac1060e0138183010a1f343ee48e5898e1412471c03b007e171a46dc11b004123663238f708fc712443f148cb8bfe3f02463c637207522f63248f3a916f19dc76a48b38b463a3a458c73d1ced093633d824c915f08fc76748ad847e3c82455c283167d22a600c8eca914f08cc760486b8bfe3a0a10ec64904390e4e11c8392859f08dc16744a189221282251c4910945127e248849e894b1244252424b8466092a128c23304a116de2d185b68b67168c2d942218c92088210cc6490431087e324821e8acb191c2b245618c8e15822b1c6470ac5093e119824e849308cc124485b90d6216a30dc8af0c3521de45788768fe722bc3f94811915e2042440c8af11011f3647287cc910f231c4434837918e20da3f8c8c70fe120a646388288baf236c2eb488391b62362365c8eb0d9521e64758882909323ac424483591d620d239ac8f50e69217647a887890ab23d442a483b91ea20ea3e9c85d0fa521d642e88748fbf22b43ef47f9917a1fe2325c8e30c95131647184c48f97238c3e5473591961cd2365c8b70d95192e458864a914b22cc325461b9156186a43cc8a90c35175e45285d690ef229c2eb44c590ee13123e9c8790989000e3e980029d9319fc764421b837a192410d50938772424639d908f82f20e727bdc5fd0c7e3dea846c1c30455171632085c4a0af180482b4f6984823da276fc0351dbd3ba611e8ee89e2708fc7894ed1847a3b42755c23f1d553ad63468eb48a1f08f4287508b8d423a8273cc23f1cf1099e11d826684cb08ec13244b7892a12da25ec49509791d062d5874082fb16b40be426184760982131c23b04c5097e11d825e84f308f413c42d5847e0b5213bc23d04ed09d611e827484e708f413945cd8b4e17322e3c5a70b8d172e2d385ca8a3f126428f44b9892a12e225dc49509750b7611f82dc85af08fc16b42db847e0b6a16cc23f05b10e7e120839e874309041d0439d84820e721ccc24107310e6e120839a9ca709047294f578ede3d5a75fc23f1d7d42260e081e6a10f00fc0555085898e165c28650838a2a155a840cf59004141fe33f87630cb21afa83ec1b907d917162d3875d0b8941ee26385eca0f30eac691507790ae205a7e0c1e903da06747e048998b622bc23aac755113141d61b7872ca0e718f47b3506b8eaa41aa444c8af111122662d1863d11313f0e44f88f091331e7c0c9889890f721ec27247799f861de2838c119023a00827e7c5fb0c7a3f3a837c6b70ef541b628485070cfe1a6435f481591aa23d440a8e58a0d718f481d506983e63962833c5fb00fe1adc0eb90659e5e1dea831c8d70ee50d6651a8a1106b20db423c886311b623644c890618d66411e2fd877a9f3b19240db821a9f1f18dc0c58f6686b328d450883590bde1acc1b68f49a08e11e2773c23b1f1d0d6651a906106b228441b686b308a211e443188db11b2217c47a88151dce27b4831838520ca1dec6d085f308863e7451e4ee79dce3d22831c1c320c6029474a906587f21dec7ce85f31479418e50886b3146e17dc3bd506186b228ca82fc17f1ef93b9e2e88ea891173b9c44547898f161e24334505d8b2a154282dc6230c5e1ee243ec8db10f9200640088db10c611ca409c86b1025416631b818b039e3d8c7b35057838602940f3505581c22e02829c35d1b4d3dc639385610dc23dc27c0c4c70b2e3e02828c5ff1f39413e06a852ea09b03e401045b58b4616d27a3c1890c6e1d4c7a3504b8c6e41260c58f469f9b19247e6504790c6411646d88d90ef5410e405886090a3206446d88512005410626184ea9fd318ec7f4503f8e5e40f646c88db11853d1631b8f44a077064c7a25039893a139281bc3a9041d0d661ac8a11146a11640f984731e7e218c2e888db11b240223e7c003115a1f3a7cec7611f391c1e11f8706a06b06dc0e945c98b4e19042e450338312074a818c207205f1464318502d80f2075a815c5a302fe16da814c3f903c939663248e58a04f1804052816d02d6030408380450082141c812c5e903cd408e3618802a01b403446e489f915e227a3fac86b0fe9408647a888a9d8b00e407f41d9847e3b120e7c1d90ba2073a80fc84d10bd407630c8609041d406e7c38862a03317441f650178b4617cc0c987530c6e16da7bdc5a71ef54056070858502913cd62d38f34a027011407f501190d211e2807c0690041403639688c5918e23121acc9ed08d228d480383ff06b228422e2c4ad0b890d661ac845506fa368a805c4b300994026359877a9db7169c32087611db5401e2348f389f5317d47d44f9d8b4e19047ce500586b211e2801c26b07d940061ac84769083231c4204fff8316083a7fec1b71ff7116479fc6491e7d3f7e2d38f9c91d33f7c4744f758c920d7c0868f7508e93e4631e81891f223fe67b181d29fc717ec7f14e8b8c7603844008e8b04193fde2fd863d0b46062c3a685b71feb3f0c3bb4fcf8b46062c7e74ff3834e067c0104ff1840608c27f7c6b109d53fb60fb8f909fd719043dc4fe981c208327f3c5150c613f9631685589fc7074c79787769f7723a44758fba9fc3)) (q (ReplayFast.packedGroup 6 0x6e42fd805503a61ff475d884d043e0cc41f6405587e20fdc4ca85fb06f22adc4d489c7158e2b0c66f8133037225144a0827b03e606040c3821b10323e1c7c485d703ae0fb41f484c100aa13640388333064e294c042816b02da339464a85fd0a1a1f6c0608e790db2229440384030e620e4a55bc37907e20fdc4ca8abb02da2adc6554abb9f2e0fc44a2894115761134230845b13ee290c8d88f8b1f6e462255dc3790906329a55bcab7157606e42fd8071056e029c8578cad14a61ff426b88a29f2f026c011837907e20fdc4ca89a90b5e09ec7d7804301ee01145178f9706ae2cac6558c631952137c33d84a32272093a7cbc0f7145e03e452a8045008247642cd85fd0b8e190437483571f2d476e1988c88a3b328bc52a859714a61ac43748357195e32b433e870123af195c35e4faf800e00140dc85fb02c605b40858faf13ee04c42308597043e294c47ac8f510313ebe0b1810b02da06e42fd812114b244c4289914f111e220c7c381d302fe475c2fe84af1f5e172a898c57f14aa1664529870b0d62130c89851d78a42166c2338121045e08b40b185df0c46475602080450b8d474e2fd8f98a29f15fc8a75071a38641c48c4d1c3045e08b40e48e98811f026c0478020a093010c8c449a993520fc48e98a5b0f8e297431a874d037241244e351d387e226a41fb8994a3a318ac2a851cf840608b28e6c5df0bd2142a8e5c4cf2393047c2bb51c78cbe1da28e2ccb7184e0e9463451c383fe071c11551c1a27212820bec1ff02f93d4e0fe8f52a37f11740de919f03fa214c7a08220a363071c7c551a18eee23a43d149a993520fdc4c589a923420fc44f1818d0ea646c461551bd88c246aa8ddc6fb0ab126a68d083f707e212248dd87c70ece26a466d51bb8312309a8b9d017032645ca8dcc1ff0c613fe67fc8feca36f15b42ce51b5807204028d9c5130ac546c63e387669fc71d0c7f14ff58be63fd28d2d19f234a43e28d7c10d235b0d8c0a4509f8392427a8d5c18b0bea07cc73a51a3898611848d1512ba2561dea87dc5f321f546a637287810f41467e0de919ea34f147c31851a59e82214a8d1c11722bf457c11051a187ee0fc40d6519f88ba399230dc61b11e1467637587a0a3370c6c7558324a2e745cc7304fbb8e9e3eea8ccc74f0e9a296a8c9d193233646646b5519b85c20bb45cf519985ce2e9a8c9cd11232634128cbc2e105de36128cac2e91b69464e1718b90a32319643b4518f8d1a099a73ac1b71cea3e728c6c0491dad140e2f985fb134d13d628184f50bd9462e34c86970bd945f68be8cdaa2a7454c0ea51898d120c641335187837239928c2c483199d460e3a986332075460624e85b4a2ff001c16c517d996e0e9c634517b861607628bcc373064945de1698668a12b17cc84a517583723f8a8b9c89f109526a63a9874f13513eee7dd8fd8a2e307dc31e821083672d7c58f814117c906b60d98009035945be1c38f56a2db1d343bb516b8d3609e28b4cec11e96205a8b3c0070159459643a8002a2c7010c07f516181960082771c6d31dc5457e86e8564a2bb1cec3b4515b8e8645664418e5ea2af031416c51558a2a44dc2ba515380e214228a8c1110ac9453e385856282970d8c086814aa29b14542ac50ed80f643b27afc4611ebd452e36e80d105b145260fe914788be08728a2c6892287010c13348a58d721aec3344873914a21cc25051418d7612a4282513f8f2610a287bc10f21ee158a89ec1fd08be3e7289dc74f1cbd0946128913990ea209a89bc70f0e1a19a289ac687097544ce1008123045144c62b29045111d1e6e473879a8ef31de42d9512f8f022172896c3f503d944ae43b88dea02b405438b852ea25319643b251278816216e42d88f2a24b14642ac47398e721d92891c0c101fd44863c987c4a23f131c2ba511d9eb2232a88dc093038a079a88cc8830eed42764058f4b2139445e30a852ea22b18b42ab51138d1612f2888c4c30f99443e08f8020a21b12f43438556a217019c13c5109a1c61ee2883c78d086e1ee2882c0a303c9440e2b2813b0e5942ae44190aa8edb130c3b651018d1e3b5a641cced19060a046374ead87b23ab41f150ff8bd607b287ec1c303d943ee3bc85b6a1f311740fe821aa1ef185c10c50f5898e1672879c507093616d2878c6cd0e0143be03d85f921db1ac486150eb83723ea2874c6950e21439e02284baa1cb3f0c3cd50b7893605fc2e344e78bf21d0c2e6849b216e139a871c62b0ab143862978887101d437e00881a8a1bb224440d50db8f1218c286cc549020540ae3a1902aa1af1aa428550d5807e00e42aa50138aa2030480950d38c76202c43c820d21a3185c29550cf808203fa7fad0170ea63fd2866ce6f2197145c2a850c98142431e2578506a18b1d0c7be50c3a0ca42ba860c017035142fe32c8762a17b032c38350bba15e3cbc72f50b98f96208285bc5d503ad417e3a1905ea16b1b542b8851ea167131c2bb50b18a32154a857c1b903ad42b601f84b8a1571d343be50a98bbe08c2853c6850dfd429628b8630a14706dc0f982188a5312742da8529110e2272850c84d1cc921ee319849d10f616d23ebc7d71191427e0e38020a13b40743cf509b8e16236284cc68b0975425e28a85748edb1c2c2b247678eda19443b350958e9a18d481dcff50b6d3f060dc81d282fb) (ReplayFast.packedGroup 6 0x17162fe85c4a5030e5c7ab527f8be649fa778c5a71de142d631880cd216949fe83586190ea949f61018228a4db165c9365277892a125c32d86530bfa49da93dc65b0ca61afa93cc3f3091d49de2828507014e1afa79ac59924d9392e24a86650ca617fc2e38f6b034a1d92724cfc30f391e8e3a687a299ff39246e487171c952d361538262968b042c0388162966f125424c85a90c823cd47b548ab966e2d344558cff05122d1293ac495092e18042855273a39a3a528fad1f51b01107620e8630a4e349bc6bd82ef1ad149be17082e91b5149b624a8497014a1804283526b974a2f041728b9c969b2cdc5a68d1704fe3532934c2a92499499e1808700a4cb094c1b982c29847308c1d38c1ea4c70d5c6b74fb39f66467a930c25307b5439608d851d0aed1e8e31a90e50b6d10262e184bc880f102430c84068f3b1e7430487a2a4bf17ec0dc877b11aa21341f5525d87c61a141ec873b0ec512fe0228687097d496e0038130a2f703148bd525982b60dea92bc65705b149561a98a10a4a7002c08351e180864782928c64f04c5493e06282d4a49b1a0c925c04304c5492634d827487271ccc1c9524783fa3e72921c683248549163f280eca4870abc920c03d04c5020641287df010148fe042923d8fbe209291dc6570e0148e634d8f28a46f1a8413a523580ce09ca919c06104ed48c634d8276a45f045c513522d87e2123a2cdc4d50b3548ae32782dca45315240a991b6a44f04cc096522582660402379c6f30cd1488e0608128a443032c73c4ed18d423b4290fc0cb00ce04c2829c6b320a548760148e50a4371b4c1808f12a433234c25d803f0585485e27d88d2a42b1cec1ce4a578072053c52b52139a5a0e946f0521182463a4286dc64321b5483e0b980c9004148360338738a41717fc04c81a303cd48265d38d1105e636d2903c2d705ba03141925205807e1a0428084baa407382c6d287211c11480635986b1144533de67b8cf399621c8467951ff860a010c08351fd92621acc1358d5a99f734ac5a9827f1ab52d0632086431dad2ce626a86bc94271ac45094b3796720a2c142828f166d2ce659c828d05022d0259cccfb167147ee34683cd0ed147e60048100966b2cd4642827f18e147de3598a10a3eb34cc1738bc8a3e70f8c0ba83a0a2eb47cc8ba8b9f05d22e428bac2eb22e947ce5e68d3705ce36128f8c15102be15da8f7c005002206aa8f6c01b001a041a8f5ce1f1afe0bac5e251e984b21d7c1ed51e78d62255a8f2c013002a3ec28f1c03d23c31a2413151df92ae161c4ad51dd9c3a10146c1414d81c205328ecc68d04c145d61798d04a29f010c12f513193520ff2885c00307f930d61d48c349e8b17cc7a250ed8db20b5a864c09f0126008267dc28719f5408e22d826b19013f86153825e9ebf07f48cf845d1ebd378e00b81b09a3f395c8ea80fe988f378c62383ab1a3d3ede2f98fe09f5f1a241304f97808206c27afc84f10ae101a10ac6a12215082e105860b04290d561aa8c8c9e6b1e943184cdd88ce41c2563c12502460082561c04514af03040804a31891a3292516c0c5020124f611e823b0579222e02385cc8fef011c02585c68fa7193c388473984f21dc435087c4804f009c7ce821f0c2607cc0fd81f900a2175c0cc84931ced02de4418f87016d08e62fe8f7b1e6a1d0c0bf9174846b08d411c83ea8c1f183c37386e51459183e52b86e914611576307856089b3090411f84251279135e2fd86b100f6075c81184ec898b17ec0e940b78bf602dc72f449f91063e6a150c88b1f3502de82f81d280ef1a143b2405b9ed6016c7be40739efa3dac0ba805b809206a202ac7890e71000e24183f100aa25e41fb8995037217ec26c8ac3158e000c529807b215e2cc43fe82b105420adc4518ca71902338426183330662135c52c8ce517d615b466f400389b20fc402a897907ee26542fd8945128226a4001805b23122fac11784af0142473459882b30276329a02dc3f113520fdc4ca85fb00aa136400191c3128a250402d8b3105620a840508097194e320401083270196325202dc4d907e201544bc807319020a6c02d407387e20fdc4ca805512f201cc03b89a90bf6136400191c30bfa13545638ac30372250c2d7826f016e148479a84a702fe06a466e81d3000a001c24f87fd025621b4451855d098902de4e3897914aa03845be810506e6016e1b18ca6800717f426a8ac7158625e40dc8943127e16bc4fb810d1ebe2fac40c812d1f0e3e242eb855d03a6075c1f683e900b605fc0b7807704de3cd426287d30fee000c0cc80b701ae049c5be800502012aee3528278956f167c398859c90ef17a40e485770a3a00823edc62d04611cc62fe8f3489b7163c0708baa89b30fc422d8a430f2611844fb820300aa25e41fb89950bf625144a089a923863e2c7c6822d0912177c2f481c91f0610a42158f55019622c487680210ada4324529405587e225144a08f9709060154230907113ed015624180551f2e0de41f883f7132a06e42fd8943128a250413d9071194e2b0c56389f709b20fb46408853052a0a8c1508f4110ee31ac6708b31043e0164014866f049e1a4426d81170fa6209a26cc333066233945f5821f0ada206c52c88912262144c8a740558906015210dc6d10a3d01567cb83f1128a250483889f708c22adc1f883f7132a))) (q (q (ReplayFast.packedGroup 6 0x3a41ba8a34a77b195c37f4e378dce38da8afc45f0e16457a9ddc6e124d60bac1788d68a7731c2c1a653b78afe1cb2986c8c50e5145b602e80209ebb17dc98648e98be618d43a6877711d23d72837c5f720dd410e2f9916c88eb11d48218210a21b44342a953b581460dd40f682c3057207148b553b3813e4ec60d081e4a75f115c0de8fcca75b192c46653ab8c7603a4108525180860314182925105b14d569aa821ca7531d0c9c153a78ca600829d2c5150b2a155a9d1c36919494e863738cf0a70f1c2c9c3539fa03611e29cec0df04214e6e1b48478a733019c0935397a3aa0402471c4af11c647543fb804ca7034e0447053958dca18f4070858f0422445e4078813110e23cc88b51118b0244427e8c6351fa14e4e2c3872ca72317843184ea79d4e1dd29c7c6c11c394e3607d816ca717130c46c502f9dd640ba9c4cea51f354e1e39687d70ac94e1615986c09e7f116479f5011a0222382958c71122413cfe3a7847310c6220c9c192b10c163cfa9c1c5d10eed4e064348fc69e37171c78d8f7ca6ff07cc0db85fb1f2144662e89118a6fb149c2724f7583e63dd29bdcf4b23514de623687c8918f17cc3a988c69ffb07cc7fe50e181c243847e453779eca1312463c1f3118d4dd62268476a6e717dc9a847f58fea22829b8c3f526254dbe12983e0a6db0714303535fa6be18c29b3d36723322972081c30502053aa63598ea8a6d701c40f25297898e165c94b53699dfa142a9b3c3a323321d4c54653658ebe1d6c33450398b1640e2827c31d06361b8482753638d661dd29b0cea70eed4d7e3c992bf0856147e36e851e9d131614744481d86be06f440e535d84a60ffa77ec4971df94d6e75d913c8fcb1f943ee535990c611da9abc6e90a5d4d5675e8148a6a7042c0a453518d6240fa9a7c67d0d79009e0c18026a69b1d343cf534b8b0614ba9a4c7710f8946763c0863923394d1e22b81b7268b074c23953438eba1bdc3dc41d38bf6217c431884d11063e1c1f48e5f0752074a9a0c5971cfd4cfe358858b0e594cf62c18117255d40f62c1811704424374957485d8eea40f439345d38a26408442e85d30f994cee32a86670ec94ce622c845f14c14cde02192d8a253193489453358d6e331a893d1271eb94cce32986650ec94cc6312857ca65f09e426686a10af94cb63528276a5e71934979532b8caa197435e53298ca6196c35e5327a3161af2774c2b91dd20b0a992c6550cba1afa991c6550cba08f411d86bd057540ee2f9903aa203012c880532184d6497a98fc2dd0c9e195c35f531d87964c6e0238264a6330d8c6d1531786ae32ba98ac04725b94c4e12983e2a3e747cc1ed53118d66331a987c175073d4c362c5903ea617462c79453098d82331a983c27304ea01ac3524e159c3236b43908e1481c71ba41b580e3175d4c1638b8e0ca607034416e460789963bc2298c23b047e0c6a296c52d0c0e14c2861c2c305721a6c738407980f21acc861530186de1acc39752ff88ca123a509c6b314254bf60ba83b707394bee0ba84289fa317cc7e84e179b52385c38e8e0aa5f31a2413252f78da61bf297ac67f22521afa979c6570df94bc636982dca5df132c04b850aa5db193c32f8764a5d7017405552e98c9e197c3b1524b8d1a0c3c9254e119b52384438d8e16a57b0aec95e82c2a5cf0d8c4b446858d0a1a1c2e652e58ca2197c37e52e386c6328a897c649225d4b867a98a1aa5bf132c28652dd8d12099a96dc11f02d5040e0628102a21f046c88752d98d1a09928acd15911d94b5e4418f891cbe0fa43a1838707b94b56267857ca5a7132477852d1898e3bc2966c62d0aed454e24d85b122a546768ce82c7259946763c0919ca59f096c19252cd90b61032965c64d04f14b26090822ca1eb142c87a8508a58f1a1c8c652c5898e4392961c68d0ec94b062bc857d098e168295fc7931d5e10aa95ec06104f14aee35b84eca38f193c8e352b9858e103295bc8e303cd4ad64748774a5670d84228870b08e21cb44628864a56311cc79f88610c323d2c7eb52af8e1646ca40ec10d08b2207410f503fa07e1dea92ac36d24a94ab623b901f07d14aae1c383e088a707f42298fcca22f1e8470fc609222d29f63a786e50f392936526874f0e9a2922526ca4d0ea629f26f3ce1f1b0a10146f352a985b6193c13352a7892e16a42f652a58b4e19043c38e56a54703c407b8020a11317fc0ce90888ef317cc3bc4e439e5219f491d4c5b9bde316c1d48e42a5430ab427c804ca53f17642f281e6a53b071403750258bb6409294dc4cb00dd4a66052927b24e94a5e2868507252b1a0476b4fbf8c02079c0f480a907f12a962f98fbe81172a942f64089834a4a42000c0890002022a949c6330be61ac424e8778a25f07f48974fb59f6a467a3d1c5f30f454a461fa9104a51f0f8c1ec873b07414a360e2809503cd4a2e054928987ea0792859c59721654a1e1b48470a4071dbc1ce51818c66460274fce9f24053d7e1c48f5ea35318e48d44f5183fa3d427e4c63b1f9140ce0dc9032a05b17ec81650bb8bf642ea861c5fb218521ee2f8887a9eeb11647ba52678da6499a932c3f124c94a1633f88b4a32b071c11450af85c2465239ac5fb215d16962d2873488131a2c20452118a3a48428ffc0c523fd3f8601e8fe0849b032c16a423384660932941c1c31f15) (ReplayFast.packedGroup 6 0x17dc06a80f30042084c302912b098629dc2ca940e91b717fc2d385c72236501c258902e848b205444e90290346009c1f78a21112e1354360895112aa42243588a4b048a345c53b85950a2a05948e588da9a2f009c44b86b11442130c2c38f92848b03ec51a825f048a0d941be8d16913b225c2fb8815004e22740518a210d6e4f7244ec7c9102a0fbc82888970c86009c3588f9d14420fd494893b31eba066c51a941312a2255426a889d038a07b42ed8f6f14ee14548e44f9da7b6225a7c9c35d27a93dbe2c393d6912f009c44b8f6f149629ec3a985f30eee235c749901713a93dbe1f78f6f0b32205479a8601014a225c01387c90c923e64a0c895114f606f42f9863720ca05fc0d08f931f3a28827c9c5f30b461acc7c95065804e205494893df14413e761fa8fc50bca17a40e2850d2282008435c851901e6436c06481649f27402489588d709823a4c8794e3987ea4eca44ec0210a3203cc8864897902a0fbc01387c90bfe3dbc0528f350b323dec253906d12a2433243dc5e5038a3e4a1f7c02714ea0fbc01389d503e6127c40c88c30bee1ac43bd88d5109a06f4230822107da0cc41a3933e8a53462c35f44ed8092141a1f7c3ef004e29d45398a4b13aa13b453d85f30326460a276c0270f9220541f78a7513aa06f40f980a5149625444aa8641211217144718529004213b49528a6108ba46fc08581650b2e3e72294c1bd08c240f453b811f21660714303851b23c913b632085a7037a25444aa878721ca165c83343efa0ca17dc40a87c920a2009c53a8a7b093a1ac42c583ef00e2028c2768a210d86237483743ef804e20543e4905114f6419453a92930e86162c35889d5037a07cc24e863b12a225542fb84d527b628841fa9291276605fc0cd84b9230221ec44b889d0982130c75d884d118a29dc87f8e39086e4a04230822102160fbc2be861f0a22441c370852887df1c2489b933f23d20cc41c383ee9c7329d43c3821714c211742358e39237a1f1287fc5dd21fd46f6384870f0d7a1c9c32886e9074228d422091e8a0cb50640f988150f9241440138f6f014a180453a81bd20ca28841fa93b3252e419e9e78a76a0cb009c40a87c920a24fb453d4f9da07a29da7ccc1c10336079a7b7c02714e5205640a802713393d1e0c585b6916706dc7a34815a83222cc0f988151f353d7637d80fb08824f1a459d419116646f40138a7a916722cc01387c914e616643988f7b24ee1d847a190cd08021ebc65f4f43801600740d44b4588824c4a459c0271166267247ace57020d22ce7a185fb036e50640f9802720ce23d453a8a7b031612748c088b3112e228406a80e91d761f6451a821903a20dd45a248f58bf6009c47a8a4b031240d43ec88e11f3123d647a86b10bf641940138a750d621f243b08641220e1b8431d84d5036e05fc2e686850976411c01f8f5d06a23dba47ac5fb03e64ce447a8f9ca0cf3d0c2fd81b72832009c9df8a7514e629ec053818b20cd4efe2fd81b7004e1f2453a8a73014e4efc525818920cd4efe05385fb036e3b6c0bf9067a06a18ec0f987fd0ffe3aec4058219041a042c06a93be9e8706dc0139067283207cc01387c91e861e1c2fd81f3144229cc35985c5283610045258cc703121afc73a87710d2a507622687c4a83717ec76d817f20cb419481a5067a0ce28827a1ca2114ea29ec359863b03163d0aa0cc02713a9505e0538375271943363218599014e3dec25387590a121ae486688a4a82b3df42e685fd11a5504e2bf859514ee4f5e1ab93d6a82312c42e6540f8a2a472aa06d32b1125502e3438ed6a8130ba464954078bfe446c2e384b10041501602381b0a80719d412553818c86441a013d381004d500695181628813012420453f985e632ba9c0d3811f354fd632180fb0df64e929f0c04704bd43960108eeb1cae18c40668164804f39740134ea987ea4f8208dc16302da165c09840278f92009c9fc8457037a247449080a50236271c7e3885f10c63aec4268883043e0fb4552810b022e09a44f189df0c8242244718597098e3a040b290e5253a4a8c083411b88ae2474490905113c617cc754928b07ea4ecc0cd8fc5198217a40e287c30042332c38589df0b2e046c2bd4ea993764fd475453ff837a4ff622b821e91c718040d188e2a7f339744ed4f018c82169c3c687af082e3c047b5534787ea0afa7dac8611016407222cc5f30ea63ed2013d3f9004e11640db83611f9a07cc9a389c6a7f707cc0c48e74804f0e8c2fd81b70266192422c83611f9a11dc0fd81f310be218c48d891f1d7621347c3821f206a075c8018115004d4fe672e898aa7ef1acc75353f586da26ea9f9c37502d54fc63e18cdea7df090411f8424a71b16649c64ecf8c823b3a7f5c7611fd54fb62f993dea7b74f6c83753eb89ca4fa643f8f9aa7cf01c49f2c17f03c94f8e8e58eeaa7c3094c9da53df8d664f763bd93db91aa21348014a7da6c6235c7a58a7ca7b342240105003837a11848014f6f83e6235446b8ebb10163dbc10c4851837a11844288e58a7af130c9eac117270d3d0e7658f42a7a707cc2fd845f1ce94f4602081aaa79f4cf408b881f912a207c10c515f8b0e130c08b915ea79b4d3c33e93bca7973d8c81a53c98d0e1bfa9e3c25306ea0c929e2c5fb22554f0e39883cf1ef54f067ee87a09d47165475153bf82c6)) (q (ReplayFast.packedGroup 6 0xfdc5148a251376286450d86330326405c0fb8e8c82370e647b4817903cd01363e380a506ee05b40b1810b04ba0fdc94c83f310ba4e3430091bf20ae465481281e7038229f402689f3000e046a026c04d04e622aa026c4f9111a01348b0831e94fb29f44f451bf814a0ddc0b1825d07ee0fcc24493ec9d534bc41924b3782e6082253eca19237e286a446d2f31e5109761bb80a51d2a070442e81c514fa4a64951816322160794110938d0236001c06581b108760c6c190825d281622343e392f294fb02940f28e95038208843008ea9276a09540d84a69814a046c94182dc90bb08840528377271a180432a865d0016007442e8ed7111a0fcc4f781b103cd27be05286bf2399223605286bf24e51a6e0f98850844302941bb82210d36217611d823d07ee0ae234dc23b047a197432a892d0d7e22aa110c0a506ee4e343008221253249b404483f71d2a442c0da869b284625344b389451ea624a234dc43f091e113459b81f112b2256c81e89288443029484485a706ee4e34300888d01ee03c49518efd232a07140d28fc507ee27cc110843f0b8a190434d86d70f164c1c0e28fc507ee02942d386012536054c985850c8f170c743dc8e7d0f160b72110c0a506ee422444692a313ea07147e283f7232a06949c689ef10ba0ddc052938d0442224631d863d151108860528377111a035484492a3232a05fc0e28fc513ea0fdc44881f30426202475d884d037a11841109003245d27be0529089111a4a8c30080f701e23bf40e28fc507ee15fc2868507095a169c2944891814a0ddc844888d254618048ca81a501ee03c477e81c51f8a0fdc2d3938d112227ba4fac59725b527be50389f7141e27bc4f44891823a4c1c94e488d814a42241bb938d0c02058c3e3888d07e60fdc44884892526032c77e89f3064a1b4c37e84ad25e63ca428549f39d9a0994341850a93df1d3c53e485d93ca271c4ef89dd13761d3c38586e50d662172448c0a50c0212bc90581a30b964bd48e6488d8f8e02941bb816d0b2e058c085938d1d2a079488581b5034a508c446942503e61184110881710363d2c44889ef13e6299c99e8a6893e73d4c8d48a5493df2a2c81e8a88911b283ca1389f513e627bc9bd888ca84f26d44fe878103ee0e2422d8fbc93eb27cc94689f4a84b271c8df89cca84710cc97f469b814a1804283850b02a61afc34d929c9f4f02947d353b7a76e319aa10d2f90642097aa0cc5f314b5410e1ae8d4a89a7134c2ee81c308ce08ac3148945128207a422d8003260e50642448d5c89a7271c3e38a5d09a6296c8cc8ec111da220c82144d38386119c115862f0f8a18a43118f37238617fc95b85ed09a6250477e41e983da07a402e803b241d4e9e11d93a704c9507e01e941b8d060992a0cc26b1431504e88280a31dba0ae2a07c5ad0b4e06c295bc5ff03464adaa03c73b07354c6e3e18cb087af0f5c98d53fd80a2009409a8084a7db466c02392f904ca0c8432793df81960b72904d01703262284409820a972348245c853dd88d2080c9afc79326bd13ae2e885d509d54f5e10187931f0642f421553d58e7248340e482309fbf17fc7ef53cf8db60b6a9e4c26b069d4f1e1e692d8a77f343c695828519f930be61783a91a5d48269df920905da2f329dfc2f305de2e9a5c8cd37172248229dbcca30516331a9d9c6db05ad39de0c488bc832b39dc0ca510b83863a52472c59311c940560b981a88b0b11b40134563a2160fea10cc5130b0a043c31d80e103e608642b18817103621e43f89014a723070c11753458012001c20a830305b6197c1cf47e38ce6149c3f1533989c21282989cca32613122c65f53038b2229ca7e6c457037a07cc7e652af83724d12898d13107f54a362c192aea30317c48c051958c024a3277bc1ff23291b7636e93029deb106c77a8ef705b947f693d91fca20716248814d1f8b4e347a26bc59109ad42ae2f890aa8fc700c43f14877838e21da7c8c1b91f213d569f78f54a58b4f242a9481f8a2e1b7a2b1c10f103e158a949c32125f20c6a5c8c2f1172147a634191c9808e099a8a3c5c3228d302e24c84950ab12d9e5b38141181546f62d685ab0739460e08b93fca2ab145496a5147a14e15628a0c7511e41236e1fa88daa257165c9624e83893a3a0a081c043020544362f1912081a7146406950f78dea44da229c1b708a51a7e34f8710a1e71ac439350e58ab2155428a859ea0cf16ac3b45065812a3a5a817c5950a2a15e27f1c6fb0f71398e3008e629f3b1fe44384f938b5a16ac1d04f6f8a2a4e442be4f5d8f02345e37387a091b702a474b489d8e623dec0bf8fe28acb043c87b85d50ac9225e373836b0e5d0fbe0fe83ee90ff14542c9911e843b08741a6884110350fbe0869146848b1d647ab40278f92009c40a83ef112e135444e824500e2028c5258a210d6e21fc0f080a3261121fe51086b713aa21fc53d86058ea6181243fca210d6e25444aa86430bfe3dfc2e387430eb21d7424d887f0982130c53b859522a921fe2fb877510fe13a2122c027113a292c1228a7b0ea6225c35889d50c0b405c74988d70ee9091644b881507de009c358889d149625444aa87c90c86192484489d503e609140de8f9b11aa235c46e8ebb109a202c462919f14c21e3446d817f03461814230822107da042c1a38331276e0592302c95112aa) (ReplayFast.packedGroup 6 0x51d46464a1599420f1412f8ed304c200140048047007a2dcc32686510d0630845948527193616c45278a15050e09dc63c4a15942a3dec50b4c8f806a3be2528cc911932318402582df0d1e099c1e28c928fd73264630947928aa51e464c8c610dc20b7c3f58c9b239a4934a3547eb9932318416f87eb008e097c1e58c908fd751b45948c9918c20b7c45c8c9709c21b84610947b28a22dcc293946f001251a48ec8261194219442d887eb149f0ea41ce8c8e8fd72944527863f0fd551ee021825f28d2324aa3ccc9918c21b8416f94410b4a010c649946f193231846469475192151de3419142a8eb0ab4a38c721193551b664c8c610dc20b7c01e946d288232342d28c9328e20a5c63c833117c651ce0a79122a8e30b7c01e946fa8d2097aa36cc9918c20b7c01e86e11fc20a9c057946ba8a251a61e28c90815f056c057546785620deaa32c05f03be02aaa31c00f01fd02be05780fe9933090c64c945ca8c3122c1c24c9985de0ba464686e12812121c16f8c9928b70acc1be4c998dc2516c37082ef05d23234a04848705e62dcc16f871f1932517e0af8380872705bc1c94f2381823c8aa2ecc6705d23242a29c2df23b21a348a1945d28820a94a29545d8b4a0a945bc5451a8a22deaa2dcc9b05d233c2a04d40919ad2d3601e8b4ca26b00fc89a545999260b9c634476b8cbe1daaa2bc3cd054a3ebaa2ac2a51921514e66482eb1921514666b82eb1925513e1718c92a89b0b7c381544b878a328aa24c3d30ec9511e16f8104a88b1354056544387a6463a45bc5b1006a1ccc1d488b6a883510417882eb1919510664e82e3195d16965ba8b8505ca2dca0e9c1b903a50e2e3a4838b0b4950fe4318f6ca87b22e42e5543b9fb250e67ee9072816f06e405b51398cf6128c445d13904651fae025888a89d7329c2458cce843f427c2f6414b8b22052c08687eb0fde3aec43e84eb043d50de1bc80a302c541ee2d6907a96231c5c3908b10a86b062c2da5433840618c27a3c6371e8d3a2601c80ad001e0402273c63b01c23a220e7c4e702fe073aa18c6410c613dbe3218f6e813f027c0f5542f884a10ac1029214a85b1e643e4406184a601829accf8726b141de83b933ca213190c37d9108a377190c8dd542b9a4a355c13e8da29587150c56145298d0614a21ebc68d07ad4ce63369338a853080c3c9846908554d2613a92372691509e31e878103ee113c7d1885f10c22154405840d05d60842a12c3f51d2b02a474a434f86ba1c2c1a753ed88a24a1a83ac6b320e94ef62ce8f7b0b3d4e1e009801902554ba628c812aa32f16ac1cf503b8c6640ea88cc6c105660ad40f250af838608a2850c111270d21663c0874f071221643058fd71f76239c2e890a090b3102c7de911910b1429e066812a9b7b2dd409a8b2a9b7736ec6df87131b79020e43a87e1010538d63e085ec9a030bac6804e318c9a4ef2717d2e9214d1a7e2f686d50d3d21ee0e0887a9a6f34dc7178e290e2638aa69bce2d1c621c7c71a4d059a0a465c8578d6a9a0b344469b82e51a093f0e3a68ec11f863f42885c0a922154ed61008228a0f304143218e5684a300dc12884a0989b41e462652659a460e9c6ec5079a0f237ea8e6c2a91dcd01861b992650576018439c4e47854a47326a0c415073d34fe7238d410ce634fa723c67b0cea391a68bc63d1a2d48c614f9230a723117c89e907725714e3642a933ca6f71d3c96d52b983ee4ae299ec7812571109e3c08426a617122423f848b1b4542968528668a5e74bcc47052f5a5ea4e42779c45508de3cf477952f583d208aa979c8691ed9449e3c09126a5b71e041c49126a527071404a8e949ff306247fc50e781ea03f40104873892221ca342c6850b9a3df42a685fd21cd148e29184df09411c0616f8700a4db13d4360525b890e0df2917c3a5075231da202cccf080a324a8edc2df06f9473618683c504c10b3e36382ce9d8f1a0c7634deb97c232c48ed8bf497c32f8419a834718f52f865f2833317c102be0078007015d34ee6348ca504fa31fa624cc49186234ec1d48d20989337ac62483a718b137ae1d583a51bd546fe0078007015542c601a885ca12b1cdc39e83e0806719e41d58033049d3e76337824e9dff2b0c52b85069de7045c0de821e94fb180477e8021012a141a534cc251ed232d24f9c1c5023a08a24f7c0a50c0218fc25387310b32238c283819d1dfa03cc858447b88f60fea3e8c2e91dfd065e0b785b10e66065c3e8875690bb065c7ce84a488b30f0c729425d8a3615f2110c011002e04aa026c459009a10cc12e83f725320fcc42e822106ee120c21282d105a627bc53480f71dd644fa4f7c005002206c48ca4459809a10cc12e83f725320fcc42e8221014a0ddc9c6860108b227cc8ca81e703820e7432886590cbe27bc7668ed70636001c53449f3814a0ddc110885d04ba0fcc1fb929908b205b42cb8163009a4a0c9c6860102ea394c32886590d7e463428584cb24b606c222cc0f71de646fa026c25d07ee4a6442e8221009a46fc0bf845907e6296c84a87c714b9116642e825d07ee4a6402691bf02fe0ddc052938d0442035407b89f3090629f48388a0714ce116454351bf814a18048ca81e703824a8a53ec3f307ee4a6424190710f8e29f49b391be94fb29f450551bf8c661acc87d4a7d951a3d4c53549f387e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3f160e18fc4a0b3125424b9058a1af255490991bb11f941667c79059101a3b2c03890d6a377248431b81f70be6125424c8371089e4d8423a874d01aa038406f896712b246ec49d525b889e4d8292cc44f08e9484e4b192130f9148b6a1c8ec0a42746e44aa85fd092a19042e38f6b0ec21d0c0bf9213109221847d152139cc225128ecc8491cc146e64ad895523ce477c959517383724f128afc7610351186e3c086470a26186a2adc63d0f02125424c8ec10f421d34370855b12c5418e31f8e4a9aa317fc32085c69a5f062c7e14d0783fa457a623c79f1e96418a617c5890bee1ac42618d50973b34bc62383a7185d2e4e5ce8d131a0e0b8c5c9516b90223e3c490501b8bf63e8c80d8fc0a06b07cc7b29034a2cb05fc881c1b9098934be6238c55074a34ba157c2af283d41aea048c6897531eac37e4ba181f202740b64b9d973a0bb41738d6c973b2ea41708ba0971f2e3c5ce82e917813ffe9e5820a9fab0c345934f418c823daa787c04707a2097a77cc0a727e53b5618183bb082a4aa2768c2fd1699396e15593c6919f233c19b83291a8d35468819040962f04dc58b4ca1834a3f5258fd21318a524ce58f83ac8fd71fac508826b08ce11f46408a1108ce1fac23e826b126631f264cc8b1073924ce22d8467091224cc8e78a32926728cc7c693d68fd7119c508823b047a328449987eb09163262650c23f0482080c64dc793085d326622d87eb091250aa64bc2b922d60b0a647c379245931ee3218fe698eb08a43168f80942f163c50b4c6f8c5a1542636c00704cd31860dc90471daa1cd23ebd3ad0ead1606261858106c21c2c99f87d70f99186e30d91a898bf239c8d44c2188d2473a5bfc5f30e9a46825b9c74f23412dc61c08b7496bf000c5084b2b8fee463a3fac6371ffd05363fa814c942f07cc0868a16965316b48dc41ef83de10ba22cc73b08b12c9e1e991d8963f21244274a518ea645ca527c1b91f1e3d8c7d44a1d8ede0e6a50bc36301c24d5250ac8db146d233e6d183271aad21ce00a801f03964a9a438cd5b0516351a42ec5990aad1fe66a48c07067235aa3f5c26b08b635721c8c26b07211ab60f086d70a15148e4298f412291121e0f181dd0bd911f613a923504e6196c002918887230e2422d8d50867f07cc835429d8bfa3dac7be84af1cb5066620783b30735065e0228f0e809f013c0cb945c809f065c0278cc3032e1fac1728ca305be0bac14e8cc503322de214ec2df11720aa438f8cc68333057c0cc4197809e1fac17582e519320b7c0cb8c6919a2329415288b8832f065c14e8b7f1d0a22e214ec3c522863b4c3478c6c832f318c0cb8b6e8333150c0824197832e121c1c0419782a22f7c19c8c5f0536496a027c7eb05d60b9464c82df0332013c0cb829d078a0cfc5ba947719590cfe1e282a5239a3b4c5c1429d98c631c4243945a832f065ca2e408380a200ac33984df0a4604f404140bd846e02f402887ca832f013c0cb8cc6815f16c433980ae832f1fac17582e516f20b7c92682a9194502be0b781970dd62172027c1990fd60bac1728c9905be013c27084dd015e0a741e2833f1da6097c01e8b16867f0a941558b2a853b318c5b78b25090e0a74a3342c98bfe3daa057cc990fd602bc027819909ba13841758b6f05be0b94631829d119d02be02784e109aa1fac17582e505be2cb46518b79054e00f4057429d82b6057c599404f83321fac17582e519320a740278c6316ea512c769404f853a06643f5839105d60b7c19f80431da6098c1e883bb078a1934a3082c90ce6124411b815b02a2057c5f3833918fa09dc0278b2d198a309465a802b0a4605bc8b2433f867e2df423e837c867f0cdc19f833d16e22e1c7688b5e87231fac64c829d05d62dbc1c88c5f0d5a057c6378715246e31d2356c2df03320a74a3043918fd60bac36382e5046e326434986ad0ff22c94143833905920cdc1c847f999321fac1758b6f02b60bac5b7803905be21ca356cc990fd60bac5b782df004600ac50a429d8fd60bac64c82df0ff2008c0158871053a1ab45b78a15964a056c439d12306722f7a356c871053a0bac17282a706721ab2438c2eb05ca318c595829710e20ce463d47f98fd60b9464c87f90d26285c3fc869310e51fe63f582e519321fe450b87f910e721cc64c8a1503321fac17582df16de2f7c0a888ce942b06643f582e519320ce433982df0dd2128443a87e1142a285e6318c7b052a328a50ac27b053a01440428133119f122c1c04873854a0a4c63e429d853a2c9c1498b24853b0a741538c5e90e30b7c6318b7517ca00f4a3947f984f606643f582eb0d8e0b9411b8c9905be0b2419c833b066e0e4435687f9054e2dbc635815b08fa0e023fcd31b194d1ab616f8b2516562c5c58f80431e450e46029867309221c7c374933910e621b443a87cb0fc2021c04281b9072205241f48f890fdd06663f582e5193231a46528199054a32fa0ccc6e1193231a4a2880430fd60b9465286730d8e08dc16f825f249a492c1d18cd519b628546138cbf076a32dc0cc84d5191e21b440382c707250666399816f197e00d42d8867309220b7c2468a17191e21b443888070c961fe446783930d5a06643ab94271439285e2709259165d285616f804304be0f2c65f47eb992632445288c970fd6326463086e105be0f14a298a15054a) (ReplayFast.packedGroup 6 0x497422287870f26298c3c7839b07f6468a92ed1e70f0e1e4c233820d14d948b63c389aa9ea329b47a88a0e841b1e4c1c4845b0419484e22f8a16a3cf1e1c52e51e39d7643e28ddc7930f0e11b4222845523751a963528c78a3c30e2450d4fd78e9e45647eb51df8f0e1f228e0c5ff1e35417e0338aba841f18f43bf862110163d2c107905f0f3d46ee3de8ccea3734b143814e1d8f7a08aa698c3fb197d2d5e42a885e850b35746d7827d050a0a0c6988e1d16ae00f489f51978b5a465a8d1c3891bb145b61f187ab24b945a627d90ac961b2ac458985b116192a468f18a90a2a718942d3861d22021fec27c85568b5308fc2d585a90da61a2433442bb857621c45084a9195220f1454948bb89aa1b021e9c5ab0b4e1a341e988baa28f17942ec81eca27f0ab4a0d51398b4e16b4a025123807e502a885c6cd0e214386020940ea1af00ec79a509b807216a42d680c122d936d62d693d09a1717643184ba79b6a2e9c1758d6a97474eec93582e31af52e569dd8da897172e2c17682f105c6342a5c5cb8b172a0b845d14b8b85ca0bbc5c54adb85da0bc456d507785be0e02831c0c127313136626840f17392a06540858f130115be2f0856f0c6137ee9328dfaa0b3004400b8126a08319fc3b44fdba1ca1682124c02904923d1e91e8086883f1f54376441d883e107279ac17503553b8e101913e9dab0dac84d44a389c2128a674c46927ad2fbe2c58ce8806f00dc5f74ba18b322e82741c037227139de2fa943493eb02444fa47d18cea1f42252c67b0949396e1838ee287770eec76a439387520e4a561c153158537ae2fa8f4687770eec9a24d5b8f324de2695c03d1cb533f6187926899ef0c648f0451f81a2147a3bec5f70ef933d60dc92d699e317d48a94ce98be63a0a64fc2b72541323e10392be894b00dc2524c89a2d243e263cc27900d601b21f7c1fd07de221e22f90768a5f18ec29786170c2a4f047e4452f8c76038429790e1110e186447787a098bf07cc9ce4c138386482c8384bf78072448a593cb2728792fbe33d91c104652d2e02383cb04bd2b3e695828719f9256e17782f116dd255e25784ab0c89243e4878b431a8e0a3c6ad490f921e0a0c1428b52921f2d2c1438da690e321c448793be90e321c467e490f84fa0a046d349038c621794115476b8c9e1daa459c24d1165240633a921c91fb179431848f799ee23dc38b871b19e123de65788cb8e2632b2459c22d04020b5232dc3a519690cce1998c89065a31e2199c333064e327a2e9ca0b0e9a283a2adc4630242473a10cc1b100420714465420da3860e6465c4157871211740fe81bd1cee043e3048fbc81bb18dc06e8191041902ae2e987c90ba6259c05590411242156c10b895b0cca006c329801502ae04a447e810f0cb625141f981bd04322564831876310e6304a32dc3a30e9e4ccc5fb415792ce196c99989450e9e055c666465b88ca196c00a843107e6323c82c41578cb6194c1fb848925321afc8f38e328157410449085d30ab602ac0ab88739e6a259a0abc6650ca61d8c0ab88730ca6196c35f89010d6633d20abc66102ae10c4006801f03561994329876313520f8c12986ff10e6243c71b890290e73f6c4b14157921a258c4598944815b094c75640ab8ba6156c24a800d0932198424b801b02ae02b42fe8acf074610c4055927b00064bfc1b982b501fe141c2ce8ab7277a18fc8a340ab8ab6174c2fe8acf08620e8c24a800d0932198424b801b002a142c28280ab0b3a2adc9de80030c7e4bfc1b980ff228d02b68208217002a006c094895b092a003405693290b3e477c5998ced17de23dc67441578ab6317c218846502ae323c93d4157a082085c24a84970cb600544ab85fd24ee055c2858161014e09dc43987bf1bd5255e820892103e6256c486895723be06dc38591a298bf156c23285d3159e177462f45d38f8e410410b8661004e005400d812912b6196c47e810f0ba5426e06f8148a08341042ad505984f247f2820c929208217ac330865b08d24ac2820cf9f1251156e2ad894c9d2f4ccc0d485cc98bf198432d92b082af125424b850502ae142a567c495001a007c0d493330b9522067c185eb1f3d1d560278cae8c37029474b45d38e22435a2b2c17f0e8648b22adc95b0e16248456789670c7a1e042ad81f712b6191c2b2896320c625642c185d318bd15964908acf12ce18f43c0855b03ee41644ad85a30be61d347e187550c363b040bf894512b2239c47888ef07e63aec8108881118a15948f391df12ae4dac8204f358e9a258a567c7c720b1159679a88fd0b12159483a8929221624c22add0590f8e256c82c8acf121a248424a849912ce1e0469789630c7e426c2ad88f1102245c483980d502fe2adc2a9455b924218f43c0879f0ab61d0c9de509b92ce125424c86610ca6426c2a8855301f61bfa84dc63d0afe166499491e712ae426c07d8549274224ea84dc4c3092a12642ac86e10f42239c4779021118a426a567c92103ee198432989590c761f1c4b386fd0dca2b3c30d4be397c60cec5fa516b88ce423247bc10f09c223da8adc2ad2639435e3858bf4a0b325548dc90d712b6125482c89630bfa49dc2bf916b121a406c7d1817f10c6456c2e5516b814a49d435492b2a0b3248482c8601121a45ac4338fa2a0b34164486929914a239744a2892907ea)) (q (ReplayFast.packedGroup 6 0x36145cfc2f105ca2e7a93bc0170012041a93ac3311a8948ee2d39430a34f002c00e81b09a1f48ec6874b8d891612243d98435087e10f48d38b8d0b49469e927804f1991343e8d38d0ea4e301040218b9ca4df17fc680526b9bc62cda932c04f24d249946575269809e3272932c2e118e52e365d1895ba49e2e344ad8c7305da2e125c6cc6327f22dd25c5cb8b1719497616a824d1a33033c1144d018c822cfc5958f4098db19042e64c37986e35f41d48d7097470b5c16a864f18d92e565d18b94973705ec1044b8d9a322e341798d00971b2e341748b9aa47749c491d4f0b801205ec785523b9a060b946964b1f85de2c7a916c2ef178147e66878c3f074a36526f1c0071bc5479e0628f3095cf0bc45734edd8d063b728f0c68d2285470675f810905a946ee01e825ea34f49bc6b45165987e314c1728c369fff06242fd8ffea25f000c161512986a2051c09d8b66a17f193485f510f93e640548d35065891632ba7f1c465199e122466046bf88ca1afc45a877122413a1e34186be964b2cd4140828716492e0e3898b828697042c162834a988f06940f2478f8f1e1cdc3e2492f802e47e2495c1231d0d22f63c688a38c863f8a44fc48d26111d160fb91268d9311844f4469387460fcc00180b28d23071483245b38df6190c87244279376016431e81c308ce08bc8b581f1125a24c450d8781084e28641f98ca103d228a42f786010e9a480462344278c7a06463a7845b25b5016602c89e8817f113c7d08b5708e5016650d8799042e26ec8878e5d144218f4495892f08ba01645148191117a263c0d28c890e8643e405f8817070e215c2134191925e24ac02c8a291cba288431e845d03fa1e040de817f19121d0c3a2874b032223543fe880911ce1e8487c88171032215c7c48427081a0e1c1c686c7017e263c39a9047030e45c41f680bb00a60f7e3498f2083233aec42a9247084e263c1c380bf87e617fc1ef40598c7a11740fe8781037a19242d185f30e9a3f0c7608c47224e06440c288e711e20e3c75d8855225e228c44f9149081a1b2405f80590d2216cc3368f208f374cf437388550f350f7e1ee83df08762c9a887ca1914564b844f450df8c7e4492868c60121093ea6051837928260ae434182c096e71b945b94e8b83163a2c7d450c98c5a188c07c85950242154c01f8164a0bb145482e50c187ee43240f24befa7ce2fba6b7c63d26ed34665c58d191ade0b9c5d7509d81c2204444490d11f9142061af8455255933d67c3916519e93fb635885910e593f664678d769f9729a463383a719993c6e8f08a189dc716145054e9785b2452c16b82070c611696a2085a49ca305cc59b8437036127e622a845b08c227e270ecb8f05d60bcc6814ce59cae3cc2647c2d7191e0b6204fc3f5013d312e31e909c97273f047c3943e8ce711a477144a18ce600c42504a63819604aa484c66f051a3942479c2e715b11e7e0028ed68f23193491d45578c86155a3b2c04f170a32741738c728c1718fc7f3456383ee4e52275c4672591083e02d81ac841b08344a084eb041a3d0c305879f048224240c4838908b61ef4625420d89d608342b1898d041e298c7a9879e8ac7298c305879f065a083a19ac74f07610cb631e88f31fd908368ef8467041e08343cf420f89d61e7c531860b041e0aee4ca8d2f14b5083e275860b14c61e7c0fb8995057625e410785fd21de294a107c78f0f0e18841078f1a8577477c19686210f0e13ac74b84671f961e7c3c787910f2618bc66e822b045a38742b180050bbe4f7c03b91290eca4b0c33f845b23aa2e4c13c831f05750cb63de8fcb0f3e1e443c987bb13ee117c6538ce5065a0cd464a93df17d53f2e8ef848b23be123465f4f5d8e9e1acc3bf4405880a32da74bc01f001a125474b4a59800a437a520c80b1f951dfe95a8ec089d7298c305879f23be13ac310862f22d61e3c3c3877f148247023bfc77f03263f0a3bfcf53141513ae8ef87bd0f3e1dfc4bc8a5906c613aa52cc62f22d6117c4fb477fa3be18bc8b589f70f3e117c8ef86210c5e45ac4fb87bd14c6182c3cf81f70c7a1e3c3c3877f14b228bc52fcf5d271a239a52cc04d14a617dc3588c470e864d9c2ff8f6b238201240ce8a59000612249c74a59809a294c0de8945128208640788a5f286e443c6838a5894bf294c35886c11bfd290631e817f2875266e0c98189133527ce00390c0932f27cc840420f841e05fc3ff910291e7204c4798fd88f3f298c305863d23761e3c3c387930efe18848f38a410e9e1e7c47888ed1022227c441901714be48b44fc87930c5e1ef48468e5f132d48b6520863d26fe07cc9168996a3cf1e4c5218a630c1618f43c787870f2618bc3bf862123ce45ac4fe874f03e61e7c4788811113e405c535922d9f9647028f3c63d0f261dfc3a7879f11da220c72f89988c171e4c4e6862f23ce182c8b589c714c63d4c4da460b8c16262a8f3c60b14c646ec3c9862f139227144c487bd1ea642344d7460b938e1e4c4e68a630efe17ec0dc838908b63eec3058fbc9c4338142448e209ea306344e94e1d8c5e188411591c30bbe016a531c78723ce298c3c9878f0736273c1c487bd08b632e2531ca631ea2070c3178e1c9ea3479c3c387930efe3d428d1c6810cfe3daa531ca6323ce48b40c487870f2629b49e98a0e94c7479c8dd87870f26) (ReplayFast.packedGroup 6 0x94c955440b8c7a3f5a1c7c74b071e11541b08fcd1416070c51689851ec2217c4308863109a2154405884911063e6c5418a0d1452102c7cf8a6a88173f3450581c308aa25844ae818f14b607dc7e48a8708162a3451e418f88aa0e2405f8e670cf20f9c20387830f0a06ec0df9383031e09bc1659140951b07dc46d825302fe41cc80e820b151a103406a84410df60b141914a2d8e960d847e68a0b071e401c1b08fcd141611544b0895d14d611c442f886110c6213442a880b1092220c7cd8a831f8a415c0bf867914b60fd45148a0d84d64064804467983ee11541c48e671f420eb473083e7080e06ec0df86090f061e1433c826f0596084c0178f2093f7047403749a783ee4962205c1f701be4ccc105860902fe102c46d8a5a92c707dc7e44903a01a1dd21c7c9a70e960e3c281896313f626141b890ef0b1e3f3448189850a422a0c505820311023e7c234822d0bbe17a48db8eff20a927ee4b1874b0a060e3c481840313f5240e0dc863b14d63e8c227901b1ff2217c430886302fe296c426880b11060fa412b8e5f20120e1c51e8743145211049b7438f8e96258c543838f141a080c3c6864308d228b48e78e691206072428a92e8945b100c4fd89a6941b1d2c3e5c95f14163dd44c2438f8e96269c4b0895d12c61e6453581f703723e8c227901b10be218c0e981870302213442a88831f0e0fa41f68e5f208e1cd41c786ab0d5e014c3ab88cd0f96192c165878508191d2e0308a7a87bf06e431e81f70f023e8c227901b1f7a217c4308863030e06041c7884d10aa202c7a588831f0e0fb420691711d821e84823873500a602ec3a586c707bd27ee09981b90bf63db41b0845510be218c7a49361109a3e1c35986b107da0fa4881873504da0e4c0c380850fbe21122aec6470d62161c7cd84c311aa45cc810855c92c701843e4495f80c23b8c53d48e78a361b7a444c48b175d018603089e2907302a464b479b945a0c72213c1c503d908563748a3e80c3085462c8a6b0f8e01845438427130a08543cd858f01c207dc31d8a8d12be258c8b586e5235207fc100911711de084c462817f21824c0451444278f8e1e6c10a895f12c63374213809981320fcc9d8479b8f8e1e6a419c0e90dd20b1c1ab82f9106620e442a88891c3e4c723cdc061150e239c4c2879b142e27ea3cdca870ac61e6a473ca6b141a08540308a8714162a349a287810dca46a48ce88e711de28f475d8855118a01348a4840d1f222a0c1a090f29f23162c5414d17995633bc3908cec968704345a191ae942f118450b4a0d83e607dc4fd479ba426283210ac9e30f8e018410a86450f36118c10191cf045617943c990b5110114be372858f0a5d23c6315862d08511e6e10a8a0b03e61e6c4d4902c8f372a344d381f30a063e4452d84311a2d18e6074935684af07dc9d54215a6d629ac4f181f7134e258c4af8061150e18e43cc85030dca46a447888ed1022220c7e489850f36282c66e8fa5208e402410a86a914520de412b809b225d1e6e0308a87134e46a49ad88e68bdf1e043cd40618bde29ac0308c59a506449a030c9e30bde29ac99f806126423164898864325c14c8621a8433151a28f431e86e7042b140c9b391a080c317bc535933f0862118c101822d1f1a269c3e387930ce622046748387042a018451486b326414dae3e38a8ca67f17bc53591279fc6282a816c8511451345e230933f20d117be816936b1a2e28f421f843b084f278c52d8389151a18f40fb896312be100c9b38f53224e282c7dd877f089a070c8b5822f0bde1acc0f489a9084d345e8168b8d1a2e278a9b5d02d26d628f45c689e31a2e28f29b5c9a7087606b44f1843b14b6062421f84890ece4d9c62a502da05a28f49b589e294bf07dc31e8a5ea6ef1214652536b8f8e345e546885b8f02216c68b5185a30a32fa9aac7810c7a345c7ee939ca1431ac42618363214140b681689e3197e26a41f98a290d661f1c54693670efd40b63e3895f12c6269c4f18503151a07dc0dc87810c7a316465f89a91452402446a88d711be21547a588050f421b84816898501f60ddc192832104b60b1466e840d268b11745054c5993c6269c0d6876726ce296c0c48c58a67f33d440c440b889e0e242388b5708154cf63e18cd8a6730504651533383ee4e72994c35d2625216e42d931d88b64ae2967c1170ed9435e07e92ce917b10e445e504d81e64132756c543064901864d4837304a6018475690d705714c6e1c38672a61311541f452ff8bca3fc2970c4350f1a118c101842b085246c4116848f242a486c3dc52db81be082a7f1c4611fc54b5e1f88cbea1a30dac06f8baea14f4e247b64ebd814a43425a1cebd21450a061408b429117147c20e456f80d21784318856f214d129644584a4a5930e741cc91bd0e7e50ca7a8d193063628426a7c04328353126120823b1891266e4cd8f51131130d661a8d4e9c3b472c28a92c2971f38746bd8b8f05ce34b2962d2771f2d441613583e69b3f0eac6cf4bdb87ee44125dccbdb07522ee2961c005001e041a95fc78d08594ad663492b199260b846525299936a045c4ef46c98d924a62772c3951dc94ab61c48cb4a5431e349d942db818a0b6a8bfd17f04c54a6651489e9137646ac4c752538bf64fea6c2cd231aea0b846d04ba78032494a5cfcba7173e36141718bcc9b0b))) (q (q (ReplayFast.packedGroup 6 0xe042218ca4831f041431f8d1e830b2eec3db8b8e81af11c442f8861162e218a05fc0e501ae15cc0e180bf26f241440c28fa310c2218c4058883031e0e3c22085f30c6e32fc3bd8f6707ea05fc82b9200830b070c22a8f6d10be218c4268883141a3e6c50d942514c902fe9bc8f6d10be2184431884d10aa202c42488830b0a02fc1b0818506ea161405f80a308aa329455c8ca70f661ed43e187c1195e32c41ac838f0be61c4c7a443599eda218c441885f109a070c7ac85ff2416422486292a70d4a17b44a0900f17c102fe23683f906c20d647e28ca3197e1b043d7830d198e33346338a13075602fa2c2cf6d10c6220c42f884d08aa070c7ac8a43129a252c5068f9b1fea286c532838f0146304c90590890f82181c01040d78ae6035a06ecb9311a9035e07280d726f20d840e1845508ee03740c7c863110621844059051071e18dc2368a3306b23d9c7cd817f14290376828838f0be60d8422a847710c6220c3bd86a910c2202c42f884d26c21d0c43386370f0e11b422088a301ba3d9c0bf818f08eb0e0c652418f87ea2d1206ec45512f6299c5068f9b0b1e286c532909d0c0202a424d90f481af0d84072937908f2218c44188611092202c42f8855109a037406b8a33030b24d449c818f145d03762c2897881af11e442f884d08aa06fc3cc886311062184405902110aa23e44a1893f148607dc7cd8fc914a6295447d90111e921d0c33586ab1ef60e3c31b80dd0e8e11d47b380d7030a3c843c2c785059a103247dc5cf283235bc73d48f988aa11e4431888310c2202c42f884d154a0e3c2ff8641218a252c5068f9b1a26286c5328a6701521cc47bd84a711c61bec0bf819d0e86082c75380d50d52437c9b447838bfe19048f3458592f623e447d818e8ae7401c072424986da11e2072c46d01ca1614013898c81cb09244d383690b0a242c4838999089e07dc1638a5f250e26ac42f886110c620ec42688552042202c41a88491106283498e8407031e3e6c30486150f0a1e0c1c68995133e06fc07289a50a06048474089a08a0703a47d540e59f36267c483890b06d21c2c1a4834d04de044c07285cf0a0615843b08f7b0b062682072c36926c21dec3578f210ae60394413821300660bd20dfc26d037d3eae37482f8934f11b43e4845508d2269c21b8cce934f115410b9212849309244c845858b0a25a47ba898c8b0b09244c88585133225a4124899101be0da47d5886110c6202c441820b1f3605fc4cf89a704ae18dc4d08731071d16161b4846d184222041c090bd27463e843aa4249a6f216144cc8fa310c6220c7cd88611092202c42f8855109a113c483890b05be0d840c78a0d132a263c2208253197e329463482b105362cbc63f8053049116169bc929b0b0a3dd44b4529b931a10e433983871eda115442f884d07d206d47cf41bf837e0fb2940c63f2821484e23683fb198211a44c65001909a220c5064c5fa0123a948004a838dce2a0c62f50a18b124282840c1b9210140468088776a3cf3e8c42f8863109a220c862c44f017e39940bf90c5270519b62398ea51cbd128e33684a2964f3c3c59343bd877a484a734c7931cd12fde18491e6921300a448444a18a4e12820a7c14f17ed498618894569cef18dc73b49d380c2274a630c5fb18c12dfe31a8b7e8d5b078c3564dbd8d1a512223ec23d08f9317e31e8c5e90b3113c42c4b17909a215440588491106063a0d9c0b710c504ee0d98dbd02762c5a8a8cefd0a1942de72b939687ab1cc41ea8f7a89d31ac42fb84e89adf1c2c2c49150989702dca1f440b8e9e102c0c48619189635bc46b9382883f107c4134f2d82160d32689c0e10b1e18ec7d5886110ce202c84e90b70415310631d80e906a611d22b5c56b0bd92d5e1938c7e878b4fb45ab92b88767368c6d78d4b07920f141d983c704d637046898d9718820e4c79680329f7b1e4c7348fbd0ce549662208e6b1fd5441e0c480be9c0b1e4c23482030b4e19043b09107086e18c4a14914b060236ba6edc3752801349609093408e8b18f43a24cb99c0a34941d38dda98d7339c63583a71971484e2078f68965718fc40f86f31655477e3859392a14b294c0c4899e9f6b088473940bf889e02fc7da84728f2b1e54852501f8082172a80cd01f203146de2bb80aa895b12b42e545658e6215947bd51af8d9e1bfa8cec3f5014643f2815d02b07b545ce21c837aa2e30bcc5bd51418c3a18942ac512f8c5208c2893c26b1aad445e074820b1016218494350f3a7a2010400b8100a05f026c64b502d888249827bcc6431ef140ae81583d8a03b4d64875500d831617d44004b93909a21545c944b38c8639bc25985509dab044476a46f38df21bca7fcc75b25013f7692e8c92813f068404f4fd78b0e4b3a7dec43922953e96739839c8fb704843ed8f809f431ecc3e44f91886e1f22751cea31f053bfe34a87d311693b8e8ef87c49d4711a42f58ff09cd311a4101842e9ccf072494d4d199cf2488468c4b25964a31fa70fc5370a8e18c26a7c31d1a9e0c8251ec659147935566ec8d5507ca37ca62cc8230fa10db61b8836d12e92e4e1f38327080d2a36314822895073f743ce4a6b80b228aa4f5c05913d5296e0c585f5273e3f0251ec65f0e2128b6090902e9453048475149858bea062c5c949618c8a42d24aec86108dd20064008fc08cf3) (ReplayFast.packedGroup 6 0x2ffa4a1c32b24e9108e211873f074124fe02c89bc9253010c0258558825304a44948ed89273167c2a84085804a021249ad1fb1aa210022b4c569083a4f7a494c0650251249e5858b010b622aba492c4d50975049e099812692470acc485c89f07051f9636c80eb85fe455a05cc02501724ff43f280ea921313e446949078d120c445a648fb86c2274a47cc36106ba288224eca7514f61274539438585be0e1247ac45508b62722466c36306c225aa463c6db27bd22862c5898291132224086811712f922264b8811113fd219e086811712d9216636986dd108b042416e4807900e29fa400c6dd1dc1085640082151511204e4f286e513b9201e3728a7490031b9c3728a388faf194432f86fe842718dc7e888a11136204c47682130c324d323e7c69505811f2e16f8e7d0f724f3c68247858352405497d4783809e335a3bbc2ed18d11d5e5dd8d2305ce35d23aaccd722e231a239ac2d9009d1cce1788b788cf34bb416c466d8b2a14549f18fe68c1b2f342448bc089271ba406f836b0925181e37386e91345174e5b78b890eca0e9c20a8b768b0b05d47cb45739a722f3c1738d86892722245e6447789124c4a23acbef230111ce1ae8db2819b033491d44479a920f7e19b8d6a8793169c85b43c5918e0e3a1d9ccbf0906118466743939f1646c42ef909300b50df60028255205d0dee0958ef6846b05c402d41f586ba4f220c7cff500c1061e2ff8e4b03d1060622d874f0e8903660fb937a810f021c7fe823506fa063c04385fb13da248c4938353037211547b6880114b6404442f886110c605fc1c7884d1016220c0df83e901b2283c76d837a81b3021c0c381810c7a0f7c1c988450f9e03640fa8210846b0df404383b306a611e4431888310be215442683a30bf611b40dc8455046a403440087770ef60fa433587330f921e643ab88cd100e0e4c0fb83c50f0a183430883c90926175a1d9c18f07660e8c0438a33126a24e40fb845108e6217c4308863109a215440588831f1e1e141e4c451010e17ec0dc83df0eee1dec1f483ed0cd61ccc13787d68767021c22a8f4f08aa06e4236885f109a0fa41c38f910ce50df61be83b2878b11441e243b3a6f20ecc320836108f2217c4318f8707923e1c441846d031e110c04381cd07f62bec57b8a432036318405b85fd21490f2604385fb20650df604383b306fa27dc7b6845503a50ece1d9808686fb08341019379010e48ec1b08fbd08f20e1c42f884d06bf06e4984418fa6f2063c04385fb08da441c0dc901b149e3e8c227866d02fe0e3c42f88630e86190442688831f0e3df41f6877b0e6a17f413482870d520df4220835e86fb01c40e683fb1432294c160807b06ea25e20c7d379031e021c22a837d06c23db480e8863071e220c32091d3189617f4532437d810e0df41d9c985071d0df61b0864108aa021c7028fcd08ee218c62588830bfa0dee8e98a0486bf17ec0e6846d03723db422a885f10c619b4400884d19ea1d0c0bf83e90cf20ffa0c7d379010e06e472e8f6d08aa217c0e9884d148627dc1f48439263506163a1874d1fbe0e3a072c4d50b41035e3a68cb2817f190c2ca908321ee425a043ce5d26f2063c05f8973017e1e1c072846d08aa021c06b83f5030a11ac4fe8afd1be611044f682c71aee1b7416a80cf088d06161fa9051141617cc21b83611be611c443187c3110637e47cd877b0e1628143548ebd1411035e05f80e5010e414450585f308aa317c4f4408786c202fc4fb8455124e248c1af808701ae27f2043c45508e2217c42681bf08e2218c441886110f202fc4fb8ff51416190407285ff0b4e1e1c4948925030a3e6c50290cd11c6281c1bd808713da23d4374911701d205fc5d787ab1ef90dee31d80bf01ca0dd415989ed1d7a1ba462080e91412185c9a5418588e2218c4418861106a02fc4fb8ff51416190407285ff0f0e24a44928f9b140a4334471818508720dd46d04185940e19042d389ed1a0223d488b850301d205fc16281851ef90d7e05f89e908aa0ecc238418f9eea11d40c780bf026603941af89fd08a211b42358ac5199e329c66083f5079227a41bd8ce7204611041be85d288eb397405f818f08ea03944fe89f714a21e0c505447588ea356c53691a514b911d650789fd10b227da1d9c85f2002218a0c7d37901ca0ecc0c7843707ea32fa0c7c35f08f2218c44188611d26217c42683b326f21e3405f846d026603947ba89f708aa06fc80b87cb0bfe021c4f6818f01be2dc2043c27b05be10e46528cbf05620acc1528b2f1f3633546348029010e48f448443b3a6f211b4099835f076610dc23a43b382664de41af846d07f2328c8b98cbe86fb17fc98340af806a02ba124d20b27b102fe05f80e50492070c16f900724ba013c1d9837d07ea4de465f87b319910df60e1900705be4974236925506fa329478e875487670b7c92e804f08da110c7ee8cd7197e0fe41ac8ca505360a9463f945916f60ce40a88be886b30b7c17082e318d245145bd4249817e03941ac83b304920fd423682df07020d4c65144478f6a18c2124c0e50ae6111c828838f0be618dc2b9824910c2218c40588832666402450d457392ea115462f900504d64062223c2df08da0dec2238f5a87670d6405f835305be11b4201820308d21e4c9ea838108aa0eca1acc0bf01ca401c1a9846d05be)) (q (ReplayFast.packedGroup 6 0x17c21e8087088228d421b8a61058e0d5c2498a7503ee0d5405f83d514f61fd44048ebb227a0fbc5014355810e28d453082c712fe0e041aa924f19cd124e12b8503106e203a05fc08700be10f45398441146a10dc53082c703ee12641e384931406117c9239391036e46ac40b86091a0e29ec4058857042229dc3b0840701aa45bc05f449380be021c21e8441146a10dc53082c707df0fbc23bc7b324d110ee08893b8817f190c9d280bf099a39ba218c5150b2a4e948e5904c87df1e1c75f925d05aa033c3da88fc87a3070c97a43c79242021c4aa4365847a124a194c2df191a22b44ad42919406021c4da41e98c463f920e7c87f0e1629da0d3c241047e39a44a44185a0de1adc03e88dd10520a4206bd057078e3f1204ccf652205022653c907280f74564760405f8f9210ec03d805f147e2704044843b086224dc519893b13da0264233916b03863cdc8e18623218206148fb877e8113022421d83f3086228cc22e80991f4e4a4436091f708fe37fa04cc17f034a3f0c0304089887610c44bb8a330a5e322406b8a3880bf017c4b3896500f6022404c8cdd141e0d5c24583f3034e2f6c05181bd086229b41f9843b07a23ba464b943702d6003c9498f310b2a2a146838a8a834f28ac13590532492351a044c98706d60fcc989405f80be10c44e6807b00be069c04c8781123a248466e86e7136a022494889bb06ca117498541a78f02017c03d83f312de1b9c04483ef136a070c65080610be618d49a688ed110642ac4ed928b201226ea044c17f034a1e8c030405f811201ec21881a70132017c4fe894d1296337202fc1f700f618f402f916b0c46061422d85ee80bf017c0d3c08900f6216c1f9843113fa25ec4a6894b08ce45ac0e1822f0dce0dac311862f03d206142ee86010f3a1f1453288ef0e122d82044c1a70efa01ec1f984310dce2dfc03081a501123e9c50d92010d820d942458da680bf01ec24583f3087610c437381cf00c206942ff80891942311c7d38b2700b21b0402f920110e20d9413b8e311b9d073e37385af0e9a3f0c0bf8fa72522480402c86c106ca373c7178dd2834f01ec218877d12f614bc5418a6701af06143a6863f00c101ee0d3807b0876270203dc1a7039e01ec4db84670862273c21d8a0080f7069c4c581a70652073c0d389b51242247421d843100f625bc66e800705aa260a03dc6e708760dac832870300f6122c06b407b87aa18fc4ed86b10b2201ec461889681af018471780d6839f069c4c581a713ca069c0e78329886227320e7c1fd110e44f20d3c477034e10ec4c841a7839e11dc21d8a3f0f4210c449b8a33127627b4697846719ba22cc03081a7147623b444184670876122c19483d523a628da194c703042a338c6578329193928ee76091a90e864a0451c47a1887611dc51f81cf036e07cc31e843b086228cc7fb8781227a018440b880b1e9608448d487a101aa28e437083d50c7e28dc9d28d07147528064598983858e0d5c24584891ad121f60908a290bd208ba3bec45f14bd11de1ab8476892721c449641cf887610c40e78493147e25dc2b18a328927124c3be8986892710ec0e785210e060414249477d8876073c290870301d204143758b84895b17f425641cf8efa10ec4bb848906c64c4a03dc59100f6220c43e8f87039d1df64c1877d12d226ac2188c6513311df63be898709161b9c21d8a0100c20f544c086b10dce0d5c83293cd19591df61b58476839f073c3be4983887604143818a89091628e437390d1130529e67b1910293a719348c8499b8ea6274a324c5af010e062c4cd4247848e3c82097c649037a04bc87c49e193c2021c53c4d099fae43748a44c159b4638043908dfe836706cc23c4a018e9a30520a5c6b1029526ce5008087136534062fb8fee99cf0dac06f8b74997b41342aa4c6f81fa402a5a1c0df168531960fb935498c348bc65e83ab18c92f9e32791d6965b2cb45bc813517cd312e596933916f1310685e91ce982b39247e74bfb8e1615725f7c45f19812d86358930c8dcb1b945b04be19f8e3cf48c14b618bf6468258ac13f028a2c520a1c14316c12d261a08d0889bf137c5a44bcd8da60c1c344917e967b067c76d4b1d98020b9c5fd44a3967a2c72015c02b0945126624c891c96b705e41cc4b499c522d6c2708e228e831e243a08e6a967b2d241738b3c975f00f41324499810e254224bc497093246da5c4c6d3171222b25c9c00f22cd2e263c68e9681830c6406090d891e72ad44798a9e96ef34d45e582e71b052dc6a2c8b7a96b30a64763494392862cba49ad3c700960f341eb8934969b0014a314b4585be0b6258bc4a71d6d2bf6062830522c5020601480811201250e5bd813517d11fe64a187f895f700f496c4af785be03fa562c62318dd1f7692287dc810b014c0424a819d9a1d8488048d18c42234252dc62121c5266e4cd8992949f188c88a4a15838608c2505c59f22aa1682502cd611b020cec71649ff843e3c5a4d3c5911501137e26f8e2509c62d624d2c9a71349137e26e84df16b926f60ad80b2934f269c5ff83371801269e1a1833d1a89269660a8d5d067235fa4d1c27304ea003c92b49859c5634cc1798bc892fb1b64874488b8db23a8489582dc8163003c00380b0908b147c445884492e348840b1496d8d0622d24b5d09f0461250e4a18c01064e) (ReplayFast.packedGroup 6 0x1a0c326867d017e0c74192864527a24a8c1aa89f508423bfc886935e872f0b4c1c98433226201343608fe308e50b4e219846527de1e4c1c98463250619cca1482d107fa1e5c1cb83b9076e0ed416984651f16473c44085df0392172c23b8a6285a710cca1482d308ca4fbc1bb855b1f16220405587110bbe07243268f7f25461fd2231c4330726118c2ff84ad1fc60e4c02f89e8896b09ac1ae848d1a9911ce1bb804d13ce11cc4f444ad88ca3bec25686bf25fa3f4c8d1405f8d660d7402f43b38766263a231c39307fa11943c993491fc60e4c23189e90d6609ac642446388ca203c36043b388c209ac8214393935210cc1d9820308c60e4c320878d0ff90e4e1d989a9086619cc3c983930c7e50a4168846327de169c1b983f11f3e3e348e78f550fe2177c2f490930cca4b944ff8255096a407c19243b3876626d43e384ea8ffb10a41c9c3f707e20e4c4d444eb8906206c1d9843309d51fc63c98f550ab622c23ecca0f16e6281a275c003135206242058a0f040619cc0dc9103070e1ff440187d9109a40843f888e107d20fac7cd832f06862a1444e8a89251a2a2c2758e6d130d206e3c983b307ee10cc4c6820327aa206a1d9c433076512d641b84b5008a1fd241bc1010c261a1c3fa4829886632fa256c6c10d7e1934256481ba30a28c41978c7e901f17f41f880570d7e19348d184ad076e3f4a256c6bf1e4e12b23fac31b064a0b4c37e47a38aa245ec2a947a180ae49e23cdc2f11b611a461f9825306e61a4441c479780ae3b923c0cf3506911be637c90d518dd01f603e92ba8efb070c4cb46f380ae435a323c0a520ae18040e18f59284a06840cd86468d6f415c0ce81c32416182c05580a51f8a3d641248611023a0a6c0b146478bae184230ac24104760ca2309c79b064918460108efd13f5182e0908c7488970fcc22545f9982601822facfc50d8217d42fc88708c13116c893433386663dda2fcc03d274d17d60e18f591f8a07b40f286c10bfe243c8d382730be3001400881d68b47070c2d145ef8e2637322ebd235151a4c1a2d1c229253a3a622b0c659217e1102281cab7198912ce233848e892f169c30544939f6a326223dc643145217847f34477892a427c25a913688a70d549ae834c845718b411540bf81f602fa225c057197d11261ae845b1b5d11164408c41285110ee1b1843a817304d405c44438be240e2220c05723e502be1d480ae887b015c9474437892e21da218c133134d03060a980c0881b11fc9bb43ef80ae4dc21f1ce1d16990f8602b847a87bb01844d943dba0a249ba1ecc0571fd50f5602b8d40871b015c84a438180ae3b221aac05707c10d3602b83dc8693015c1f1432980ae0f6a17cc05707b10bd602b844885af015c22542c780ae110a12bc0570889087602b90e08433015c76941fd8cae2caa0f7d40f221d075e10c81a8839f0e8c7e541838c9a12ca00bc0171e1504be02b8cf4815b015c056411380ae40aa073c79703dd038e5488fae81b7015c8b640d787ee3ea205fc6f30649017e2468cac80af02fc02f8437139a11044e0843d13aa0da4089805f01b610f405f84411382015c4ee80d712de04141c087b301c5036e05f898b00be10f405f89d50bf6015c4ee844113821ba41b48437139a247c48d83a308a20b1c238885f10c2218c4268855106a220c20382f905ee036c0738c5f037e411c1c690b91f39015e02f843d017e275422089c106d2190c21b89cd058e1e1c02b8381191a2ae48e0405780be02fc21e89d50882270421b89cd06d2015c06b8113936a07f49d740d780be10f405f89d50882270421b89cd08a2035c4ed9389250d015e02f80bf087a275422089c1086e27341b4898b025e0f544f181cf0bea135409989d513822734163845106d2247c48d81b908de217c431883b1f0e3f040eb80571f2a277a02bc70b06920d3402b826b0226060a097c0bf00be262c21e89d50882270421b89cd06d204bc0e7c453136904be02f8441017e270421b89cd087a0b1c3c381cf156a190c24c83c7025e3f9c0ff87b3086104be05f89db025e262a0e7c6431d7e22b416b412f80be10f405f89df0e16191c4ea81b90882270421b89cd058e11442fc8587098604bc10e840d0c26185c0e7421d8c8e184430a81cf8ac2175c447412f817e017c21e89d50882270421b89cd08a20da442b895c822f14542ca91cb1fce08040ff90c9004102fe02f843d010e10dc5308441146a045c4bf836b017e29d41638492817f017c21e8441010e28d405f905114f618dc21b8a61022e25fc999880f106e1fc40978643010e28d44bf836b01be0b1c17c86e1039e29dc2c48ed4839f14542c98e812026420a08bc0bf025e017c21e8437010e29842208a3501ae280c08b8a7504ae478c404411780be10f404380bf025e035c501843714c207dc2208a35058e0d5c22f8117043a1c240e741178216045c7408a76825f021c02f843d017e414453d8637086e29842208a35025e25fc06f9333101e20dc4bf8a3506d629841c082c705ea090c194412f80be10f404380bf14e6414453d85f30b4610dc5308441146a0b1c1ab849314ea0d54501845f07de29dc28a859521f204bc40d84c11082425c2bb87091e590fbe08b8d0886ab070c92e8476817f017c21e8087017e267216bc2d705aa493c06785590c9e001c91d84bc817f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102e044806114ba3fd44f243ef90020b721f2c71f1b650aee47887a30849052e04b92de815b024c213408981120aec02b805906e6000c259408987a2064402c82bb04a60dcc00180ad072e015c0a5817f07ca02249738ca487cb27f44cc81f30bf639d20a5c2f9069210f41c3874300221d1464b899900e242ea056c3d103220aec02c814b034a02b20a5c39704a60dcc00183ef0d220be43a190c3070e1d141f2807113fa052c53243e592e625ec22f874485770f440c883e50ece103415d840d0ece102c93f874f00c214bc3bf89a10d6215944cf42bb932a0aec0dc90ef0a5e294c44e8a54881b10344b440d9800603645f786be87cb0ff423f819107a201641b9800307ca42340e186231d2a08bc991818700c23fd42698a4287cb0ff40c883d100b212b431e84630bfe03640f983e5148614bc23943e58b5e0dcc001827b05be1d3c2978cc1199a501c65a83e518fa123c6338317052e312a247c4a50cb6330c7958c2481b327f422d80d887fb064402c8373091e113423384ad06c60ff206cc63d13fa03644fb448f80b20dcc001848e88e7322487c8a550e86205c5208f7e88c7018493f89f7148646646444449869205d419443d180b20dcc00192e312dd02b6030863504a60dcc00180610ac21d3495e86a907a202b20c8c05906e6064221fc12f103110364bc840b130d0fce01e887087a305fc87d439788b611844fe418f800632fa0c2c883031d01660c2889f00b2000c16f819114d6119c2478057072e28644c789bb076201820c2c0032651016602c83f3030a27ac44f800308ce0d96496893107a21e842ff839700c10d6e9928364830b0fcc02c8003030a10fc1ad840c887f119c4b94185830a10fc22d8693091637ca21fc97308fa18220c2c97b129a252c4fe83d106b609ac300818514c901661f9821700b229aa1f8d30707e101661f9869b042e27344b7805908c50ff6653847f19490fce001882887e309ac2308d568323000ca11409ba34a29b202fc35b03090166086852280071f1c02f805900060fcc13d818103220ff421f805900be0fc423384d707ee000c4b3809a887f017c02c827b0302000c1f9819111220cb45368a670e9e1b921fec189112217ec81a87d88137122404d91c301ee06a466e933b18910fce02c83fd09ae0ddc07d843f0df645e415683f311ed0ff602f819109ae016413d818101f60fdc00183f1090612243b383fd10fa02ac04d43fd865a055c507409b86ee14c466e91c3000a095404d919b1bb50fce02c84d706ee017c8bc8321055625c21c8c72519a9063e7c48a0c80b31f1c02f839109ae0ddc0c7892d145624c402c8cdd000e03dc1f9805704b619121f9c46714362864498892d07fa29442fc418f88e6135c1bb818f07e6015c233844888e7135c0c7805707e6017c1bb894b129a337412d80f7063622bc69d43f380be0e440c7805707e6116c8c243f38d3627f20c7c39107e6259c4b2820d09ae11cc507846719ba0ff40028739031d11ce02f8a6d14ba055c4d5804d0ac62a121f9c39107e6119c1fe847d031f135c1bb805f08ce11cc22d81c3045e0484055894b1486304c0c743f380be0e4426b83fd009a0fcc1fe88e900c2169c2ff93071eba1b0450984b487e729949ed89fc8723135c1bb839100ae0fcc02f84eb122a244c66e800704b603dc322cea91ea113ae1f984eb09ae0ddc233805f08b609ac1ae864487e70e4402f893f07e6262c2fd8463109a2354804447389120a121c8c3fd00be1b2427586f9038645ac233822f0c4618b40ff847d08e64b241c846f980be156a2b1cfb320dd13ae02f89cc89af1f1c275805f05be06040c884d707e225d450d8a2b1a5e43bc2b1806114464f0c51244d783021be44d48003076306e40c485af039a17ec39e84c50ffe202c424820b01c21d9c1c4808907620eb45448743094a3dec26b8a848ecf1afc536473d930e25ec31e8fba8df3286450d832d14550646275819107e226ea0c8c05f09d626ec4e680030ab60e2402f84830912470c1cc8cb6830306041f883f3131d060637c8181135626544cc863d03ee06420c0c3f7143628ac50c8f1b03011be64c586c987ee26ea19fc5f3067d1a4e13d86928d7f26642058a428d270d6c13586459a9622bc91b92351ada36fc1a08c0889d7122427545cb88b627322adc9b513ca27347a989c689d70d7451844ad92f6261c4bc8f5312e511de22d8a6c88e7134c4e143b39df641021c9c3cb2829017e3e3805e85a71504756427d8ca20e7205fc73d25f9017e219805f0ce60e4c94183fd076a1194101879327aa123416993ef1f16473c44085e512c21c2405f855b015633745d08d3b131e288c2ae8a26817f017c1018f8b0bca2204169879308ca473c4b081c90bd2177c7c684330ce60e4c94183fd076a0edc9ea848d2852298c7f3856d017e09f47a688ab131e25d48778a2284fb17a42ef869328ca255c28240bf886650a4168846527de49ec35f86f9043d017e1698393017e09f41f986c908ca1e4c9a48061091a017c35484730be61dec46f880521d60ecc4c64473931601e44b74463a00626d213ec2d300c20e4c13e839794323fd44dd427d88ca1e4c1c982d3269212343b3805f0d7e1a0c9b38cb318ee09f464540bf87260b4c1cb83f30d92017c23287930f2e0ddc21993ef20fe3bec360927b0d7e) (ReplayFast.packedGroup 6 0x41403d804f031a006c0e6805713e6000c02c42ed8e66328a0c6c3f30866018421f89a909160414176800300360ff403d818d0c0e07940548bdb084f04342d08cc4831b06348b291ff084d10ce2458433020a0bb4001805700362cfc03d8c6d05ea013c8ff84150912112e2138cb50752333221fc00300ae006c12f800704c2193c082873500f510ce00d800300ae10cc5d1800300f6013c08244338036000ca21800700ae47841fe807b086a122c244867917290f6e6f183db13e510c66298de107523862082c3fd0912332206bc0031e2650da00fc01b00063c3c02b810525863e1400f80d6884f2da41788c3e8037006c176c3fd0912000c03d8057171a183c664401b8912122c00d83fd000601ec6878c67082a0bb2206c3ab18a50fce00183f285db10345fb82ed1b520bcc5d242ed85da48b2206cb1f23f1102e56b8adb1531006e001801b00f50ff6001870307e72e3403d403b807613b218ec087122101de03b8498847b0c74682807a80ef01dc245800300f608fc11d92650cc601dc32a800300f62e3437f4077881601dc120823d091a355203bc23f0476000c03d91931a0a195433187c70e0a15341f9866700ee0ff2205c7c707e6000c03d8667047e08ec12084851a0a120c03b8dfa87fb31247a18373234d0fce3e383f309b2000c03d8663047e195412089470dfe1b9c6f343f3800601ec11f823b090a120c6c243f1917a01ea1e8c64d0fa50de631091d081ff003411f91608157133c08f929c803f08f4139800307ee0de45ed80a30156007c07f8c96878f3b0c987873f0f710d661098a4a8573084c3e38a4a8427021c4e340ffa5964722055c00d001e17c200fc2c123d20ae200dcb8d05e900361e387c9001a000c03d86610ca61c148f689671242256437580e90c190036001801f0156125400686610036194c31f821306b203fa109c01f0cc2194c10943598dfe4172109c63f06b1007e1e387c91242000c03d83c712ce21cc03086650ca61d8c006801f07a2015c0d8894504ce405c0c9889b1866084c47682f30f390f46001807b078e259c43986650ca61d8c33086ff1c6d0f1e3e383c686ef149c54343598dfe302a190cb9f064201ea19fcd0d1a3a0ea4616433580060d5c03d430b86163a3a191c04f19ae324c1ac8ca4850b0c8c8ba807a81bb0e243a98aa501ba4d820c8c44f1ec106063d791c480f706444e083d1147e01ec5178181067e0dda0c0c07b07a227040c8820d147e28bc9bf8991010e28d45178a3f1ea628cc232874f08c238840c08df3285e0fdc24689a3050a28420c0c461145e28fc7a98a3308ca17fc2d3930b09120fc41b180ad12ee1ce406b407b87a228fc4e08087146a0644517874f13da119c8e1833514660bd41cc807b1d820e244768dd911064d8c0c04335810e28d42339283239e22044c890bd031244ec73488d7070e212419a43d187a227020c8c9c10322021c51a87eb00ae021c96b8a3483230fcc4c889c1010e28d44f681f3074606444288b5e87e72704043844b14690fc61f88a1087a3021c3e38a3487631df4112907086ef018451a8087137d04de1a8813702890d9627984ff0bd90d6e374832d94ea021c4ee43098c824d0a16ccd8b1ace0ce460d4207847e45da0c7c0f30a32155a0c3c30922ad055e0ab8dc91b9e1c546e8415782ae1c7c38c8dd482af17bc6e5414599fe1c743918e4e826f1c6c3928e4c81b3036409b813f17790366607814516c501761d38c6680b3395416c404d8386447200ac20705a24afa001c7c7002a063c21980570006013423391c30732061c52e404d802a063c219805700b2000c0268a0f13ca2974536815708ba26ac5ed8f6908fe3ee2026c015031e10cc5358a0f14da11741ae930a802b00540c7843300ae01641bb8003009a017423391c306fa06a41ad80d91282251483840d9a3860e6406c9071121a0cb44a6435b80b20d6c48c891719b90d6e233805923860e64001892119ba036611d933b173901760c7847f031e10cc02b80d90ab5013600a818f00ae0834219805906ee000c026846708fa01748fe835b19ba0d941d883d1007a243a1e8c96d1d0e1a5c3e243b1831e10cc02c8377000621c493d888d19ba001c07b931f063d01762338059002a063c219805706ee000c43e80ab06b633745d086c100ba0d964c78a1914360cb44dd435b84760d6a02ec3f3121d01360c7847f031e10cc001805c802b0164026818f00ae0ddc001836517b6028c99183b1062e03c464b80150be10d960c7847f00b2063c02b820d06ee000c9a483d103863cdc8e1822f02420d921e8c18f00ae08349a48059009a1b042198377000629ac4388303072e3f621b2c0ab023a17d41b243b180b2013402b820d06ee000c051943721fe11fc3e2920d0f9e3ac21b9c63f05910646230843f1cb1043621888a11301026e08681111361006600c800b020214c2044c5ff1d9a1fdc96c82c880b31f1c02c405d872e330202cc0890322261c02c83730006017423384772631017604483d1130e283c4b3896500b2026c129805706e6000c0868a1706c62a245f290591dd2466c02e90e6830f29b423b8fb88137102c044805904f60b7c206809b07fa10cc4f283b11355026e206840b011201641b9800307fa10cc23f809b038645ac1178e950c464c8c0c3409b8136283a206c08914b9)) (q (ReplayFast.packedGroup 6 0x21c0ab4247848e160c504811514ed091e503811514e907ee5598aab074a2af20c3c0570de2193c0c341cf82fe073a0fcc19d0041045608a8087088e3cfc8d289e50872273208ac11508da0b5a08ac46d058e04543c38447037a115c043835308de4ebc42f886303e2213444183e9070e10bc364923b154a278a08ac447037a115c10b808708da11ac209878d0822246c48f83531de611bc9d789df10be218443286170c3207ec0fc8ebb109a20d446293ff022a0e2c1f6826f06720d1c55a8c7b06b61ca436582f70d5e091a223c05706b210d624480d6867b44a45b381351755096e5308087139908c626989fb0041088e3e1822c838f0d844e841058f9211ec32181c700ae08ec3e187b3020a03ec186830304621564312862d1e76121484686a1044508c63e1823b00961212115c45508b62982111c25507f623e44678d68820b1f0c23d8a3d0c86015c10682c7040604147398ff1073a179473480e781ce1d9a082c6610209071e11d8231147a1f2432187870f7e1f0c12d8357067a047408c86eb0cc210d422f86a1038e08ac303922902b2111c41441c78232047411d85e5038e134c11184eb074200f4318853502da476c1528d54867b190c51e823b08ca2694350871108be193c19e44658db2199497f874e867b269435087110a2e24a41318293180e36bc19e8d6a84b71e1c321823b0c1a183c2fa843508ca20e4117868d0476177c269825b0fee1da2232ce790dba003c00382010c6217942324435a44210d22fac67307823d5221ac11d047617d424291c300960c840ac84348463165409085151452472c2f487bb0f8608c4311884088f714542ca91cb0c861e1c23d88418402181a0abc9df0b0e276a0a2c4d3045104de0ab81370e420512247c6570a2e123a41cc0f30402034a41bc08714fd20a66d78bc505c635fa303cb2904760084275804b0aa50b7e16f860685b70b7c16d43fd85be0ff240dc2df2541204e16f945e901f0b7c776407b85be453a00ac01500f50c26184807a86fb0df403d4207840e01ea00cc01900f517be2f7807a8de71bcc03d46138c2601ea169c2d300f5000e001807a88a7114c03d444585be1112403c2df1d89156e2ad807a90070b7c5c4480185be49023ebc2df0fad1ffe16f93e08ffb0b7c86744ed89da01ea3fac2df235d1fc6816807a83b30b7c0ec47eb85be45fa3eccd4f00f51f4e16f91ba8f9f0b7c96247a385be49da3d0c2df174d0f8e16f83e28f3b0b7c961479185be1e423cac2df20f11e2e16f8ce48f130b7c76e477f85be47823bec2df22c51d9e16f8e96829f0b7c0a74763a7ea01ea2d9c5b300f5005e16f80168e9f0b7c647474585be3dca071c2df01c51d0616f91b88e7f0b7c5a5473d85be3c3a39ac2df1dcd1cce77c807a8e3b0b7c792470785be3c8a382c2df21e1065e16f81968e070b7c59f46ffa09e01ea37dd10900f51be616f91cc8def0b7c71746f185be450a375c2df19d11ba616f93ce8dcf0b7c9d946e58f1601ea364c2df22951afe16f918e8d37505c03d469385be4b72348c2df262919e616f88ac892b125403d466d85be390a334c2df2485199e16f924c8ccb0b7c876466185be42f232dc2df1fc1195616f8fae849b0b7c126465385be409a323c2df1e61191616f88b88c7b22a403d445d88ba01ea31ac6f100f50c6618c807a86230c4403d425584aa01ea12dc25b00f5099e16f8266861b0c3403d4317862e01ea21cc43900f50c16182807a861f0c3c03d4313862601ea18ac31500f503f607e807a860f0c1c03d4303860601ea17ec2fd00f50c06180807a85ff0bfc03d40f581ea01ea129c25300f5098616f826084c70b7c131425f85be097a1bfc2df06fd0b5616f82d4820f0b7c0834325864a01ea18fc31f00f5188637b807a86370c6c03d461185be1bfa17ac2df05e90b5e16f82d6858f0b7c163437586ea01ea078c0f100f503de07b807a85a30b4403d460f914601ea306c6fb00f503ee07d807a81bb17cc06e4609a76a0082170cab515d20b8456c460782b63b122fcc389139917d607c8484803f007c68145f1a3860e62127d23f049d0bbe66b8c6905de32921d8c6d9087d003600683b0840f0034103404d801a01322f7c00d21cd168e0068ac68acb00342d14563801a18422b0c00d0c8d045e00681168ab700343a04531801a19b210fc00d043d14be006896a849300341244523801a1e520fec00d03f913b60069258830700340c144eb801a413226cc00d1825075e00681d6811f003404744d7801a4d92269c00d213d12d6006887a8967003453e44ad801a433224ac00d2545123e00690da891b0034907448b801a3baa02ac00d00a912160069070890700348c4447f801a229223ec00d226d11de006878888e700347f94467801a3ec2232c00d1d35118e0068e9c88bf0034737445d801a39aa21fc00d0cd100860068020886b003465e443388d627e463543fd8e0e0a1210ac2151026000c043880687ef29cc2c38a7687b7309432d8c66831b309463383ab19990436981897e820b470c1ce8e6881af0cd4989405995d62264556401f9afa0e9c6b8401b89160414001805700362cfc03d843f031a395476e805907b6181c1fb801f009e035c08680a924e5043608685a11b4a0bc45de43db820a000c03d8057003606341ed8047086a4aa402740598006) (ReplayFast.packedGroup 6 0x2a4a015c491006a00ac05e886c80c318a431380eb085900c6152806100ea00c4223830d1faa1ffc06b807f01c7111c2d585ad073a0a5a06bc5ab0b5a0e740d7407f80620a94030830d04be001c723864f05d62d1455a403180c2169c2d6807f280a00c203fc5ab0b4e0db2018c2a500c200c403ac6550621018615285a700361fec1d1805707960ed41e6803106222f3455a8075010e2c2c5808927153e2bcc55780e30cee018450f80e902de29c403f90b080eb1a2413180230b4e006c3fd82371602249c54f8af3155e038c24889d9137202ec0b7807500fe0652018c61d0b4e006c3fd86250ab200c200dc01b1582015c76680d7052a2afa06bc1030b5a169c56080570036012c38180d7036216ac21c839f062e10bc1818ab522a6111c3478769035e1c8458887c315c60cdc62d41038b5a169c56080570036012c38180d7036216ac21c839f061a111c5568ae507521ebc57840d780362b0402b87031135022e44f9076807b169c55a878b097e227200dc7b7003500c658385a70062249c5434031953e149c580401b8116040c00d803d00621a4c23685348063022c06b8303156a10bc1e9913900610db6346876881af006c01e80d725f20aac57c40d780360abc582810315d21c84568401b8036000c282401b8bb21784283850b2272040c04580d700360db2282d139011614142178303156a00c42ec85e10a161a0c4484505a2724a7c2ec85e10a162be4156840086db17642f0850b0d06141c89c808b04ce1cd464f8af8865710e43e4401b8d06099c39a8c9f0a6a006c7d04297952a2a841d48a9a835f2ac458983a915e9040e2f085d90206142c37c830d1581040e153865b0bc21764157850502c2000c1c14031952e2b4456485270061022e2f085d9011633f4187865b0a15022e06b85e10bb2022c001807b0de21a0c28580a7288d022e02185e10bb2022c2858683227e1bc418b8cbe8117035c11d85e10bb20abc84d850502ba040c55a81af05560a5c2f085e30bca1764045833915bd06be2f085d9055e14140ae80d7288e0c5c0818ab50476426c5749049062e4cdc313861d0f720cac2d381ae86570cac55441af86da293206bc23b0b4e16b42f085d90aa6166444c85a901ae010c824877f00f61bc4341850b25de196c0548021035e031455a866700c207ea333cb0d05ca016206bc5a91132154c11d86250b56178430e85d90ab21a4c3488655007a142c64f847f0dde035c3e445a99132154c2cc86250bc218742ec80570cce15642d4850b120e227455a8e5b0f8e225a2d4c0570b520aa41bf45a98d12227455a85a90da61ae43f5466780ae22642a985990a92228433382a915fa1e2a450c5530a92010c02b88990b3208ec2d685e10bb2142c451878b018a228401048a3854e0dfa450d2ef24a1227654f82e315d100c62d38a9715922b5455580bb00612266312861d11321564306889b80061f2244cc3171581225e11d803d112e226457e830f21362ad455c832b15452266312861d0ab210bc56048978c4a18740fd85591582015c34945538c4a178430e85d90aa2154c28385050cd20c62448c5a720cd2236109899283f707ec44690490f6f015c56041fb95662b04223821d058e0b5c0fd8aab082a0eac0278ad50f6e2b42446cafd009e2b42443cc3905ce30c21a6c17b02e60d323fac0030f8e5132367c54f0d9e1fd438087a71e11153e3d8854f2899120e8e185a3090521f65658acd0e322b4a43dc96f0b12277a43bcb83170d0f762f285e10b5a0f72439c5db0bbe01ba438cb1d16c92196a238af70a9e030c72b885b8f4e1fd2373c689008e098a20ec6c9083a042636486e702120b5242bc213138921060308a4884fb097c130800904f90f7e1ef8dae8437147c10d823c9073276c4f18ecf13c9123e327848e86fb0dd41be407d8b2201f2414c7c712691fa6a1087ce8edb481c11e43b18b0e1db20c1c6510305015603b8054815708fc1d8408d811a02aa00ac4390029030602180c08faf2e2c18f47d3968a000a3e7d1930635185630a80768f97090439d843e83fb198c0fe45d38ba6111a0ebc07703ad1b963e586e48ab718842ad40178b5a005a0c1c00b03050c965c883248f7703c4239478b956a2ba41728b068eef06ac1aa4729871e272a375c0fd028d1b2e1ca83fa88f70c843be823c87bb01bc0104139956a2c1c1748ad881b303645d28c05027236920a1c9af07ba18144f8413f82862ccc23d813f1641051e12a83248287051c0a14619994a1ddc5bd46178c1a1552303c2b502aa0e0a2fac48b085911ee23d912916650bb617685f488df2bbc31842ed8912015c3bf846f05d917d63d782d685db0bb46644535953a2b9c57f447ba2522c52237c7b70fae36f21d8c695076111b615587d2888b11a42224419810e26ea040c0810f15039e20c80e6810319043e7405380a6020219ec33d1b52369c3898daa874b36743898d98867b384438b87211c25095e0018256827f04fc09c8b18828f04f419e414396ce051c0a1433f867e0e9461e83a718890e961d28d9e88cb15042d0445f98c2308c615442f80063e82077c58b14e50176666805d196900c601880031dbe16c443a87e901de021c53d441380ae105c0bd839887ef38f469e83a71bd90d4e1c5835302190e2e2c7897e86a729d443f82f794ee16244bf415787ee))) (q (q (ReplayFast.packedGroup 6 0x1a5435e805707f63da45ad8fbe804b10d43e487b500ae3e8401d805d004a007c1638415082e103c029808100ee4484041876f0ee2480c3eb85230f45020601d8435058e105c02b820d0f921ed400f802500ba3e840298631082a07ec34a88b51e760acc15b85710ace05aa029c2c7082a103c2f18ee3116a0acc932403b886a007c02b808d00763e843e4820d0f6a014c16381fb0156104489085e301cd014e02b801f086a017401d8f110f921ed402980810286070c0cb808706da25fc2d382c90bfe462c99384f9162e0d8c05784db0659065e00f843500ae017401d820d1e22050c02983f905460adc0e187c908721ed47d08081004a01dc22388cd11ea0cfc0bf81e3032e4adc2d3819d05920b5c99384f909e213f401085650f8204942a98db8815f3dec0574143886a1f2421c814283bb27248d289ae828710d42238025010210ca029c43500ae0fec02e403b80ba10d402b83fb086a3e8402e8025003e015c02981e303ba0cac159803b0d7a2f9c99386950d2e169c10e8ee31bc61f5c20882dc8077017421a87c900a60cac15182b303ba078c0f087b500ae020401284470d520e141c081430b4e06741648f7b007613f427c8653048e1f0421c89f907ed0e0602b807707020db44ea4385810e045414890070c160b1c34d838513be160c1964385810e096c95989de87033d6495b819d0ac50cae02b83f880a7015c21a805d07f210d43e480810b923e84046805d004a111c13d82b305460adc19f8053071e23ea0a1c057004e050a046cf57010310d478c405d80ba020439d8380810310d43e4805d00ae46f419583851ca63da420a84390cb205d43d487b3004a007c02b86bd011a0e6c3eb85851e0202021cdc057011a3bec29a829f00750e1601280408657017402b802506563da4020432b886a00943d9805d0872105483b8d0e85af395c1c6831e81db05cc7cb405d81da1ebc012805c81db10d43e4408d8c0217f40d6403ba256131c2cb8077007606a40468020804b03b401282d7086a015ca0d80091df60cac1cf43738b3e31ec2d042ed822a0a42076c2d706060c3414c82ad01d9040e50e87c4804b0b5c02b8025008e506c14c801f22b60c3418180ed994632441938c7c804b10d402b8025055a0fe2012c2d701da040c3d78025255a111a167d1a5052103b616b8435065500961868317085e0c0c02b82af088e0dcc2188c3701761b1c167882d105e20c4415886f0fce1f541768b2318aa30fc01281410ce203b462785210a4a242462842ed888e0c0c61b831706e602ec21784310fc6111c18b8373005a10bc2188303186e02ec1868057055e0bb45aa8dad1c0e050407685210a4a242470742ed861a015c22383a91b2a37747668299064e30d216bc435003e111c02b846d0df20b5c3c482670de20bb43d98007172a0eec225843086e714145b442df878a280a00fc01f0d0219fc33e86830ca2015c35482df09120fe41fd827b05460adc3e487b505920dcc1ce87c900a70734223805706da27543a98aa511ae23844248869070a0b1c1cd85f9067e354c5a883af1be20dc40294385a73610e21b9c05707f6111c0bf839d070a275408a87530522401c1b9439d871e278a1c2c605088d0b7e33f86830ca2015c1c286830cfe01060c68446803f1a0433f867d0d0619443278057113e0f5400f87c901060b7c35d91190f6a0b2444f80571ca6378c1ce8375058e2d1464d8f391ca201045c7439d80ae378c21390e50ffa0c4a16fc057010619fc1ea889f0f921a0c32886c105be0e16729805d80ba111a16fc44700ae2e741cd839d087205e430d8384803f16a433f86830ca2015c04185a502fe007c44f8197888e0db44f1875306e5007e02b801f0107227c15983f8803f015c2d486510d0619fc2d28de3088e1044207801f07aa0734340867d0caa10e40cb8b8f05d20b7c3fe92710e0e057c5fc8d271676020c6944655913e1f222d4c3d5113e1a0433f85ff1e821f222d2c44700ae31341cd8b9c87ab0f5444f867f0d061944327805700ee111c23f87c9080217140d6818c87ab19fc3418447270a063402e889f0cfa1a0c328805702ea4c3c78283d50eca0caa0a3c0f7028d154e43d808705ed14d67ab840f116114165e183a9176112466eb8c430752366a236c2ad0e690b8e22382e305e211b21e2c3c5088d11b66c9849118761cf42368d7a89230e8c1d48d7b1ae609f4236c2a524c507ee83b82d7058e1e342d2926503f61e543be440d85da1dfc19043d380420e360678eae86e7111c55288d723b2096a1b6c4471fea0e3a18dc3cf00ee3bf435642f5883228820cbc78d088e015c57f8d2d0f5e1ed470c840d074e378420a8175082e2e3c0cb80811f2e0dcc78140e78822105407342eb8482002c00e877685b736241738bd0852f0c6c42c832484af00a47a3921c846f08ec11f823c84330d541c683a0835f2f5c5e9871317a906566c4833b1ac505be2c4859114dd040e17a825681d71e3437440e989a24a7206bcbb916d902f60549346815f08341e4407f8eda01d636c86cd04790186444808710cd00d615491da805700ac55f40318efe0c3a015c031054a0864187804319ee1c1c5838031061e0a9402182630c9e086403d83b500c20b6c55a873f249633f42d3801b0ff6249c5858af3155e2c14553816f160202bc01581cd137a) (ReplayFast.packedGroup 6 0xbc39087171c8100be06b8e3e805b1c7c3898e0c80532fc45fa871317e5007e3de856e800300043e4400d8f8648dc6b2400180520fcc4ea800100ae0fcc1fd8029009e267421c84470312096c1c48a68800300a4027800d07e610e43da87af003e111c02b81c3005a3fd412d8a7b01760e2416485ff1ed2000451083f90d66377a000c49b07e600a42238ff514f6169c027843904b60e24000801f06ea116c0178a73021a1ac40468def098238d2017c02907e6013c4bf85a700020c4c3da87af1ef60cb42c780e1009a38d45da402d80f600a6027808708720fcc47a83f3000201041c1804f005a021c189835108721ebc3cc844700ae11c442f886110c6213442a8849110617e448f891b04b6101c1f38e65154a09b413782cd05963e6c2e881bb270620e44ed877b0cd61d240bf8f6901523c841d68029005e2c6a020c02d001a00040278375010e0c3421c83f30f5e111c02b80ab11ea0fe42f88cb8805b111c0278087131610e41f9825b00020d4423c845103a50036027843907e6111c167825a8003013c21c83f3088e003400081dd0002003408a89b4800300340278001131610e41f9825b010201ea000c04f000210e43d9801f0386346447b400d809e000421c83f30f661ed43d7801f005a0034043844704b607dc7db8a7b00ae26740c4808311ee470c910805b0bbe08ba016c001058a013c21c83f3088e00b47af825a805b021c501400d810e0db4027843907e6096c00083030f661ea43da87af00ae007c22385a70b92068c16b8f69008239e44bf838906c60e946cd400180020034016809900b1010602b80770081026606a8099009e10e41f98447241202ec0bf820b1012213412d919f0521026606a83f30f6a1ebc02b8077088e482453d85c90bfe068c952817f00a6082c40688831f3629cc9b680af0f82121202cc00d00f501060558484805b0034000804f07e61ed43d7807b01aa10e4223805704b626740c492091ffe082c53d8a03101a020c7c38ecb098a1ac40da829d14e50036000800d009e0c5c21c83f30f5e111c02b83fb039e0102006c001009e0fcc02b8077001a02ac02c80f709090036043896f06e2111c027808707e610e43da87af00ae096c227847110c6220c5528f9b13c6276c2ff80ae800300b400087b3009e0c7c08a80870486013c21c83f300ae01dc223825b136a17e41d6844f108e2124426886111ae461c2388aa5131623344f1800d09b100b600087b3009e0c7c21c83f30f6a1ebc016807b04b607dc121805700ee111c7fa838914f60eb41648089108e212c424884d1022235c8cf8f9b140629cc35b84a712fe3fa4196402d809e10e41f9825b00021ecc027831f04860fcc02b801f005a0264223844d071224cc8c3409987f6116c60a4083888e07dc2268099071206e4087402d87e62672000c3f3088e0004016807b0312267203dc3f313a900b601683f30f661ebc00f844700ae1d4c1fd8e14805b021c027843907e61ea43da87af131602040418728800300043d9804f063e1ebc0bf85c90486013c21c83f3088e02ec0c9807b139200b4552838911ae21241d7407b888e05fc05d819307e6013c21c811501c626b447a807a81c704541f9844f052201ee0e183f302fe1ebc2e487b30f6a007c02b8fbf0ff601ec3e180ab1fb604da03dc447211a104c03d40bb8f5e17241ce407b82fe316c3908dc10752365a016c99b088d00063d7817f017617243d9804f063e0fcc3d487b5003e111c5c28cf9195e00b41d48cbb1992000467585b100f629ea05dc7b3009e0c7c1f98057193a32bc6648401052a0c9c64340ab87e6003203dc08713c5000602b8ecd052a0aac13d8439232e07342e487fb2202104c26a80011b2218c429987251b19000629080bb00020c9c5a3400182821f7400040598156111a027c3f3058e013c081807b0f661ed43d780e700b200ac55940598c4a169c02b840b0e06156489c80e305e201641bb8aea81cf050c3d487b501cd013e1f982c70f6a1ea403d8103009e05ac55980e682d701ec0c3804e8287013c03d410380f60ba41f987b3058e050c03d82e90f6649a408183f3058e1ea43da87af0486111c22f821d01cd050e20a926882070fcc163807b05e6090c3d987af0ba501ee03d83f30f661ea43da87af088e015c67c8ad118e60eac1d38c291976050c3b28e570b0a040c32382c70b763c020a1c3f3082a0b1a081c0570b0a0b24782407b8f6601ec66482a5262d035e38d8e4480f7015c13e83f30f661ebc22380570e7a01ec06b82610c9e097c0038b4505c6476c24840ab8f920e8c1068077010e4bcc5528f9b13c6276c04389b5037a115c7b68ffb17c2217c0f889df109a48ec75e83e92006146c1c38419048a11fa046c6b10bee4faa026c0571ef602bc277832d01c22eda006c7c10f921ebc00f804d0b92023480382c7001902360138290809b0134176804d05be2752026c36d13aa401c12d844d06da111c06e89e2801b068c0ce85ff0b4e015c03b81c3009a00341fc81e10d4a0dd40b183170579020e08a85a700ae096c4da843901ce39a403985df1f3d0206223844f255d01761358a2080a7068c0fc403b80861a0c13340259e660b7200fc03b00ba10d400f80570f920834012843900a6040c0cc83e116b60ef432c8fbf0d79014e01d84350f92009421c805d003e)) (q (ReplayFast.packedGroup 6 0x3c7c37a80f901e6056c0a8801d07ba1b3a03dc6990cba196408b80e71e3e1e9c3d581430dde004432182b308fe0ad4224834901721534275800502a2065c0378f6b048900763d580f9003a1e9c00b84eb07c615343778f7b00f64f4406d835507fe024477e847f05463fe4118846b1161005e0b9801680f712cc0cd8017802e0d5200ec01d264a4cac03d861527860fd40d541438002000c83b92b4825b00046694117800241ac00140118f8e0042073c14300050046008800300020c8a008c0b90002004400191db01ce028c835801101ce1e1c08b80f901e607948a381d702e63c2208bc001000600448ed829b0566039c051878700ee190c5b880f301f2057c0a8853d0a9a12d466983dd0a123c240ab83e30a6247c408b824924d64092073c0011a6102e600f80028053000443884a301720d1c5cb401f80022dc2008d07700070004306828501ce004400f87870c1e00a43af800301f606042d6801d02fa03d4321812d05f22e6c70f8fe7091e119c3e289f90aa64fc20c0c003087a04b6000812c82fb00048e1843d025b0ee4202825a80f7090403d4099a0a20fe2030c6c5083d007e000801101ce183414280fb047a000c32185210f3200a41d180610f0e1f0c1c1827b003e0be421e8f9303fe31ec3188e1f044214ec2a9809917ba30746018bfd18b2229a04ccd3f01322d246a140998496209c3ea80991b1a0d0472640998fa20264376401f800200a43c3860f0eb61d7c001860d050a018407383b902fa007c24c82470bdd007e000860d050a03ec0018029047a01841c183f501ce1e1c30783b902fa0a6c15889230f86207c1ec87c101fa03d4321801f025a399c24c85ee825b04ac9c384cb0d4e135a00fc7c30f82167c8898603158a21f4096801f270e087a096c2290932134a030c003002211aa014c01101ce0004001878706b2183ca0381808023000400883f10c1a0a1407d823d04c20ee4212802907ea1202014c0010c1a08f400883f104c20ee421287c3257e080c14282050ec201842ed85df0c0621fc0008003084a1f0c07d848105620a6c159812d00de00a42f7406180020fc400882610772183414280fb084a08f424080010c1a1e3440f801107e209841dc82850006109411e80fd05661f0424c8001257e18a43c685f50376135a014c12d00c200a20ddc4d10bda01ac353401180021e34073860d050a03f4321807704be00442d682050bea3f9c0bc826700020a1407d80031f7e06ea133c0010f1a097c03b860d050a03f400885f507e2000c7598261800232fa12fc3f101ce000c90a818106b1044e0008df481cf0004073811307e2080c22c92be82270004089860d050a097c07e81b104c209ec00086430c1a0f1c00183590b5e148412d87870c1e3bbc1c48de5094a3482089c00101ce05fc306823d06a20a1406a800304fa1d0c3b083cf078619cc133825b14f627540fb86370be63a340894267810e096c4f185f324b5091e092847d22a9039e000826f00021834142825f04da17bc00180fb01fa08f4123829d03623bbc1c180010eb217fc07e940f000603ec07a860d00824bf4049829b05664bbc133859f099e121c94e80e70f821092163c001089a10944fc426780020de4562849704cd0a76000860d050a03f412f824704da17bc07d8643079e1d7c3ad83c32526102413080ad0126176c14e8eb9057e1a8423b843f0a2e038c49c429d80021834001828501f60a745059063056f332c6488001067631fa073c6430f4a039a14ec001158a425c133d2bf04cd0a0600083f9197d09f6000826f8f0e183a136c0030931018644480610639098600080030c1a0a1407d83830479097e000817302ea4afc2d680110c1a0a1407a80fb0f0e31ec12f922304c1099e4fc846b02ae337a130c00304c2000c3c3846b0e7109864fc846b17d6325419c8c8084bf00441bd4247a2be06aa122c171035612d40ed940c843b140436041fb80561a2440180aa83f300043fc41f180020f7c6a441e3810e276a0eec89f0c0d074626a8408839f19fc3e541b78002057490b83248313000466b413da00e00042228291010e26740e780df0f92021c3c985fb027a05fc0c5818914f6292c32083d90ec2077209ec1cf027a2d0c0e7413da5b606dc404880d1d763e1c851813d03a1077676d85cd0d0a04342328b80839f25bc043897e837700042cf855319a5068e02687c8833300045538b09068e2b820cbc15102b621ca0c9c00119a900ee000803b19a9061e0008b2e82d700043c1414380024ad20a0c0010ea9045600082ee821f227c8ed41038bfe475425a40e7a0b204b41048fe681c71c3447340d799f6035c1408b3a81af0a3456740bb89a649f2057c2ab175d00960678024808f011c89f4035806a0c42055c6d30c2102663628d8e811b0e5401040838eb21d7421f408181021c8c1f240819c521c846d8407b86aa01da02bc0430d122192026c89f066a015c03d804d22f632bc062800323fe1df43e986d9196223dc38a8be70b3232aa026c89f00ae01ec0018001009901ee02b889f000600043c187f50a9232949588c69192633dc0008cd316ae000414c839080af227c001800100ae01665bd944f1949015e0008003113e2b0402786191cb6000c3d88802809f335c65282f116f501368bd82ee8083014c2ff80ac800310d4000402f9b76) (ReplayFast.packedGroup 6 0x10243a1877311ba231439687090af24b045058457000624a4010400d809a096c02f897f06c604340d384030456078c358878700fe2374462872d0e5e1c2437080ef001a07fc11284090f8a1e3c3b883a11ce20f0c6f7400d809a03bc0d384030f0e096c0f186b10456003402f897f06c6428406d810d00fe2374462872d0e121cbc370802f024616841b9802b0005048e02680ef034e100c3c3825b03c61ac4115800d00be25fc1b190a101b6043403f88dd118a1cb4384872f0dc200bc46b8e9311aa2134092812324621062091c04d04561ac43c38b0f1b1638ec63d833b0f82089c196907d1ace267414d86a513aa11d42ff838e81df01340d384030f0e096c0f186b10456003402f897f06c6428406d810d00fe2374462872d0e121cbc370802f024603bc2fb86dd27be0bfc5f381b5049a15d45ec855709824df4196424d959a0dca0dac04d034e100c9ef8be703c61ac4115822519c100be09180ef036a4f7c5f38aef026e00bc1128372836b08dc091823d0642095408085a30c8616b40ff8fe681df013412690770861017e12d81e30bee1ac402f815701b6130c272849b01de042c15083b081df01340f1870b0aba267426186b1215e188c03f88d511ba4084462911123be0cb41ab81b480ff3e6c0f1405f83c63e6c026825b034e100c1ae832d01de0484006822b0f0e235446b884d10f2017c4ce81b9230e41f41f4835904d20e1c19784c10932275431d883306ea094c03f892b0afa097416e851107c101fe3df870d0e1e01fc26b855a86bb01345168763020a1994001432f809a04840f185f70d62100c19680ef09ca340424c89d5093a126c03888330b4e19041ec876110b231b47a0847910e611ca02fc04d024200340f1825b0bee1ac40e180a3215e44cc117862d0f8615e42be8a2d0afe176c2609025099e13948ce807700a61272006c04d04b6069c201822b03c617dc35882f500ba1b0402f835d0ef600344bf88d511ba213436188c520fa44141f691df133a0e242ea80db06b228b4828832d088629ea12dd0a703c506d607d88d8834f11ec80381a7010e078c7cd88d5109a11ec1f3838706be262a0d3c04d08d6069c244897f04b611940269007133a0f9c1c3846903c61ac42488709094604840c18ff1065a06d407791d324be235446e884d118a0fa4197872c894701340f184910e12401c4ce855d01b512460269007133a3a8c0908bfb01b512260f1847b200e122206dc04d01b62742244d0ef090301344ce447b809a096a02fc04d05ea017402f4479824203c428e8e908307013423482030f2631ec28a8c210bc616b42d58ee30b4611f42b6818288e30d7417a434b98420d2c1ef446d8a260f820f1c04d03c629ca235c04d285904e672b80c5003604e217ac04d05e91196026883713ad118e902890902d90cb6026832c80db07140364157809a055a22bc04d047608fc0014451809a11aa074c9d301d2014a000c00109bd0206000808080b3000402c404f8002013a0a3c001028d112e0008870889300042b94237800208da14bc001052d111e0008b24888b0004443407f800201fa0cac001032900f6000803c85b7000416d4075800201d221ec00116ed10e600086ea8273000409c443580021e2a10dc001043510ce00084a28863000423d442f800217d2170c00105c110b60008bba8033000400c442b80021bea214c0010c1d0ff600083fc884f00044c2442580024cf2184c00106110aee00082ba883f000430942d380020b4a20cc0011409105e000942e882b000447944138002250a208c00126bd103e00087848817000449344098002416a203c00111e1101600087d887ef00043a743f380021fa2190c00106410f9e000867287cb000420243e3800251621f0c0010dfd0f7e000942887bb000469d43d5800234da1e7c00127b90f1e00086e4878b000473e432580020c921e1c00123b90ef600091f4877700048f543b980021db21d7c00123890ea600087ce874f00048be43a580023d521cfc0011fa50e6e0008c56872b0004231439180022e5a1c2c00117950e0e0008b04870300045e8437b80022f121bbc001178d0db60008c16867f000470d433580023342195c0011c490c9e0008d5e86470004580431f80021ee218ec0011c4d0c5e0008e2c862700046db430d80022f3a181c0011bf10be60008cd885e700046f4428580020a12178c00118d108f6000823c85df00045b542ed8002309a175c00117650ba60008cb685c7000458142df8002333a16bc001169d0b3e0008ac0859b000454942cb800210aa14ec001085109be0008e2884db00045ae4267800238ca12fc0011bed092e0008cda849300046a4424580023442120c0011b6108c60008b7a844300045ff4205800231fa0ebc001194906ee0008c18835700045b2419b800210b20cbc001084906060008d8682fb000460041438002324a08bc0011b11039e0008d6a817300045f4407b8002301a00ec18900021e6c5e44017809a000e08b86f50022000c0a187ab0f4e007405c85490a9a03e4079801700f63dec28480a501220bac010407b8002000c00881170dea1eac3d380b9002e050c2a48cd3093213ac1f18156802f16b400b86ce803b000407381170f56050c008800300f64d3c79482b30c2a00743ab40db810e29da03dc00301ce01ec8ed401d8b32)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6445b40338afe03ac1a8824300461b8401a82fb106a2304019839102b206ac1a3872a806b03ac0c380330046014401a801f01d60004042828f02b2058a042c68903c6022c0ac85990442499c3828be280a3061c01186890066007c09a832f00a2021400080ab03c616643828205068e0ce40c040ab803e0a22042c023006a03aa028c02301d6396c3d881fa8047061c019801f004603ac0c4800105120144193832b01160564389836d06860c743e1833e80a3022c099815900a2128443a87e1015606ec1108287010902ae25088750fc24ff413d810e80a306ac1c283910e260d0c18687c306f5008e01180ea806703ac149810e80470aa4087401f851e03ac011815f003e00cc67e83d50fca05aa019c1a301d6008c0a8815f008a007c3c380330f5a01440c7801705aa08fc05d8027804e0a42028c045003e041c09c909880670114073831f020e19045a092950972193432783d522561c42011c01f0312008c0d1878701ce0d6a014c68f1682010a011c1a30d16007c07580230e06191402582a907821d845a091131dae166442e83d50f861b2408282c70775008e0a0801f849200a400f8687004603ac38280290c8a0a4c15282b68047068c01480230d0e03ac25384b1002e098c15484cd03c500a6011868701561ec42d388028047092434380230ff612f425b80070a82152c29c81d903c60ef400b843309c61d045f3843c8047092434380290a8213e4a0592c72202008c178944d01d6499c219843d09aa19bc146803305de0a3c099815908961eac02882db0756093a019c43d0866513426a80eb088a0b9c01987ab022d00ce173828d006620943ef93fd02fa0564045402981d60964014810f04921a1c2a580c10a72342c0da80c1047e1b4c5a28679051640c2014c2cd0c521a1c12c854b018200a43778767002d00a612480eb0d0e096416682e51d02148426a80ab101e0ef422584490abe1c64218843d062e09ec14f86f7032a00a43a6838e862f043c07542e5a436005c0d142cd8d0e0964255826301d60a94130428f811603aa060c627018106d60da841510850a2e2f085ab08fe143212cc2490d0e03ac382870124ce440436883bd223e07c2124c0450a9a1a1c25f87a1020e030c063944d0f2211dc91d41f98a16078a0f8c32d0b06054e06d808713bd050e23b80e681d70d5c0eb40e78c860c7a060c62f10b501ee166832309c20e0a01ec64301d60c7a01dc03d0076022c187403d807600f4112830506320624145807b0f8607c203dc03b007a089418c828f031100f6112803d065e0dac060818905161f0c33081f0807b2bf40fc403b82be054c0a182bd058201ec073803b079609641e6803d0a8e15240d180438f0e0c7a01ec369008647fc08380c3049206242a786cf0d0a00f4205874a84930b94a38403b80861a4c01d87210311039e0af81d680f70c1418c8189051e0924073833900f50a3e39081928517137c6794289830e064c270833485070f341c9427f883a0fda0b1c1bb09c20db20adc47d0af904ee0b1813b065d055e1208717062d050e17a815703ae050c67b828b24720f720a1c15703ae06240ad818702ba1c8c09640b981720d040a1415b82ae075c17a8289051e0a0c178819316b208120abc15b030e0bd40ab818902be04b438f819319fa0bc413f92490409055e67b82f1051a09fc0c992390409018e77b80f102ba00e424a84d30122018c11492cd02ad0b8617087a71cad13ae3d581a285170bc4145819289bf1c5c46540018a1200040f144db9dee182226cc1e3056a13363588192898b2fac09a8b7c896708b4129835e894b0c9497b83a889470b74142449d87160bdc2d1810c817b1aa435880bd03c50cbe197808712dd126612982bc87170e2c19d44918e8605fc1c3844289130d7c160410d85ee3a04086413d847a056c142404d809a04f2115c04d045502660268098858f01341634281809a0a021acc04d06b100d6026803480bb013402e416f809a05ba23cc04d111911d602686ca88d7013442b4291809a0a420e3c04d038d04160268104871701341c542f7809a0bda1a9c04d06a50436026810c88cb01344094453809a12621adc04d06b5110e0268452886301344f04419809a2052200c04d0c910ffe0268ee287f7013481443f9809a3efa1f0c04d07f10f0e0268a20876301344a943a1809a253a1b9c04d12090d7e02683fa86bb0134522433b809a29d2197c04d12fd0bb602689d085b3013452342a1809a275212dc04d13110936026840084970134525422d809a0ffa112c8ab057a0bd2111c17327a106d642181a78b4e006c3fd412584960bc41d582ec824701344a84109814a078a077c90f05e9017e05481e2805f17f404e90c68057145488f81e2804f0134013400d84a60b0a001c04d0f92078c9f4804d04b6078c2fb86b1034e100c02f897f021a428406d800d000608fc36e802b0c4618a40ff8201021239e42bc857d2582282c26085ef09ca126c2d9402b8f0e08b43e18f6f2581000e026800d04b6078c02f897f2142036c08686b10f0e000c01586e104463dbc2d092c10af6187c31285db0bd2133c266831f157639c416c402b809a096c0f1805f12fe0d8c086937280070134006825b03c6017c4bf90a101b60d8c08685f70d6207fc10080030dc240fa001c04d0c5a188c0f185f70d62) (ReplayFast.packedGroup 6 0x5401f801d21321eac00d80188047169c08181c107a60a1200ec015003a414489180230c3a189c18f4023802a007401181df03b60d22011c015007e007482884b90152029427f809522d2481417a80eb265a320a00ec015003601dc00e86350c42448c89a85a70b92076c03d4019814a107c0528018803b005401f801b003a0294011401d807e006c00e8023897642b43c38308803b006c01f841f002a0066054890a802b481401f80710936006c00e8015004600a476b84b922d2193432786510d1606b401a8057065e107c8df8351003206342358479042621041ae8e770b1e053202bc1ad027a44ac168863d08be11ac109888b10820d7416c84010b061c2c62e403580ae029c17a8035014e0bd409e815505ba48cc1e2861f01ce320a02bc32f236a0494235821301d6016a01ac24d276d00a60148023240a00b617a824d262100a632085a7004601dc00a801d240a00fc00d8029083e0ac401a84fb09fe13cc2e2809700ae1e341e2848b07921b5c3ac8631050a0344103802101d602140bc85ed1c16382434e802c810b0cbc1ed846b0426016e82a835c80af005401f801d0052190401a84fb012e13fc0118057050a0f2449787a500b5015e32085a700ee015c042802107de07fc1cb845101d6337a042c6410b4e1e941c640578c82169c2048f7d13e60fba01ac015003a00fc25d90991d122e4c32783c5094500a600a92050036029c1ba81b70176345a011c015003a00fc00d80290976426485683090812169c320878d006a015c1ba802280af3a245c983ef050900d601f84bb0c9e02c405982dd027900a600a801d007e006c014864116821d7c01a8019045900a601f801500523b5c3af8042806b1e041944029802a1e1c1ec4019814e0ac420f4015803a00fc00d8621224644d45a085a700523b6c01a83b700ae00641168097056211cc00a8787254a0a5a00cc01300320ac48434057814e08b201ad123226a00a427d92050ec2185476d8035014e024417a84730d6644ac0f88e08806b03ac0894029a26a13cc01f801b0c422d0489187ab003618842fe863500ee169c01484670bd900a611a8f7c803b481401f801b0d1e069c8809217168200a401a801d015e015a02cc2352829015e197801b06220c6406c80eb1c1236943d387ab0e36505470690152169007619783190622007201ac01b00520c1c18c831111a6440401f868f1682485c11d9205014e024454083f3282a11cc17a86b3225607c4676402991a64404347823b007e006c02b80350052029c0488265167a1252014c8d30052440402b80350bfa00fc3478b410f4a0f22014c03f0051015e01f868f16820a9c027ca81008500d64699101007e1a3c5a09217240a00d4053826505063a7a01ac03f0d1e2d0490b9101240a00d201cc6d9026d00d600d8035015e3a7a01ac32f003b0a0c12992eb01b1006e045801b009e00740628001006a201a00ec01b011610d40008035003a1e1c72b8806803702ac045805922f6000401a832f0116007401c8457002e15242a6853d00ae19a42f0801b213615dc0f1808506ce05bc17140858c52189c5758aed09ba11ba01cd447006b00d401c816a807b42bc2404039806a021401c808b018100e601a8085011603cc01c8115011e00f4063c3cd04c1023e01a816a8073021404580f9006a03cc04780390079023e04280350116007411e840d0e060c7c1bc815d000100e635f8114806b021401c80f303b200e404286f501e6000409c801719ee412401a808f0b5a1eac1a686ce807302140008039020e0c2c0a0868919ee029c0458669006a486408b80c3018e1e743d1814f027200743d387ab1cae48ec2f293d109b6102c4af414181160074170413988ae1e82042c08b009e022c00e808500b1045e0518800821f131459841058a82502a06ac5e5225d022e000810f0116029c26c401d8c86007405d80d50c86007430f81f11f02009a06ac7b10c82190c06a9101003a15fc1979447020a078c027837f054e0aa428441058b1a0cb2075c32f0b1e0cb2073d0b303e1035606a87b1022903563d8801d0c86187c045857f03e202ec88f90b3225605441fe40bb83c6162c196401d817603543d88141003a039c00081611145039e05d80d501cd00763d880bb01aa00742138001054e043a060d1ff022902ee32180bb288e0304073c7b1009d030604580bb846202ec0af812c817708c43d881150c8647fc0b540b9975a373c2938dc280f7119c1b2406389964a741af40518c02078a01ac2ab19ed00ce00187c109e9008e192815d004600cc192811501f6295c11b8063004d00ce0ab8cee80470c9408a80fb14ae08f406280f7046e009c26980bb1a31007e2f989e28003007c0758023006633f4000403381d6008c02887e5006605ac33e803480a303ac045805101d6008c8bd82f90312057c38a812c80a30be4075808b004603ac0a880b88067007c01180eb00031194000402381d6043c14780230066007c028800100f65134055c7b1010b0b3c4014051804600cc075828f03b219e43698051003e1d1438e829f0f62206c7bc897d033240c203dc6d3003e15142cc81e300f609fa028c03301d6486c011c23100460f8a01ac705002e203a019c1410047008c00f80eb006a0ddc147803300020aa437c86e705de10b493083b5070219b40d182eb0a42)) (q (ReplayFast.packedGroup 6 0x6429584e70a22036c045874b01023fd41ac408b898e1e1c91d85c525a212bc0ff876f0b46056a044c0870bf6440c875903302fe1d2c76d824a810b000c043812320ae1584803817f06b2398423d407f80f62354810808700720cb4001807f02a607c48d987cd021613040428481007a070c30086290bda1f04117408583e201ec46a902100720cb40a987cd0baa46cc085863b0a26235c43c8639109a073404283ed07d61134115838701aa0e7c1018410810b00e4001808704d2017419880a706ea1cb43548057091101fe46f8805000604849a0802f8f860484859862d007a165c89584c7010e048c297802f21d61d2a03dc039000601ec07581f1024242cc9a0862d007a411c83086a905ea029c84287c3215100f6043803c80f701ec35982f50d5200e400180870246068c00d807f0dc21eac31a86210e56119c1a88363065e029c04281c30c021584803835902363fd42ad92d30e95021600180a70346006c3108087024618d423387b10f561e1c2408e5f010a1d2c2d385fd1e823df484280b5009200641e781ef0f760a5a042c003014e068c00d8621010e048c31a84670f621e1c196863b1fea062c125825300ae09a428780850f863dc435081c90fb6442a042c1b90bf6000c7c183ff04560fb4427885310f23a4c40285b5093633c428585970bb2054c422846c80ff068c03d86b305ea1aa401c807f0312021c01c878707b21d2c35982f50036094c1d186af0d561aa4196800307620e8437187210102120472f818b0e861d1c18f864b0c3e2084a018085014e0dd402b8f81047a422c68d4085865e03845b790f3183d020635982f50d52021c01c832d0006048c0e1860101520fd42b088db017a0cbc87a817f04d2038424d918d0dae434c328883d0696110203fc1a30f0e000c04383591fea1d2c2fe8641063e1d0c72f8481038602a4471807f21ea170c1fc407f83863f1482b8f5921120c6a03dc0390006021c09190470e5a1c9c240835106c611c41ab86e10c020cbc0a3919d200e415c24283591ed211ec1c487c305e5015e1ba849880730a440f98087007221441e140398522015c043833b142e0cbc20c8291037a07cc2308057010e0cec81e8153142e0cbc31d9069102e206440588831f12068c01c8f9b03c601ec15c83e9206e1dd203dc6010036028c82883f506fa4a5a02bc0570521016613581f5069e1c2443f815280af11840f9808720d2214440b881905ea3a4c4418057090201fc04380a900b20e3c31b85f31fea092c1fa807327ca16da039c74300c7068c02dc01b04f9016630080870246169c31f8731094e3dec0d28743041a092c8d2877508f61aa481892ef00a5015e7c38883010e494c8e990eb0496078c3a593c3025d015600d81a2809f0bfc187801680731aa435884191d7a078a00ec01b08ee00e200cc01d0032006c259403988ba0c7a01ac0810311007688088d30bfa012c3478b41034e08ec00d803909e2007454087590ec21ae414c845d087e015401a8305009e17b402b823b0096234c01c801d15020a6435c801b22021d6422e868f087e1d8402a8035060a2d04484804f034e1b54473805900360c140f88d591af20cdc6fe4059a202234c2fe84f1034e38d202bc62d0f7e1b7a027c68f00aa0c1411d843f009e105c84783950c5a1f0c36f404f834e395c025823b09a617ac88088d30bfa013c36a88e700ae009c094405788a20e5c7018c0d068e355a027c04b0476134c0bb8208806b440400e88d300722a0434786b90ec2012c5a08055006a005488088d30bfa118c027401d8072012c3478b4111a608ec00d801d1d9a1ae423b831f0c6a119c02588d30d1e44045a080190bfa069c02c84fc803b4404025868f1682505401c8909006a234c2fe81a7002a006c3c3831f0632015c00d8253047614a4032801d08e5010e39187151b5500e611d868f2202012c5a088d30bfa00d40d3801500862a043d587a500b63c1c04180390bfa395c8a8814b1e9a006c09b86d503fe0f240988732807300e4190405b802a00d40218a810582440411d868f00962d0446981a709de016c03187ab0d42020c36c86d51de20c84061817700d60082031c7ab0679016e3d587bf0679013e19783c91895010e11d868f00962d0401a80150086013c18f84770d460b04077404f8476006c31a846680870054025910111a61a3c5a08019282a010c3d3804f003617f411d8f070ab60efc0394057827e059c197404fa202012c3478b41282a08ec46984ef1de205c40278065003a0082027c01b063200d400a813a806b006c188804b0d1e2d04027801b06224404469804b0d1e2d0401a86d7008500d600d837505520a4c17e8311047650543d280eb0a061d64071847d006a020a023ccc719921c4c665403589921dc43534019802a012c88088d30d1e2d0400c80350bfa414404494150476465484481e703ca0a9402387a50205011e19080ff027500d63d5941480531dc42f6401d891a033200cd101033a1b5c828804b0d1e2d0404488d30bfa08ec00a801b0032003c0568047052a0a9403191511586007418f863523ca4db200ec5fd015a4144031878d118e1e9c19040198476440402986d700961a3c5a08015003600643c3831f062204ec06480cc8033440411d92a500a5005601f801500321a3c88088d31682414405480888033) (ReplayFast.packedGroup 6 0x16c3d2815902c246f470f415980b64244056864302b2156428b862502ce0c94008805b018a028404881690bce1b74316862508361a7c890416980ee17b423381090cfe07e4158826082b3016c062873b012e05620b3c0c500b6190c056816902ce156404b8eb482cf016c321853302ce3ad20b4c05b0f4a14dc0b0923b1d69031602d80c502c305ec90a40c58f0e0314299923b00b61a2c8ae40c582c2016c32180c502cf11642e3416588360e92062c00308d6016c056801b238e274c75a86b1039e0e0c63d8e1f01560c9407380c482c3016c2bf86430bb21e940b0817b1a1631ec28887430d621dd446a902102a6058e26188ea82bf000c384815e82c3485402d415f8e5a4e2c0e3415d88360ffa0adc39b04cd0566345876882af1fdc8ea8284801b0fd402f800c82ab09ec0844151a00e11ea0a7c2f5029b0424099414b8c3e18ac18f411d838a04720a4c64d0f3d051e2a0892482870d8c0eb4141824a05d41d34087810e041a09fc003054104f605681a282730bd4099c1d704f611c2098c3e5032e11ea097c01b01ee02ea095c05d0bd904a600d80f7016d048606e84da823f1a2c053411d80e617b208dc05101f2079a08ac64103864adc82885ff0b4e17241648f690f0e016c7ab80b1124a045400e4119884a0b7a08bc079012e171a08ac05d00510446099944481cb04cc07240ab826602aa086c1330b39042e099812a821304cc485410782da0cba080c165065d03ee0b4832e81230244197408f811e0cba045c08b065d021e043832e80f701ec19740f982120cba07bc0fb065d03ce2ca832e81e3056419740ef82be0cba075c161065d039e1ba832e81c7047419740e1823e0cba06fc121065d037608c832e81b703c419740d981ee0cba06ac155065d009e01380ea819b116c06e40138026091a064c2a307c103161d18280818702b40a140c18cc6123a05ec01b0fe1009621080248177006c30b40b9803610aa05bc0ad0aad02d600d845c8167006c21440b180360c22057c01b0c6902b600d860c815713542cf40a989aa12da053c4d50979029626a84b8814712bc0f140a18b26078a04fc4f903c5027627d81e2812f129c0f140958956078a048c59903c5023e2cb81e2811702740f1408989de078a043c0a703c5021605081e281031ae40f1407f89ee078a03dc09103c501e62fe81e280e7132c0f1405d8992078a02cc373010e23fa02bc65f03f9013677b8564807b0e7c15d4039890e0932019c01b09d900be2f09330802b028c1974003810e00e40918003002a00bc03980330ac227bc1ac8ff50e9500ce0438481037217ec00185990246397c46b88df1d2620146f5874b0bfa1cc42538f7b02fe0754038906d095a068a017c0150072000c043802f090206e411c874b00e6412a017c32f06c6005401c8003010e048c0e18601005e11ec101804d08d21e4c9ea80330786017448586b31a8e353456e83e10346462c7948f27270100ce0d183e708d2070c00183f10306116446d8492805f00e40018015065e00bc22d803d05ea02a401c8003002a0cbc017845b007a0bd401980df080607dc0e181a30f0e10a43a1805706b2501c1c482e880af021c43588db0e9605fc7a2403d80b2061441f4033810e00e40918003002a100c02b803d0065015e300857f05ee04341a984c70e1a015c472850701520774786896d0771015e1a9870d0c02070c25584a9093a119c83d403d83ee000c3f6880b010e0844105863702fe1cc43a540338072000c00a832f235a00be043810b02223a0406d40158072021c19680151182232440587f3005e0cbc1c5836301c200cc4b1847a80670cbc9a98c20805f005446488050072000c03c802f0e12230c44188c110f2212445f9021010e0cb431d80030246054c0f88a3d07a2144c8d987cd0c72042c26085d50b9e402417a8033090200f40e18601010a188c314802903461d0c00e40338006029c4618883117e213482386a90066080c23483e70f264f5402b8fa48067021c23d822b1cca41f4019824a80f300544618883118221e445f9021109a021c01c832d0c76000c0918d2502a607c4385851323661f3431c810b0baa173c751900908f608ac17a8e65014e092c2b08481208e41f4354803384d2015a00ac0390006021c03d87090e16036c6928087007201ec38580db0e120cb400184d502460cbc1c5836301c200542d785fd0066120403c888105ea11ec41981a30f0e19041e480b716f22dd4742888512463a0c43b852c8067000c0d181c325a2190447187c1090500560438039065a0cbc0708363071601ec38480030e16036c263892b0e963fd41258033038601fc00a821480ff180439786a90d660bd473183f5013e502c0808bc080670cbc04384810372220474581f708f5005601c8003010e1c4c00a8481208e3cbc04440158e261b8404380390e960cb419780e106c60e2c38480030e16036c263892b0c76070c300803300fe02a400a91b5121602e2019c1c3010e1d2c2f98003098e02042be8e7f0c4a18b40198a148103042c0a490450fdd01fe38986e10f0e131c384850b1e9a126c3bc8743063e187430f85ed0afa1f0482f8ac3035e0d145cc407b810e00e4196863b0006048c03d88d711be21e4402807f065e0e2c1b180e120ea1cb439582f50d52085404484810386180405490f50936))) (q (q (ReplayFast.packedGroup 6 0x10e021814280d304c41da826080830104023c25302710106020804384a60422020c0430f26012c34780410a82011c048404181ee0104080404f8252068a021c25305ea010c07881328087010407b8043149e0c440834043808203dc3c98043034e210c165819b076a332409687150849010e17e81068083094c17a804101aa04ca020c1a70f26094c07b80410086210c10e804b0d1e08ec02780691da20b4409b80210f861e5a034c42f01a60232027c1a71086012c347807b008f029c1ec81a2808703dc527831101f501060758138803f16240a940038006007a01ec003253100e60018838806b000c04d40318006262a009c0ad002600c401a80310022004c32180ad021200a405b90830a2e052c01c82a5007a274c38883d4807b02ec04b86b10b22382201cc0ad002600a405b814b017600c4008803913a6025c358859104dd00e60088017058a02b40098029016e052c3a185190a2e0b7452788d101761a2c3e5829d089a190c84180570e220102018c003002211ac0098643015a01dc018803900520aa415980bb016e293c00b86810c4a145c28c814b05ba00f40408097012a1f2c29183db0e6e031478a403d8b22044a01cc03100720ab49718010807302b4008836300260c9401c8591048100e6001801b01ea190c05683c70cfe22443a18017058a00c421c86a9002211ac0098077010211dc01c91c70ed20ee43e58737007a3c5406284b506be0f6a01ec551007a145403c40398c8602b40418b17219500c600880130c8602b400d81091176101401880f524a20f1c33f83b31e4e4a1444881170d321a5c01c80248063004c05680bb1d9a0c92014c01b009d009670b8043260a3692008c003002604bc056812902961a2c3a1849b0a2e190c00d80f7210600a4038803106a2039c17a8ecd05424d8c008802511ba274c361809709d200ee261815280630c9469582af1d3d00a6009801b01ee041c0018013025e02b4094814b0d16145c312801b06a2039c17a8ecd0542004401289d3012e16e445d930701ae0264126402585ea1d0c9b188e110d21b743e59375080d004e140803b00b61d0c01882c50afe190c056801b0f4a004c17f80e7004a011c0508029031201a4036870900de01e6226805680df028401886430f8a17742f585e3071a01bc0f68a5902162cb2037c0310c8602b404e808500be156420786dc80db0d4448140698d521c4c18183d121161b643e18891057e0e34042805f081e0b72014c05b004a006c018801305fe039c3a1803b06a2011c050827b0afe02b429082b3056200a40208ea113a6025c2de805c8083062438982f880531dd446e88c50e5e1cb43628c7100361e6433a826d0dda208c480401380260096001803b08d600941d740138c86009402d803b015a0c9400d843901ee03d429b804105a61e940188077281e18c407690150eb21d742de8053020607843a182c50036004c10384d10051004e0018b370b96004c055807303f21aa402bc77511aa20ec02b83711d4d015e001843b05d9010600187a508d601dc1ed940f0c6203b40209014808f190c05680ab03a2453201dc05b0062006c182803b012215fc3a180f30d6217dc32180ad0eea235446e90210d86054c26184e5093615642888162807700c400d82fd028500c602d803b002e00c41eb8afb05ea1ad41fd88bb049a097a018c01700761a34023801b04aa029c02b8031004a02b40988261227e01a202bc0c10c8602b42ac85150155011e00b85a700ae17742ef804724da0ab4130404780b61d6401d8017004a011c414933505e901a63e188f680af016c056864302ae00ec00b8025003601dc96c807901fa03d42a185c700ae1e9403b8053015a190c0ab801725b2169c1388083023a01b202bc00300d2005c03c801b00ee009401d80ad0c86055c96c80fd01ea150c2e3805301261e940e280c10e8601bc07484cf0106015c38486b1093e1dd444788c311ba3fb43618371185e0bb2034c5a7002e01e400d8077004a00ec056864302ae4b6407e80f50a86171c02981c5018201a4088821f0ad6489a088c643002e01e403b8025007602b40ab92d901fa00c400d80f50a86171c02980670f4a0444041811d8f7e015a088c69d066503f600b80ad06420a9415382a90d6202b432181570f4a07b40e281c3085e0b1c2288dfe80f3005c056864302ae4b64060803b00f2171c2a18321054a0aa47d640c1815a006c07b80e7064101e6056864302ae40544f98a590076005c96c80790b861ac40608a5b0642125c15282a9021630445a98135177d030601d80170062000c0eb90ef06e2096a03cc017015a006c153832101ee2964088403b804a00ec03c80971e821d6400b868d0c86045c05681570b4e030403c80971e821e9400b8643022e0f5c2d380ad003601dc02f819d00ba020c02b85170f7e156408e85ee80bb017404081f8818301dc0d49015026205c406087c1025610fa023c017015a04c43e188f7054a011a062c171036100ee02d8091002e02b400d803b01fa095408483208077005c346876901424b6401d82a5147a0c0c38581528077024400b80ad06424b8c14a913f055600ea012c0c50142016c39d8643015a006c0ac85d90bba01e403f87691d6a004431e80250ab218b41f783d102b9009602d80c502b201e475a80110bb21e940128e1e82b3) (ReplayFast.packedGroup 6 0xc7c0208378802300dc00d8005015a002c07a864308ae00441e38683018500460028001007600dc0088b390056007a01dc03708ae004c00d805b1e4e135c1298074806f02b432184570026006c0028137006e016c26b851700ea01042a84037815a001409b870f000a00d6000801f803e04b2002c00505ea05340004005800a068a007c07303f1001600283630001001600780550026152407a82530a8e00a41e380110eb60e8c22b879904f600140008521006a02ac23e8037048a19ec11988270faa062437686c5062500de6e28d151b8e500c33a8060806b004c02a8253001e00a41d1800f0a920154002852118c632bc654867504a1001602a80048067100c08a402f88063e4a016c4030881008e79c847a803b100c1cc40118ebe004a007c1a30002053c02a8005015a450452d81e918f6000405586430ab24494009827b04a60a1436e800f1f3e3084032810a801f015400280010a42489c01a8bdf006e2fb2000c00f000203cc048857f0346006c0088457015a190c07b80050ab202e428b874309ae1dc4358801d06a2039c17a813f26c6235446e88e120422314434815f26ea0ffa00ec32504a60f3482982f4801f04f4007401986c204fa007c055001e039c00088bb0121003e000805501ee0244192800f0022068a007c2531175000600e800f0032000401182f50d6a09bc2c38152804701540734001801e008c07382b50001008e45d801c801f003c0d1801b015a002a00ec00f003a04cc04382f4803b015409e81a301ce04fc17a83510252052c3a1845527ed006628a804e801f015407b400b80161552006c4cf01c215da005c0190649001600282df0013115409f4005800a007404f844d032606243898118800b007403f800d0a8200b400480a30016169c00780050112120c0a1830124221f0410f400b86c600ca004c541258e1a1c00c800906b204945d487ab0ed50026275800f003a02740068541258e050c180810500120014044807f00320d541ef821904563e4c2f6800b07fe089c209400b80861f0c0874005803a00b42a0868700460034044809d00fe006417a8143060200ec08292c7000a001c0058009024e00fc5d4812506b2119c94481cb0bda16ac23e802e8077027c044809d00fe028c01d868709d6012201dc5410346169c36b85c1007606940cf8687015e011444982bf08ce17b403581ca808b02bc36b83630d0e0a6c01983b702623d5c23387c30d4e02d201dc35902820e9c130803b041d003e0168541001a007404f809d0032011418a800e807f1b3412e40338d0e198c03b81230dfa41445a081b300b1003e1128ac3244a003c28e932e805b1504086800c8047003400e809f013a006413d8023001a055400c801d013a027c13d800d00fe0dbc9838aef15ae0a345474023821222aa006c023003a027404f8019001a111c17a4023803a008c2d3800d00fe4c1a011c00d003a0244139814904e9003600e8091013e027403f801901ce24f4161800d0d161b5c0168ed70b7e00cc0d187610f4a0d7c08d911b004500ce275800c805b01142758324801b007404e8019013e039c15e802d00660d540068005001201141d484231dea1ce2006c019005a00cc1aa801d013a027c07382c3001a0af4047807f007e04ec0318687097e01267be8b41034500fe561806707520c9407f80cb08ea4bc2019c02d003a027404f801901ce0af402480331586019c1d4832501fe067c0824033803a027400c809f01ce0b0c01683b7001a0af449e808f012204ec06d821b0092068c7ab8787006648ec6da803e806705cc111802104e200ca01fc0490c6248ec5a091ef259500b600e809d0032027c07382c3057a023c048808906b200b401f812480c701bc11e403f86b20e9c022940f1e0a00ee05f8486805b0ea4192813b0a3e1a1c755921f00ce12943c6820304f248ec32c918d02ca117a00ec079010200740168925014a193c16e81a30f1a02c2016c071003b006424d801d05a6018c3a181a3002600b417a80e71c7243bc018402d8d6217dc2bf936311ba1b0c03e84e501e600ea00ec03f008a0014358801d00320394034832501ce0bd445d802d02b6068c1ac878707b2020a016c8bb0d1602a40d1803f0ec20fec01640698b3600fc0228079003a006434383010da602a4034813b0b4e19042b685690f5619047be85dd07fd01e62fb80810afe006403c8045050a0ea4370835126a101e603c823d050a03bc2a19224810702a432682771669020600c800700f2020406d828501a2033c0d180710f0e48ec0524081800e0394038c1a300e2016a00ec01d03a2018a00ec081003a012403c8019014a169c07280db050a0e343c381a28103012429f85c1014900760e8804900f200741e281a2803b00640248079003a03942a18285047e0b7473c864f0db6029c2d380ab1fce05cc59b80210b46455200ec04900f2006400e854301de2494915823c803b012403c81d100320a1411f82dd0c9e195c32f801d034501e6343814680e31a2c08f89250ec2004a037d08b11ed01a649280450949010e2b6810c8033010c0d180130031012e234847a808f0f9c23d4043808200640d140418082011c17e804308a201a2021c04705fa010c07b804b047601bc269820101ba034a037c043008e03dc18881a3018e1024059822901e22342036c00f0241)) (q (ReplayFast.packedGroup 4 0x42000c13f0026001406f8000800b0044005810100460a442298005002e022a005c0230522015406c80db1dee114c010800b02890006000812c804704b410b8000803f038496a401d802604fa00dc0f921f9005e2c5812c800f001c0e1806c801f01ec007401383461e6400b8013103a0a4200bc19110be3aec87c829110c63e1c44188611d262124426844f0022006c00b8031230e440c8408e5f09220d6200bc44f141a0bd40df8f9b0f32070c028805f002e07ac1fa8359154a39949d48038802f0bd47cd805f039a006c0bf8017073a41440ce8359003a0e2473082d7075a1d4412b40179f36017c028801b0c6603342f9903b0b6a0d643bd874309360fd412986a900ba02f401682bf005e1dbc63c40139eda218c7c3801302fe440c02580230061004e7b688631106217c426845500360dc400981cd0bf64d8484081d30e860e1c22183588027283417a8f9b008e0e1c01883e90386014402f938303d61d0c1fa8039154a0d62000c001004d0046000832c801b000436b4005886e0014114800b8c5a0032002c43709b500060d180ad000a190c0008029210600d2000c00b0026001400d80ad0de600dc00886970d2a007c3d28017058a1d0c0008699212e1aa4a0e8056803f094c9e380248017006c00280ad001603d43218013078e) (q (ReplayFast.packedGroup 3 0x6000800302a20a42001c003052200140088152800b015400e81c308a6001c06f8ef7045e42bc316800501ce0bd422685f70045001602a8453003a04e400a813b01b200843e1801e8007000c148801d01f201440e1912d1f32046c0d085d7000a114c0038020800b03e403980e32539000e0d1801d01f2014403b83590006190414880070386006c019811b256e0034029807301c6003c064804c8007000c1ce87530012006400b40018002085c01e8153000a002c44a40018002007404785f70d621dec7528012801721a4005402398be04fa00bd361027d004e7b6813e802300442c0813e80173f1c09f4005a51a) (ReplayFast.packedGroup 1 0xe80010032075a000c0550002039c00182f5045a49241358c7c8007015400080e7045a0154073931105e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28885 : (runProg 6 (evenMask 217) (s28885,get4 s28885 0) p28885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h48 h56 h60 h64 h78 h80 h87 h91 h112 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s28885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z5271,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1465 u124 124),(R Z7098 u30 30),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2277 107),(R Z7744 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z162,Z3658,Z162,Z162⟩,⟨Z993,(R (R Z5791 u48 48) u112 112),Z993,Z993⟩,⟨Z1656,(R (R Z7312 u16 16) u80 80),Z1656,Z1656⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z295 u78 78),Z4060,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1125,(R Z6574 u30 30),Z1125,Z1125⟩,⟨Z1879,Z7411,Z1879,Z1879⟩,(R Z2783 u120 120)⟩,⟨⟨Z460,(R (R Z4871 u48 48) u112 112),Z460,Z460⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z6926 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2050,(R Z7599 u30 30),Z2050,Z2050⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,(R (R Z5377 u48 48) u112 112),Z750,Z750⟩,⟨Z1509,(R (R Z7175 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u109 Z2316 109),(R Z7774 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z183,Z3715,Z183,Z183⟩,⟨Z1023,Z6094,Z1023,Z1023⟩,⟨Z1754,(R (R Z7330 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2614 113)⟩,⟨⟨Z335,(R (R (R Z4172 u48 48) u78 78) u112 112),Z335,Z335⟩,⟨Z1145,Z6736,Z1145,Z1145⟩,⟨Z1943,(R Z7435 u30 30),Z1943,Z1943⟩,(R u56 Z2853 56)⟩,⟨⟨Z499,(R (R Z5031 u48 48) u112 112),Z499,Z499⟩,⟨(R Z1306 u91 91),Z6963,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z7643 u28 28) u30 30),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5598,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1563,Z7230,Z1563,Z1563⟩,⟨(R u109 Z2361 109),Z7809,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1040,Z1040⟩,⟨Z1784,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1784,Z1784⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z365,(R (R Z4450 u48 48) u112 112),Z365,Z365⟩,⟨(R u23 Z1164 23),Z6794,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1981,Z7475,Z1981,Z1981⟩,Z2942⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5097 u48 48) u78 78) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1342,(R Z6997 u28 28),Z1342,Z1342⟩,⟨Z2199,Z7665,Z2199,Z2199⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,(R (R Z5712 u48 48) u112 112),Z931,Z931⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7294 u16 16) u80 80),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2516 113)⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1096,(R Z6366 u30 30),Z1096,Z1096⟩,⟨Z1853,(R (R Z7372 u16 16) u80 80),Z1853,Z1853⟩,Z2734⟩,⟨⟨Z398,(R (R Z4675 u48 48) u112 112),Z398,Z398⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6889,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2017,(R Z7533 u30 30),Z2017,Z2017⟩,Z2991⟩,⟨⟨Z605,(R Z5176 u78 78),Z605,Z605⟩,⟨Z1358,(R (R Z7054 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R Z7693 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),(R (R Z5293 u48 48) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1488 u30 30),Z7110,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2300 45),(R Z7754 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z166,Z3677,Z166,Z166⟩,⟨Z1001,(R (R Z5830 u48 48) u112 112),Z1001,Z1001⟩,⟨(R u128 Z1664 128),(R (R Z7317 u16 16) u80 80),(R u128 Z1664 128),(R u128 Z1664 128)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4102 u48 48) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1129,(R Z6590 u30 30),Z1129,Z1129⟩,⟨Z1886,Z7417,Z1886,Z1886⟩,Z2787⟩,⟨⟨Z471,(R Z4911 u78 78),Z471,Z471⟩,⟨(R u27 Z1255 27),(R (R Z6930 u16 16) u80 80),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u56 Z2059 56),(R Z7603 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z5403 u48 48) u112 112),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1515,(R (R Z7184 u16 16) u80 80),Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z7782 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3733,Z187,Z187⟩,⟨Z1028,Z6162,Z1028,Z1028⟩,⟨Z1769,(R (R Z7336 u16 16) u80 80),Z1769,Z1769⟩,Z2628⟩,⟨⟨Z348,(R (R Z4236 u48 48) u112 112),Z348,Z348⟩,⟨(R u23 Z1150 23),(R (R Z6766 u16 16) u80 80),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1964,(R Z7447 u28 28),Z1964,Z1964⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z506 u78 78),Z5045,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,Z6974,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7648 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z5611,Z904,Z904⟩,⟨(R Z1570 u78 78),(R Z7239 u30 30),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1045 23),(R (R Z6266 u16 16) u80 80),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u107 Z1818 107),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z377 u16 16),Z4514,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1170 23),(R Z6809 u30 30),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1985,(R Z7503 u30 30),Z1985,Z1985⟩,(R u60 Z2950 60)⟩,⟨⟨(R u107 Z556 107),(R Z5138 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1346,(R Z7003 u30 30),Z1346,Z1346⟩,⟨Z2204,Z7673,Z2204,Z2204⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5733 u48 48) u112 112),Z936,Z936⟩,⟨(R u127 Z1614 127),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2521 113)⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1102,(R Z6458 u30 30),Z1102,Z1102⟩,⟨Z1861,(R (R Z7377 u16 16) u80 80),Z1861,Z1861⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z403 u80 80),(R (R Z4746 u48 48) u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1216 56),(R Z6907 u28 28),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,(R Z7568 u28 28),Z2026,Z2026⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z614 u80 80),(R (R Z5203 u48 48) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R Z7059 u16 16) u30 30) u80 80),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u107 Z2239 107),(R Z7702 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5322 u48 48) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1494,(R Z7132 u28 28),Z1494,Z1494⟩,⟨(R u45 Z2307 45),(R Z7759 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z174,Z3684,Z174,Z174⟩,⟨(R Z1014 u28 28),(R Z5990 u28 28),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u23 Z310 23),(R Z4122 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1134,Z6678,Z1134,Z1134⟩,⟨Z1890,(R Z7425 u30 30),Z1890,Z1890⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z477,(R (R Z4961 u48 48) u112 112),Z477,Z477⟩,⟨(R u27 Z1270 27),(R Z6937 u30 30),(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨(R u56 Z2068 56),Z7623,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z776 u111 111),Z5441,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1546,(R Z7193 u30 30),Z1546,Z1546⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7788 u30 30),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z191,Z3765,Z191,Z191⟩,⟨Z1032,Z6218,Z1032,Z1032⟩,⟨Z1775,(R (R Z7340 u16 16) u80 80),Z1775,Z1775⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R Z352 u87 87),(R (R Z4296 u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1154 23),(R (R Z6771 u16 16) u80 80),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1969,(R Z7453 u30 30),Z1969,Z1969⟩,Z2893⟩,⟨⟨(R Z510 u78 78),(R Z5066 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6982 u28 28),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2175,(R Z7654 u30 30),Z2175,Z2175⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z5619,Z908,Z908⟩,⟨(R u23 Z1574 23),(R Z7251 u28 28),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R (R Z6278 u16 16) u80 80),Z1076,Z1076⟩,⟨(R u107 Z1830 107),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2713 113)⟩,⟨⟨Z382,(R (R Z4570 u48 48) u112 112),Z382,Z382⟩,⟨Z1201,Z6837,Z1201,Z1201⟩,⟨Z1990,Z7514,Z1990,Z1990⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z587 u16 16),(R Z5150 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1350,(R Z7007 u30 30),Z1350,Z1350⟩,⟨(R u43 Z2214 43),Z7679,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z972,Z5755,Z972,Z972⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z7302 u16 16) u80 80),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2527 49)⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨Z1111,Z6486,Z1111,Z1111⟩,⟨Z1866,(R (R Z7388 u16 16) u80 80),Z1866,Z1866⟩,Z2769⟩,⟨⟨(R u65 Z434 65),Z4774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1221 56),(R (R Z6918 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2038,(R Z7578 u28 28),Z2038,Z2038⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z618,Z5237,Z618,Z618⟩,⟨Z1450,(R (R Z7063 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u43 Z2244 43),Z7728,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R (R Z5347 u48 48) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R Z7140 u30 30),Z1500,Z1500⟩,⟨(R u45 Z2311 45),(R Z7764 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z1019,Z6042,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7326 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨Z328,(R Z4140 u78 78),Z328,Z328⟩,⟨Z1140,Z6719,Z1140,Z1140⟩,⟨(R u109 Z1925 109),Z7430,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2846 56)⟩,⟨⟨Z484,(R (R Z5007 u48 48) u112 112),Z484,Z484⟩,⟨(R Z1301 u91 91),Z6954,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2088,Z7638,Z2088,Z2088⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5483 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1554,(R Z7218 u30 30),Z1554,Z1554⟩,⟨(R u45 Z2337 45),Z7798,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,(R (R Z6246 u16 16) u80 80),Z1036,Z1036⟩,⟨Z1779,(R (R Z7345 u16 16) u80 80),Z1779,Z1779⟩,Z2664⟩,⟨⟨Z357,(R (R Z4351 u48 48) u112 112),Z357,Z357⟩,⟨(R u23 Z1160 23),Z6781,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1975,(R Z7458 u30 30),Z1975,Z1975⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5082 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1337,Z6988,Z1337,Z1337⟩,⟨Z2195,Z7661,Z2195,Z2195⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,(R (R Z5633 u48 48) u112 112),Z924,Z924⟩,⟨(R u23 Z1580 23),(R Z7263 u30 30),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2512 113)⟩,⟨⟨Z255,Z3860,Z255,Z255⟩,⟨(R Z1091 u87 87),(R Z6314 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1844,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1844,Z1844⟩,(R u113 Z2720 113)⟩,⟨⟨Z389,(R (R Z4632 u48 48) u112 112),Z389,Z389⟩,⟨(R u23 Z1206 23),(R Z6849 u30 30),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1994,(R Z7525 u28 28),Z1994,Z1994⟩,Z2978⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5159 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1354,Z7022,Z1354,Z1354⟩,⟨(R u107 Z2226 107),(R (R Z7688 u28 28) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3339⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨(R (R Z988 u87 87) u91 91),Z5772,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z7307 u16 16) u80 80),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2531 49)⟩,⟨⟨Z286,(R (R Z4029 u48 48) u112 112),Z286,Z286⟩,⟨(R Z1119 u30 30),(R (R Z6534 u28 28) u30 30),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1875,(R (R Z7393 u16 16) u80 80),Z1875,Z1875⟩,Z2779⟩,⟨⟨(R u65 Z446 65),(R (R Z4833 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1244,Z1244⟩,⟨(R Z2046 u111 111),(R Z7591 u28 28),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨(R u45 Z631 45),Z5258,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z7072 u28 28),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z7738 u28 28) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z660 109),(R (R Z5272 u48 48) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,Z7101,Z1466,Z1466⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7745 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z163,Z3672,Z163,Z163⟩,⟨Z995,(R (R Z5802 u48 48) u112 112),Z995,Z995⟩,⟨(R u128 Z1658 128),(R (R Z7314 u16 16) u80 80),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2552 113)⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨Z1126,(R Z6578 u30 30),Z1126,Z1126⟩,⟨Z1880,(R Z7413 u28 28),Z1880,Z1880⟩,(R Z2784 u120 120)⟩,⟨⟨Z463,(R (R Z4878 u48 48) u112 112),Z463,Z463⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z6927 u16 16) u80 80),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R Z7600 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z761,(R (R Z5385 u48 48) u112 112),Z761,Z761⟩,⟨Z1510,(R (R Z7177 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u109 Z2317 109),(R Z7776 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨Z1024,(R (R Z6106 u16 16) u80 80),Z1024,Z1024⟩,⟨Z1755,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1755,Z1755⟩,(R u113 Z2616 113)⟩,⟨⟨Z341,(R (R Z4233 u48 48) u112 112),Z341,Z341⟩,⟨Z1146,(R Z6754 u28 28),Z1146,Z1146⟩,⟨Z1955,(R (R Z7444 u28 28) u30 30),Z1955,Z1955⟩,(R u56 Z2856 56)⟩,⟨⟨Z500,Z5034,Z500,Z500⟩,⟨Z1307,Z6967,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7644 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R Z5603 u48 48) u112 112),Z883,Z883⟩,⟨(R Z1566 u78 78),Z7234,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2363 109),Z7810,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1041,(R (R Z6261 u16 16) u80 80),Z1041,Z1041⟩,⟨(R u43 Z1789 43),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z366,(R (R Z4451 u48 48) u112 112),Z366,Z366⟩,⟨(R u23 Z1165 23),(R Z6796 u28 28),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1982,Z7476,Z1982,Z1982⟩,Z2946⟩,⟨⟨(R u107 Z545 107),(R Z5116 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1343,(R Z6999 u28 28),Z1343,Z1343⟩,⟨Z2201,Z7668,Z2201,Z2201⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z5715,Z932,Z932⟩,⟨Z1601,(R (R Z7295 u16 16) u80 80),Z1601,Z1601⟩,(R u113 Z2517 113)⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1098,Z6382,Z1098,Z1098⟩,⟨Z1856,(R (R Z7373 u16 16) u80 80),Z1856,Z1856⟩,(R u56 Z2737 56)⟩,⟨⟨(R Z400 u80 80),(R (R Z4676 u48 48) u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z6891 u28 28),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2020,(R Z7537 u30 30),Z2020,Z2020⟩,(R Z2993 u124 124)⟩,⟨⟨Z607,(R (R (R Z5178 u48 48) u78 78) u112 112),Z607,Z607⟩,⟨Z1359,(R (R Z7055 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u107 Z2233 107),(R Z7695 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5298 u48 48) u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),Z7112,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2301 45),(R Z7755 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z167,Z3680,Z167,Z167⟩,⟨Z1002,(R (R Z5845 u48 48) u112 112),Z1002,Z1002⟩,⟨(R u128 Z1666 128),(R (R Z7318 u16 16) u80 80),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u113 Z2556 113)⟩,⟨⟨Z300,(R (R Z4103 u48 48) u112 112),Z300,Z300⟩,⟨Z1131,(R Z6594 u30 30),Z1131,Z1131⟩,⟨Z1887,Z7419,Z1887,Z1887⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z472,(R (R (R Z4916 u48 48) u78 78) u112 112),Z472,Z472⟩,⟨(R u27 Z1258 27),Z6933,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u56 Z2061 56),Z7618,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z5410 u48 48) u112 112),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1516,(R (R Z7186 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R Z7783 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3739,Z188,Z188⟩,⟨Z1029,(R (R Z6170 u16 16) u80 80),Z1029,Z1029⟩,⟨Z1770,(R (R Z7337 u16 16) u80 80),Z1770,Z1770⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z349 u87 87),(R (R Z4293 u48 48) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1151 23),(R (R Z6767 u16 16) u80 80),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1965,(R Z7448 u28 28),Z1965,Z1965⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z5049 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z6976,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7649 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R (R Z5612 u48 48) u112 112),Z905,Z905⟩,⟨(R Z1571 u78 78),Z7240,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2505 49),Z7834,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3833,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1056 23),(R (R Z6270 u16 16) u80 80),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u107 Z1819 107),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2705⟩,⟨⟨(R Z378 u16 16),(R (R Z4534 u48 48) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1171 23),(R Z6819 u28 28),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1986,Z7504,Z1986,Z1986⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z559 u91 91),(R Z5142 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1347,(R Z7004 u30 30),Z1347,Z1347⟩,⟨Z2205,Z7674,Z2205,Z2205⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z5738 u48 48) u112 112),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R (R Z1619 u87 87) u91 91),(R (R Z7299 u16 16) u80 80),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,(R u49 Z2524 49)⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1105,Z6466,Z1105,Z1105⟩,⟨Z1862,(R (R Z7379 u16 16) u80 80),Z1862,Z1862⟩,Z2754⟩,⟨⟨(R Z404 u80 80),(R Z4758 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1217 56),(R Z6908 u30 30),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2029,(R Z7569 u30 30),Z2029,Z2029⟩,Z2997⟩,⟨⟨Z615,Z5206,Z615,Z615⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R Z7060 u16 16) u80 80),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u107 Z2240 107),(R Z7703 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z696 u30 30),Z5343,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1495,(R Z7135 u28 28),Z1495,Z1495⟩,⟨(R u45 Z2308 45),(R Z7760 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z175,Z3686,Z175,Z175⟩,⟨Z1016,(R Z5994 u30 30),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u23 Z316 23),(R Z4126 u78 78),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1135,Z6694,Z1135,Z1135⟩,⟨(R u45 Z1892 45),Z7426,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2841 56)⟩,⟨⟨Z478,Z4981,Z478,Z478⟩,⟨Z1279,Z6938,Z1279,Z1279⟩,⟨Z2076,Z7628,Z2076,Z2076⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5459 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1547,Z7200,Z1547,Z1547⟩,⟨(R u45 Z2334 45),(R Z7789 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,Z3773,Z192,Z192⟩,⟨Z1033,(R (R Z6234 u16 16) u80 80),Z1033,Z1033⟩,⟨Z1776,(R (R Z7341 u16 16) u80 80),Z1776,Z1776⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨(R u23 Z1155 23),(R (R Z6773 u16 16) u80 80),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1970,(R Z7455 u30 30),Z1970,Z1970⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z511 u78 78),(R Z5067 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1334,(R Z6983 u30 30),Z1334,Z1334⟩,⟨Z2176,(R Z7655 u30 30),Z2176,Z2176⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,(R (R Z5620 u48 48) u112 112),Z920,Z920⟩,⟨Z1575,(R Z7253 u28 28),Z1575,Z1575⟩,(R u113 Z2509 113)⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1077,(R (R Z6282 u16 16) u80 80),Z1077,Z1077⟩,⟨Z1833,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1833,Z1833⟩,(R u113 Z2714 113)⟩,⟨⟨Z383,(R (R Z4571 u48 48) u112 112),Z383,Z383⟩,⟨(R u23 Z1203 23),(R Z6843 u28 28),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1991,Z7520,Z1991,Z1991⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5151 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1351,Z7011,Z1351,Z1351⟩,⟨(R u43 Z2216 43),Z7680,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3327⟩⟩,⟨⟨⟨Z146,Z3639,Z146,Z146⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z5756 u48 48) u112 112),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2528 49)⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨Z1114,(R Z6498 u30 30),Z1114,Z1114⟩,⟨Z1867,(R (R Z7389 u16 16) u80 80),Z1867,Z1867⟩,Z2770⟩,⟨⟨(R u65 Z437 65),(R (R Z4779 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1238,(R (R Z6919 u16 16) u80 80),Z1238,Z1238⟩,⟨Z2041,Z7584,Z2041,Z2041⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z5239,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1451,(R (R Z7064 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7733 u28 28) u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R (R Z5368 u48 48) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1503,Z7158,Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R Z7769 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨Z1020,Z6058,Z1020,Z1020⟩,⟨Z1731,(R (R Z7327 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2605 113)⟩,⟨⟨Z330,(R (R (R Z4169 u48 48) u78 78) u112 112),Z330,Z330⟩,⟨Z1142,Z6720,Z1142,Z1142⟩,⟨(R u109 Z1930 109),Z7431,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2847 56)⟩,⟨⟨Z488,Z5015,Z488,Z488⟩,⟨(R Z1302 u91 91),Z6959,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R Z2096 u112 112) u120 120),Z7639,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5489 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1556,Z7223,Z1556,Z1556⟩,⟨(R u45 Z2338 45),Z7803,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1037,(R (R Z6247 u16 16) u80 80),Z1037,Z1037⟩,⟨Z1780,(R (R Z7349 u16 16) u80 80),Z1780,Z1780⟩,Z2670⟩,⟨⟨Z359,(R (R Z4352 u48 48) u112 112),Z359,Z359⟩,⟨(R u23 Z1161 23),(R Z6783 u28 28),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1976,(R Z7459 u30 30),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1338,(R (R Z6992 u28 28) u30 30),Z1338,Z1338⟩,⟨Z2196,Z7662,Z2196,Z2196⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,(R (R Z5638 u48 48) u112 112),Z926,Z926⟩,⟨(R u27 (R u23 Z1583 23) 27),Z7267,(R u27 (R u23 Z1583 23) 27),(R u27 (R u23 Z1583 23) 27)⟩,(R u113 Z2513 113)⟩,⟨⟨Z257,Z3861,Z257,Z257⟩,⟨Z1093,Z6334,Z1093,Z1093⟩,⟨Z1847,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1847,Z1847⟩,(R u113 Z2725 113)⟩,⟨⟨Z391,(R (R Z4656 u48 48) u112 112),Z391,Z391⟩,⟨(R u23 Z1207 23),(R Z6850 u30 30),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1995,(R Z7526 u28 28),Z1995,Z1995⟩,Z2979⟩,⟨⟨Z593,(R (R (R Z5160 u48 48) u78 78) u112 112),Z593,Z593⟩,⟨Z1355,Z7032,Z1355,Z1355⟩,⟨(R u107 Z2228 107),(R Z7689 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3351⟩⟩,⟨⟨⟨Z159,Z3653,Z159,Z159⟩,⟨Z989,(R (R Z5774 u48 48) u112 112),Z989,Z989⟩,⟨Z1652,(R (R Z7308 u16 16) u80 80),Z1652,Z1652⟩,(R u49 Z2532 49)⟩,⟨⟨Z289,(R (R Z4031 u48 48) u112 112),Z289,Z289⟩,⟨(R Z1121 u30 30),(R (R Z6535 u28 28) u30 30),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1876,Z7399,Z1876,Z1876⟩,Z2780⟩,⟨⟨(R u65 Z449 65),(R (R Z4854 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1248 u87 87),(R (R (R Z6923 u16 16) u30 30) u80 80),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2047 u111 111),(R Z7593 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u45 Z633 45),Z5262,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z7073 u30 30),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7739 u28 28) u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R (R Z5280 u48 48) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z7108 u28 28),Z1477,Z1477⟩,⟨(R u45 Z2298 45),(R Z7746 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z164,Z3674,Z164,Z164⟩,⟨Z996,(R (R Z5809 u48 48) u112 112),Z996,Z996⟩,⟨(R u128 Z1660 128),(R (R Z7315 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z297 u78 78),Z4082,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,(R Z6582 u30 30),Z1127,Z1127⟩,⟨Z1884,(R Z7414 u30 30),Z1884,Z1884⟩,Z2785⟩,⟨⟨Z466,(R (R Z4889 u48 48) u112 112),Z466,Z466⟩,⟨(R Z1253 u120 120),(R (R Z6928 u16 16) u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2053,(R Z7601 u30 30),Z2053,Z2053⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z764,(R (R Z5392 u48 48) u112 112),Z764,Z764⟩,⟨Z1513,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R Z7777 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨Z1026,(R Z6130 u28 28),Z1026,Z1026⟩,⟨Z1756,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1756,Z1756⟩,(R u113 Z2617 113)⟩,⟨⟨Z344,(R (R Z4234 u48 48) u112 112),Z344,Z344⟩,⟨Z1147,(R (R Z6764 u16 16) u80 80),Z1147,Z1147⟩,⟨Z1959,(R Z7445 u28 28),Z1959,Z1959⟩,(R u56 Z2859 56)⟩,⟨⟨Z501,(R (R Z5037 u48 48) u112 112),Z501,Z501⟩,⟨Z1315,(R Z6972 u28 28),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7646 u28 28),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,Z5609,Z894,Z894⟩,⟨(R Z1568 u78 78),Z7236,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7812,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,(R (R Z6262 u16 16) u80 80),Z1042,Z1042⟩,⟨Z1807,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1807,Z1807⟩,(R u49 Z2682 49)⟩,⟨⟨Z369,(R (R Z4452 u48 48) u112 112),Z369,Z369⟩,⟨(R u23 Z1166 23),Z6801,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1983,(R Z7492 u30 30),Z1983,Z1983⟩,(R u60 Z2947 60)⟩,⟨⟨(R u107 Z547 107),(R Z5117 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1344,(R Z7001 u30 30),Z1344,Z1344⟩,⟨Z2202,Z7669,Z2202,Z2202⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,(R (R Z5720 u48 48) u112 112),Z933,Z933⟩,⟨(R u127 Z1602 127),(R (R Z7296 u16 16) u80 80),(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2518 113)⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1099,Z6450,Z1099,Z1099⟩,⟨Z1858,(R (R Z7374 u16 16) u80 80),Z1858,Z1858⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z401 u80 80),(R (R Z4702 u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1214 56),(R Z6892 u30 30),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2021,Z7541,Z2021,Z2021⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5185 u48 48) u78 78) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1371 27),(R (R Z7056 u16 16) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2234 107),(R Z7698 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z5301,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1490 u30 30),(R Z7129 u28 28),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2304 45),(R Z7756 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z172,Z3682,Z172,Z172⟩,⟨Z1005,(R (R Z5855 u48 48) u112 112),Z1005,Z1005⟩,⟨(R u128 Z1669 128),(R (R Z7320 u16 16) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z4104 u48 48) u112 112),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1132,Z6638,Z1132,Z1132⟩,⟨Z1888,Z7423,Z1888,Z1888⟩,(R u127 Z2827 127)⟩,⟨⟨Z475,(R (R Z4932 u48 48) u112 112),Z475,Z475⟩,⟨(R u27 Z1266 27),Z6934,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2062,Z7619,Z2062,Z2062⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5435,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1517,Z7190,Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R Z7784 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z1030,Z6186,Z1030,Z1030⟩,⟨Z1771,(R (R Z7338 u16 16) u80 80),Z1771,Z1771⟩,(R u60 Z2637 60)⟩,⟨⟨(R Z350 u87 87),(R (R Z4294 u48 48) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1152 23),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1966,(R Z7449 u28 28),Z1966,Z1966⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z508 u78 78),(R Z5062 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1328 u28 28) u30 30),Z6977,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7650 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z906,Z5615,Z906,Z906⟩,⟨Z1572,(R (R Z7248 u28 28) u30 30),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z7837,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1057 23),(R (R Z6274 u16 16) u80 80),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1827 107),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z379 u16 16),(R (R Z4536 u48 48) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1172 23),Z6824,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1988,Z7507,Z1988,Z1988⟩,(R u60 Z2958 60)⟩,⟨⟨Z565,(R (R (R Z5143 u48 48) u78 78) u112 112),Z565,Z565⟩,⟨Z1348,(R Z7005 u30 30),Z1348,Z1348⟩,⟨Z2206,Z7675,Z2206,Z2206⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 (R u23 Z953 23) 27),(R (R Z5745 u48 48) u112 112),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1625,(R (R Z7300 u16 16) u80 80),Z1625,Z1625⟩,(R u49 Z2525 49)⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1107,Z6470,Z1107,Z1107⟩,⟨Z1863,(R (R Z7383 u16 16) u80 80),Z1863,Z1863⟩,Z2759⟩,⟨⟨(R Z405 u80 80),(R Z4761 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1219 56),Z6913,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2032,Z7570,Z2032,Z2032⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z616 u80 80),(R (R Z5217 u48 48) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R Z7061 u16 16) u80 80),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7706,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z5344,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1497,(R Z7137 u30 30),Z1497,Z1497⟩,⟨(R u45 Z2309 45),(R Z7761 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3688,Z176,Z176⟩,⟨Z1017,Z6034,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7324 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u23 Z317 23),(R Z4128 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1137,Z6713,Z1137,Z1137⟩,⟨(R u109 Z1918 109),Z7427,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2843 56)⟩,⟨⟨Z481,(R (R Z4986 u48 48) u112 112),Z481,Z481⟩,⟨Z1286,Z6942,Z1286,Z1286⟩,⟨Z2079,(R Z7633 u28 28),Z2079,Z2079⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5468 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1549,(R Z7205 u28 28),Z1549,Z1549⟩,⟨(R u45 Z2335 45),(R Z7791 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z193,Z3774,Z193,Z193⟩,⟨Z1034,(R (R Z6242 u16 16) u80 80),Z1034,Z1034⟩,⟨Z1777,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1777,Z1777⟩,(R u56 Z2647 56)⟩,⟨⟨Z354,(R (R Z4349 u48 48) u112 112),Z354,Z354⟩,⟨(R u23 Z1158 23),(R (R Z6774 u16 16) u80 80),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1972,(R Z7456 u30 30),Z1972,Z1972⟩,(R Z2916 u59 59)⟩,⟨⟨Z512,(R (R (R Z5068 u48 48) u78 78) u112 112),Z512,Z512⟩,⟨Z1335,Z6984,Z1335,Z1335⟩,⟨Z2177,(R Z7656 u30 30),Z2177,Z2177⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R (R Z5627 u48 48) u112 112),Z921,Z921⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z7255 u28 28),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u113 Z2510 113)⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1089 u87 87),(R (R Z6286 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1837,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1837,Z1837⟩,(R u113 Z2718 113)⟩,⟨⟨Z385,(R (R Z4572 u48 48) u112 112),Z385,Z385⟩,⟨(R u23 Z1204 23),(R Z6846 u28 28),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1992,(R (R Z7522 u28 28) u30 30),Z1992,Z1992⟩,Z2965⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1352,Z7012,Z1352,Z1352⟩,⟨(R u43 Z2223 43),Z7682,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3328⟩⟩,⟨⟨⟨Z151,Z3641,Z151,Z151⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z5763 u48 48) u112 112),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7304 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49)⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨(R Z1116 u30 30),Z6518,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1869,(R (R Z7390 u16 16) u80 80),Z1869,Z1869⟩,Z2777⟩,⟨⟨(R u65 Z440 65),(R (R Z4794 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,(R (R Z6920 u16 16) u80 80),Z1239,Z1239⟩,⟨(R Z2043 u111 111),(R (R Z7588 u28 28) u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u45 Z627 45),Z5240,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1453,(R (R Z7065 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u43 Z2246 43),(R (R Z7735 u28 28) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z5373,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1506,Z7159,Z1506,Z1506⟩,⟨(R u109 Z2314 109),(R Z7771 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨Z1021,(R Z6062 u28 28),Z1021,Z1021⟩,⟨Z1742,(R (R Z7328 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2612 113)⟩,⟨⟨Z331,(R (R (R Z4170 u48 48) u78 78) u112 112),Z331,Z331⟩,⟨Z1143,(R Z6722 u30 30),Z1143,Z1143⟩,⟨(R u109 Z1931 109),Z7432,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2850 56)⟩,⟨⟨Z489,(R (R Z5016 u48 48) u112 112),Z489,Z489⟩,⟨(R Z1304 u91 91),(R Z6961 u28 28),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2099 u112 112) u120 120),Z7640,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5494 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1558,Z7227,Z1558,Z1558⟩,⟨(R u45 Z2339 45),Z7806,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1038,(R (R Z6250 u16 16) u80 80),Z1038,Z1038⟩,⟨Z1781,(R (R Z7351 u16 16) u80 80),Z1781,Z1781⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z360,Z4426,Z360,Z360⟩,⟨(R u23 Z1162 23),(R Z6784 u30 30),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1979,Z7462,Z1979,Z1979⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5086 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1339,(R Z6995 u28 28),Z1339,Z1339⟩,⟨Z2197,Z7663,Z2197,Z2197⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z5645 u48 48) u112 112),Z927,Z927⟩,⟨(R u27 Z1584 27),Z7280,(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2514 113)⟩,⟨⟨Z258,Z3862,Z258,Z258⟩,⟨(R Z1094 u87 87),Z6354,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1849,(R (R Z7370 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2726 113)⟩,⟨⟨Z392,(R (R Z4673 u48 48) u112 112),Z392,Z392⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z6851 u30 30),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1996,(R Z7531 u30 30),Z1996,Z1996⟩,Z2989⟩,⟨⟨Z594,(R (R (R Z5167 u48 48) u78 78) u112 112),Z594,Z594⟩,⟨Z1356,Z7047,Z1356,Z1356⟩,⟨(R u107 Z2229 107),(R Z7690 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3352⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,⟨Z990,Z5777,Z990,Z990⟩,⟨Z1653,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1653,Z1653⟩,(R u113 Z2549 113)⟩,⟨⟨Z292,(R (R Z4032 u48 48) u112 112),Z292,Z292⟩,⟨Z1122,(R Z6538 u28 28),Z1122,Z1122⟩,⟨Z1877,(R Z7401 u28 28),Z1877,Z1877⟩,(R Z2781 u120 120)⟩,⟨⟨Z455,Z4861,Z455,Z455⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z6924 u16 16) u80 80),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2048 u111 111),(R Z7595 u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R Z5263 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1463 u91 91) u124 124),Z7076,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2270 107),(R Z7742 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R (R Z5287 u48 48) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1487 u30 30),(R Z7109 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2299 45),(R Z7752 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z165,Z3675,Z165,Z165⟩,⟨Z999,(R (R Z5823 u48 48) u112 112),Z999,Z999⟩,⟨Z1662,(R (R Z7316 u16 16) u80 80),Z1662,Z1662⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4101 u48 48) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1128,(R Z6586 u30 30),Z1128,Z1128⟩,⟨Z1885,Z7415,Z1885,Z1885⟩,(R Z2786 u120 120)⟩,⟨⟨Z470,(R (R Z4896 u48 48) u112 112),Z470,Z470⟩,⟨Z1254,(R (R Z6929 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R Z7602 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,(R (R Z5398 u48 48) u112 112),Z767,Z767⟩,⟨Z1514,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R Z7779 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,⟨Z1027,(R Z6134 u30 30),Z1027,Z1027⟩,⟨Z1768,(R (R Z7335 u16 16) u80 80),Z1768,Z1768⟩,Z2626⟩,⟨⟨(R Z347 u87 87),(R (R Z4235 u48 48) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1149 23),(R (R Z6765 u16 16) u80 80),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1962,(R Z7446 u28 28),Z1962,Z1962⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z505,(R (R Z5042 u48 48) u112 112),Z505,Z505⟩,⟨Z1316,(R Z6973 u30 30),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7647 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z900,Z5610,Z900,Z900⟩,⟨(R Z1569 u78 78),(R Z7238 u28 28),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7819,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1044 23),(R (R Z6263 u16 16) u80 80),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1815 107),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2688 49)⟩,⟨⟨Z372,Z4462,Z372,Z372⟩,⟨(R u23 Z1167 23),Z6802,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1984,(R Z7502 u28 28),Z1984,Z1984⟩,(R u60 Z2949 60)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1345,(R Z7002 u30 30),Z1345,Z1345⟩,⟨Z2203,Z7670,Z2203,Z2203⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R (R Z5727 u48 48) u112 112),Z934,Z934⟩,⟨(R u127 Z1608 127),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u113 Z2519 113)⟩,⟨⟨Z266,Z3873,Z266,Z266⟩,⟨Z1101,(R Z6454 u28 28),Z1101,Z1101⟩,⟨Z1859,(R (R Z7375 u16 16) u80 80),Z1859,Z1859⟩,(R u56 Z2749 56)⟩,⟨⟨Z402,(R (R Z4704 u48 48) u112 112),Z402,Z402⟩,⟨Z1215,Z6895,Z1215,Z1215⟩,⟨Z2025,Z7552,Z2025,Z2025⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z613 u80 80),Z5199,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R Z7058 u16 16) u28 28) u80 80),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2238 107),(R Z7701 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z5305 u48 48) u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1493,(R Z7131 u28 28),Z1493,Z1493⟩,⟨(R u45 Z2306 45),(R Z7757 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z173,Z3683,Z173,Z173⟩,⟨Z1008,Z5982,Z1008,Z1008⟩,⟨(R Z1672 u80 80),(R (R Z7321 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2558 113)⟩,⟨⟨Z309,Z4116,Z309,Z309⟩,⟨Z1133,Z6654,Z1133,Z1133⟩,⟨Z1889,(R Z7424 u28 28),Z1889,Z1889⟩,(R u127 Z2830 127)⟩,⟨⟨Z476,(R (R Z4947 u48 48) u112 112),Z476,Z476⟩,⟨(R u27 Z1267 27),(R Z6936 u28 28),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u56 Z2065 56),Z7620,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z5438 u48 48) u112 112),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1518,(R Z7192 u28 28),Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R Z7787 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3763,Z190,Z190⟩,⟨Z1031,(R Z6198 u30 30),Z1031,Z1031⟩,⟨Z1772,(R (R Z7339 u16 16) u80 80),Z1772,Z1772⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R Z351 u87 87),(R (R Z4295 u48 48) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1153 23),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1967,(R Z7451 u28 28),Z1967,Z1967⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z509,(R Z5063 u78 78),Z509,Z509⟩,⟨(R (R Z1329 u28 28) u30 30),Z6978,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2155,(R Z7652 u30 30),Z2155,Z2155⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z907,Z5617,Z907,Z907⟩,⟨(R u27 Z1573 27),(R Z7250 u28 28),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2507 113),Z7843,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1067,(R (R Z6277 u16 16) u80 80),Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2712 113)⟩,⟨⟨Z380,(R (R Z4569 u48 48) u112 112),Z380,Z380⟩,⟨(R u23 Z1173 23),(R Z6830 u30 30),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1989,(R Z7512 u28 28),Z1989,Z1989⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5146 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1349,(R Z7006 u30 30),Z1349,Z1349⟩,⟨(R u43 Z2212 43),Z7678,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3325⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u27 (R u23 Z954 23) 27),Z5754,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z7301 u16 16) u80 80),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u49 Z2526 49)⟩,⟨⟨Z272,Z3877,Z272,Z272⟩,⟨Z1108,Z6474,Z1108,Z1108⟩,⟨Z1864,(R (R Z7384 u16 16) u80 80),Z1864,Z1864⟩,Z2768⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1220 56),(R (R Z6917 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2035,Z7574,Z2035,Z2035⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z617 u80 80),Z5236,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u27 Z1386 27) u59 59),(R (R Z7062 u16 16) u80 80),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2242,Z7707,Z2242,Z2242⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z5346,Z724,Z724⟩,⟨Z1498,(R Z7138 u30 30),Z1498,Z1498⟩,⟨(R u45 Z2310 45),(R Z7763 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨Z1018,(R (R Z6038 u16 16) u80 80),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7325 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u23 Z320 23),(R Z4138 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1138,(R (R Z6715 u16 16) u80 80),Z1138,Z1138⟩,⟨(R u109 Z1924 109),Z7429,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2844 56)⟩,⟨⟨Z483,Z5002,Z483,Z483⟩,⟨Z1287,(R Z6950 u30 30),Z1287,Z1287⟩,⟨Z2082,Z7635,Z2082,Z2082⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5476 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,(R Z7217 u28 28),Z1552,Z1552⟩,⟨(R u45 Z2336 45),(R Z7792 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3803,Z194,Z194⟩,⟨Z1035,(R (R Z6245 u16 16) u80 80),Z1035,Z1035⟩,⟨Z1778,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1778,Z1778⟩,(R u60 Z2648 60)⟩,⟨⟨Z356,(R (R Z4350 u48 48) u112 112),Z356,Z356⟩,⟨(R u23 Z1159 23),Z6779,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1973,(R Z7457 u30 30),Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z519 43),(R Z5071 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,Z6986,Z1336,Z1336⟩,⟨Z2178,(R Z7657 u30 30),Z2178,Z2178⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,Z5630,Z923,Z923⟩,⟨(R u27 Z1578 27),(R Z7260 u30 30),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2511 113)⟩,⟨⟨Z249,Z3859,Z249,Z249⟩,⟨(R Z1090 u87 87),Z6302,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1843,(R (R (R Z7366 u16 16) u30 30) u80 80),Z1843,Z1843⟩,(R u113 Z2719 113)⟩,⟨⟨Z386,(R (R Z4604 u48 48) u112 112),Z386,Z386⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6848 u30 30),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1993,(R Z7523 u28 28),Z1993,Z1993⟩,Z2971⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5155 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1353,Z7013,Z1353,Z1353⟩,⟨(R (R u43 Z2225 43) u59 59),Z7683,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3337⟩⟩,⟨⟨⟨Z152,Z3642,Z152,Z152⟩,⟨(R Z985 u87 87),(R (R Z5769 u48 48) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7305 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2530 49)⟩,⟨⟨Z285,Z4016,Z285,Z285⟩,⟨(R Z1117 u30 30),(R (R Z6533 u28 28) u30 30),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1874,(R (R Z7392 u16 16) u80 80),Z1874,Z1874⟩,Z2778⟩,⟨⟨(R u65 Z443 65),(R (R Z4808 u48 48) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,(R (R Z6921 u16 16) u80 80),Z1241,Z1241⟩,⟨(R Z2044 u111 111),(R Z7589 u28 28),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u45 Z628 45),(R (R Z5242 u48 48) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1456,(R (R Z7066 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7736 u28 28) u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z5376,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1507,(R (R Z7173 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u109 Z2315 109),(R Z7772 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z181,Z3713,Z181,Z181⟩,⟨Z1022,(R Z6066 u30 30),Z1022,Z1022⟩,⟨Z1753,(R (R Z7329 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2613 113)⟩,⟨⟨Z333,(R (R (R Z4171 u48 48) u78 78) u112 112),Z333,Z333⟩,⟨Z1144,(R (R Z6732 u16 16) u80 80),Z1144,Z1144⟩,⟨Z1939,(R Z7434 u28 28),Z1939,Z1939⟩,(R u56 Z2852 56)⟩,⟨⟨Z495,(R (R Z5024 u48 48) u112 112),Z495,Z495⟩,⟨Z1305,(R Z6962 u30 30),Z1305,Z1305⟩,⟨(R (R Z2100 u112 112) u120 120),Z7641,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5501 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1560,(R Z7228 u28 28),Z1560,Z1560⟩,⟨(R u109 Z2360 109),Z7808,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1039,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1039,Z1039⟩,⟨Z1782,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),Z1782,Z1782⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z363,(R (R Z4449 u48 48) u112 112),Z363,Z363⟩,⟨(R u23 Z1163 23),Z6788,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1980,Z7468,Z1980,Z1980⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5096 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1341,(R Z6996 u28 28),Z1341,Z1341⟩,⟨Z2198,Z7664,Z2198,Z2198⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z5711,Z930,Z930⟩,⟨(R u23 Z1586 23),(R (R Z7293 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2515 113)⟩,⟨⟨Z261,Z3863,Z261,Z261⟩,⟨Z1095,(R Z6362 u28 28),Z1095,Z1095⟩,⟨Z1850,(R (R Z7371 u16 16) u80 80),Z1850,Z1850⟩,Z2731⟩,⟨⟨Z395,(R (R Z4674 u48 48) u112 112),Z395,Z395⟩,⟨(R u23 Z1209 23),(R (R Z6885 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2006,(R Z7532 u30 30),Z2006,Z2006⟩,Z2990⟩,⟨⟨Z599,(R (R (R Z5173 u48 48) u78 78) u112 112),Z599,Z599⟩,⟨Z1357,(R (R Z7053 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R Z7692 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z992,(R (R Z5781 u48 48) u112 112),Z992,Z992⟩,⟨(R u128 Z1655 128),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z294 u78 78),(R Z4050 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R Z6554 u28 28),Z1124,Z1124⟩,⟨Z1878,Z7406,Z1878,Z1878⟩,(R Z2782 u120 120)⟩,⟨⟨Z459,(R (R Z4863 u48 48) u112 112),Z459,Z459⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z6925 u16 16) u80 80),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2049,(R Z7597 u30 30),Z2049,Z2049⟩,Z3105⟩,⟨⟨(R u109 Z657 109),Z5270,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z7086 u30 30),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7743 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28885 ok28885)
