import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s10742 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 2040025) (lf 16912449560) (lf 77978150488493595035746308)) (node (lf 1261716) (lf 130307900154029) (lf 917568) (lf 1261716)) (node (lf 134152767963284) (lf 140754468946156) (lf 134152767963284) (lf 134152767963284)) (node (lf 13758980235) (lf 3416479) (lf 13758980235) (lf 13758980235))) (node (node (lf 4765048839) (lf 1777873) (lf 1376320) (lf 4765048839)) (node (lf 11611185285) (lf 13577312605488510992432) (lf 136353669906516) (lf 11611185285)) (node (lf 16711622839) (lf 3522841) (lf 16711622839) (lf 16711622839)) (node (lf 1071971074416656582) (lf 1335342) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 43433863667727) (lf 8929278100447367282850) (lf 16912842876) (lf 43433863667727)) (node (lf 8560118005452542083208) (lf 8121147447) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1564858) (lf 3375425) (lf 1564858) (lf 1564858)) (node (lf 1990867) (lf 16644595832) (lf 1990867) (lf 1990867))) (node (node (lf 3691241495) (lf 9076870068535266164902) (lf 116560447045686) (lf 3691241495)) (node (lf 62126769446959) (lf 9445854496202495295672) (lf 62126769446959) (lf 62126769446959)) (node (lf 8412670172895966150788) (lf 3424599) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777863) (lf 116561319460910) (lf 1777863) (lf 1777863)))) (node (node (node (lf 1597575) (lf 1007691) (lf 12214255646) (lf 1597575)) (node (lf 157232243326990) (lf 1067481769849749676) (lf 13422690376) (lf 157232243326990)) (node (lf 105015777091735) (lf 25636585590) (lf 105015777091735) (lf 105015777091735)) (node (lf 1062963875027697860) (lf 3383707) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 1122313) (lf 876645) (lf 1376368) (lf 1122313)) (node (lf 100616656707719) (lf 9224480056519836713138) (lf 109955994861592) (lf 100616656707719)) (node (lf 1531963) (lf 3473695) (lf 1531963) (lf 1531963)) (node (lf 1071970524325265550) (lf 13087752250) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 113259295359110) (lf 15638241477) (lf 13422362670) (lf 113259295359110)) (node (lf 102815948431499) (lf 16712130743) (lf 102815948431499) (lf 102815948431499)) (node (lf 175926223011888) (lf 3522881) (lf 175926223011888) (lf 175926223011888)) (node (lf 102762089264516544363790356) (lf 13087604760) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10330573011789929414664) (lf 136904835915977) (lf 12482773050) (lf 10330573011789929414664)) (node (lf 1466419) (lf 1007675) (lf 1466419) (lf 1466419)) (node (lf 13893181639) (lf 3228009) (lf 13893181639) (lf 13893181639)) (node (lf 2023623) (lf 1376280) (lf 2023623) (lf 2023623)))) (node (node (node (lf 7158066364012550996100) (lf 1728715) (lf 14227767326) (lf 7158066364012550996100)) (node (lf 1351843) (lf 62129856700463) (lf 13691125836) (lf 1351843)) (node (lf 9076653869361651925142) (lf 17249042680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1695823) (lf 3506559) (lf 1695823) (lf 1695823))) (node (node (lf 1138699) (lf 1990885) (lf 12215222326) (lf 1138699)) (node (lf 97318121824421) (lf 16980582645) (lf 900822184887795742) (lf 97318121824421)) (node (lf 138001528610987) (lf 3309863) (lf 138001528610987) (lf 138001528610987)) (node (lf 1513254010252525640) (lf 1597504) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 46730922074131) (lf 1892455) (lf 917550) (lf 46730922074131)) (node (lf 130304007577771) (lf 2039929) (lf 130304007577771) (lf 130304007577771)) (node (lf 1614019) (lf 3539279) (lf 1614019) (lf 1614019)) (node (lf 972894631594852500) (lf 136352529055768) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 2080595979) (lf 7449960491) (lf 116560715481146) (lf 2080595979)) (node (lf 12282388627) (lf 16846315707) (lf 12282388627) (lf 12282388627)) (node (lf 99135754527527676485877828) (lf 3252619) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8120901717) (lf 12482723864) (lf 8120901717) (lf 8120901717)))) (node (node (node (lf 13221666949) (lf 137453047988378) (lf 1409192) (lf 13221666949)) (node (lf 11611218085) (lf 16040902862) (lf 13825343566) (lf 11611218085)) (node (lf 66524816023607) (lf 3211529) (lf 66524816023607) (lf 66524816023607)) (node (lf 114912858300559) (lf 1335326) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 13624270987) (lf 1892547) (lf 13825835086) (lf 13624270987)) (node (lf 128104984289445) (lf 16980549845) (lf 6567806592340562624548) (lf 128104984289445)) (node (lf 1126004372998013082) (lf 3424567) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14027432137) (lf 1335408) (lf 14027432137) (lf 14027432137))) (node (node (lf 1745045) (lf 16577798375) (lf 12214337590) (lf 1745045)) (node (lf 129753983303844) (lf 9445854497302812360888) (lf 129753983303844) (lf 129753983303844)) (node (lf 46734412161093) (lf 3391829) (lf 46734412161093) (lf 46734412161093)) (node (lf 581655) (lf 116561319460894) (lf 581655) (lf 581655))) (node (node (lf 1532059) (lf 15906726059) (lf 13422362688) (lf 1532059)) (node (lf 101167016476820) (lf 14020088513050675347548) (lf 101167016476820) (lf 101167016476820)) (node (lf 1663051) (lf 3449251) (lf 1663051) (lf 1663051)) (node (lf 8120901657) (lf 13825064984) (lf 8120901657) (lf 8120901657))))) (node (node (node (node (lf 1106053) (lf 16711885001) (lf 1376286) (lf 1106053)) (node (lf 1288046537603203086) (lf 130307497500845) (lf 16643981376) (lf 1288046537603203086)) (node (lf 1499191) (lf 139105000128748) (lf 1499191) (lf 1499191)) (node (lf 15772278987) (lf 3441021) (lf 15772278987) (lf 15772278987))) (node (node (lf 9597689991) (lf 2105561) (lf 13423149128) (lf 9597689991)) (node (lf 15369347237) (lf 13577312605488510795824) (lf 138552693194836) (lf 15369347237)) (node (lf 136901614297257) (lf 3359007) (lf 136901614297257) (lf 136901614297257)) (node (lf 936862535504150670) (lf 1597486) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 9597698182) (lf 7047258149) (lf 12214255662) (lf 9597698182)) (node (lf 1400875) (lf 974903) (lf 1400875) (lf 1400875)) (node (lf 1564854) (lf 3408193) (lf 1564854) (lf 1564854)) (node (lf 1728659) (lf 16912769148) (lf 1728659) (lf 1728659))) (node (node (lf 12282159251) (lf 1908841) (lf 12214730806) (lf 12282159251)) (node (lf 167133284016174) (lf 2056315) (lf 167133284016174) (lf 167133284016174)) (node (lf 1630279) (lf 3391835) (lf 1630279) (lf 1630279)) (node (lf 2023641) (lf 116561319690324) (lf 2023641) (lf 2023641)))) (node (node (node (lf 1335435) (lf 614427) (lf 12482723870) (lf 1335435)) (node (lf 319523) (lf 1957999) (lf 136352864600136) (lf 319523)) (node (lf 135802505339063) (lf 25636585582) (lf 135802505339063) (lf 135802505339063)) (node (lf 114362968260804) (lf 3408255) (lf 114362968260804) (lf 114362968260804))) (node (node (lf 1188989884648439812) (lf 942181) (lf 16644374648) (lf 1188989884648439812)) (node (lf 127005875314855) (lf 2007157) (lf 7516438552) (lf 127005875314855)) (node (lf 11585104750433446215706) (lf 3490079) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1712209) (lf 524323) (lf 1712209) (lf 1712209))) (node (node (lf 3422724115) (lf 16443613413) (lf 13690830894) (lf 3422724115)) (node (lf 129205167038635) (lf 16577880247) (lf 129205167038635) (lf 129205167038635)) (node (lf 175926222979120) (lf 3547567) (lf 175926222979120) (lf 175926222979120)) (node (lf 102762974726248130400632852) (lf 109964249595928) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 10330573028832560988180) (lf 136904835915945) (lf 109963645616186) (lf 10330573028832560988180)) (node (lf 11289920815357227327522) (lf 16980599027) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15503843527) (lf 3375473) (lf 15503843527) (lf 15503843527)) (node (lf 1630359) (lf 1409048) (lf 1630359) (lf 1630359)))) (node (node (node (lf 1409359877) (lf 2056403) (lf 917534) (lf 1409359877)) (node (lf 1368227) (lf 7449731119) (lf 136353133035596) (lf 1368227)) (node (lf 9076626847213796245654) (lf 3195139) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12322920481182758551566) (lf 3539327) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 5033517067) (lf 1876163) (lf 12483657786) (lf 5033517067)) (node (lf 97318121824393) (lf 16712114405) (lf 109958679560222) (lf 97318121824393)) (node (lf 855786745484361882) (lf 3195179) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 114912858317001) (lf 13691805772) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 46730922074117) (lf 7047274535) (lf 16643981358) (lf 46730922074117)) (node (lf 130303739125925) (lf 13872496543863466164312) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630403) (lf 3211601) (lf 1630403) (lf 1630403)) (node (lf 1098997070630109332) (lf 13086605342) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 3959676955) (lf 16040960235) (lf 12483166266) (lf 3959676955)) (node (lf 16308953267) (lf 16846250171) (lf 16308953267) (lf 16308953267)) (node (lf 8560262142083443769540) (lf 3375481) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 5973385241) (lf 524312) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 1006706695) (lf 6241820749) (lf 1376302) (lf 1006706695)) (node (lf 125905692598437) (lf 131407344877774) (lf 136353267253326) (lf 125905692598437)) (node (lf 66524279136281) (lf 3375385) (lf 66524279136281) (lf 66524279136281)) (node (lf 114912858267791) (lf 1597470) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 909820593553129611) (lf 1990891) (lf 14228488276) (lf 909820593553129611)) (node (lf 101716705222793) (lf 9298276040563618513108) (lf 101716705222793) (lf 101716705222793)) (node (lf 1126002723126591642) (lf 3506487) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 696403) (lf 917571) (lf 696403) (lf 696403))) (node (node (lf 1237015) (lf 15638257863) (lf 109963377180726) (lf 1237015)) (node (lf 61026184060971) (lf 9445854497302812229816) (lf 61026184060971) (lf 61026184060971)) (node (lf 117111747322053) (lf 3424597) (lf 117111747322053) (lf 117111747322053)) (node (lf 974871) (lf 13087146014) (lf 974871) (lf 974871))) (node (node (lf 12550627475) (lf 16040943787) (lf 13690830912) (lf 12550627475)) (node (lf 134152768077988) (lf 14020088513050675216444) (lf 134152768077988) (lf 134152768077988)) (node (lf 5302231115) (lf 3219847) (lf 5302231115) (lf 5302231115)) (node (lf 1777877) (lf 14227767320) (lf 1777877) (lf 1777877))))) (node (node (node (node (lf 1138821) (lf 761883) (lf 1409054) (lf 1138821)) (node (lf 157232243359766) (lf 139104127393965) (lf 16912449600) (lf 157232243359766)) (node (lf 11437512781245968695318) (lf 140754468897004) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 13893197963) (lf 3506557) (lf 13893197963) (lf 13893197963))) (node (node (lf 10134610055) (lf 2105553) (lf 13691584588) (lf 10134610055)) (node (lf 1368103) (lf 13577312605488242360368) (lf 16643981424) (lf 1368103)) (node (lf 16711622825) (lf 3408159) (lf 16711622825) (lf 16711622825)) (node (lf 1071971074416656526) (lf 12215148598) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 13825597578) (lf 15906709733) (lf 12482723886) (lf 13825597578)) (node (lf 10994736874783047434250) (lf 16712130803) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 35738222010417) (lf 3440961) (lf 35738222010417) (lf 35738222010417)) (node (lf 64327135043605) (lf 16913031292) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 12282159239) (lf 66528037642313) (lf 136351656640566) (lf 12282159239)) (node (lf 1450156) (lf 1024123) (lf 1450156) (lf 1450156)) (node (lf 5302198343) (lf 3318163) (lf 5302198343) (lf 5302198343)) (node (lf 1777815) (lf 136352529055856) (lf 1777815) (lf 1777815)))) (node (node (node (lf 1597579) (lf 1007643) (lf 524318) (lf 1597579)) (node (lf 352291) (lf 7584211023) (lf 138551887888456) (lf 352291)) (node (lf 105015642742935) (lf 25636552814) (lf 105015642742935) (lf 105015642742935)) (node (lf 129756332400842) (lf 3441023) (lf 129756332400842) (lf 129756332400842))) (node (node (lf 92368171745412) (lf 1892581) (lf 16912810108) (lf 92368171745412)) (node (lf 127005875298439) (lf 68727597867093) (lf 109955994992670) (lf 127005875298439)) (node (lf 105015911276715) (lf 3522847) (lf 105015911276715) (lf 105015911276715)) (node (lf 62127843434573) (lf 1335360) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 7748434236364146507923) (lf 15906676933) (lf 13825065006) (lf 7748434236364146507923)) (node (lf 129205167022219) (lf 16577781943) (lf 129205167022219) (lf 129205167022219)) (node (lf 1441187618913452080) (lf 3424585) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 102762974708232082422267924) (lf 116561319460888) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 10330573028832560988168) (lf 136904835899561) (lf 112162668904506) (lf 10330573028832560988168)) (node (lf 11289920815357025861650) (lf 16980599019) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 13893165191) (lf 3457393) (lf 13893165191) (lf 13893165191)) (node (lf 1108004269683425430) (lf 376856) (lf 1108004269683425430) (lf 1108004269683425430)))) (node (node (node (lf 13221568645) (lf 2056395) (lf 16643981342) (lf 13221568645)) (node (lf 1400995) (lf 16040935654) (lf 138552156323916) (lf 1400995)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577)) (node (lf 12322920481182758518798) (lf 1335320) (lf 12322920481182758518798) (lf 12322920481182758518798))) (node (node (lf 10403045515) (lf 1925351) (lf 1409088) (lf 10403045515)) (node (lf 128104984289447) (lf 16712114389) (lf 1135017065582231582) (lf 128104984289447)) (node (lf 1126004372998078634) (lf 3211569) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14027448525) (lf 13826023502) (lf 14027448525) (lf 14027448525))) (node (node (lf 1220755) (lf 6912794663) (lf 16912449582) (lf 1220755)) (node (lf 96768634470564) (lf 13872496543863466033208) (lf 96768634470564) (lf 96768634470564)) (node (lf 1663171) (lf 3244369) (lf 1663171) (lf 1663171)) (node (lf 729111) (lf 107214866432030) (lf 729111) (lf 729111))) (node (node (lf 1269907) (lf 16846266603) (lf 136351925076026) (lf 1269907)) (node (lf 16308986035) (lf 1135045111048913082) (lf 16308986035) (lf 16308986035)) (node (lf 7969930299079227113608) (lf 3408249) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8120901705) (lf 13422362648) (lf 8120901705) (lf 8120901705)))) (node (node (node (lf 2617319431) (lf 8389369941) (lf 12215189558) (lf 2617319431)) (node (lf 11342749829) (lf 62129856946281) (lf 138552290541646) (lf 11342749829)) (node (lf 66524816023577) (lf 3408153) (lf 66524816023577) (lf 66524816023577)) (node (lf 131405666967695) (lf 1409187) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 1171471) (lf 1925315) (lf 1409136) (lf 1171471)) (node (lf 128105521225897) (lf 2023543) (lf 128105521225897) (lf 128105521225897)) (node (lf 68723839311931) (lf 3391803) (lf 68723839311931) (lf 68723839311931)) (node (lf 1745107) (lf 1597552) (lf 1745107) (lf 1745107))) (node (node (lf 2080579607) (lf 15638257831) (lf 112162400469046) (lf 2080579607)) (node (lf 26941189316623) (lf 9187586568371679461560) (lf 26941189316623) (lf 26941189316623)) (node (lf 125907840344261) (lf 3490133) (lf 125907840344261) (lf 125907840344261)) (node (lf 12618104419557378146326) (lf 136352529055774) (lf 12618104419557378146326) (lf 12618104419557378146326))) (node (node (lf 12550627467) (lf 1941613) (lf 13825065024) (lf 12550627467)) (node (lf 134152768077972) (lf 14020088513050138345532) (lf 134152768077972) (lf 134152768077972)) (node (lf 13893214411) (lf 3375485) (lf 13893214411) (lf 13893214411)) (node (lf 16711885013) (lf 917528) (lf 16711885013) (lf 16711885013))))) (node (node (node (node (lf 1138823) (lf 679963) (lf 376862) (lf 1138823)) (node (lf 157232243359758) (lf 1135037413930598604) (lf 116561655005256) (lf 157232243359758)) (node (lf 11437512781245968597014) (lf 210014909153390) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1679437) (lf 3359103) (lf 1679437) (lf 1679437))) (node (node (lf 11208351879) (lf 17181638864) (lf 14228455508) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 7852679219) (lf 16912449648) (lf 10847144907794593103878)) (node (lf 136351858475176) (lf 3440927) (lf 136351858475176) (lf 136351858475176)) (node (lf 1071971074416623758) (lf 12483584058) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 13825597574) (lf 16443580645) (lf 524334) (lf 13825597574)) (node (lf 10994736881380117200906) (lf 16712130791) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 175926223011896) (lf 3506497) (lf 175926223011896) (lf 175926223011896)) (node (lf 102762974726248130400632900) (lf 13086474264) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 100065692762246) (lf 13282196222757368004680) (lf 138550679928886) (lf 100065692762246)) (node (lf 1450152) (lf 8389615675) (lf 1450152) (lf 1450152)) (node (lf 5302181895) (lf 3514795) (lf 5302181895) (lf 5302181895)) (node (lf 1728711) (lf 245784) (lf 1728711) (lf 1728711)))) (node (node (node (lf 1597587) (lf 12765696388744587329562) (lf 13422362654) (lf 1597587)) (node (lf 417827) (lf 7584210991) (lf 116561923440716) (lf 417827)) (node (lf 135802505322663) (lf 17249050873) (lf 135802505322663) (lf 135802505322663)) (node (lf 129756332400836) (lf 3473791) (lf 129756332400836) (lf 129756332400836))) (node (node (lf 109960357789828) (lf 1925349) (lf 1409070) (lf 109960357789828)) (node (lf 1035920284480454790) (lf 16712114419) (lf 900819985864507422) (lf 1035920284480454790)) (node (lf 138001528610995) (lf 3211559) (lf 138001528610995) (lf 138001528610995)) (node (lf 62127843418185) (lf 548928) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 1220629) (lf 15906676901) (lf 14227767342) (lf 1220629)) (node (lf 1053936882281627786) (lf 1117028513516142774) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 581699) (lf 3457359) (lf 581699) (lf 581699)) (node (lf 134704470204565) (lf 13087146008) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1269787) (lf 136904835670185) (lf 113262180548666) (lf 1269787)) (node (lf 12550856883) (lf 16980598971) (lf 12550856883) (lf 12550856883)) (node (lf 1646665) (lf 3482023) (lf 1646665) (lf 1646665)) (node (lf 5973385289) (lf 12214255640) (lf 5973385289) (lf 5973385289)))) (node (node (node (lf 11074183301) (lf 2056347) (lf 16912449566) (lf 11074183301)) (node (lf 1466531) (lf 16040935630) (lf 116562057658446) (lf 1466531)) (node (lf 35737953558553) (lf 3547567) (lf 35737953558553) (lf 35737953558553)) (node (lf 12322920480632667160590) (lf 1597464) (lf 12322920480632667160590) (lf 12322920480632667160590))) (node (node (lf 11476787339) (lf 1990887) (lf 13691617356) (lf 11476787339)) (node (lf 97318121808009) (lf 16980549861) (lf 1071961174449176590) (lf 97318121808009)) (node (lf 1126004372998078618) (lf 3195187) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14027448521) (lf 917539) (lf 14027448521) (lf 14027448521))) (node (node (lf 1220741) (lf 16040927463) (lf 102266795671606) (lf 1220741)) (node (lf 129754184655018) (lf 13872496543862660726840) (lf 129754184655018) (lf 129754184655018)) (node (lf 1613893) (lf 3375445) (lf 1613893) (lf 1613893)) (node (lf 974919) (lf 13086752798) (lf 974919) (lf 974919))) (node (node (lf 1269899) (lf 15906726091) (lf 138550948364346) (lf 1269899)) (node (lf 16443023509) (lf 2072701) (lf 16443023509) (lf 16443023509)) (node (lf 8560262142083443769480) (lf 3424633) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 5973286937) (lf 13690830872) (lf 5973286937) (lf 5973286937)))) (node (node (node (lf 2617368583) (lf 8389369933) (lf 12483625018) (lf 2617368583)) (node (lf 15369314469) (lf 62129856946225) (lf 14227996756) (lf 15369314469)) (node (lf 12416639145) (lf 3424537) (lf 12416639145) (lf 12416639145)) (node (lf 131405532717199) (lf 1597612) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 43432789794827) (lf 1990851) (lf 16644407416) (lf 43432789794827)) (node (lf 8560081976655523119240) (lf 991351) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 173731159187514) (lf 3195197) (lf 173731159187514) (lf 173731159187514)) (node (lf 1728707) (lf 16644333688) (lf 1728707) (lf 1728707))) (node (node (lf 3691192343) (lf 16040911015) (lf 113261912113206) (lf 3691192343)) (node (lf 1450033) (lf 9445854497302006923448) (lf 1450033) (lf 1450033)) (node (lf 8412670170696942895236) (lf 3539285) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777875) (lf 138551552344094) (lf 1777875) (lf 1777875))) (node (node (lf 1269909) (lf 68727060930637) (lf 14227767360) (lf 1269909)) (node (lf 134152365310100) (lf 140754468946164) (lf 134152365310100) (lf 134152365310100)) (node (lf 15772262603) (lf 3391869) (lf 15772262603) (lf 15772262603)) (node (lf 1777865) (lf 16643981336) (lf 1777865) (lf 1777865))))))
set_option maxRecDepth 524288 in
private def p10742 : Prog := (q (q (ReplayFast.packedGroup 6 0x202143c1f10a1508ee011802c8463156c118823b050d156e12582ba86970c9c1a5407580ba0aa2026c0750099006612680188a23038422a40d38606034c07d40e381c20afc14780e285230a440bd40058a220522001c003000a010a289c1ff036e13821c3c04509ca144a0b0c05f00d6058418d820d09ca138a1b4c2bf02960da41a0820d070d144e289820d0a39130e02e84ef098609ca2acc04509ca021c106851280ef054c0df81ec807701dc0c2803a8aaf06ec10d820e8a070a34186850302f509ee09e82bf04360ab413d455583f6154e02c84f48aa30a340d682a28a9f086c2a0450780c2141a2a6c2c306ed0d160fc83448327069c0d2816d0325152e0a88059015d1526158830485eb0bd410c41a9852a06a22a3c073099915160ed808486030bbc180453182aa06fc03c82ef043113c608e84f0866f026407d433584d614c213cc041010d09c6196808b87260c2a00ec08b0039038e0a583370619036e0778142815b02b408940d185020902067c27901a2033a046c27101b6038c19a808c8a870a4c185428985d2139a127c26d05b9034e13c824f01a60a22183c2bf060d00d601a8042856f027c15b80fa8a0b06d411344f183f201aa183c2d50a0a0c1a0c9c185002105ee0bd8192897709f417e416180c213c425d40198032058212dc25b04b207b205fc02904c602fa2a0c15903910e161728385061113e616184f907190cd61978334802b00540b9453f851e14e428e453d89be0c9200ac01502c114ee0aa82188a7304d4186453784c60a9219dc33b067213641a5c38d06950e0e1c182f88a6b018427d82c303ba0e32299c169034114c613682408a5f055c0e4452d842a0c0a1aec35d05f109862818306815702ac16682608a57008c0174529871a017c0ee436785560d9a293c1db05a905fe0bf82408a4b0b2c07981c0857307ec15c4063857e0c1a026c0630099141e28384e28a4709f4151452185d2144e15f8308868b046c1a241818302062a19fc065067d141e1c884bf89b2022225ec201061e089a1c0c04f01010dee02c82ba81e30afc1728308809b03c4026419582fa06820b2c16503290c760f982ad043a072c18e84d103b6141a1bcc2ab03a104de177813686ef0a3c186436385ca139a189c01300a200ac189831886c305a40b9433f80c60042076c0730a2503ae04780ea818b023c07640a78116029a046c08d0189031e04680c6839b06ec0e641cb8376072a0e3c1bb038d0c4e1bd831286430dec19f41dd86f2077215ac37906ed083e1c08363041d07761b081dc85530afc14cc2e900e612fa0e8c2c10979033e04a80ce8387048c190415f82a2057a0e0c1c1055101360e1804c815f06f40e84093812602ba0fec1ff0531074e0fe81bd00b20ad40e9451f82fa06321c2c50505a90ae60de805905710d761ae83848a270174289418982fa06d40c4451d80ba021228dc33702950bb61a0814885d70bb41758240842f085c181434d86f20d321c4c2d706e60e1e1c48387061113ce16482b109e50d9617484e2868b0b0416b41c9837607220a6c34502990c5604880fa82e305640b8400180020d9418a451980ba01aa1b3c1bb009e072a1aec36706b9145e17782b105fd0dbe15f828f054a0c34272836a868b01ac18f834486db0dbc1b645158682052a289c2e7057e12fa288c4df0685143e0be82188a1b0834184429d843a0b9415f81bb03e20ab414e44bf897e0212285c1bb055a072a15cc2b903a50da60428369029506760ce800686b30cdc0a4429d83960d641ae838106ce0dd41c5838505a60c1c14e82f8867b0e0419e4509837605640e3450786ea0b52282c4e506e50c8e1c48323070e0d2e25d820d09c50d261a583488a070e3c1a7c36f069d14060fa826505ad13fe0e0821889fb0b2416d44fb85ca138a1bfc2e506fe12ea196c34b065913e6082833986f20ce218fc379063d0b1616382c50481137617484dd06ff04d4271437186e202121a3c38106fe0bf219bc337070d0cae1958347029113de03c808089eb06f40e944dd80c21372279c12105b513c6261806a89df017426e44ed855e0acc12044eb81c2052a099c0ef026513a6173813d05f5139e147830a863b07cc0dd831c868f0d9c1a344db89b60d62272c389070d138e161830889c305a40bb44df87020dfa26ec07301090d6e1bc835a84f70b9413d830906fe136e1c0838a863b072c035835907020c72266c4cd010913661b3832a86e3051c1b4c323066f0e241a0427b85ca0bea139c11d03f201b212ec27b052902d613980d8815f097405a80ae84bf097c14a43218592080c13782dc819f00dc06742e184b2090216cc2d903c60b8203ec37106d101ee03e807b00210c5e11d829486270c4c0004277862e0c820b0c15102c102be01380ae84eb0a1c13a827704310cce1398294865f0dec1994253865e011e1bd8336808b0e241914007808a001c023401d803a094c05340a18142015c08041df83be00d401c821889af06d40be81a289ab04ec269c2f305e20902268c38106b1133e0488093018113360ed8308899705a40be81b3034513260db84c782d2069a262c169036e068a14cc1b9044d0a5e1778302846b0a6411a829689870c8c1c4831a898301cc1748087097f0c2409ac32b06ce0e42099c135042e04ca25ec1f902360b5225dc0610109) (q (ReplayFast.packedGroup 6 0x2bc0fa83db07ca14841c884d909de0f3a0fac0af076a07d41ee82bd0722136427783d083eb0e6c1d881fb03ea09941cb811d0ac107ee290839109b213bc1e541bf83f6152a057c3b1072e06fc10582f702520ed417a806f0402054417e830907b201fc057430982da0a340e983e285fb08741cd82fd0779082e105839a857b0ba4146830a84170804277832d07260ba415e800f04160f1215ec2bd06110d2e03c834680ef0b2403b42fd827a0dc4175807306fa05b414f82fc80ef080403b41ed842607b2160c0e10691007620283850882007421e40638582018426e8062803b0e242188435058201841f584dd0696038c00e4389887e10c4187851709ba10ca1c2c3eb085e10d41c280e308790e162208249087d038e08e80e286d3013c198433b80c20cec08343618646045c28a435981c210ba1a4c3590615019e29980390ac5003e004800f00ce01da193c02909850bfe1c5832505d2151a176c30d0a290bae1b8813d05d90b6e0f882ad057e0e1216cc2850601034e08e80d309e105de13781768407017408e836882ef080c0bb4299851e0a642754149827a052214bc0e108a50986206803f08f505961428296802711fc13084a302ca104426e84610026123c01f8249094109860b2841105ce0fec277832d07260b64227416588e2098425182e50822113c16c838b071e0e441c984df069e0db426c8349093e0384147816509d60fec21d8115022e017428e8461084e0c6410280ef066e125c15582f904fa09fc28f848e82cb06ac151827f091e06e40da8487092e01040b242d989ce127a130c26109420b56187851684c3127c130844e85330c341a0426181c604741fd4259836a0d0a0a4c0e10291004e009843a84930804105c30f09e5020e17f82d905b60964175401385ee127c12484a108fe0fec208820b064e0174154811d010607e41c383410636004a124c30f050a1522105c49f08fe0ad415f8427023a07e416a82ab01c60c7c208805d06620a64027801d08e2012c23041db8566091416c415f8492057a05dc2c30abd00b605d802c82db0b9418581350a3903761568252814f06840d2816d0085007e00f80dd014d041e161810683b306cc1b040878112021c0ec81db04160834130819686e707bc2a7437180e6139402282e909990dbe146830c86a30a140c64321806e009a186c04509ca0c2c186820d0a890b1e17882f3066a134c16382dc85fb0b9417e43198a860e4402084be84e705ac0d1413f801200340a98043034500ae02e80888037015c040401380ba047428c82730112051c009801b005604fc1908318869b047c04c80f8868f06fc29d434382fa0692181c2850605073e0c7818d039e14b2198c05d09e105c60b883f88657013c27b415b82fa06cc0ad4217850a085c040404d80aa0132189c17d03660bec0c6828b0a450bee0be81b30a650b5e12084d309fd056e0ad818a85a705ac0f64083857e0e1c04142b7857e0e2214ec03d09ad0a461c682b505a505e607884db02f10a1e251848d02b2125213dc53d09d10936064813a83a300fc1fb41ad81de03e4072809901cd009e0138042810b0cac042417b87da03841fe4179843a0a1a002c13d05ce001417d416780f20862069c1d50a4d00fe0b3803f01a60fe415f83fd035a140c0b8c04107d9034e0bd803f07fa05c41f882ef00f2061c15f817907f607c413d83f503a20dcc126811502320fbc1f480ef056e04ec00a80d304c60aac169424d82d206dc0ff83fb03e20b5416b82ab04c6093414b41d1857e13942ac81d1061909ee13281af07da03841b74179857205ea0b8c073057e0ba4290838b071a0d3414c84c103aa076401e82b907f6155c0bc84c507ea09940d7817082f700fc2008167007e05ec1fd821f04f603c41f8838b00f213441c08286849b00541268172841f03bc19b417b843e059c01f80f10716137c2aa855b055613a41f84167807e0fca08dc0290235049e0fd84f4823707fc0b481b702e9031604c8126809703bc1a3403f809600fc035c07900ba0e1c18d80c480c700741a5403f82f6012c0fc8481007e045408d806300d60bbc15f8079030e108422c835101de0ad415b813b088e034c14782ab061a0b4c1c78263069e0054148847c80d701e423f83810539018e01f811b022a0cc4025403f890205ec10782bf02de01740fc83af075611fc0dd8351063e0d0c0ee806b00da11f40b38313035a00fc0314351871a0ddc223433180b2116407780f9066210821a3c11f01f9083e2aa82ab041d05ee02580790a1611fc040804f02f611e214ec29d090905ee10d81f90a820e1c1ab404b809601d4239811d01c61112041c3730a01018e146817b06a20d3c196838f010608340314015836e05a40ff80150a250d16126824502e50d0e0fc82b5063e0b5c03682630052144a153c511094d094e08e820f83f20afc28641d1807a0a2c2644105841e0c92025c05d055211a200ec11d056a0c7c19c834503a213c41398105020e0a9c025801c818b0e04278401d818a094c00e4139828e0dc41a1820d068d036e09d80db02710cc604c8434800300041984291835a010414842f5847e08f40aa82f4835308e40a9823d02aa06a22b1c02300850dbe1b783ec8ac30afc17483888abf0cec082450d85aa0dcc02284e50a1a14722aec2bf06ed156e03c850b80b2) (ReplayFast.packedGroup 6 0x120407284a703a6004c019841281cb104c26e824908c5020e0728481094a104c1fe803f04a601d424882ab010611ca072c4a7090212941fe841301bb0374078801280a303bc07d40098012014205ac0090169002e004800a812b002404a405b8012016a049c009012502f600480bc81b3002416340d780120b5a058c009067d01ee004807a815f0024269409d80121352008c0090021020e0b2801c80e3002418281db0402020a029c0d70039007e06c801d886a007c21f83eb080a0174029842f087a06ac00e82e500620a3c070831906d610e415181b5027d014e21e8359080a10f41cf839d00ba080400e82e505d600b4219843100f20b2420c812303a60134077800700260194217821d03e600c41b1831906ae0e4421c80b109b202740448011007a06140578135034501460d281a7030607a40b584ed0015008626582fb007a0a2c138802a803f0fac08e801d05b6049a000c2e503e606ec08b833b020a05841bf850700420954028805300e2000400f408d827a03aa019c2e5043a06ec03982ff05d604f4072816d067a00cc0464141870e0c6c198413582d61352005c125001504be2a18135010d049e097801281e303c4129838d05560c7c1b48126825f10141f584350aaa0aac129412d84fe0d7401240e581ca13ba094c2bf055a0a4407840ff863a004a057c1a3034a05ac12e409783e6072a030c06109f213ea004c009015d024604b80910161031604b8314815b03fc06280fc812b0254056400b80160cd416e4113843a12ea087c2af0a490236174812a806700cc046410d84c2120a085c28908a503ae02e80ea821300f40154105858614a427d40e781ce0f9a07cc41b051e10a2055c0ab03c2141207ac2e5069103ae039808481cf07441ff40e580e60412068c279052614e2067c363088d032e20380e10825031e07780b28153038c20340498092120a007c00f0325001e159800680170bc4005406580ca02a408940c185ca01f420340bd8a1e0bcc26982c505a502ee164812105b902e608f820e816302c407d40ad819603241208011059a02b205bc1ab0a6d02d602d818f031a05740bf40b381320cdc058c36701f102ae0da8194814f079c26b409b89ca153422a409380ca0cfc03d824c80ff0a3c17282c080fb0a3c160405b85060342024c2970949011e0da851e80870384221403984fe0a8201ac215031500c6147830c805b138c08b851a804f0bbc09d400f82a605540d0800e804b086c0534023846a00bc00a4019846e0c5a006c429084a09fc216400b81ea0702003c125049d000e006800b000e064406f803d004a05bc0b48003030e05f40ad81b305f60a2c07380e5004e05dc0a08143044613dc16881750386048c05d8563016602dc0948079020607640c6804f055600c405a80ef02ae09f406d825102260b8c02d8013004600b4150831303620d541a9807d04ce08a41158243003100b6185838b0722134426c81cd011207cc255402386d613941854019808e0cbc07580c70971000e003802502d200340058003036e144c11181730126008c016823b016e067c01a814109ee01fc1a28019037a06fa013c0e506a20c42012c143028201e4012800d01ce0c4408f82ef01710096001852b001a088c005817501ca039c09184cf05ba009c0868024804f039c0728079004e02e2017c22d045e0a52013c009000e04c409781ed022605ac058802709a5009604c80c0801b050c0068007004a06640a08039037a059a006c0e7028200bc048800b004a0674003819b01560024269809b01c90026004800d008500be00380250336002c01780bd00920304086810f03d902f61108024805f00940018007004606dc01740b981ce039406d8099019e01fa053c1ef0a110126084810b03d900e60128221000e06d40a080e501ce050c00580ef0132047c19b804900fe00e4118407f81ca0364190807e812714cc27081850ac501fe07380e50016036405d80c0807305d416f402784960362012c0070282050c012822703c2078c0f280ef0226009c01c81df03420bcc12f4037806e010a024c07905de0c04067813a804b050c08f80e6801705040d6807f01ce02f407280930286002c04a8037026204b40658043068e009408981a902a1002e0f881ad000e07d403f800b0426036a005c0e70172039406c8245043206fc0da81b90092029c0b5800b09a507d603f821501b506a605e81a883e3039c05c80e504ae02d614a825d016906b607380bd028206b40a141bf843209d41778140837306d40d041a9848e0cda0bac2c90285054616582e0827f007421e827f086d02ee01b85628093055402440af8352003a03bc0610175012609f800f876201dc024803f00ee02bc1a582e300920b440ba81bf076a08fc11c839f03720b3c00783b3044205440aa818a837308fc168823305760f1407781b903e2017406e831907c107c616d83cc8373045408e8337079105d629880af815e0ea203bc0af07aa01dc29883de80ef06fc02483d7015e0f541da83d9055a07c41a582e300ee06e41834077823a0f1a024c39b0782012403b805b015e0ed41d48531078a0b9418c83a280930e8c1da8041001208e40068049076a08f414d814302e906e614983d282eb0a4c25b40af815e07d41d8839b02a2054c01f81ff076606e40ba8327072d02be05783c083eb))) (q (ReplayFast.packedGroup 6 0x3140648225001e0d5c1b5801f00560034030826f04d2107c02680ef012a0042006c0270402001405d82630016000c01780b9083603e400680e1054100be236841f00820dca015c121014609b4028841e803f048406280a10176007c0ab815f039209a402780b501e603f200fc035031e06040c5810f00b602c4108825a8037074c013400f809a0114186836f006200ac145803d001e1132002c0270036001c172802303a6004c0f9821d0556000c0028445081603ec018846f06ae0df417c81c704fa09fc0ab818908d90016013800703a6004c10e82ab0016008c002802f0195006e013802303a6004c0f98007043a0484001801b073202441d0803106ad006e0778079043a0acc02682ab09ee006c02780f7012a025c09d801f06b60b8c13e8382805f09ec27740278046002c00c800301c6101c00580dd000d009600980158206074c02c801906f202b2004c04f00b203fa003c0090032001c092842c800f001c00c8009890a115400180e30045001e22a800708ee129c144839109b2008c2778416800f10b40038467094e008c04d8485022e0d042758454800f01e425383c3090a0b240778065082e11541538031051e0d5c1b5803904021274003801504c609ac152809d04ba06ac01b8008802b115420b8039093a080401181d300f202ec155802701b600dc00a80a70a1d00560098495002a00940304027802607cc02e83c305c60854057830b02d60e4426c851d0112081401e81c7098a135c143401d8026008c00c80550819006620a80030032126c146803908a5006601184830032119402483608033015c241828b00e211d403c83bf009200bc00c82ed022a10ac00e80b900360134077837b05de024c013405780e211d40118483000601ac249804908a60d84018846506ae10ac00e80590026086c0f9805680e3008c00184ef065a0e4c0854041809e0102035c0f1062202aa020c099023e040201cc0fb041a010407d827901a2082419481d700710186244847900c2038422440618892008c030806b08f2074c16a848900e21234172802d08b501c6246836307161344211801303e6087402b406180c212c425982e9095201ac23c802d095e12b403e813d049212d2030c46b08f20bac03583710682052c08a848d05620314030406b87ea103c035848b00ea11aa035c3f508f2103c035848a80bf0ac4092806080970494041402189f6045c02f84f8802f005c1998342802f05f4139401180f20272005c0bd002202f402584810402002c01084588017120400b847b04fe087c172840d00160aac17c808b06f9012e23e80b70095005e00b847d010e012a00bc481036a008c05e84bd090a01c420680170a3901c605e840d0902008c02e8071007a005c044407180e611a4037820105ee012c23e83ad011d0086011840d05ca0dfc2838207007a01c401084d708f2058c0fb853480e310341bf820506460df41ab831b09ba11a4011805d05ca11ec13f82f90556154c00981f300e20cac0e44071802607cc0ab81c50166046c034404b890a0b9420680fb088d005e1968393019d002e21080bd0016004605b84848017002c0638468801702f409082c9075a03bc025806500220eb402580bd0242014400b82c901de019403d809f0402002c03880cd01b5031e0118447081a13bc196839306c6120205ec087090a008c241840d09020c4408681fd01da11e4234826503f204a405e4087810e031a064c20109f9021e05b8483057e008c0f981bb081a021c02e847b0902111c29f8377041a0e341c8831903ba136423e8163053a022205bc2d508d2103426e824908b1022e0188446810f103401f848280ef008c08b841c80cf008c02e805f081100e61a78196804701dc20083ed05ca0fcc001817b051e0d8c1c5838f09be0db404383f7043e00e413f826305460be42a881ab035e0aac1fc83f50aaa008c2898067098d021e1f980770802021c09e83f100f2000c1f683630716134417283950102142c027801307ce08740bc80fb07fe0fe40da817d0116062c0ea852e810f01dc20083f3000605ec1f6828f01e901de1f9808707de0f9c0a184dd07e201e409b80e900ee046416a83fe810f021c16483f307da000c0bd828f07ce0c34176836b022a080418784bd016e0b7a043c3ed07fe000c147855d07ce0e4426c80e701e20fe40b88086818f0ae400940bd8ab6004a045c51f01aa03240be8079017a035c01e816b01120654196828b011502f6100808f89ae011c0f581e7019202f2038c0c501b10186187807080af047c063400183e6015c08b8061029e023c00040fb80820a4c097405786fe081c0824055823a0b6a008c05700aa004200ec0ef003902ce009847902b211ea04ac2c9024202cc0778131021e024e0498094816703bc0888133016602c2078c033008d00761a6801c816b02d400e40ad815a0072063c0c70039025604a801c80b7016c00e40b981720072049c093003903ae16c801c81cb085c00e40a18142007206ac2810039026604c801c81930a0c00e40a381460072059c0c90039020e059801c80770c0c00e4033850a0072001c08307fa00cc1dd83b9076e12040e982d50026129c172841300ba000423182c901de048402684f700ae10a4032845100220c6424c801d0132032406a8133000600ea000c2e5000200b2019c47307fa) (q (ReplayFast.packedGroup 4 0xadc05f806c800b0004002800784920062002c023000602a400540018046002c003800f0002002400c4001800a00042048067000e000c17281d3001a004c155821d00220114186836f01120a2c22f803d09920964030812d08b90046003821d001e008c1ab832b012d003e00280010812008c005800708ae13bc02283410006052422140018046002c00384fb00420e2c1c680e909a20ad400080150026007410e81f30096100a000c0230016001c27d838d056a00840748001004900360118555002600140058007001a003c00882e50036045403b814501320404027801f08ba110c1b180fb0722117c26c81b5008e042400b401f800e0b9400281f300ba09fc22180fb00620a3c22f831b06ae0dac150806906e6098c014851300c1006e00580050532110a008c00b00260004003400f8016001c000800508c5002608e800909ed0036009800303e60174005800d010a01bc00783810299003e002800b000e045c03f8442801b003402e8007043a002c0a3813906820a7c186400d8016001408b8042800b002c003802700460014173813d001a13bc0468073064a037c19e84df0256030c0e980130226014a006c0030016001c002813d01810016002800d081602e4201400d804e008c0038003000a080400d8013043a07cc09080bb0142) (ReplayFast.packedGroup 3 0xc00c800105aa0012001c001000a0bbc03c8023001607e400180eb0066020401d8225031e013c0e782ab02ae004c0e6835f09a209dc1ba80d28007000c011800b000e038c065803f0895001e10180a8800b0014011800b00020024003800d003200fc0a0825308da013c15580e4801b092400040078046017400082a9000d002601180050016000c00080090032003426e83a500be1072006c00b0006008c0028009003200041d3805f083d002602e80e30552018c22b40058046002c000839908160ba4002840900ce045c1b2802d071a037c15c831f0672100c009810700be02640f980a50032))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10742 : (runProg 5 (evenMask 217) (s10742,get4 s10742 0) p10742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h112 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u76 := (R u112 (R u80 (R u78 Z816 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z818 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z819 78) 80) 112)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10742 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u112 (R u107 Z2274 107) 112),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u1 Z18 1)⟩,⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z2770,(R (R (R (R Z4864 u8 8) u72 72) u96 96) u120 120),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z3208 u94 94) u110 110),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z1925 109),Z3875,(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨(R u1 Z104 1),(R u112 (R u80 Z2479 80) 112),(R (R (R (R Z4789 u8 8) u20 20) u72 72) u96 96),(R u1 Z104 1)⟩,⟨(R u90 Z926 90),(R Z2862 u64 64),(R (R Z4891 u8 8) u72 72),(R u90 Z926 90)⟩,⟨(R u90 Z1443 90),Z3439,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R Z2043 u111 111),(R (R (R Z3994 u8 8) u72 72) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z320,(R u113 Z2521 113),(R (R (R Z4811 u8 8) u22 22) u72 72),Z320⟩,⟨Z1039,(R u43 Z3009 43),Z1039,Z1039⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),Z3614,(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z4040 u8 8) u72 72),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z2626,(R (R Z4843 u8 8) u72 72),(R u43 Z531 43)⟩,⟨Z1210,Z3104,Z1210,Z1210⟩,⟨Z1782,Z3719,Z1782,Z1782⟩,⟨(R u107 Z2228 107),(R Z4400 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z2309 45),(R (R (R Z4772 u8 8) u72 72) u79 79),(R u65 Z27 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R Z2783 u120 120),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1392,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64),Z1392,Z1392⟩,⟨(R Z1990 u110 110),Z3881,(R Z1990 u110 110),(R Z1990 u110 110)⟩⟩,⟨⟨Z141,(R u49 Z2491 49),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u120 120),Z141⟩,⟨Z970,Z2942,(R (R Z4928 u76 76) u79 79),Z970⟩,⟨Z1466,Z3464,Z1466,Z1466⟩,⟨(R Z2048 u111 111),(R (R Z4008 u8 8) u72 72),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u113 Z2551 113),(R (R (R Z4817 u8 8) u72 72) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1076,(R u107 Z3035 107),Z1076,Z1076⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z3619,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨Z2177,(R (R Z4060 u20 20) u76 76),Z2177,Z2177⟩⟩,⟨⟨(R Z587 u16 16),Z2662,(R (R (R Z4849 u8 8) u72 72) u96 96),(R Z587 u16 16)⟩,⟨Z1254,(R u63 (R u45 Z3121 45) 63),Z1254,Z1254⟩,⟨(R u107 Z1815 107),Z3795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u107 Z2238 107),(R (R (R (R Z4735 u8 8) u20 20) u72 72) u76 76),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z2322 109),(R (R (R Z4778 u8 8) u72 72) u79 79),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2797,(R (R (R Z4879 u8 8) u72 72) u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1409,(R (R (R Z3312 u96 96) u120 120) u127 127),Z1409,Z1409⟩,⟨Z1996,Z3885,Z1996,Z1996⟩⟩,⟨⟨Z194,(R u113 Z2508 113),(R (R (R Z4801 u8 8) u22 22) u72 72),Z194⟩,⟨Z1016,(R u90 Z2985 90),(R Z5259 u79 79),Z1016⟩,⟨Z1507,Z3505,Z1507,Z1507⟩,⟨(R (R Z2071 u8 8) u48 48),(R (R (R Z4012 u8 8) u72 72) u96 96),(R (R Z2071 u8 8) u48 48),(R (R Z2071 u8 8) u48 48)⟩⟩,⟨⟨Z463,Z2575,(R (R (R (R Z4822 u8 8) u72 72) u87 87) u120 120),Z463⟩,⟨Z1125,Z3052,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3688,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2203 u110 110),(R Z4112 u76 76),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u45 Z633 45),(R u49 Z2694 49),(R (R Z4853 u8 8) u72 72),(R u45 Z633 45)⟩,⟨(R u90 Z1283 90),(R u109 Z3150 109),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1858,Z3854,Z1858,Z1858⟩,⟨(R u43 Z2245 43),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R (R Z4784 u8 8) u20 20) u22 22) u72 72),(R u65 Z70 65)⟩,⟨(R u90 Z920 90),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u90 Z920 90)⟩,⟨Z1420,Z3352,Z1420,Z1420⟩,⟨Z2026,(R (R (R Z3982 u8 8) u72 72) u79 79),Z2026,Z2026⟩⟩,⟨⟨(R u65 Z233 65),(R u113 Z2513 113),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u65 Z233 65)⟩,⟨Z1028,(R u90 Z2991 90),Z7412,Z1028⟩,⟨(R Z1516 u94 94),Z3575,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 Z2086 112),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u112 Z2086 112),(R u112 Z2086 112)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u113 Z2603 113),(R (R (R Z4839 u8 8) u72 72) u96 96),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1146 u70 70) u94 94),Z3100,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1742,Z3708,Z1742,Z1742⟩,⟨(R u43 Z2223 43),(R Z4232 u79 79),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R u113 Z2714 113),(R (R (R Z4859 u8 8) u72 72) u96 96),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z3179 u64 64),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z1890,Z3861,Z1890,Z1890⟩,⟨(R u43 Z2252 43),(R (R (R Z4744 u8 8) u72 72) u76 76),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z2276 107),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u79 79),(R u65 Z19 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z2779,(R (R (R Z4865 u8 8) u72 72) u96 96),(R (R Z746 u16 16) u47 47)⟩,⟨Z1360,(R (R Z3209 u94 94) u110 110),Z1360,Z1360⟩,⟨(R u109 Z1930 109),Z3876,(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨(R u65 Z115 65),(R u112 (R u80 Z2480 80) 112),(R (R (R Z4790 u8 8) u20 20) u72 72),(R u65 Z115 65)⟩,⟨(R u90 Z927 90),(R Z2864 u64 64),(R (R Z4892 u8 8) u72 72),(R u90 Z927 90)⟩,⟨Z1448,Z3460,Z1448,Z1448⟩,⟨(R Z2044 u111 111),(R (R (R Z3996 u8 8) u72 72) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R u49 Z2526 49),(R (R (R Z4814 u8 8) u72 72) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1042,(R u63 (R u43 Z3018 43) 63),Z1042,Z1042⟩,⟨(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),Z3615,(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z4042 u8 8) u72 72),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u107 Z554 107),Z2628,(R (R (R Z4845 u8 8) u72 72) u120 120),(R u107 Z554 107)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u22 22),Z3105,(R (R (R Z1224 u8 8) u20 20) u22 22),(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,⟨Z1784,Z3735,Z1784,Z1784⟩,⟨(R u107 Z2229 107),(R Z4680 u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z2310 45),(R (R (R Z4773 u8 8) u72 72) u79 79),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2787,(R (R Z4873 u8 8) u72 72),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1393,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),Z1393,Z1393⟩,⟨(R (R Z1991 u70 70) u110 110),Z3882,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u49 Z2492 49),(R (R (R Z4796 u8 8) u20 20) u72 72),(R (R Z164 u8 8) u20 20)⟩,⟨Z971,Z2946,(R (R (R Z4933 u76 76) u79 79) u120 120),Z971⟩,⟨(R Z1490 u31 31),Z3465,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨Z2049,(R (R (R Z4009 u8 8) u72 72) u96 96),Z2049,Z2049⟩⟩,⟨⟨(R u1 Z414 1),(R u113 Z2553 113),(R (R (R Z4818 u8 8) u72 72) u87 87),(R u1 Z414 1)⟩,⟨Z1077,(R u107 Z3041 107),Z1077,Z1077⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z3620,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2178,(R Z4088 u76 76),Z2178,Z2178⟩⟩,⟨⟨(R Z588 u16 16),Z2663,(R (R Z4850 u8 8) u72 72),(R Z588 u16 16)⟩,⟨(R Z1276 u26 26),(R u109 Z3137 109),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z1827 107),Z3826,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z4736 u8 8) u22 22) u72 72) u76 76),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z2323 109),(R (R (R (R Z4780 u8 8) u72 72) u79 79) u120 120),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u63 Z2807 63),(R (R Z4880 u8 8) u72 72),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1410,Z3319,Z1410,Z1410⟩,⟨(R Z2020 u47 47),Z3886,(R Z2020 u47 47),(R Z2020 u47 47)⟩⟩,⟨⟨(R u1 Z213 1),(R u113 Z2509 113),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u1 Z213 1)⟩,⟨Z1021,(R u90 Z2987 90),(R (R Z5281 u79 79) u120 120),Z1021⟩,⟨(R Z1513 u94 94),Z3519,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2076,(R (R Z4020 u8 8) u72 72),Z2076,Z2076⟩⟩,⟨⟨Z474,(R u49 Z2579 49),(R (R (R Z4823 u8 8) u72 72) u87 87),Z474⟩,⟨Z1128,(R Z3073 u64 64),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3690,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2204 u110 110),(R (R Z4200 u79 79) u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u45 Z634 45),(R u113 Z2708 113),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u45 Z634 45)⟩,⟨(R u90 Z1284 90),(R u109 Z3151 109),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1884,Z3858,Z1884,Z1884⟩,⟨(R u43 Z2246 43),(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z2334 45),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u87 87),(R u1 Z89 1)⟩,⟨Z922,(R (R Z2839 u87 87) u127 127),(R (R Z4886 u8 8) u72 72),Z922⟩,⟨Z1423,Z3432,Z1423,Z1423⟩,⟨Z2029,(R (R (R Z3984 u8 8) u72 72) u79 79),Z2029,Z2029⟩⟩,⟨⟨(R Z244 u70 70),(R u113 Z2515 113),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z244 u70 70)⟩,⟨Z1032,Z2993,Z1032,Z1032⟩,⟨(R Z1517 u94 94),Z3578,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z512,(R u113 Z2604 113),(R (R Z4840 u8 8) u72 72),Z512⟩,⟨Z1152,Z3101,Z1152,Z1152⟩,⟨Z1768,Z3710,Z1768,Z1768⟩,⟨(R u43 Z2224 43),(R (R Z4240 u79 79) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u109 Z663 109),(R u113 Z2720 113),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u109 Z663 109)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z3181 u64 64),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z1892 45),Z3868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z2301 45),(R (R (R (R Z4769 u8 8) u22 22) u72 72) u79 79),(R u65 Z20 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2780,(R (R (R Z4866 u8 8) u72 72) u96 96),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1383 u31 31),(R (R Z3210 u94 94) u110 110),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z1931 109),Z3878,(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨(R u65 Z125 65),(R u112 (R u80 Z2481 80) 112),(R (R (R Z4791 u8 8) u20 20) u72 72),(R u65 Z125 65)⟩,⟨Z936,(R Z2865 u64 64),(R (R (R Z4898 u8 8) u72 72) u120 120),Z936⟩,⟨(R u90 Z1454 90),Z3462,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R Z2046 u111 111),(R (R Z4002 u8 8) u72 72),(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R u113 Z2549 113),(R (R (R Z4815 u8 8) u72 72) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R Z1065 u22 22),(R u107 Z3028 107),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1636,Z3616,Z1636,Z1636⟩,⟨Z2175,(R (R Z4044 u8 8) u72 72),Z2175,Z2175⟩⟩,⟨⟨(R u107 Z558 107),Z2645,(R (R Z4846 u8 8) u72 72),(R u107 Z558 107)⟩,⟨(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R u63 (R u45 Z3108 45) 63),(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120)⟩,⟨(R u43 Z1789 43),Z3756,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u107 Z2230 107),(R Z4712 u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z2311 45),(R (R (R (R Z4774 u8 8) u72 72) u79 79) u96 96),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u63 Z2795 63),(R (R Z4874 u8 8) u72 72),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1403,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64),Z1403,Z1403⟩,⟨(R (R Z1993 u70 70) u110 110),Z3883,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u113 Z2506 113),(R (R (R Z4797 u8 8) u20 20) u72 72),(R (R Z188 u72 72) u76 76)⟩,⟨Z982,Z2958,(R (R Z5226 u79 79) u87 87),Z982⟩,⟨Z1503,Z3467,Z1503,Z1503⟩,⟨Z2052,(R (R (R Z4010 u8 8) u72 72) u96 96),Z2052,Z2052⟩⟩,⟨⟨Z455,(R u113 Z2554 113),(R (R (R Z4819 u8 8) u72 72) u87 87),Z455⟩,⟨Z1088,(R u107 Z3045 107),Z1088,Z1088⟩,⟨(R (R Z1651 u16 16) u64 64),Z3654,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2179,(R Z4100 u76 76),Z2179,Z2179⟩⟩,⟨⟨(R Z590 u16 16),Z2669,(R (R Z4851 u8 8) u72 72),(R Z590 u16 16)⟩,⟨(R Z1279 u26 26),(R u109 Z3139 109),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z1828 107),Z3829,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R (R Z4737 u8 8) u72 72) u76 76) u87 87),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z2325 109),(R (R (R Z4781 u8 8) u72 72) u79 79),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z4881 u8 8) u72 72),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1413,Z3325,Z1413,Z1413⟩,⟨(R Z2021 u47 47),(R (R (R Z3974 u8 8) u72 72) u76 76),(R Z2021 u47 47),(R Z2021 u47 47)⟩⟩,⟨⟨(R u65 Z231 65),(R u113 Z2511 113),(R (R (R (R Z4803 u8 8) u22 22) u72 72) u96 96),(R u65 Z231 65)⟩,⟨Z1022,(R u90 Z2988 90),(R Z5283 u79 79),Z1022⟩,⟨(R Z1514 u94 94),Z3546,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u112 Z2077 112),(R (R Z4024 u8 8) u72 72),(R u112 Z2077 112),(R u112 Z2077 112)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R u49 Z2591 49),(R (R (R Z4824 u8 8) u72 72) u87 87),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z3075 u64 64),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3691,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u43 Z2214 43),(R Z4212 u79 79),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R u113 Z2712 113),(R (R Z4856 u8 8) u72 72),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1287 90),(R Z3153 u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1885,Z3859,Z1885,Z1885⟩,⟨(R u43 Z2250 43),(R (R (R Z4742 u8 8) u72 72) u76 76),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z2335 45),(R (R (R Z4787 u8 8) u20 20) u72 72),(R u1 Z91 1)⟩,⟨(R u90 Z923 90),Z2841,(R (R Z4887 u8 8) u72 72),(R u90 Z923 90)⟩,⟨Z1432,Z3433,Z1432,Z1432⟩,⟨Z2032,(R (R (R Z3990 u8 8) u22 22) u72 72),Z2032,Z2032⟩⟩,⟨⟨Z300,(R u113 Z2516 113),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z300⟩,⟨Z1033,Z2999,Z1033,Z1033⟩,⟨Z1523,Z3591,Z1523,Z1523⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u43 Z519 43),(R u113 Z2605 113),(R (R Z4841 u8 8) u72 72),(R u43 Z519 43)⟩,⟨Z1154,Z3102,Z1154,Z1154⟩,⟨Z1769,Z3713,Z1769,Z1769⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z4244 u79 79),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨(R u109 Z664 109),Z2734,(R (R (R Z4861 u8 8) u72 72) u96 96),(R u109 Z664 109)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z3182 u64 64),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z1918 109),Z3873,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z2271 107),(R (R (R (R Z4747 u8 8) u72 72) u76 76) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z2308 45),(R (R (R (R Z4770 u8 8) u72 72) u79 79) u87 87),(R u65 Z24 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z2781 u120 120),(R (R Z4870 u8 8) u72 72),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1385 u31 31),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z1943,Z3880,Z1943,Z1943⟩⟩,⟨⟨(R u65 Z126 65),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R (R Z4793 u8 8) u20 20) u72 72),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),(R u49 Z2902 49),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z959 u20 20)⟩,⟨(R (R Z1464 u76 76) u96 96),Z3463,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R Z2047 u111 111),(R (R Z4006 u8 8) u72 72),(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R u113 Z2550 113),(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R Z1067 u22 22),(R u107 Z3033 107),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z3618,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨Z2176,(R (R Z4056 u76 76) u79 79),Z2176,Z2176⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z2652 u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),(R u45 Z3115 45),(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120)⟩,⟨(R u43 Z1802 43),Z3763,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u107 Z2232 107),(R (R (R (R Z4734 u8 8) u72 72) u76 76) u79 79),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u45 Z2312 45) u47 47),(R (R (R Z4775 u8 8) u72 72) u79 79),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u63 Z2796 63),(R (R Z4877 u8 8) u72 72),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1404,(R u112 Z3302 112),Z1404,Z1404⟩,⟨(R (R Z1995 u70 70) u110 110),Z3884,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u113 Z2507 113),(R (R (R (R Z4799 u8 8) u22 22) u72 72) u87 87),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z985 u87 87),(R u90 Z2976 90),(R Z5249 u79 79),(R Z985 u87 87)⟩,⟨Z1505,Z3500,Z1505,Z1505⟩,⟨Z2061,(R (R (R Z4011 u8 8) u72 72) u96 96),Z2061,Z2061⟩⟩,⟨⟨Z459,(R u113 Z2555 113),(R (R (R Z4820 u8 8) u72 72) u87 87),Z459⟩,⟨(R Z1091 u87 87),(R Z3047 u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3684,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2201,(R (R Z4108 u76 76) u120 120),Z2201,Z2201⟩⟩,⟨⟨Z618,Z2674,(R (R Z4852 u8 8) u72 72),Z618⟩,⟨(R u90 Z1281 90),(R u109 Z3141 109),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1837,Z3830,Z1837,Z1837⟩,⟨(R u43 Z2244 43),(R (R (R Z4739 u8 8) u72 72) u76 76),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z2327 109),(R (R (R Z4782 u8 8) u72 72) u79 79),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4883 u8 8) u72 72),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1419,Z3339,Z1419,Z1419⟩,⟨(R Z2022 u47 47),(R (R (R Z3976 u8 8) u72 72) u76 76),(R Z2022 u47 47),(R Z2022 u47 47)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 Z2512 113),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u65 Z232 65)⟩,⟨Z1027,(R u90 Z2990 90),(R Z7149 u31 31),Z1027⟩,⟨(R Z1515 u94 94),Z3555,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 Z2080 112),(R (R (R Z4033 u8 8) u72 72) u120 120),(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R u113 Z2602 113),(R (R Z4838 u8 8) u72 72),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z3077 u64 64),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1731,Z3707,Z1731,Z1731⟩,⟨(R u43 Z2222 43),(R (R Z4216 u79 79) u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R u113 Z2713 113),(R (R Z4857 u8 8) u72 72),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1353 90),Z3158,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z1888,Z3860,Z1888,Z1888⟩,⟨(R u43 Z2251 43),(R (R (R Z4743 u8 8) u72 72) u76 76),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z2337 45),(R (R (R Z4788 u8 8) u20 20) u72 72),(R u1 Z100 1)⟩,⟨(R u90 Z924 90),Z2844,(R (R (R Z4890 u8 8) u72 72) u120 120),(R u90 Z924 90)⟩,⟨(R u90 Z1441 90),Z3434,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2038,(R (R (R Z3992 u8 8) u22 22) u72 72),Z2038,Z2038⟩⟩,⟨⟨Z315,(R u113 Z2518 113),(R (R (R Z4810 u8 8) u22 22) u72 72),Z315⟩,⟨Z1038,(R u63 (R u43 Z3005 43) 63),Z1038,Z1038⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z3599,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z4038 u8 8) u72 72),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u43 Z522 43),(R u113 Z2614 113),(R (R Z4842 u8 8) u72 72),(R u43 Z522 43)⟩,⟨Z1201,Z3103,Z1201,Z1201⟩,⟨Z1781,Z3715,Z1781,Z1781⟩,⟨(R u107 Z2226 107),(R Z4248 u79 79),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z2748,(R (R (R Z4862 u8 8) u72 72) u96 96),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z3207 u94 94) u110 110),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z1924 109),Z3874,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R (R Z4748 u8 8) u72 72) u76 76),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10742 ok10742)
