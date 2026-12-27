import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s28287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 1144052852273938460) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 129751499767816) (lf 130305886871693) (lf 130305886871693)) (lf 13503584176538450182222)) (node (node (lf 13490069641) (lf 1135014319085289502) (lf 13490069641) (lf 13490069641)) (node (lf 4362477585) (lf 864783493874843688) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 91270471270436) (lf 1745107) (lf 1745107)) (lf 8523833451)) (node (node (lf 10035244958226898321416) (lf 1144030866671910996) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1531963) (lf 9371864829330008408128) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 16375513136) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 10671579283) (lf 9298113855443775946768) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 116010825220144) (lf 117111478853765) (lf 117111478853765)) (lf 15906676933) (lf 3293509))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 9371756724247253647390) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 855760899175481356) (lf 1695823) (lf 1695823)) (lf 1657385143260479568)) (node (node (lf 1155085) (lf 1144021519816441908) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 7379562419573154644020) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 114360215797796) (lf 729111) (lf 729111)) (lf 1711436586065756252)) (node (node (lf 10403094675) (lf 1143993478645252112) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 954873078608461896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 104465550524466) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 86441664369572064459407374) (lf 864783491727163420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 1044957721445335096) (lf 15503843527) (lf 15503843527)) (lf 16040911047) (lf 3539285))) (node (node (node (lf 13221666949) (lf 107214866432028) (lf 13221666949) (lf 13221666949)) (node (lf 7315267627) (lf 7822320294045380313118) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125265038) (lf 17181016076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566517)) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1135006070466150452) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 130853024677926) (lf 1630359) (lf 1630359)) (lf 2089087)) (node (node (lf 14295408773) (lf 9297915697060171284496) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 14161084424) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 130854635290686) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407)) (node (node (lf 1400995) (lf 900822184887795740) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 2097235) (lf 128107132035269) (lf 128107132035269)) (lf 128108541313192) (lf 3539297))) (node (node (node (lf 9740061023700435124228) (lf 810737553727979550) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040583335) (lf 7084360464600666636328) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395921) (lf 17181032462) (lf 53331750395921) (lf 53331750395921)) (lf 1135041811574325428)) (node (node (lf 10671480967) (lf 1144024269602144328) (lf 10671480967) (lf 10671480967)) (node (lf 1396149973103722518) (lf 954865382027067450) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 680011) (lf 17181261866) (lf 680011) (lf 680011)) (lf 9408965512754617893054)) (node (node (lf 12416376969) (lf 7379562399781945344016) (lf 12416376969) (lf 12416376969)) (node (lf 17248559295) (lf 1062965520469164052) (lf 17248559295) (lf 17248559295)) (node (lf 1990819) (lf 130857722298476) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 15503532199) (lf 109957605818396) (lf 15503532199) (lf 15503532199)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (lf 893035) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 107215269134371) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 7379454321087469649950) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 9002947931467330224136) (lf 121510062301325) (lf 121510062301325)) (lf 17114718415)) (node (node (lf 1006739467) (lf 918841537642201128) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 900812290893873192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 828752495148138532) (lf 1744981) (lf 1744981)) (lf 16980599027)) (node (node (lf 79724190736521) (lf 1144052856904466556) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957843482) (lf 9371873836529263165504) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056347) (lf 1071961172301299760) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 12550627467) (lf 756691601501437980) (lf 12550627467) (lf 12550627467)) (node (lf 7822338331541218279556) (lf 778288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369543845) (lf 3424585))) (node (node (node (lf 4630618117) (lf 954852740864573456) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 7600896314765679738910) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197523471) (lf 1098955282677366796) (lf 61028197523471) (lf 61028197523471)) (lf 1990771)) (node (node (lf 42333143965709) (lf 918841538850160698) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 864790090944610356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 17181212708) (lf 1777875) (lf 1777875)) (lf 141304224768237)) (node (node (lf 12013756563) (lf 7084261372214724771856) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 9298113888429124780108) (lf 69823350956091) (lf 69823350956091)) (node (lf 138553297895628) (lf 134152364916786) (lf 138553297895628) (lf 138553297895628)) (lf 3490077)) (node (node (lf 12819095695) (lf 92365419511836) (lf 12819095695) (lf 12819095695)) (node (lf 57729259987013) (lf 14161576004) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3473751))) (node (node (node (lf 2617319431) (lf 109964249595932) (lf 2617319431) (lf 2617319431)) (node (lf 3288637453) (lf 918821191845249054) (lf 3288637453) (lf 3288637453)) (node (lf 53331750412365) (lf 1153035863212032012) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576213)) (node (node (lf 43432789811215) (lf 954868685058244672) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319124) (lf 7527136375461634375738) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 11408900138) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 950350790235832332) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 127556503011396) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 88255274414891845003001860) (lf 102261024309276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013001) (lf 140751447679056) (lf 119311039013001) (lf 119311039013001)) (lf 7181262891) (lf 3244399))) (node (node (node (lf 9740205152083120300036) (lf 878304192522305566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130854635782310) (lf 9371756729744811786280) (lf 130854635782310) (lf 130854635782310)) (node (lf 5436416017) (lf 936830091722620948) (lf 5436416017) (lf 5436416017)) (lf 7852597305)) (node (node (lf 7600770206283894702214) (lf 112163273048140) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 466997) (lf 1144016568389992506) (lf 466997) (lf 466997)) (node (lf 614427) (lf 1098976173398310960) (lf 614427) (lf 614427)) (lf 141304291885248)) (node (node (lf 12416360585) (lf 864770299735310352) (lf 12416360585) (lf 12416360585)) (node (lf 565315) (lf 14161313828) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 17181868148) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 1384489) (lf 954875276826345500) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8560036922513145774088) (lf 1679437) (lf 1679437)) (lf 893005) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 734173610343907344) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 9297915704756752678942) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 666609713886167052) (lf 130305886822541) (lf 130305886822541)) (lf 7449976881)) (node (node (lf 10403029131) (lf 107213658783784) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 954855486422417448) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726248130400632852) (lf 1062939679261065252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 114908697059465) (lf 837748699420655632) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001528610987) (lf 1135012667535917120) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 1098992666072973360) (lf 6510321741) (lf 6510321741)) (lf 3211535)) (node (node (lf 1279072873654468628) (lf 918821190502694940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 116012436029488) (lf 1630279) (lf 1630279)) (lf 7449927751) (lf 3490125))) (node (node (node (lf 9463472261) (lf 1135014318145765392) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 9371783745845017919518) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929432590) (lf 101164465455116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515)) (node (node (lf 112709673787531) (lf 102265520914490) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716797751741530132) (lf 7600959377255090946100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777815) (lf 1044926379994775590) (lf 1777815) (lf 1777815)) (lf 141304224653533)) (node (node (lf 46731190509573) (lf 711647912404434960) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341791) (lf 954876377143345230) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 127555697705016) (lf 778271) (lf 778271)) (lf 3440927)) (node (node (lf 12953313425) (lf 864790088797028380) (lf 12953313425) (lf 12953313425)) (node (lf 44535120437257) (lf 15570985064) (lf 44535120437257) (lf 44535120437257)) (lf 860201) (lf 3490139))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 11068532859376584917004) (lf 927828391100006430) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 5436465225) (lf 9529851918) (lf 5436465225) (lf 5436465225)) (lf 139104664461493)) (node (node (lf 87420906365063) (lf 1135012670153392192) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825623079) (lf 9298023806540972556346) (lf 3825623079) (lf 3825623079)) (node (lf 794713) (lf 101166478721066) (lf 794713) (lf 794713)) (lf 141304358953199)) (node (node (lf 1302679) (lf 9371756716550672252944) (lf 1302679) (lf 1302679)) (node (lf 1441187619047669808) (lf 14161117196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 129756331606096) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 810740302977712260) (lf 918839882200645660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560226109437932765320) (lf 630578717843881992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059) (lf 3457393))) (node (node (node (lf 13490004103) (lf 918821190502735902) (lf 13490004103) (lf 13490004103)) (node (lf 4362477609) (lf 7822257249148155150376) (lf 4362477609) (lf 4362477609)) (node (lf 114912858284177) (lf 104463537258516) (lf 114912858284177) (lf 114912858284177)) (lf 206715166064696)) (node (node (lf 44531361898509) (lf 954876383787122766) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 7822320312737077985344) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1071957873766367280) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 972878684649324680) (lf 7600959357463881646096) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 1071972720797663268) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8560226106682844512324) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 57727112241189) (lf 954876376337989660) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 855758700152225800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598604) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 878300893047848976) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 7600869293167915466782) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707800064226900869260) (lf 91268860657676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315726417)) (node (node (lf 11476787339) (lf 927848737702264884) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 7822257255745224917044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 101166076067876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372081034555501134010)) (node (node (lf 14026940557) (lf 927820693310242832) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078634) (lf 918844281589432392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 140753461166128) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 10551960965571011592206) (lf 1134993975837704220) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 17181597744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577798375) (lf 3539279))) (node (node (node (lf 10000375941) (lf 92369915805724) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 7822284265248361283614) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 127552744914956) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 918813498284261508) (lf 1144016568389681187) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 101166210285606) (lf 1827015) (lf 1827015)) (lf 1153060609606975708)) (node (node (lf 12147925139) (lf 6862945479326081286160) (lf 12147925139) (lf 12147925139)) (node (lf 12953575611) (lf 1144052852273938528) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517712) (lf 7674701319752812838968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 319523) (lf 98962489376796) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 15973638254) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108474212521) (lf 3440993))) (node (node (node (lf 13356032135) (lf 138551552344092) (lf 13356032135) (lf 13356032135)) (node (lf 16040419495) (lf 1134993975838244894) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 9002839848374808018958) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980596)) (node (node (lf 13892722831) (lf 927851487487967304) (lf 13892722831) (lf 13892722831)) (node (lf 3422871575) (lf 7822338323837052616762) (lf 3422871575) (lf 3422871575)) (node (lf 1777865) (lf 127554758180906) (lf 1777865) (lf 1777865)) (lf 9445881521099734106334)) (node (node (lf 1237141) (lf 7822257235954015617040) (lf 1237141) (lf 1237141)) (node (lf 1441187619047669808) (lf 14161133582) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 129757942218856) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 1026919682161262724) (lf 1135012667535654940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (lf 16846250155) (lf 3375481))) (node (node (node (lf 11342520453) (lf 954870333990141982) (lf 11342520453) (lf 11342520453)) (node (lf 532529) (lf 7379562412976084877352) (lf 532529) (lf 532529)) (node (lf 114912791199888) (lf 17181081620) (lf 114912791199888) (lf 114912791199888)) (lf 8389615731)) (node (node (lf 26939175837705) (lf 1135020368882270286) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953526453) (lf 7600977398250670227520) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 13959299120) (lf 1827019) (lf 1827019)) (lf 3285391)) (node (node (lf 1946378251) (lf 918813495263854608) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 14161330214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1153051262549065832) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 31338833174537) (lf 1135023662652096540) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323595) (lf 8560117987306438590472) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 6641584558137745408030) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 130851011411976) (lf 130306155323589) (lf 130306155323589)) (lf 17114718443)) (node (node (lf 110512261177481) (lf 1144021518340046878) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 9298023796645367906344) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 7674593222366639472676) (lf 1728707) (lf 1728707)) (lf 8523833403)) (node (node (lf 10035389073414974177288) (lf 138551552344160) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638576115755) (lf 7822347334334842257472) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 2097200) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 10671579275) (lf 9371900831738748370960) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 122607894986800) (lf 125908377247941) (lf 125908377247941)) (lf 15906676901) (lf 3342661))) (node (node (node (lf 2483101701) (lf 900827137522073616) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 7084387480700872769566) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 882782497342357516) (lf 61028197556295) (lf 61028197556295)) (lf 1657385143260282928)) (node (node (lf 15944059559947) (lf 864793393975787578) (lf 15944059559947) (lf 15944059559947)) (node (lf 29140480991253) (lf 7527136372163099492404) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 127554355527716) (lf 680007) (lf 680007)) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 6198817656675055681552) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1144024264971386952) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 114361155321906) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 10671579279) (lf 918826688060915740) (lf 10671579279) (lf 10671579279)) (node (lf 13893165191) (lf 1062965522885083192) (lf 13893165191) (lf 13893165191)) (lf 16040911015) (lf 3359063))) (node (node (node (lf 13221798021) (lf 105564055535644) (lf 13221798021) (lf 13221798021)) (node (lf 2885984269) (lf 900806793335734302) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092016033906830) (lf 1153029266142167052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852564565)) (node (node (lf 17043571204107) (lf 918841539252813888) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322458773) (lf 1144013269855109172) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 17181229094) (lf 2023575) (lf 2023575)) (lf 1720444884832075870)) (node (node (lf 14295670933) (lf 9371702673355143708688) (lf 14295670933) (lf 14295670933)) (node (lf 140200686117023) (lf 14966390792) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 134153170223166) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 1466531) (lf 918836583665713180) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 2097363) (lf 114912455598217) (lf 114912455598217)) (lf 128108407095464) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 878300893987373086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040386703) (lf 7379508369780556333096) (lf 16040386703) (lf 16040386703)) (node (lf 5436448785) (lf 90169885884436) (lf 5436448785) (lf 5436448785)) (lf 17114783987)) (node (node (lf 113810124955783) (lf 927853686511222860) (lf 113810124955783) (lf 113810124955783)) (node (lf 1396149972701069334) (lf 9298113878533520130106) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1007699) (lf 11945787440) (lf 1007699) (lf 1007699)) (lf 141304359002305)) (node (node (lf 1220745) (lf 7527136352371890192400) (lf 1220745) (lf 1220745)) (node (lf 17248559289) (lf 1004393987374891044) (lf 17248559289) (lf 17248559289)) (node (lf 1597603) (lf 134156257230956) (lf 1597603) (lf 1597603)) (lf 3391803)) (node (node (lf 127004935774343) (lf 1135017065582231580) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893197963) (lf 747672308155727880) (lf 13893197963) (lf 13893197963)) (lf 893029) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 139651063988259) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 7527028273677414498334) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 639588116121894924) (lf 130306155323533) (lf 130306155323533)) (lf 1144045712696983758)) (node (node (lf 2885804043) (lf 927848736896958504) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 918826689403387944) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 11006246948) (lf 64327135043605) (lf 64327135043605)) (lf 16980599019)) (node (node (lf 9731956877) (lf 711647907975233552) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276715) (lf 954868680561950784) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956932425629850) (lf 936856480001851440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 810734797835190300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412634141899923931268) (lf 1826864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167) (lf 3457353))) (node (node (node (lf 2483200005) (lf 954870333050617872) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7822257243650597011486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 140746883989516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679219)) (node (node (lf 5167521805) (lf 927848738104918074) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864357) (lf 9298023803242437673012) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 8560226089090658467876) (lf 1827033) (lf 1827033)) (lf 139105067245805)) (node (node (lf 7748434236364146507923) (lf 7379409277394614468624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 9371900864724097204300) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 17181327410) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 8191210140077751713934) (lf 1134999473395925020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 14966882372) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3490135))) (node (node (node (lf 4764803079) (lf 112163272884252) (lf 4764803079) (lf 4764803079)) (node (lf 7315267621) (lf 9298077834343338311710) (lf 7315267621) (lf 7315267621)) (node (lf 5436465229) (lf 1153051256375050252) (lf 5436465229) (lf 5436465229)) (lf 139104664576181)) (node (node (lf 9961593089371192508422) (lf 954870336271843392) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098977826827436180) (lf 7600923351756606799930) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 1044928579018031146) (lf 5973385289) (lf 5973385289)) (lf 141304358985975)) (node (node (lf 253975) (lf 7822230214356251344912) (lf 253975) (lf 253975)) (node (lf 17114325151) (lf 116007872364556) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 129755526299716) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 99517145063557) (lf 1135009369000722460) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035209) (lf 140753059438696) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235) (lf 3285391))) (node (node (node (lf 9731907719) (lf 864780749256523806) (lf 9731907719) (lf 9731907719)) (node (lf 130853293572238) (lf 7084387486198430908456) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510223377) (lf 1062930883168043028) (lf 6510223377) (lf 6510223377)) (lf 206715971502168)) (node (node (lf 1187857) (lf 1135019269370642508) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 9372080998813587701818) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 12348489776) (lf 1007643) (lf 1007643)) (lf 141304291885248)) (node (node (lf 1515657) (lf 9298023783451228373008) (lf 1515657) (lf 1515657)) (node (lf 581699) (lf 14966620196) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8707908142365311565886) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 26940786663461) (lf 112156629106716) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 93467615510536) (lf 59928820162629) (lf 59928820162629)) (lf 8389501005) (lf 3244411)))) (node (node (node (node (lf 1204363) (lf 878288798419763216) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 6862999530218191224862) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960629901) (lf 81373255860236) (lf 130306960629901) (lf 130306960629901)) (lf 7449944145)) (node (node (lf 11476770955) (lf 837768497676632116) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376486105250) (lf 1134999473396383784) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 134704470204565) (lf 140748494602276) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 14026940559) (lf 864770297587531792) (lf 14026940559) (lf 14026940559)) (node (lf 102816351084699) (lf 1144019866924875840) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 140751447654448) (lf 8389402717) (lf 8389402717)) (lf 3293455)) (node (node (lf 1279072873654468620) (lf 927828389891653660) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 127557509644336) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3539277))) (node (node (node (lf 10000343173) (lf 1144021517400522768) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7379562407478526738462) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 104463000387596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 102261024383034) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716797751741415444) (lf 900818887963639860) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728711) (lf 1062940778772693030) (lf 1728711) (lf 1728711)) (lf 139104664527069)) (node (node (lf 46732801187861) (lf 9297870661063897497616) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 1144027563506270286) (lf 8523341883) (lf 8523341883)) (node (lf 1827023) (lf 129754720993336) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 1581201) (lf 918833285130780700) (lf 1581201) (lf 1581201)) (node (lf 48933166948361) (lf 15571083368) (lf 48933166948361) (lf 48933166948361)) (lf 7047028777) (lf 3318163))) (node (node (node (lf 11208302727) (lf 10939531292) (lf 11208302727) (lf 11208302727)) (node (lf 1351139265060569100) (lf 954849988864278558) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 6510223439) (lf 936826793187737614) (lf 6510223439) (lf 6510223439)) (lf 139104664330421)) (node (node (lf 9731956871) (lf 1135014321366990912) (lf 9731956871) (lf 9731956871)) (node (lf 4228325415) (lf 9371810782835944980538) (lf 4228325415) (lf 4228325415)) (node (lf 729161) (lf 104465013653546) (lf 729161) (lf 729161)) (lf 141304358953151)) (node (node (lf 1237127) (lf 7084387473004291375120) (lf 1237127) (lf 1237127)) (node (lf 1441187619047669808) (lf 14966423564) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 130855843250256) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 1026919682362613922) (lf 927847081589604380) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 918841536971112478) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288670225) (lf 837761896110571560) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 114359142055956) (lf 114912724066449) (lf 114912724066449)) (lf 1693417238545760312)) (node (node (lf 26939175854089) (lf 113262784675918) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 900825485033406528) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 140749836845104) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 1269787) (lf 7822320286348798918672) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 140752454975524) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1153049061915164752) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 31339370061863) (lf 113256140750876) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827885064449117683724) (lf 1044909887320358920) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 138554371817700) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 837759150552727568) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 7822230222052832739358) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 8707610877302113878028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315726385)) (node (node (lf 13624270987) (lf 98966986031156) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 837768493180338228) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 8560118002699601379364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701)) (node (node (lf 14026940553) (lf 954842291477118992) (lf 14026940553) (lf 14026940553)) (node (lf 1126004372998078618) (lf 7822347338732888768584) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 140753863868464) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 10551960982613777399830) (lf 1144001175226662940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 17181696048) (lf 13893181639) (lf 13893181639)) (lf 15638257863) (lf 3391829))) (node (node (node (lf 11074117765) (lf 98966985670684) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 864777996316704798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 129751768203276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566579)) (node (node (lf 112159850864778) (lf 1144016568389754938) (lf 112159850864778) (lf 112159850864778)) (node (lf 134702322573477) (lf 927840485727911988) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 8560118003799113007142) (lf 2023647) (lf 2023647)) (lf 1153060609606910172)) (node (node (lf 14295408787) (lf 7084306408210998558736) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405471) (lf 1004392885984198664) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 107764890763326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 417827) (lf 1135006070465789980) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 15973736558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108541542600) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 139648916504604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819193999) (lf 1144001175227203614) (lf 12819193999) (lf 12819193999)) (node (lf 5436448841) (lf 114358739402766) (lf 5436448841) (lf 5436448841)) (lf 1135041812513849524)) (node (node (lf 10671480971) (lf 954873085252239432) (lf 10671480971) (lf 10671480971)) (node (lf 4228177943) (lf 918836585008037946) (lf 4228177943) (lf 4228177943)) (node (lf 761931) (lf 129753781469226) (lf 761931) (lf 761931)) (lf 9445881521099733975230)) (node (node (lf 12416376981) (lf 837748701971038224) (lf 12416376981) (lf 12416376981)) (node (lf 175926222979120) (lf 116008409235476) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 130857453863016) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 1368103) (lf 918844280247222300) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 738665108900970504) (lf 5302231115) (lf 5302231115)) (lf 15772246187) (lf 3408249))) (node (node (node (lf 13490004101) (lf 89620801650718) (lf 13490004101) (lf 13490004101)) (node (lf 401425) (lf 7527136365566029725736) (lf 401425) (lf 401425)) (node (lf 114912791167120) (lf 7674701299961603538964) (lf 114912791167120) (lf 114912791167120)) (lf 8389615723)) (node (node (lf 44531361882121) (lf 1144027568137027662) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622761) (lf 7822338327135587500096) (lf 12416622761) (lf 12416622761)) (node (lf 2056415) (lf 15570108464) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 3959660571) (lf 9371864802941729341456) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 140752454991910) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1153052362060709992) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 57728185999399) (lf 1144030862041055260) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082829) (lf 107761266884616) (lf 114912724082829) (lf 114912724082829)) (lf 138554371768524) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 6862945487022662680606) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 17180983304) (lf 114912724033677) (lf 114912724033677)) (lf 17114718439)) (node (node (lf 13490266249) (lf 864783498371137576) (lf 13490266249) (lf 13490266249)) (node (lf 3959857203) (lf 9371810772940340330536) (lf 3959857203) (lf 3959857203)) (node (lf 1990867) (lf 8560036937906308562980) (lf 1990867) (lf 1990867)) (lf 114248139091603013227069498)) (node (node (lf 10035389090457605750796) (lf 139648916504672) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 67623924949035) (lf 927847082797678656) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056395) (lf 1044939574134423600) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 12550660251) (lf 1134986279256850448) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 679984) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845) (lf 3162439))) (node (node (node (lf 4630585349) (lf 918841536031588368) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 7379535385880762466334) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 936825693676109836) (lf 43435743043599) (lf 43435743043599)) (lf 1657385142991847472)) (node (node (lf 15944059559941) (lf 878307492936286266) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412517) (lf 7600923348458071916596) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 129753378816036) (lf 581655) (lf 581655)) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 6641539514444890226704) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 927853679867445324) (lf 4362592315) (lf 4362592315)) (node (lf 16980353237) (lf 127555295051826) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 12819095707) (lf 927833887449874460) (lf 12819095707) (lf 12819095707)) (node (lf 15503777927) (lf 14161526846) (lf 15503777927) (lf 15503777927)) (lf 16577781927) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 107215269134364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315218469) (lf 9298059819944828796958) (lf 7315218469) (lf 7315218469)) (node (lf 1712209) (lf 8707800028486463782924) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 43431850270731) (lf 927847087293972544) (lf 43431850270731) (lf 43431850270731)) (node (lf 828761849185206420) (lf 9372080995515052818484) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002143725928598) (lf 8560226090190170095654) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1720444884831944766)) (node (node (lf 117110136283269) (lf 6862999522521609830416) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325087) (lf 140752454746120) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 17181425726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 1351717) (lf 927843783054671900) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 2097375) (lf 128107668906181) (lf 128107668906181)) (lf 7449976939) (lf 3260771))) (node (node (node (lf 9740205152082650513412) (lf 837756396002107422) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583311) (lf 810740298346299432) (lf 16040583311) (lf 16040583311)) (node (lf 6510223433) (lf 93468420816916) (lf 6510223433) (lf 6510223433)) (lf 17114783975)) (node (node (lf 13892706439) (lf 954875282128011340) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1044932977064558640) (lf 679963) (lf 679963)) (lf 17249059068)) (node (node (lf 1515669) (lf 7600923328666862616592) (lf 1515669) (lf 1515669)) (node (lf 140750441922744) (lf 122606552743972) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 17181802604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955)) (node (node (lf 15503515783) (lf 1144024264971190300) (lf 15503515783) (lf 15503515783)) (node (lf 15772246155) (lf 6789149491433807593480) (lf 15772246155) (lf 15772246155)) (lf 8389501005) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 89619861569552) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 7822176178857304195102) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 78074720927756) (lf 130306960629957) (lf 130306960629957)) (lf 7449976937)) (node (node (lf 5033287691) (lf 92365419511843) (lf 5033287691) (lf 5033287691)) (node (lf 133603213615283) (lf 927833888658145320) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 855774093315014692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980598971)) (node (node (lf 114908697059469) (lf 756683904920027152) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015911276699) (lf 9298113881832055013440) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1062957271447273520) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 1279038238836817932) (lf 837756396002066460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 116011630624816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274567) (lf 3391821))) (node (node (node (lf 4630683653) (lf 89619862126608) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 837756398552432670) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 97865930522636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577896691)) (node (node (lf 5167620109) (lf 954870335869190202) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864341) (lf 9371810779537410097204) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 828753594659766310) (lf 1777863) (lf 1777863)) (lf 141304224719085)) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 1135019264605683788) (lf 8523358271) (lf 8523358271)) (node (lf 778319) (lf 104465953177656) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 1302673) (lf 1144006672784883740) (lf 1302673) (lf 1302673)) (node (lf 57729259986953) (lf 14161674320) (lf 57729259986953) (lf 57729259986953)) (lf 860263) (lf 3359067))) (node (node (node (lf 2617368583) (lf 113262784528412) (lf 2617368583) (lf 2617368583)) (node (lf 7315267597) (lf 9371864810638310735902) (lf 7315267597) (lf 7315267597)) (node (lf 44535523155985) (lf 1153055654421626892) (lf 44535523155985) (lf 44535523155985)) (lf 134706483601589)) (node (node (lf 9961593097067773902854) (lf 105564055797824) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098979476296204436) (lf 7822284280641524072506) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729173) (lf 1098971775351783466) (lf 729173) (lf 729173)) (lf 141304358985967)) (node (node (lf 188423) (lf 810727104206766096) (lf 188423) (lf 188423)) (node (lf 1144019871287689374) (lf 950357387305697292) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876163) (lf 17181474884) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 125906229469349) (lf 1144016568389681180) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 1099008065611399276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603) (lf 3375473))) (node (node (node (lf 92918464454791) (lf 878307491057238046) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635782286) (lf 7527109343968265453608) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858317001) (lf 97866467393556) (lf 114912858317001) (lf 114912858317001)) (lf 206715971502136)) (node (node (lf 9346855575561) (lf 1144026463994478627) (lf 9346855575561) (lf 9346855575561)) (node (lf 532537) (lf 7527172407557188288576) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 855785088431358000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249059008)) (node (node (lf 1777801) (lf 9371810759746200797200) (lf 1777801) (lf 1777801)) (node (lf 1614019) (lf 1044957720103157796) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8781695118660283990078) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 31338833174565) (lf 1135019264605519900) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 828737101985349640) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 878294295977984016) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 7379508364282998194206) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 1153002877862707212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449944113)) (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 7084387492795500675124) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 97867541135396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 9731940489) (lf 900799095143366672) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 9372081002112122585152) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321693) (lf 140753058463792) (lf 6510321693) (lf 6510321693)) (lf 3375377)) (node (node (lf 1279072873654419468) (lf 954849988058529820) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912811079) (lf 127558314950704) (lf 6912811079) (lf 6912811079)) (lf 6912794663) (lf 3359055))) (node (node (node (lf 11074084997) (lf 89620801110044) (lf 11074084997) (lf 11074084997)) (node (lf 12550758539) (lf 7527136360068471586846) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 107761535320076) (lf 131405666967751) (lf 131405666967751)) (lf 16846315699)) (node (node (lf 79174300680324) (lf 107214866743354) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 918833286473154612) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023635) (lf 97867675353126) (lf 2023635) (lf 2023635)) (lf 9445872513900345131228)) (node (node (lf 10182836931262867980292) (lf 9371657637358869921808) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705567) (lf 1135023662652194900) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 134152767569976) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 12886196368) (lf 927840484519739420) (lf 12886196368) (lf 12886196368)) (node (lf 57729259970569) (lf 15839420524) (lf 57729259970569) (lf 57729259970569)) (lf 7047028777) (lf 3375457))) (node (node (node (lf 10134610055) (lf 13087014940) (lf 10134610055) (lf 10134610055)) (node (lf 12819194023) (lf 9298113863140357341214) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 1044913185855242254) (lf 53331750412305) (lf 53331750412305)) (lf 134705544077493)) (node (node (lf 113809185431687) (lf 1144021520621748288) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228325399) (lf 900822186498523194) (lf 4228325399) (lf 4228325399)) (node (lf 14564368585) (lf 107763548586026) (lf 14564368585) (lf 14564368585)) (lf 141304358887615)) (node (node (lf 10671546515) (lf 7379535378184181071888) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 950367282910494732) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 134154378182736) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 1026913085091496068) (lf 954868679756480540) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769480) (lf 639585917098639368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943819) (lf 3506545))) (node (node (node (lf 9731907717) (lf 927848736225869854) (lf 9731907717) (lf 9731907717)) (node (lf 401449) (lf 9297996775047603634216) (lf 401449) (lf 401449)) (node (lf 114912791199944) (lf 129752305074196) (lf 114912791199944) (lf 114912791199944)) (lf 2056315)) (node (node (lf 44531361898505) (lf 1135020364117164067) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543145) (lf 9298059838636526469184) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 12751192112) (lf 2056413) (lf 2056413)) (lf 3227907)) (node (node (lf 2080612379) (lf 900799096754339856) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 122606686961702) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1153052360450097232) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 26940786663433) (lf 1135020364117164060) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 97865662087176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307833233612) (lf 3473789)))) (node (node (node (node (lf 7158066364012550996100) (lf 878304191582781456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 810734800788160542) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 93467883945996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315529777)) (node (node (lf 11476885643) (lf 107214464090164) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 9297996781644673400884) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 104464611000356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675347548)) (node (node (lf 936828446616682632) (lf 79171279880208) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126004372998013082) (lf 927851480844189768) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369933) (lf 101167015591986) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 10551960982613777399822) (lf 810740295393411100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 14161428530) (lf 15503794375) (lf 15503794375)) (lf 15638257831) (lf 3424597))) (node (node (node (lf 13221601413) (lf 107214463729692) (lf 13221601413) (lf 13221601413)) (node (lf 3288686629) (lf 9298023791147809767454) (lf 3288686629) (lf 3288686629)) (node (lf 8191291231262545068174) (lf 130851279847436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679253)) (node (node (lf 112159649513604) (lf 1144021520219095098) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573461) (lf 9298086853637220974644) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 114360350015526) (lf 1826967) (lf 1826967)) (lf 1139548161054703836)) (node (node (lf 117110136283283) (lf 7822176171160722800656) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200686117051) (lf 122604673695752) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 127556100358206) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709)) (node (node (lf 1351843) (lf 1144013269854748700) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 16376291444) (lf 128106595147973) (lf 128106595147973)) (lf 128108541542568) (lf 3490145))) (node (node (node (lf 1122313) (lf 139651063988252) (lf 1122313) (lf 1122313)) (node (lf 16040583339) (lf 9372080983420424912926) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 129751902421006) (lf 44535388905489) (lf 44535388905489)) (lf 1103514964915290292)) (node (node (lf 113810124955787) (lf 109964249792584) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396149973103820822) (lf 9298077849736501100602) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1007709) (lf 130853293113386) (lf 1007709) (lf 1007709)) (lf 9445881521099197104318)) (node (node (lf 1237129) (lf 9297996761853464100880) (lf 1237129) (lf 1237129)) (node (lf 12953575609) (lf 14161182740) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 134155988795496) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 10847144904496058220550) (lf 927851479636181020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 6789140484234552836104) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610) (lf 3424633))) (node (node (node (lf 110512261111941) (lf 107212987695134) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477609) (lf 7600923341861002149928) (lf 4362477609) (lf 4362477609)) (node (lf 114912656949392) (lf 747687701318516772) (lf 114912656949392) (lf 114912656949392)) (lf 8389615675)) (node (node (lf 44533509398541) (lf 116561319559252) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526441) (lf 918839883542921280) (lf 12953526441) (lf 12953526441)) (node (lf 1826971) (lf 15838576688) (lf 1826971) (lf 1826971)) (lf 3326211)) (node (node (lf 2080595987) (lf 927820694518611984) (lf 2080595987) (lf 2080595987)) (node (lf 112713432342661) (lf 14161362986) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 1153055660595642472) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 57727112241161) (lf 138546787385372) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 114358336749576) (lf 130305886871749) (lf 130305886871749)) (lf 1957999) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 7084306415907579953182) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960662733) (lf 8560226073697495678984) (lf 130306960662733) (lf 130306960662733)) (lf 16040911055)) (node (node (lf 7379454313395251101828) (lf 878307491728326696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7718002739) (lf 7822320299542938452008) (lf 7718002739) (lf 7718002739)) (node (lf 1728659) (lf 93469494558756) (lf 1728659) (lf 1728659)) (lf 17114833147)) (node (node (lf 10035389090457605734408) (lf 139651063988320) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957909018) (lf 9298086860234290741312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1663131) (lf 1062953972912341040) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 12550627475) (lf 1143993478645809168) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172896167502018) (lf 1728560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547813) (lf 3342663))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 7527109338470707314718) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556239) (lf 1062926485121531916) (lf 61028197556239) (lf 61028197556239)) (lf 1657384043480219696)) (node (node (lf 1946296333) (lf 900827140340645946) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 7822284277342989189172) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617996333166321254422) (lf 134151425392676) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 141304224768245)) (node (node (lf 12013723795) (lf 6862900443329807499280) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 954875277631717452) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 129754318340146) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 10671546511) (lf 954855485616750620) (lf 10671546511) (lf 10671546511)) (node (lf 1646665) (lf 14966833214) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3424599))) (node (node (node (lf 1006706695) (lf 109962102112284) (lf 1006706695) (lf 1006706695)) (node (lf 7315218445) (lf 7822338308443889827870) (lf 7315218445) (lf 7315218445)) (node (lf 44535523156041) (lf 9002947933666353479692) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461)) (node (node (lf 17043571204103) (lf 927848738507571264) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098979476296319140) (lf 7379562422871689527354) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 828755793683021866) (lf 1777753) (lf 1777753)) (lf 1720444884026638398)) (node (node (lf 954862087049461892) (lf 7084360451406527102992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325179) (lf 950340894631034892) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 114362363281476) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 3557105701) (lf 954865381221548060) (lf 3557105701) (lf 3557105701)) (node (lf 128107668971721) (lf 1062953972912513086) (lf 128107668971721) (lf 128107668971721)) (lf 8255283307) (lf 3309923))) (node (node (node (lf 9740205152083120300038) (lf 837756396606275614) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 104465014505614) (lf 9297969753449839362088) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750363153) (lf 9932505108) (lf 53331750363153) (lf 53331750363153)) (lf 139654554599654)) (node (node (lf 13892837519) (lf 954875284275494988) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 1135009369001033786) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1071954575231434800) (lf 1007691) (lf 1007691)) (lf 141304291885248)) (node (node (lf 1777813) (lf 7822284257551779889168) (lf 1777813) (lf 1777813)) (node (lf 1597507) (lf 1004403882979688484) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 17181818990) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 1035920284480454790) (lf 927853678659469340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 91268592222216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1024109) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 107212047613968) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 756691605259616286) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 7674485122781442850828) (lf 121509793800333) (lf 121509793800333)) (lf 7449976913)) (node (node (lf 9597722763) (lf 92365419733032) (lf 9597722763) (lf 9597722763)) (node (lf 133602810945683) (lf 9298086847040151207976) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 1044925280483147812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 9731956873) (lf 810727101253779472) (lf 9731956873) (lf 9731956873)) (node (lf 105015911211163) (lf 9371900858127027437632) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1044949469739221040) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 10478164980977407000588) (lf 900806791724777500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 122608700391472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3457357))) (node (node (node (lf 4630814725) (lf 107212048171024) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 9297996769550045495326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 8707664920497642422284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846332147)) (node (node (lf 81000833945388945089052676) (lf 102261024309283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987297813) (lf 7527172400960118521908) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 11140464678) (lf 2023641) (lf 2023641)) (lf 141304224719069)) (node (node (lf 46731190509587) (lf 7822131135164449013776) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956063) (lf 1144026463994642508) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 107764488110136) (lf 1040479) (lf 1040479)) (lf 3408159)) (node (node (lf 1581215) (lf 837768490630152220) (lf 1581215) (lf 1581215)) (node (lf 57729796874309) (lf 14966980688) (lf 57729796874309) (lf 57729796874309)) (lf 860233) (lf 3391835))) (node (node (node (lf 4764852231) (lf 116559171977244) (lf 4764852231) (lf 4764852231)) (node (lf 7315169293) (lf 7822347315643144585246) (lf 7315169293) (lf 7315169293)) (node (lf 53331750412361) (lf 93468018163726) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461525)) (node (node (lf 9731956875) (lf 107215269396544) (lf 9731956875) (lf 9731956875)) (node (lf 4228325427) (lf 864793389479493690) (lf 4228325427) (lf 4228325427)) (node (lf 6510288969) (lf 97867943788586) (lf 6510288969) (lf 6510288969)) (lf 141304358985919)) (node (node (lf 1237139) (lf 9297969740255699828752) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 950360685840629772) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 127557308317776) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 125906229436549) (lf 900825483422728220) (lf 125906229436549) (lf 125906229436549)) (node (lf 7969930299079227113608) (lf 5239505895649074839560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091) (lf 3441009))) (node (node (node (lf 11342520455) (lf 900827138461597726) (lf 11342520455) (lf 11342520455)) (node (lf 130854635749518) (lf 7600896320263237877800) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858316945) (lf 101165002326036) (lf 114912858316945) (lf 114912858316945)) (lf 206715971371064)) (node (node (lf 26939175854093) (lf 1144026468625399884) (lf 26939175854093) (lf 26939175854093)) (node (lf 466985) (lf 7600959383852160712768) (lf 466985) (lf 466985)) (node (lf 1827037) (lf 1044936275599491120) (lf 1827037) (lf 1827037)) (lf 17249042624)) (node (node (lf 1777849) (lf 7527172381168909221904) (lf 1777849) (lf 1777849)) (node (lf 1630403) (lf 1062965521542905892) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8781713133058793504830) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 22542605918217) (lf 1144026463994478620) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 9127198728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590605) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 7527082316872943042590) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 90169349013516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449747505)) (node (node (lf 10403045515) (lf 878307492533633076) (lf 10403045515) (lf 10403045515)) (node (lf 8929061900174174208146) (lf 7600896326860307644468) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117540287063797563540) (lf 9002812838871671652388) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 114908697043081) (lf 918813493921284112) (lf 114908697043081) (lf 114908697043081)) (node (lf 855786745484361882) (lf 7600977402648716738632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 1099008059235991600) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 1302559) (lf 86867861291036) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 134154579509296) (lf 6912860231) (lf 6912860231)) (lf 16040927463) (lf 3457359))) (node (node (node (lf 13221568645) (lf 107212987154460) (lf 13221568645) (lf 13221568645)) (node (lf 15772115115) (lf 7600923336363444011038) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967695) (lf 114358605185036) (lf 131405666967695) (lf 131405666967695)) (lf 9224480056519836713138)) (node (node (lf 918813498284261508) (lf 1135014320964337722) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 9298077846437966217268) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728663) (lf 9002812839971183280166) (lf 1728663) (lf 1728663)) (lf 1153060609606975724)) (node (node (lf 10182981059645553156100) (lf 6641584550441164013584) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8523341855) (lf 1144030862041153620) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 17181376568) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 303139) (lf 954862082686615580) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 15839518828) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3408225))) (node (node (node (lf 11208351879) (lf 138549404860444) (lf 11208351879) (lf 11208351879)) (node (lf 11476983951) (lf 9371900839435329765406) (lf 11476983951) (lf 11476983951)) (node (lf 5436465169) (lf 1062927584633159694) (lf 5436465169) (lf 5436465169)) (lf 1135041812513980628)) (node (node (lf 113810124972175) (lf 918844288233209928) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228276263) (lf 9298059835337991585850) (lf 4228276263) (lf 4228276263)) (node (lf 1777877) (lf 114360618450986) (lf 1777877) (lf 1777877)) (lf 140204578824383)) (node (node (lf 10671546503) (lf 7527109330774125920272) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 1098994316951322636) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 17181573200) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 8412526037914533249156) (lf 105559559241756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443753096) (lf 78074452492296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 954852741804097566) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362477585) (lf 9371783751342576058408) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 134150351650836) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523849851)) (node (node (lf 44533509398543) (lf 1135020364117164099) (lf 44533509398543) (lf 44533509398543)) (node (lf 106115288703145) (lf 9371846814931498893376) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 13153894448) (lf 1810587) (lf 1810587)) (lf 3252619)) (node (node (lf 1946378259) (lf 7600977371862391160848) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 1004403883113906214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153055658985029712) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 57727649128487) (lf 116554675683356) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 101164197019656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138554371817676) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 9297969747952281223198) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898083468) (lf 9395634188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7047094321)) (node (node (lf 13624500363) (lf 1144013272338382900) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 9371783757939645825076) (lf 31339638579221) (lf 31339638579221)) (node (lf 729159) (lf 107763145932836) (lf 729159) (lf 729159)) (lf 1711436586065756268)) (node (node (lf 3422724115) (lf 1134986279256293392) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 9298086864632337252424) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 9002839868166017318962) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 10551960982613777367054) (lf 837761893560287260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 14161477688) (lf 13490512007) (lf 13490512007)) (lf 16577847527) (lf 3490133))) (node (node (node (lf 11074183301) (lf 102265520603164) (lf 11074183301) (lf 11074183301)) (node (lf 3288686605) (lf 9371810767442782191646) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092566125297806) (lf 134149814779916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566549)) (node (node (lf 112159850864772) (lf 900825489529700416) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973625493) (lf 954862083492184116) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 129753513033766) (lf 2023623) (lf 2023623)) (lf 1153060609204256988)) (node (node (lf 12147925125) (lf 756683908678221840) (lf 12147925125) (lf 12147925125)) (node (lf 12953575583) (lf 1004403881100640264) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 129755123646526) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309861)) (node (node (lf 1368227) (lf 864793387331960860) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 16376389748) (lf 128107132035271) (lf 128107132035271)) (lf 1049465172316979368) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 878294296917508126) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040419471) (lf 6862999535715749363752) (lf 16040419471) (lf 16040419471)) (node (lf 6510223437) (lf 134149948997646) (lf 6510223437) (lf 6510223437)) (lf 9298262528114529304756)) (node (node (lf 13892706443) (lf 1135017070347386952) (lf 13892706443) (lf 13892706443)) (node (lf 1396146674166186006) (lf 9298086856935755857978) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 761883) (lf 134151828045866) (lf 761883) (lf 761883)) (lf 9445881518900173848766)) (node (node (lf 1515671) (lf 9371783738148436525072) (lf 1515671) (lf 1515671)) (node (lf 141300197744825) (lf 14966489108) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 17181769832) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 11342766215) (lf 954873077803057180) (lf 11342766215) (lf 11342766215)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3449251))) (node (node (node (lf 11342585993) (lf 1134996726899245086) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 7822284270745919422504) (lf 3288670225) (lf 3288670225)) (node (lf 696403) (lf 6789149506826970382372) (lf 696403) (lf 696403)) (lf 8523833459)) (node (node (lf 44533509398537) (lf 1135023667417153620) (lf 44533509398537) (lf 44533509398537)) (node (lf 105565532881064) (lf 9298077853035035983936) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728715) (lf 15972810800) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 3959676955) (lf 954842292282884112) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 14966669354) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 1153055660864077932) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 31339370061861) (lf 139646433230876) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 127552476479496) (lf 112713566560397) (lf 112713566560397)) (lf 8523735119) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p28287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19147154e5f8a56144c33b8e5e9dd71c840c94ee98266146c3228e329dcf1fc43ed4ee58e521efc3fb4ee38cfa3b8632086a09b4b36940cd4ecb8a6a1b8c7654edf89ea13dc18d4edd88fe18fc2484edb8b5e1892711ce2306ad3b6609681909c5f14ac7178ebe9daf183434e40758f361f6a035c07500d6007276ac52b09a2144c718475b85ba0c1c3ad87638fe21d8a3acc7fd0eb13b4e3018ece9da30e4c3d1c7fd0f46129a767c6630cca1592722c6b90d76172c2bf85f49c4b0cac7128e449c9f13ac727449989ae12623bbc7790eed3b3640187978fa61e5a6c2cd8509d2064a765c6870db53b2632985250d713b1e31c82c89d8714ac7614ec585020d6a761cebf0f7a1efc3ba82ed06a93a9629883371d49364e1748d929d830bb47134ebf89a2145429e4eaf8a5e3aba75ec52b0d060ccc72f4ebb864a0d5273fc2ed065a14bc26885151cfd3ae60a184989d6f134c75ac5af0ce114e626784650a713ace2ce85be9d63360c00e4eaf86661b12756c57d03a53a9633b8ea51b0d3aae26784670a75394606c8db28ff71ff43fd8e509ce31db43ba87fd0f7e1cb43de8e7103353aa609c801c8e6f1de439b475d8fbe1d72753c5e51afd39763fe8e5c9d4b368c7274ea38d063a62750c68d0d713a7e141831a9d3b1db43ba87fd0f7e1cb43de819b09be14f274dce2503353a661968e4d9c9a3942711ce230ff53986730872c9d2f1a4434785649d2b121434786369d271ff43968d949d2314d434983490dc13a3e240852309313a3624084989d170dec24a4e8988de0f7420b4e4582963912743c5770be53a1624084949d071efc3de4e178b96385a740c123052139fe72c853c9cfb05ec0c84e7b86460d5a73cc39f098939de39687fd0eda0d5a73ac5970aee16fa739c5fd0c4939c6250853c98f334ac6548c79053a39be0b28d369cdb0a146954e6b8c0618142b24e3388fe38ca734c67d0d41399e1428d209ccb14ac6c487b50ffa1cb46c34e638a5e397a730c7fd0f6939762978e5c9cbf14f43da87fd1cbb1fec3624e5b850a368272cc3551caf1ef43df87749cab1ed4729c7fd0ff53946297832d0d8938f60998e3c9c9f14bc19b86c49c9b1fec3fe876d06a9392e0bf867d1c9314c40a5828506620c1c3b187f10e5e066a723c7f10fdd3916298832702fe066a3cec7f30f3a1242721c7b71b1139063508e3f9b7a36223cec7df0f3938f628d8e3b88fe13242488e399b82362271bc52f0cee38843f787f10ffe1b1271ac3470db538ce248879d0fbe1c940c846d98b2e1b62718c6a10a7a36f66de87ee8e6b1efc39a4e2f9b7e0642716c7f10e4538ae3378e298f7a1efc3f14e2786563654712c3550e5a388e3fe876c9c4319dc35043e583120f9428547418a460dec24b45a780c61d043f386fe8b4b169c2d284c49c3f383c318801b0ac9124e0df85a70925387601c80bc9c37024c05a4e198b3a380270bc5770be938562e88093047502fe04e850a817702ec00380be857b070c15e4e138b0a196215ec123057a377a708c36907da0de21ffc50b1b060ffc05e4e0f83860adc31882948f031ecc3c04e0d8a9615642fa4e0b817a382620084130a15381e1ce83d49c0b0e7c00e4d8183863602701c4d5098938062bb85bc892701640f340418082124a6ffc5cb0be537f60c48187003937ee19c83168e171fa43854df98a4e1ae2378c6f1000537de0c3831a8de71bcc0014df58b0617ca1c7c36d08220e3a6f9c3690ae2122c1bc4df189aa12623a6c40d07fa142a35fc7e70e991ade35b84f50d7d37be1b6838e9bdb01642624dd9837a37622fdc1bd0bf537ae3f387408e8b165c2de46f78dee1d126f4c5cd0b9e142a3a8c1bd0c62161c0ec800905291be637c87509bcf0db402185890715379636a86ec8e9f0db402185890719107e3a187e90e9d106620f84f30831378e26c83d49bc31c343bfc7d70efd377e31882969bbb06f4021858903a9376e2ed809f047537662c38631052e00240ec47c38dee1f0c2a245fb85220a4c004854b03b117de2fb85490bf5375e3fe872c9bab165c2dd4dd38af616ea35ac5810d69374631882bb0cb925c64b8846908b637424b8cdd31ba2112c4b84dd388c6115c58b4dd192ee11444b74dcf8092163c0ee4dcd845e089c2be85ba9b97027c2854dc98c6215e432b4a158fba1f7c3b8478b8fa61e2a2e1c5af142917062e185470b8136c60fb81eb17c10f162998db0877b0f141de84c49b8f17543054dc58d2e1a542b243d79b3e06ac0c1801c87a30f5c25683d089270db42498585071d1b4e36986ec8bab17542e9850a9b8713640b84dc18f6e1e6e3f8879a9b7f1c8c6dec7f10f6d36ee1ed83f09b730f8c221422d837a06fc1164db78a6a1314365850a9b6b0bec0a181709b6714cc1cd83dd08da10f26d8c39b088136be34986dc9b5b1a3435e4dab84be0c726d4cbe317da07ec5f94da78a6205fc341819d1b4b1b146d1c7350f7e20126d0c17b060d0c662ed850a862f0c6428483169b3f05540c081aa9b3b15e42dd4d9b85e20d526ccc5ed0bde15926cbc28108c602a40824d958a6205d46c64d93850a0b726c8c4bf095e02141e942b1850a0ac26c7c36908ca117c1bb4d8d8656361a6c5c6130c1e35626c4c52b0992143c29e4d878296066a6c2c51108c20fc26c1c091012a142a6c0c1230529) (ReplayFast.packedGroup 6 0x3e9603e8381079d393e6eb8e531b0f393c6c344a7894e1e2c1dd4fa38c723a327d0c185035531162f28c449f3f15e46ce85530cad3d6634186c48bab18e47ac44398baa10e41f34f9d873610f27cdc3e1082d3e661c9842c9f2f18fc2d7866a9f2b15fc2f94f9387be142a7c8c50f0c7e36246e0848c9f1f145429e81750f6a375c0cc4f8d8f361edc29e4f8b8eb2364a7c4c48f0f363e1e3db853a82ab055400e4f858cee1b127c1c50708853e062c2838a8cc30f7421d465b8cc2152c32d407580ea12427bfc3931e230f6c2164ebf8a1e18fc755c53b1b82124274ec155025539c624e8de7059939062ef86b68df71bec3d54e3b8af60e2a70fc5211cd1384604980bc9b9f010c2c481d89b6b38a42a04db187b610aa6d3c3dd08791ff61fc850a8fe31bcc38047eb825a3a3a019c033006e125a24ac48109291fa62898e408fcf14ac74e47df8a5639c21ebc53707ad1f762878e3a8faf0bb478847d389a23af23e5c1c31c3d1f1e17382b08f8b0cd46d347bf8a563aaa3d9c52b1d7d1ec62b68e108f5f07d46d847ad83fa373a3bcc4d71b690676298819c8a8314ac2a0428983760a220eec1b903b90dde1b4837686f30da41bc442d8a5a10b2248c47f0921123623f848c8a7f14ac29f46c58a5e1b120d0c531034106662988198833f14c40cf46c38a5e1b0a364c52f0d9110ce2968432886314b4218442b8a5a10aa217c52d085d07260db81c88ed31de43b444ed8f7e13b23c3c7bf0f0d1c6e3df871a8e531efc39446f58fae1bd2381c7d70e051bce3f486f28efb1fa43be473b8fd21cea3c7c7d30f1d1d2e3e9874a8e331f4c38c47a58fbe1e923d4c7df0fb91d563ef87548f4f1fc43d3478d8fe21e323a9c7f10ea51d263f887488ed71ff43d447618ffa1d8237ec76b0df91e0e3b587828e271ecc38947058f661c1238fc7cb0e3d0e663f383988de31f9c378470f8fce1c3a342c7eb0d0915163e285448f571f1c2a244ed8f6213b23d4c7ad09d91e9e3d784ec894f1ea425347a58f4e129a3c3c7ab094d1e163d284a687331e141cc46fd8f0e0e62001c6fd00051bd637a80029df31a0c0bf8ef88a7314ac29c4f7d8296066e298819a8a7714ac29d4f7b80260a5a745c4d50a463a2a363c52f0d8d36362988d8c9e17149478546d98a6a1b62740c1c31d0137ce0168df29ba3161c6e84ddf8386377a6ecc2bb1bb11d4615d87509b5f14d46d74db98a6636e20ecc1bd03b1075e0de81d6870f0db41c3438d86da0e3231bc4850c6d04ae243812a83a706f40e941d5837a07520e8c1bd03a1079e0df81e6893b120424e44978902125a24dc48109350f9e1b883e687130db41c4438b86da0e2a21ec533087908ee0e0823a887f14cc21f443b8a6610ea220c5330881110e29984428dc314d437046dd8a6a1b7214bc1c3052d0a660e18298852b070c14a429183860a42149c1c305251b6e29a86da8dbf14d436f4e958cc63a5270ac1c11c29376e0e08dda9b3f14dc6cf41ab8a6e06aa7bcc473079d3dde2a985bc9e1712043278f0a8db3199436c4f75855a0abc64c4eeb89162e5a3cec6470f391cb639687fd1dd53dce13f86249ee3148473e4e338c8e38ca7b7c1751d493db63fb87918f7e1e423cec47f0a421e727b5c79f0fed3da60ba81909ecf15f42df4f658cee14843504e318a5638c27b1c53702a20614060834503551e7635081330f3938d629a86931c6938ce2908e329e9313442d88f490a7b14ac29e4f618cfa3b523f7c6770a42190433787db0fe21fbc3504f5f8fb619aa7abc2f50b6209f47ab4f5d88ca1892756c1bd1d593d6e19283509eb304b47464f5786b61dc43ef87dd1e491a2e34586890ac93d5623784149ea713dc28486bc8f131f7c3c44f519e7a0d427a7c7c11cfa1cae3bc872a9e9b05d46c347fb8a561a0c29e87fb0f693abe3418eae9cc71454341817b066a398c7a5c4a11b493c1e34183331cb51ef678387bc9e931ef43df87e31e493ae626b8eb89e8f041410581029e8b02cc00e4f4389a23d0628a8ebc891f11fc2474f3f88c2312224ac4951d160dfc2fa4f3d9c5a1dba79dc5cb1d9d3ce61c983ba9e6f1e5438a4f35837a0b1a799c13303213c9e1638f27059138ce0998e329e6318e424c46fb80061ecc37d4eb98ca63ae224cc4810a4a1262797c18907c2142a749c5311d7e3a4c3da4d878a620cdc6c34f2d85de19ba795c47f025a1242391c7b70fe21c8c0c94f298b6a3c92793c03f03a93c9617786709e4738b438b4f098fba1f7c7844f0d8a3e3c323cfc7bf0f3d1c763bc871c9e431c643e9877306b51e563fe87949e3f165c3054f1d806202d278dc4eb09ba064278cc2a703213c5e22a85150a560f6c78987150e321ff43e987950f7610b424f853a9e2b11fc26681330c8a146c2484e8b89023a2a789c0a9089a04123a0c4810e813c4619683549e1f14ac75f8e571b351f463e987d09e1b02a40ca4f0b86fe1252784c77106b537c624085250ca637c2783c7bf0fc619c2175c2eb06a93ae624085251d7136a665882111b513c1629386ba9e071ef43df877506b53c0617785b10ce13bfe29386bc9d3714c474d4efd89023ae277dc66f1dcf3b9c3f74ef9866a36962978da480eb01d43374ef78cee3bca77ac145027a0072779c6411da93bc62d783ba9ddf149435e4eed87ba142a715c4d11b12)) (q (ReplayFast.packedGroup 6 0x161c0e9505fa23202b4053895694e3445c292850d050640cc76586650dc629c417e8d37059e3512538d11d1abe29c42d88a5e94e316c4539899f14e2134482f511da0b616f288cc9110156270a88bc28320663b2c371836503660bf40b5910f0a4e12fc25786870dba445c88c81c10bae08ec00380170c120744767847920b60f544b8911b994230dc1248cf8a233423c6648c1d2216093466d5117860630cc12382431a7e442c64e5115849e321a889c03b03a13cee76584af0dc61a1c36e90310d761ad479d50339d9612bc37183171dbe0704818903306da125c0b28364a2230c0c619510f9d9612d425786870dc614d405d8527220640c2886c0ef01fa3f9e7f38198a217172c2c190fd03b144266c18fac8d6b149432786b51d0938a67148670a20f07f463e47bd89a216c43de853ca20b004c0a351039b06434405a51018032006c76750ff8b06074a87ec00b001a3b3a0cac0a712b506360c684df032943ee28990f989a214f287bc5110a7543d6288845f0a7543ce07180dd00393f0e01e8fc29b0b1edc3c68e2d0a2a3612878c61b1a0543be01f849ca1db00fc0218496a0ef052c268833720ee43ae828853ca1d3344c08c8c2a9b6b13442328db51d69439e289853aa1cb18246d750e38f523ada870c57f0cb139161b18e44a1bf19642c28496a1bb13d427b831c9b470cdc6d18f4ca1b707842d44d9f8d0e142a1f1c47b0e8211e20abcd9f02ae06ac1eb8507074610f20abc4c102ae10f41f1801ca1b3141c0d5474189aa1d0286bc5cf07cd435626a83d4a1a715442dd50d1807200f424b50cf8aee08aa866c1df04cd432e76786de819f033c069801ca19301dc036801ca18f00ec83f50c59d2e430e36d8ed39da61b72860c69d01563fda821c14b02ea0cdc821819a9f0f0dd42878dbb0f1a3e1a85fc50508290cee19d8185063542f625884c107a503561d180d5087942ee0048294a173097c0d550b78c8e1f72248c50f09213a760c08e9c80eb191403a42b19e2a04cc15850b5886e11e284fc3db085d01d609980749dd31334774509ba136427c7e950b38d1a0c6a858c5050db942be2ff86c6a15b061c14a50319d961a1c33186b920621aea855c635052905560ab8154a15304cc28d8645214d3c1e78387630ffe3aba853c4cd00e9429634386b88f0f1e1c3384ed18a5a3b42253c52d0726129a850c5e52141428e054851f0325428633e86a2a137052c84d509f8e6a1d7a84ec6411ec1426e1988d92a133144c77d44ed89da1fda84bc5eb0d451d5e12f86e085631d5c1584efb8c823bea84ac6410c7e2afa847d08f212e42546645097847a092460e50958486307a847cc8b211e321a849c23d0496336a848c24519f9423e11f8c16a11b00fc845c58703b1422626e853ca10f1b1c72a853aa10b0f1c1df84c4a107166c2cc84c4a103181c21f505b8af2416a83fc58303b141f61ba848ea0f719144a750798cde38a6714853aa0ef137c26e8da48eaf1e7c3ab4efb9df63b8a83ac63f099a19ba839c17b0a42064a838c46b0a7d41be28a906d89a2403a7b4c5151ed11f9e195814b0fce0d52396c72d1e9941ae0bd81929b83370478a50699c5a390a833c0e71b65415e28d90571b11419631f86a0a0671a1c19e90331d413916343835d1c8a3b2c35c86bb0bda15fc76750639c3e4186723872e9c8318e4720505f82661914174807480071e0c001505d807602d282dc5770d6d41662e88df4a0af1edc7168f68a0ab18c432e505383b608ba828ce4f0f69413e1b8850aa09b18fc76a504b85ee08ba824d03d0a79411e19c8364a08b143c29d50439cc236226d1cda30d8d3916343835d1c8a1b72820c4c3035540fe6c4903d866205fc3da8dd71ef91d763af875d0e6a40ee4008d86a07300ec0ec50378b6e16e42b2503583be089a819c6bb0afe3b2c79d86dca06315fc32e502f8b961592816c60904dd40ae3d5878106ed40a6349831aa04f175c2b24fcf81923f3c2175025846e0c72811c0c90331408672385190d41407e00281e6871716041c5501d82ea066a80dc14b1df1406633e876aa02f191c0998c768f0f1e1c3f14fd99fb2066280acf130c220fd2809c14b03311da618387690ff10f861f0841ca0233da4807cdbf0a7940363178658a017023c05a50098f5219ba803c6930dc1401625f83d4a007166c6ce5001873610ea7ffc7a91ffb0ba433746738b620bcc3394ffb9d1e3fe631c866a9fef139c1fa4ff59d0614fa7f9c3db0ed53e361c98db089233e342484ff1871a160420d40e18356036e06d80e100393fbe3dc8fed8f5219aa7f5c1df00b53fa62ef86269fcf398429d4fe5886203cc3124fe3895a13040b84fe181d606d2739c0c101e639cc2214fdf8c12110a7eec5891bdd37261628dc905993f6e3cb87ba9fb312942164fd7889236c27eac259046a089c0e5801c9fa70cc40bf8f7c9fa317fc218842f094a3f3e27481989f9b0e6c23c4fcb8b9617d27e4c4bf08853f1e01e838a9f8b10ac76686c29f87023c05c4fc18a0a10727dfc0a108393ef606081aa9f771e3c3934fb98cee3ec2625c5e518953ede34986da989702a46254e7980aa39e27dac68b0a153ece20580b89e5718e47954fb18bfe1b0a1f8c51f1c5a1e341f84faf82e6063a1f8c18f09d20fc27d6c03901693eae2158fa989ce1b0a7d3c2350639) (ReplayFast.packedGroup 6 0x5c2754c1e1044d2c2617d84b900da40d2511c2fb0972288c8c08255044e04548a24a378a6614dc51b8a3b089228d2580c5330a6a2c4c584844916012efe29a8537097512e65df82fb097112ee46a88cf20ee21b225ccbbf097245ec8bc44b9977e072c0e681bd228a0ae41618a2323260db425c81150216024c8c68ea8897306f41a684fb09fa0c6c8ba836d097618dc8ad85d10aca17441b681bd097212ec12a825b0b5245dc81b811d232f100c6f35193a3260d3629a85370699464e11a82b909f613f418d8bbf04b612ac16184ef1d0a072c0de91610a6a14dc8bd918d0272007446a88cf10da211482188caa30313f427d9180944713f427d85350a6e0c7c1a6c34d14452efe2558ddd09de464c15f8497058245848cb8b5f96be2efc2458baaa32f14d429b9195961e2c2c83b8a38a32746548c981d4a32b160c2c3915ba2b62f128c9c03f006a45e28c8c2b90635463e130822ea2c345845e247ad83721eb28c6c4b9097a3faa5e5c11701692dee5bd8b9b03d607d40fb8b73168a45dc5e54b6b847a2daa8c5c00b017946265db8b8b04962daa892c03b224945c68b881c8a30f15f48c2c03b03a9460e08a81b4a3030c6c511517f96a645f68be8b6a9447288c5d3517d84922e2a8bdc53700fe06d25f1c4d317c545de2be9176a2f312f42558170a2ef088c8b6c03503a9087610e916ca2eb13ec27e825d063d45ce03191718e0a1cfa8b7c5510be9456e27d84ef0d7a456a8b0c34f22b9456e29a86ea970727f483b8a0096cf2dac1008b42967f456c13345a38b46079a59ec1e916e607ac1018b7b22da2f2a59dcb3f16762d941028b3c9677082c0ff8b3a967f2e0c5b38201167d457e1e5808696ef242c49090771239297629a853714ba2bac19b8a2e94bb14d429b8333066229720f2c55503ca00725bac59d03cd28fe37686b8944714d429b91611446457c51f4b6396c62e0c5b281ed16e92d8e8b78b6303fe2dda8b7c1f303d62d9a8b6c59d22d7014c0f34ba181322e828b4d0771311459e076804700c1459627784ab05720aec7464ba18a6614dc12b8227021e2e82114c22922a209ba8b1c4cf15e1458619685350a6e0c941958a3094470cdc1998a22a29f01248a7515f86622b4a8aec5350dd9455e2998537011e455a8adc5a30c154566205811908f1455e0848ba0a2ab01348a75153809a07728a8c5970a6614d42e5860aa29f164c0ee514d809a163c0ee514b82ea14540c751498a7e150426d849f085941162649044a28f1c8c29f51458a6e06d25d0c05101d12db65b68ba11706080c5b342e382960cdc3ae82e2a2870aa46534b6d96da2e541038b6496db07fc1068b6ca283080c1048bec9bc300a41bb8de1015d016602c8057087944e63c18706a26f0e4c227842c91cb239c472801ca26718c414a4b1788be2c5a890c44b08a22c6258bc45308ca2c5a088c43b0886044423e4fb58a4e3ed288ec4cf089e14ea88cc121012e0072883c4cf0a813fb626985af1fd943f622985ff0d86200c40287971d0610ac24f853a9cb3145472c853c9f0f307c645824f19f93cee2e88ecb8b0617d2544c5b10b5e2a224b8c03b01791ad62d7884880eb3b2c33186e30d6a1adc4b880750a9a1a1c35d852522321972769c2fd06c91ad635a852712e201d42a6855b0be91f2e3e887ba8d6b25c403a8ecb0d0e1b8c35c855b0a9a199435a87cb06c91ad635a86e31a5537be29285271bdd25c64b881c103860c5c0de801900161ad476584b50dc61a1c29a82431da6448435d4ed38016005429380bc92e307040e181bd0d6a090c2c2c00b002a02d203acecb0cca1b8c34386dd06ca0bf488e8ed3226e18242c280751c8a11d40d989711a9d391625f84af1c8916162c085850d6d01d637183650d0e1b743048ed3226e3b2c33282fd223a12fc25780751c8b0f4c1e6811b08f12f8e22c8f8680eb1b8c3438ed3226e1b741b28e450a1a3b2c79d82fd21fa44cc17e82e505f205ac5ec8a6317c6191403a913897c72a446da8a8680eb133403a4a638b5e298a5eccbe3040607dc1078bd897c7441c10481f117c544fe89f8d02a20f441c5ed513f9952092462050fd8cc644fc35b85cb21f944fe2c382c10cb944f666c8ca3047a33ea89dcca31872092467d4f3b8d0e1b8c2928ec91e7544e64d189a905d244ba89bc5270bde1aea121cc95199e090c6165135897e12bc23883cca23f447c6545115859a048c14c4ed39d961b8c3438ed2848b44d488a8c1d048a305a88ac247222944d661d8ca50486336a899c6e30d0e1b743018ecb1d9e1b8c3438ecb0cca1b741b282fd04b2079c002800f1c8a149c05e908f03a20b04898c5830d6d44be268845f20f144b600b800d017944ae2d788dca1fb160c87e81d4a25333d464e824b1a7d449e01a91258b060752891c2f706c91ad635a86e322330be41b2510fa216119422f88d6a217237422888f29d571324755510186063382819cd3d06063362818c71d0f8129c605481068d6b0a0c76584b5095e1b8c34386dd0a6a40cc53890310d761ad42e5910b21fa440488c910f2243423c0d88d830316382a88cc6e30d0e1b7435d85cb038208ec00b8f3aa21f29c488c8f3b0d0e1b8c36e8ecb0d76442c88781c1211d447e620824319c14466141903314e21a1c37186dd1d961aec88585cb221e005c11d908ea22f))) (q (q (ReplayFast.packedGroup 6 0x48c2919d2010fb21f8c6eb8e832463363426f853ca01b196c28284f5201a0e0c2bf8414a45f19d476a522d8a2614f283cc4d120f13c26178920d04fa3c22915c4a10cdd10d621a84c49c27125c7098e8ca4530f641fa522785da0d6a804c4a1201148963e887269e231124788522389a20bb43f3520d85e64832910c5b10b5e29e290fc2e9128d3f563498347200e3f5418e521d8292370a90bd217212a2b0290dcb371d722b0a90cc51d212d485e14d90950c8a2cd2328c6510c96159290ac5ab242719ac31386390bbe36b236cc6d90b751bde37b870ca4230bc4751520f8b563fe23c9c46301561e4c904520d8b6219b22edc6931b960c741f3c5db07cd36ee2268dbaa0c341847e94e0586de3812905c93d0c7e25023c9c1050e3a1e4a385c70b0e01482623180ab240f17a41fa44a389461e9a902c23d1951480e33b867d15a54806176866ea3ff15dc2dd45a78f5a01242d351fd8ca2192c73551fb8c9e3a326d8c3db0f2a1dac2518db0a3f3326468e82a318dd1da63b48e68a3ef15342af86588b4b16940f351f58aaa157c33391a2a3e7153c2ab85baa3e315342aa85baa3df420c2dd4fdd8a9e155c2de438987860f04118838780863f7201bc389070e379c01b857b046147b62a485510b7947ae2f486268ebb1d7419b82dca3d3072c16651e7879617028f2c03f20fd445688a82c6a3c715242a58698a3c3048c14b51df8a9e15742fa51dd8c66199a613c5e904f602ac6135133a2663a82614c6ad18510fde2e8823a87e70fcc26d83f6a3b70cc419b8ae89ce3194c7384a638b62298a71dc3c11c753b762668edca3b315242ac8656895712ac28551d78afe160424e51d5895e1b8280cc5312031474e26684d3164147467258a72a39f0e7c1ea51cd889243da2cac0930171019e16e82e105121654033503b8e6240ea8e5c3a30885472608f8288a38f14cc1cd8d8ea38b026413751c381ca00728e0c33d1b5d46fe6de8e689f0b3e143f64335866a3d627e6c3d31f9a0f428dec1990182110a8ddc6090dc214148dcc43f08860e6c23e4f859ca63e126e5c5350d26372c18e4e719d1a135473850c19c8e1e3428e85eb218146de0de82c480fb01f40e58226892b1af426a8494a36b073416651b38bbe18e435e51b18d463fde26e8ff6a35f13ac72e51ad8c8246ae2f2869e8f231e443ea51a9a352190431f8aa6a3532aac3228b0ca34f08ec8d2c54903b1468e1b784830989188e2f48622a343144429c519f9c0215dc8b7519d84420f04022412b851604aa608cc2909163042095c14f0255466e0a9805a9fd70e7c7f54d3b99ee34042458c6698e331c469d848b1a8546661cf805a9c6b1bbc71a46f988c6117c225897c8a8b1ffc3b1830680d3213c428801c80cf1be42a2400180ce00040344e378c8238da80cc17f2031464e16682c50c620a626dcc0df1b71463643f88810039460611a80b8a2f703647cec4711f3945e634185ff1f8945d613c8352a2b7198c14a515981b21824220507d8a5e394c3d184e30d89145e28b907ca2af155c0df81c10aba182c13451458a2a43aa850c51d214139260bf8e48a14b1b8c8524eb5899e3ad23f4c6470fd107960df81e4a243114c8905141840e4502755c50f1d55450e1569142a12308f48484fa589aa3e927c8c4c91f211bf61b586fc87330dac1cc512f8b2e38024b8c09312e11ec601487b09f1313242878f88a11b0b0c8464f0b89aa3c2a82bc68306521b12809c28d1d293afe2668bbe9c3b04cc82b4e038a7211943dd87d10c4d363e2408e0297b3113c1c9842a8873142c04d8438977f38cc275879c9743061429b868d0a4e142a5cdc3db226d2e3e1a0807496e70db41b785550a9a13545b94b7b8aaa15342de4b73879a0f3c04185bc96db18fc6be4b6b88e62cea5b3c36d0abe153426b84971d0a050c32c4b6591222d8e0428b449613144489747af97b22c243d78c8504022fa25a2c36d06de13641e94b3d861e142a22ccb3d0892116446c4b3d91c6113c46b4b3b86da0dbc04084d9079d2c265ec8bf3191e07bc6584a238a1e1c8c82246a591de23841ba89008ba7165c2e985648d3f1a7c26e86a489f7134475f44b98192404a171c7b51bae404a114d0510a7d087610e800d22fe2c0403b8093036602d210ecb0122fe024c8c4821d144601dc51b8ba1045209640ef8e1509f613f418d828d051617440e084b905c5087603b917f23122c0451b8a2306ca024c10e829b16122cf42fb86ad16752cf65b2918922fe14cc1f4840b08222ebc5c78575005e072439f87811b1e0ddc2288a8c967738741664b09a3122c042e8917f0a6614d45848bbb22a2182c5d985470c3e17d42058bae961346248bf85330c2e45645d74b0197162dac5bf4a3786723852511cbc506c601da10ec077043a2d8c1b18b7b043b288c10e807706c62cea511c21d16e62d141008b9a843b01dc10e8363167a2e6a25cc4fd09f600c48ab826d0126007411d828b0635087610e8b6c80ef12e48bf8b8b00ee451408a8b6680ef458425c917f00ee2a0429b8a070a6a0e3e83b8a84869b00f42c0838e80ef0d3403b914485c708c4113859d03be159400e857900720b3203bd16105f601dc5848a2303860a2c1718bbf00390b8e03f9161097202c4511828305f6089c0ed8119175e2c041718a3680ef12f4255803900ee) (ReplayFast.packedGroup 6 0xfac1d88376854f31b46318ca7054e3252636d30118da0a9463b5301855e0a8c694402b8ae60abc01581c89c0b001c0ea407189b2381400e8071079d0d0e1a18074998b1e546eb817519894bfe04084d90a460dec3a0847324b60f3c09d8e0501623e6a09ac11f0269012e0258064a5fb30141da8d4ca5f70e741e946598af2196297cc12103154bde2ff9014a5eb143c288851513d10b8e28a817505c5282e50885e514150b8e171853ea5e7144471452ef9102218c17492eea5e3147c2908b2c9c53134471452ef89a2144c71452ed9c5a1edc29f5099941e280c508909914094836320920c9fcf05d426885151fcd4bae2688f8ea5d3118405592e79d9a40c68188104a1730d240c28fb71b5e130c85c5139800244e41bb52e59b7e3dc27f7c4d10b5e3fbc29c52d3806a15f40eb4d159a2a19a468d4d13a5a634543098d12a5a7185c30a8d7297c702ac5f141a182fe052c19881a0a593011c00f80ed00c51eb62b487ad258f0ddc3be87429e27115496847a19e2a04cc3d0872b0319093e1278f12a38b471411d4dab830a1a4c6d58e909dfb135c77e4e7789aa39da710c72b0ff23882960c5d904750a766948ca7053a34d286fc4d10a8140563ca8e53085d3fce26b852321be3a3a7c3c5d10b9a0c7279bcc89193607dc63f424f849e3e1c1248c3a849f093c1258c1e9e2732949608f8699571e546eb8caa9d9b1444230853e88571f343ea87951d0614fc2a084db093e10aa364c52d0a223fca219cf371e2510be7d4842e833f115496987b5258e4b220cec19f033a129427484eb08663b34364479987b61134064851f015205d40cc87990e5e1ccc3c6871920294b8e1da8376a5c303ac94e846915e54b7e195814b02ea066a96ec2811e0641c296dc4d1213139867e98e6121f54b661918e64a5af145429e51bd829213048de4f4b82fe1a0c7a58540a5ab17fc56952d38f2a375c7e744318f2e127c21852c98a7e150426d92c8a5a3144c29f52cf8a264a227f5c0731fd54a36264928ca3a713448e945178996145a7fdc4d31ff53f9622b8fe49ce703d473951038902440a966cfc90dbd46fe28991bf245918061ca85e10c014b2e15d86310cbd0cd672983349b4b052c6d252c989421e62963c4df0a7d1e660648799085d4b161a39006a587161c32f4db9874236e2960c24d182d4afe730853ea57b00fc0ec52bba11a479435e52b98afe197a95bd2b31a05324e644836319250e0e845838303b14ad61b8836d0839314e33b86a2981f303c07c8c52a567092c65452b1890e121414a4eb38afa085c75951cb87ba472a957cdb3154949ee232927aa36b0bdc8da4ff59fea2012956c085217945662389158a50b0bec942521d85f6021490e52ab897e1102954c03b0b2942f626c90bd02e14a9e6e48230a54b0bb41958358a547030489b504f8906413a950c46b0a814a7e4b0845515dd4a76232846b12c14a6e6b18cdf0482340294cc467089e259294bc54d0abe1972339c67314d546de0e191b6a52b25ac75c8966a52701c46e1529187ba10fa947cdbd0d454a36287848ca517121c2428298a51319f4943c5e70d451f9e0ef919a82fb1f9c0be5285810a370a776c5331dd9470e22a80c91fb31e546eb84eb09ce3f621c2c385092d3f460648fd081bf037c8e14fcf81923f3a8f5c27b23d5188e13d86229f9f3f3c2528430a507179c940c27b0c4d3b5e76b866a8777182493f405f80be0eea93fc3dd08da400293ec347218533161ed8cab81923f62603cc07195607bc662514b8b5e380a807c515201e452a93dc45315dd3ac625b81531d6149e617490e2a4ef05d47be4dc19b82362293ac6391ff9420e84185bca0231454808527389a245127d3cdfd1f4e0072938c5151e9149be6c180bca4db3a3424e84d51bcd47ce232845f15d908b68f9822ca4d718e49005269804615bc0e452679c9a3c6c1aa41238246499601f8146a4c70dd44744f5d8b5e3d72930c12d1cf93e0624b8f811d193f5e1c991070f6a1e547eb441f883e0d5292fcd990d7949763b7835a9cbb137472e412b827204aa20fc4d1083d496e26c81411ced107e3b687751ca63a0c20f525984f2340a78dc76f1c5a3c6a92bce610f65495609886faa4a707d48a747e785e213443f3515987364562928c1c303820c5a777c6531ddd39c62928e70a04319f4810524f8f52134c33540d581aa37f2906d20d0fb6391c8d6524d80ae079a925c5810afe3a12924c12d1ed149163208ffc8f331e6439b81989f77491416e8fbb1fed49162909244a48f148c28552458bd60b7477286a29b4f11bc6d352438c72126a920c5510be52c6e2328453163548fe91d87e2a47b179c6b1523b9d0643ea91cc55d0be548ce31f8f60a113014400e4f2989a63ca27f8c3571c473cf40c9463b9c46415a20fd0890d8904ae0c3812a85c33fc420b42dd8a3e02b40c942898c7e39a20bec75f09a248b43e087770f721ea43da87591bae0bb4195814b05ba48cc6c682e10ce20d640cf863b02fa01342c781f70512107c0ee43838706127291bc28106ad48d6266863f240148c60538192a1a309e41ad4e77870200cc86890ed0089066e73b819aa363179429080a908c6064c3c7c7270e561e3c3fc91b09f1b111c7c64edd8a323b723afc2ed1c490b760a582dc8bbb0f7c11b85dc85bb0b743af8e830e6a)) (q (ReplayFast.packedGroup 6 0x222c2d583a9255a236280ed0a50f6e38b4426869b035e2d9c43a852302ea0b744714e2fa14a1ee43d4836d1c5e23c480e86390c822cec44c50a5909a1ecc479501d91e613443374e2f909a23cc26892d725c61ee26c6c8f309a204b42484d1f89a212420ebc8ab03ae23e40d788751cc223ca0ebc8f31156075c47d87d30a2a21320ebc1d7113222ac1a180750d0e1b8c43a83231d9205fc73288f099d323c465bc6391677135c9a141d79156075c59d88f0992f14547174b3b85362cec8fb8c969677426c43a83431675325e17488f325b623e429290a516772cec47d41d78036157c14d8297115600342aa854d00221224322929705d20a1468f82fd1116079c0eb8cb7192e07ac6744c4584464b4a59dcf071099209e1f488f30a2a00342ad80170a9a054443a81751676209c05b80a9203a11849a6832b0662231c455894b11f211e42f88c4496770fa44798b3b269e1ed46eb8d8d0366231a9a7c53f11e52cee2228b3b08b140760a4884d203a1cbc7169318a69b0cdc47d5031a06214ea7dec1731f794d2e2928e84a603046405d52cba6021eda898c58725953f9612d83649f2f03bc6304f3987b217f48dc4f2788d61cca265c4cb1f2d3a067f28f389cab1a0c3628e5521f132d6160913103a92fd679a8f2682d305a47408bf519c607d465a4c8197be07d464053498a4e3bb28d7c4530bfe46ba7d5c39308a217fc7d5534783da33ba982d3050f814cd699a8ecca68b0b9c96e4dbf81523b346df818ca687050c24d5341825a404299fc2ed0ce13f1672990ae894719dc22583db1f7217fc2518fc48c7717fc31d86c289db13b485051798fda428231dd1790947128c3ff442f865218ea0cec5ff085e03240ce533d82961e92876d0ed21154cd66df90a29c1b3d3499a872e86330c6419040418986364404280411b8537e63448df91c190ac632282e905614cee33182929907009464153399976080c656533788e6106a99ace2d21454cce39a8fd2a663005c00d818b209d399e1928e669c77101471d43ff807a0ffa997c57b1f8d00860108064a65b135c742532b8a963602913c52321dd197e2ac865e92f727a40558828900f27bc40389ef035a25ec59787b30f821ddc1409226a653036c1eb532785da48fc83a53259bba126a8a3ca152401201e7608a4c8e6f3b8c7728f708e6714540bd80a7228d10be39b88070e661e5c06485ff085d43be02190eea64706d4990c1511f4146be8d7904492934ab44a450978a42425a7d4cfa917b14c7e28a80a704ee4c3298ec5151cf9124631f84909edb3db4351521985ba13ac90c52cd830a142a858d0b125994c6e324868d1b020c6a98cc175214536ee28f80a91b754c5e7a7853aa62b1494285531382a20d147d0531180f205c2987ced90e814c36818853e9cf703040778e7b03554c2e03f8170a5c71ea483a471b8e361dd2953c4bf079d420e2be9082a4e30ae47404c838ad24b8a603c1850d260d2418e41c5838a320c0fe8c06838b07141048c0688670f6c219842ca4830d2c07386e10a0a142422184c103554766958850aa127376c2e880bf04754246118822f0396077c7d34f738b623dca804c4791d1611ea799cd071e653e2e0e181c106413bee1f7860d07711d9633e864105e20a143b284df1dc23bec3f684a11f151d96183875b20121d9283dc27904ea09ec49d4f7580ae09a27b5c2e9112d3cce7998a1e9a0f19043228a549a0b3414684860d1a0d37861da8de09e6718fc50d4eb18a8e4902713d1d91f29325664a88289b17053c7584c958c7e41ea643cc871b16353c3068d50990f354c6ad86191ac131be637909321223322637cc8b194a090464349838c7e387c7b58edc930302ec2938d8292ff002414c49739ad219a46af4967881602ea4acc95918dd0a9615282a105563252152cc99054a34724accf751a69252e19e8074927b0b9c713491b8a363cca0afc16f02be1312414c93d12964c2c4b389591236260c19e807513021904414892f8cb635a248dd30b12ce246c4bf84d1035e4514497493d92e624f448d927112fd25ce985896712b220a4415c339224520a64ac930b12ce20ac41481af125e052c1b0836312fe246c26890771f1e4b5c4c180c10f721a4c37187a91e0224f44b982e9129604ac95385a11f4e466e03c8e9e8b4301bc0ef919b04de16846e652a78256021474f8fa702a63faa74fc13f03964a9a4b9d30b12ce25fc2688959035e24bc83b898312364b5c3dc87a91e0224f43da86e313021d64349836306c2052c41588291b6a19bc33889730c8216ac042894b045e08c40ed81df03960b7c6fe8e9ea50f148494350f7a3ae0c7a731c0ad0bd630ea4acc97f12b2398c4c1930b0682259a4acd30b12ce398c4c18075130225640d78e61125d398e4ac930b12ce246c73181af125d36f66de90f68a8b1a0c19982850a8a3aba824c5152091368633e8da0a6170bb44bf930b09a214f43e0877721a14c2e4bf85151235397e2688e5ea61319dc74cc2ed1d314c1e3e0877705da43427c9cf930ac91f963f293058eee4c0a91dd23b26070bb475d523ba4761dd23b4c67d0ed146be80a87b48ff713443fd47df8eda46bc3ef4f4b9e960cd43da5041a0821b82980ce2d05b93e0674187b2806700cc7c0502b86d240aa8ebc339047531b68eb849d1d1a104426a8fc687d7) (ReplayFast.packedGroup 6 0x288c73d9137085a0e5c815479d8bfe3ea23b5c5f3049d13b62d585e70c41108e2458c74868709ec60f4305860a075c21184d10ed6114c1a188590a2614ec3db8e4725110d0e22983430f6a437a1a1cdd71ca613b442e834311151dae3b584230a2a075c18284d108a614ec3da8dd70f3a0fa47e981af11551e763b584230a2a075c18284d108a614ec3db8e471c5a06cc23c878502f61e745b387ff214623ac91988e68fff20c485088248f3b14a426b851502f60db40c8812d093618e47b08fef11bd1dae1828b8f03ae108c28a84d108a614ec3da8e5309da1dac39988328f0b13641b6836f079a0f3c0428b7a8ed706cc18247358a6a2362276c6831f61128e268904888470c140eb852d10aa05ec39a89030cfa148425189070ffe0d0427688fd08fe133431f89830f3a387c096889d0fda1fcc723876b0f52108c79688e30f0a224490e912a89db240c2ad854d11e623a42f884ed0bca06bc5e3833110f91ffe42a87351206148433e817b03ae14b43ff88fd11e623a42258db122f11ffe42a8735120614840bd830503ae157c2a6847f091218fc27686571c3e23a43f68dd70f2a236c8f8912b1ab9128e481852d1f72128c3ff88e91c8e23cc35087978c7e23f239ac855060a2e3c483873511fa3ae4783889c8e6b215428d847f02f6156c18281d70a5a155430589070d0617fc7d887ff100620143d387970e6a0f6c47488db23e244ac6ad48db96d620bc22b8fcf035e21f231dc52d0d0618ea46cc34319d122ae439888111e648cc43c444f920218fc484435985020d62193c2ed06b10a2646d8288860b0c1446c81d7064e113c47c845305da0db41b784d901022dac1e9884b0b564bca227c8d9064e215476081ad10f90c9e46c844f064e22ac41748db9dce41d2455c8550a3605ec1408325014e3fc23f1c5ab16c51f6e8a3835a8ea71ea49004327889e2154227832711f911661928ff0864f113c18281d7001a005c22c882f12061bbc22b83270c723a2c80488e9016e02a4624432782f6387c19387f7025a1ca43a090a311d1116618288d9089e13541b68525092e3a143298639025a11643a987c78ede4c0a22cc7c71139113e18288d9089e23e42688851101e135495087b70f72391c3d4845910b242842898e690c723a2c425445989a20db4292926b1d09113e46c81d70a1e23e44078453050214fc3e0877705da3d6a193c5211ee21cac3fc8e68860b236422c83050a4a0db426b8eb9092e3a140968639064e134490087db0fc61d4c74187b30f8e20f2193c459060a14941b684d71d0a18e424b812d1d722364895889d05e219b43ed87530f8d0c16182910f08ea23648e991f1064e237417683251cb22122193c36d0b5e35c419388ab089e43d2455c00d0036005c00888e5208a113e3dc87a905da3ad2213d0f51fb63e32193d26311f90c168f881d70ab6155418288db0b5e0c9c30586ed1d022402193c8d908b2149c18288fd16360c9c29b88db0b5e0db400683710036005c0088687209e01a40b987b30a2a1edc71681931c063efa193c8fd060221e41938f4b120214d4674430591b2075c18288dd08a64c14822430588fe236422c91d323e2075c71788550a1e113c29d87b50f761f446cf88ab0a6e394c82b81d70a4e0c04296836d06e2156c2af801b002e16bc701841d082a043442e823b0d0e09e48278d2f1996315414c8173084e3394182876a9c07177c13c8e029157149c1b6800d06e2005c23d88aa9b3f236422c81d710aa113c8e9853b0f6a394c82b852706020dc4241801b002e21740c591611b3d38be71788d89d0317fc6bd4e2f91f2474c885912b0a36075c1c993030ede1dc471687a90f1239f41dc848b24012db622990450f721e243db878d0a1e133c1c983db06ea3bec7eb46c988f60b8222cc55f0a9a1bbc22c865723e21b24895890316da23f2364c6ef23e21b2446f8bc98b5e357a364c1d711b21bbc22c845323a6144c982853a88b31164479817b23e2075c23a910f179235cc89585af11be235c33e86c888b347c45b3852310aa1ad422c84751ae513b633e852d07b613b26c6c15123e934be2288eda99d31a1c99848fb99c2340c1208d6491f34c143d948f38a462d9a478c63f0ef2232a46cc1d711b22084467845309a206b4436903d0a81238e3508e471ebd23660eb8457119e1ccc42248c78b5616bc5b188c0915702d420b489988ae134c2d783931d011c8e053872291173f4c41b42a583ce099a14ec2a5053921d67fa8eae909b0b9c74d46c988921b243da92d0904f1a3428b41d783ae23ca277d0750c7e40843ed41d783ae231c42687b30f821ddc2779303115513be0eb88c7109a1ecc3dc87a909a20db427788f9248a2264176920120ea33a2277c1d7118e21343d987b51bae1a34277851710e916d626b84968a2f14dc0c2904e89df075c463884d0f661ee43d487b70f36134427785270a4a238c47888271e2a226428b82ed240219c424588fb05f6222c2da88d891f70db46974517909a1ecc3db879b0a4a23c429388e3104e13bc3dc87a909a2145c46cc8d909b223ec8d148759b2a21d247dc1d7118e0db417686710b5639120ebc1d71b1a23e44a588fb035e21d483b88f29b1b0db4479852b09a242943da87b70f721e6c3d48e2f05ca4074478847f0c7e363494681af10ea0bbc0a5866b0f46)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec64747978f2e4ce40ff820719611e5e63f8c7d041a3212398c1eb03e24d1a32fc5490cbd171e2ac85490536197225cc1d303a21524003823a872f294c31f8a5883af152c7bb419f8696182407390b124821b2c820419d8c1205441a580e7248206ac25f8f82814b146c0528131031d057e0af819d072e075c25c87b30f6a375c0cf8d9511a5067e1cb84b902be067c0ce81d71d82171a342c2fb2615171e0cb87b3036a1ee43d4851509a241dc92288d5112e38d42618f49110e231c03f88f10cd512e60af839703ae3b0446741d783660e5c2e387b30f721ea43da8dd709a2057c0ba819d03ae1a1425c879d248a20c225cc4b910311a163d987b90f521ed46eb851502ea12e4268836d10623d2440a86211fde19ac3f188228c4318e431f8b3b1051171e0ce890302be0e5c0ba819703ae157c00b854d002206cc074882f0192171c44e82f90296408c3cc873111d21ea4479865711fa14b462c84cd099619ac17788dd0b562d922e3c29b0c8247dc62f452d8f2e240a1cbc39710a910a60d9880e872f06741cb884b03ae216421284d1239a1edc72391aa884b0db431c86410c7e20f459d8850872f06741cb88f30366067442c8011002e006c00680690c7e21540af81d7101e43ec06484550f6a3f6476a439790aa06740af884502fa21621b3d2cb23990c162ff8da2833b057c182819d1d8221520cec305033a233a182c19d0d36057c18281d70a5a0d9c268880b08a615043da87b70f721eec3d487d1103a202442281750a2a052c7a492eb110e231c714866b1ed63ae4465847f0c8618f43d183970852109431087a70b8e1f0c342481da446057a405d07702bd04160538104833b067c4a5880b120e06cc0eb815f105e115c19b819c9017067c4a5815f03ae13440d984530a821ed46eb8795101621747e8880e901705d483b84b91065145e83b885c833f0c140cf815f117a41dc45a419f860a075c0af8517101622d422984d10dc622dc289853b0f721ea43db8e470f6a21040d9881d033e33148e188a911e63b5c31f88ac90170c140af88a51d82210228bc305116a0c1428b88a502be3a4c420479d819211541714517860a057c0eb88b509a221040ba92d70f6a375c28b879d16d612e440e479d860a22d40eb8453114e47c42d78d73036611ea28bc4d110824b5c3da8453115233140d9881c82bf057c28b89070f3a202c0d788cf02a2075c1b88483035a2154417885f12062e84474844d01520d147d080c104ee041438c87730fad217e0af879d035e233c28b9309120d145e3ce880b035e05440af81d706921a4c0d68fa10a2e20bc4678855018209dc444890305da217a444c6930a2e14341b88483174223a41ed879290bf3b143b787711c5a391c3d4921920ea23a429188fc9017057c18288b482bf1e740d7815e8fff3a1416184968ea70ae415d849c8d4b029c618415f8f3a0c140af88a5108214a698387b289231d4c3dc415f82be124429b844f82a2135c8fa442d8a4a209a0afc42d02be145c33a88271d32232c82688d2885b057c28b8675104e1244484844f1da9057e3ff850d092206140eb815f0a520fa421686a510164c2442c480b8962202c98488fe90171ecc3db8e47030a202c1a2885e901718fc7b246a583ae0614248850d02be14a41f4842d1196234c1f7c6772099057e3ff81d706e2120c5d0815f1186232c0d684d910422f8c460415f86e2120c5d087ff0a1a12440eb83ef02be39fc425415f83ae11241b88483174212bc29b836f05da0cb41a2815f035a136423b8d3887df0dc42418ba109a223bc1ed8449239a1ed43db87b90f2a1e343d482ed0ce2136435288e107de18347c6442d91aa202c4808909089e21740a8842d035a20ca3ffc4910a6e3632248c7ff0d26145c28684d106da14f43dc87a9092222244228859248a480465b883c91131a4c28b850d09a214f424887b90f521ffc006801b002e00444228859246a01a2248c4910d26145c28684d10a7a1f043bb87ff1116222444888c311e6232a448c2ed035a3b1441488f31049222e3ff8349030a075c469815110bf06b40d580c110bd222634985170a1a134429e88838f6e21a67238e2d2431124634985170a1a134429e87c10e3a1ee43d487ff069206140eb886911a605440d6849120ea06ac410812d05ca030471a8455095e029c0b8805d020521a634985170ffe1434268853d0f721ea41a4818503ae05440d681ab018248d442fc83108aa4c7a3ffc4d106e2120c5d087ff1186212c3d987b90f520bb47808eb50ce222243f188d68fff0d2499081d709a247343e0871d0f6a1e54224837109062e840608b9b213e17f474884af0ffe23044248d97035a208a3ffc36d06de1ffc089810f079d1ffe23c8784883f0bb4196841e8f3b20dc3ce81d710fa114c26885150a761ee43d4885f0b5e1ffc437485f910213441b692ef0cd618e431f8b3b10f11ffe2d585b116c6217a3cec1d710fa114c3ff879d10fa134428a853b0f821ddc0d990d110d91ffe3ce81b305da21b23cec1d710fa114c26885150a761eec3e887b51ca61e541828869102606d44a588830bfe1e747b9886f10be2d8c2d5867b84f6189233cc08107a5139e106820717b5109e2678426885b132422a853f0f821ddc3db8e470f361ed43ca848d1d561a8434f802d09d6139c33d86790ada) (ReplayFast.packedGroup 6 0x1a1c349867509ea05f40d78a2d0c8205d435087f70e521e7c78a8ae11db21ec20cfc15b0d26067c4d789c903e71344320923f1ff9067e0f989b9033e39840ad41f3833e392c0ad419f833e06bc0ad898b213a265a0cfc15b02de1a4c4df89b1213a275a0bec641245d056e343815b02de27640d789990d26272c144817c82b7056c0d7817d02de1a1c3498ad1050a1a3c14984f5033e0ba40b28d1c82b7056c0f9817c851319d472441f38d0e1a4c33a81f282b705f43438693051228bc0b78a3d0d1e13d414982b1050a0ba452a84d70f62056c69541698af615e4742415b8d0e1a4c347829309a2140429a86cb1a3a0bf40ad9099098a124c0b4428982fa41bc34786870d2619d427a81751ed2246c09687b10f5507ce5738e4914b1067e3d88b0d0266196c8d48c7682fb05bc3438aab02fa06bc50f417d8d0e1a4c54e89bb09462b020b7c68702de07cc560868703e605bc4dd869311f22a720b7c17d247607cc4dc852102f60c941769303051218ac3b78abf02de164a0bec50902fa067c0af81510dae1b3c0d684f503e61a4c34786870cea224c4d78a9b128a2a5c2908f130f6e391c350863f15321ec40a0813b01c11b5e0f9817d0d261a3c1498d2b0dae144c1a58d45035a1fa416792dc8daf2a6c2eac34b064a35120bec69303e617540be88bd0d9e1a4c0f986d7135e0bb444b46d78dae1b3c4568d66917b07cc4c586930baa22f20bec1f30dae35040be88ad117b3b0c50e48ad8cea148496f8d9511571cbc72386110d4505f60f989b902fa262a44bc3251c4a35141a5898a8fd30c944a245d5864a0cac50941f38baa07cc343868f0cea13d4178864106aa1dbc7238ee10a321484315816502de384c76a89f68f63135c70945d586461a4c34782931cce0c8c28487b10baa1d9e0a881aa8bab0b9c3b385d50d261a3c149868709ea225c0ed87e902ca384a44bc2e70ece17543d881a70d0e1a3c27a8535112e1b2c8d18e1302ca04ec0a08cb9037e036a44bc6870d1e13d47378e128fd3347416b8cb88f630cac34981f30cea3bcc51645d583e61a4c33a85d50fd23afc4e445d58d2619d42ea47678d2607cc26b86750ece27243f489c68ecf131c5df85d59de62b822c9c5210cea13d47168e470322175435041f38b261a4c34381f306560c9451741f383e6164c3b38f0f0d0e1a4c33a8e4915cd1eae7248ae28ecf1a1c7878a588daf1b5c3668d448c5734b43678d368b8b160c867459386961a4c34782931cce1a4c0f98687035a2b9c4ae8515268907ce34986870d1e272c1498325050a34840f9834b133115ae3b0876c83e71a1c34989cb050a0c9433a817f060e4ccc3b341b980fe08c208fc34501c1009e45e811f004e231c11f8b7d0a06140424084b3096a12a40dc81bb1bba2d745d8858311ba2ea40ea85a9000e00d41fb8b4125f609541da831b150e122c45541b98372047c45641bb849a2ed20dcc1cd023e231c11f8b7d090a120425984b511ba16a410981b90cae1ab45e141b9823e2ec45cf86691779047e08f88c7176a18445dc411f978608fc5be8f3b07d2416446e859d22ee009c46384810d5a2de45a08b5d17722ef407c801f24a601243a187470efa1c146f98896804f07a401381f5023e06ec46b8026823f009c0f588c7023e009c0fb81f30372231c0508b5d173e2ed45dc8bb1056a0b042e2859311be2e745de8ba90c5615ac24583690f561e043d841bba24e2d02013c02716f1047e5b8861116dd009e013811f0b3a2da41018bb0823f009c0f481e700a62da41008b40804f07a446d916b1682238411f8b7d11b623745ae820b041e009c0508bb5177a2e7c5d882b504ae237c5ce8b59175206ec08f8089008e0da424586f10ef61ec2470c2c11682082c5cf48df89fe120427883870e9e0f0420d48dd8382121424185d10b06159246dc59d11b6083c5d848db9682151c0f4916c91b307dc8a648c7918e22f246bc1eb16d1231e11f8b7d04ba231a44bc063112e2ea2463c8c7056a08fc5be8259173a2e9416b8b78918f2e7c11f8b7d04b208fc5be825d16f20b4c5d248bd84922da245bc5cb116b15fc35685f2915b2ed430d8bb091570aec5de47038e060182454c2d116f1229e239811c913b12042439264912f0e9c3a748918b2e110a445c59711151eb61da87ac911712142418577205d222602380f300c5221e205930090bf00c42418487011e4222255c4a9095520c62ce857d042e407c0ea424799fa307c1238cc89047208c231845f12e9208e4b7846b163120764ac914318c60aac63b431186222cf240ccc11184520560c29028820b09ec08247df865e1f7a405c69324f920261a48daa8f5b00943d647e7803e459a39ac94b0e69196603787e687d715b41f5402f8aea00ba316c5cb1d0d1296316865887cf1454978409f813e0f9a033c4a500cd125629284948bb713cc2ed479384f61e4a112c22523390e0e29183828c47118c311475d88c647aa1c4c14b0eb900de1c4803686f306246e5402f805e0de23f1d0631fa51f0e23092e68f4f05d4918479d8062402a3ccc03101262f2a3cbc03f057e07421c5c03d069a104486a838a870b148c1c241fb83f61e5c6d4820d04162fa23cbc1fb17ca32b41078cba83f707ec3cb81f503ee2fe23cbc1fb17da07f467741fb83e607ec0fc8bf28e631e5c3988f3703e6)) (q (ReplayFast.packedGroup 6 0x42bc2ff87b5100610c495041b983721b742948acc90ef0bec11846dd836620a436e851514351b760d78a2a837327a443b81b914821b72453c0c1114d304617d81cb09d9293e13d930c8dbb145451c86dd10520bb496e46dd8a2a4c1c36e4a41835a0d1499180c1035a20a4453c46b0f661f0438e81048dbb14e429f8a4108a6394452744ed80f2089a0dcc8771d2605d428a89e91192232c0a58c110f664bac34983470f7603043e88a0d1606032441488a718462c34377880b0dba3d2422985fd14fe0bec0e684ed0371229e3d987b90f521edc71683470c0a1a4c26888cb119214542938f4914fe01fc4538aa702560bec84885ab0cd618e46d690131b31229e1748eb703262bc405088a698472a9c0f98b0c982341dc587487790ee27a25f6c44302bd21de0d7851510ee2fb452b894b14aa06cc4148b29a1f61edc7168e4716512fb628a81b31052286e3d987b71c5a1e9a506c3dd0c123f249624877835e1454360927309a221dc52a81a11436397c19186e522463d24506487984e60bbc6754877835e134443c88770a2a149c34687b31e921ee43e087bb141a1ea438e87d105fa0ce40d9882908d6029c13d810700ba2fa450d812b242a42425f4c2e919d52f8e2299014978f02c47a24b2b90561b043724b29a46213ac9434b2786c6340a57dd0b9180d2b66053818c948f43648dc49e997c62bec4f48b2b164e41dc0d78a4693d32c9c5f48a47178e2bec5f68ad912962ca428990fb0f6e38b44f48175032606cc053882897db2fb45948b2717d239845234bed97d2291c5e38b8f15f50d669508e5706b12f8e5f189e897d306bc4f48afb17c72c9c28a82ed17c64b744144be5810a08c25f1cbc7035a291a5edc32d1cbd2f2e1408f02978f3b044f44bbf813e0c425cdc1c1038637ea5c0c537052a0a44958863525992dfe0e181bd054d2dee6538d01049230fa5accb591941168e2d1826696e341fc84586b696df449417b90c696d734546794b678d1a0c7a5b2cd0314bf297c6704b638b3a49325acccd7047a33e25a9cce1240a340a21dc36f06e210ec0af4b3d8442461a58dcceb186209346994b19851637da55ac0931c2a4b0435d4a99a3b628b41998a5a9527046c1174a87812608ea537c5650a4a1a2432486b8802b00548c54a6d9a0230fc11f8cde94cf33ac633829f19c5297e11f8c4094172e2c5bf823f16a5091e1238a0b14be08fc61d4a5f99b6282e12682411839256624093149237002c00c81469203135c47848ff9bd6453a47ec10d12cd23c62928dcf21da4d2a477c525093923ae8768e8491b7145446d48e78252062a472c0090252382a471ce4f0e41238600980090169237e2928e7691b741b40c948d7800e4412463c24d170122f62a4854b1ef608ea447c205191922362c390388fdf085c75647ed806a07423f1c1af13351e7e0e38a0e8ed3029c3d0476381fe03cc60747118582445a351c57d0b79181630286652589172623586268ad70c5c855831c8a6313447fe448d82a64a4a184c68d1f4d0a1e14382050416323a143ccef0402326a0d0c2e90fdd013e0278a0f140a144c33e869b0e2248cc87d8f61141a1edc31c84d70286391c7478a0b0d4502361928e5b0ad6366a027c04f14e6267c0ba90fb0f6a375c7be83230f6e38b47528a771d8229ac0a592eb09a2144c0c9808d14da14d406081b31272408c88680ed14de2e1c5f78609239605740b685a504dd023685181b31271013e34d81971cc226a43888ec1150222344478331009e2a440a187e30c723f4c39787631b420a0c17c82c8809f1484198817f0cfa052c298847f099a18fc4c18e1f11c61da4098812f0fda1fdc1438dd70ec240643d1879f03420c242e4808d009e163424685690df51c4645e871114c922f645e81f314ea426c50848bd9406299c7308a5e8e232a4c8e88a0e8de70f747aa40cd819a1bcc38848ad8f6e3b32347c52108c602a42f2868f21450d46711835091573d4491848978a2a3d3c6c44679897e12bc33c48158b72364221cc43903551fe62f7841c8fd314948fd47b185f64c423d5c6ef1b5d1e3e1a488148e6f151c8b741fd83fa169a395c5270835169e00f85a68daf0a3c31b46cb8a4e105a348c15f218a182a347c4e909d63db41fa467582f646c22c9c2e923f1124e34786911cd6432a0cfcd45220234aa0bec1bf038209a20b7c45f1b7a42820adc15b033e05f40b783410cea1b2c77986cb092606cc27a868f0d0e164c3d8865b202e20a4320846308d2115c6b48b2716422cc4366927e8d97124c22281b3035e1a1c365894d08c611a422b8ab515662aec806927f1d161b3484a8d688d9711ac73089248b27148409687368927164c0d7868f0d0e351419884928b271a1c34781af09261b34290867506623f4c6a088ab19e9124e0bd852109ea1b2c09681671ee2124c2c946cb8f62196c3658a1d1e663d82365cd0718ee04cc84e8a528b2719d450e90df1daa1edc2c98f328c571324719416f82de15ee34386ee82df13d434986870d1e05bc0ad819f02fa0a4c2bd91a90cb634a47b08285155115ee149817b0a421ec409681911c5a1edc73690fb1551124e39587f91dc50a2629090a30bca02a43c7417d82b605bc349867502fa2a547798ace82fb056c0cf86930cea05f454d84d125ae1edc723928682fb056c0cf85210d1e) (ReplayFast.packedGroup 6 0x3e8c9154df79fd64ca265accb503a1176e28385da9be70bb490f45dd8d2e17723fcc5270ff13316085900a8f3b113466243218d260c82084c1090f390fae01283ea93ab0a244ea4d8d89ae36326e5c03d1c75291e52390909b7f194c98d4dbd85f6466a6d8d2511f4d10ce22684329b1712f46c545db89fe176a6d7cdf90d6d1e9e29087a68ecb0c943b24dab8e82201a6d4c1871bfa033c0ef826e9b4f186c6af43858d260d1c18d416982d216ea0a2c145070907160e28bfc888f0f6c2234d9f9d2e1b826cdc36f06e22fb2249c4932185365e97682dc8633371418c85649b2b365441447eb8c721faa6cad33511f1364611b8d84927b24f45614447888e3e626c6c1410709361618b90ad063935c67b78ac29abb404c69cc7c72589295652a8ae69a5306141a28d28811b0c940468f1b1b351a867668dbf266a34d43db812d09d60dcc72392430d4134d60548d851d9934be74a87c69a533e2c0704d219b8a3e4a68ac13b0282036a683c381093533ce02183d099df10f40af4ce984e221a492e4ce586fe126a66dcde90be533260af80ce98ab31541634cbb815a25e265cc503035532de1fd80ba99632534783895a819b13a4275817902ee43f40664cad8a4e3a2262acf2b05892cd6073929095cb039c9894ae38dbe24fa52bc0db262529567838ac0948f06fc0de8226945712bc261868493f7192c80947b1895e1b7e09f87b08af71b7c2bd86e093f30d246d743218692061419049b787f6102428547c78c12057c73547c3840a322a3c9cceb19ea0b4c657471b9dca1a7a0cdc32b0296066a31dc133216d035e06b8da6885f41ac71687c681a3034402d4367a41e08c20dcc367037210bc31d8829050202a438d87930f860304989828903691e4e414851f0512294c1a293230182039c59883db0f251c6e41480a90502147c176845925ba2b8222cc17b08b118ee29489b6885f3b041b341b986ce06e431d882905021c6c59b842f15c24b7c5298151030a0d140d580c101ce2cc44e3c5ff08ae405438a81048e3718ec4148ec114a605440ce834b1662115c17689c715c23e8406090d10e3604124e3c325050233d24dbc1ad14a518ee0d68ec114a50d9e1448b0b03720d9c58784d121ea1f0438e845f136e05440d688290c762b340c2834503561b0e06081048c772c2c26890f50f6a394c1f4845f0a2a05ec7ac863b0d060c8c58186c301ce17f452349b785124652428c34926450d9e1448b0b0372134487a87b70f1a14541b3819d035a2c0c41483db24110d9e1448b0b0372214451c8b0b09a243d43db878d08be14543438c55159a0d1c0a592eb01820d9c30486e1097e220e22185e9015a48a21b3ca39161605d42688367160521461448b0b05122c340dc879189a2220c87a472f89ba48c2347c6230f22482228ecec51e7a1a3a144c2890a3a06bc4ca451d851214744e3894b0e5e27ea427c6232412030479c472fa0ee27da28ec28913f21cbc4f4851d05fa0be44d3920d136d147614489f90a3a27ec19b82891cbe27da28ec28913f2271c0d9872f13d220a4231851d109e214419e869313ee134487a8f4903e61eec4d389b70fa2466c0958fa700de42442d59282938f0a244e381b31052200c4fb48ad841e3c92144c2890e5e27a40d9882918b21edc716878d0a3e48c4274920885130a240d7872f13d222b44a58a53166e05d40d98cb0915b1cbc4f481af0366294c59a8cad105119d671688ac851306bc39789e9036620a45158289266a2b82144c72f13d206cc4148a2b05124cd45294289a0360a245c7872f15ca2e3c59b89e908be147c95f8a5685131cbc0d9882905122cd452a880315c50a2641489e9145619d4570845f051132c67068828995b118c0ba8288993718248e0463b87b618ea52bcfd314ad28ae0ba817b1455323e8dc8478991b1414283831a964313cc28286b8957f02b4903425384e6094a548d061214121e629087a70c823882397c3e9037221e4548872f07d206e4570894b166e06cc41481af14a609ec19b8c7695232afc90b865b1ad20d8c1748d3490f30fa40dc89f70e5e2b8443c894b166e149c0d98829035e294c13d8e4f1b461f643e685fd0bfe2cc493f8b2123a616bc234921290f30fa40dc89f7035e294c59a8c8d07d206e43978ae10d2614d417c81b307d206e459a882913ee179c053827b10f233f460f8b871522104c6c180b500623a7a646cf6f166d3216699824b193131fe3098cfa98fb0634791810698ef340c62fc36119e91cbe1f481b913ee06bc0d98a531052406c7e980a7166e1cbc7169073171e2cd2401c4d1094106e60dc88f918be275419282ed06b2200c414435989a20d6262fc1af132a134425081b31051128681e92a0866b0cd43da92a109423be247cc8f903723c9c0d6882898b314548384c23814e09dc7f848f98372308c47c8c55894628e2611c1af037231545c78f810fee14543d987b51bae4a246114c55837206bc7a184a314ad21d6235887498473f4c52a4a4182f648c236ec0c107ad06e60dc89c70dba275417688031052488c4ca818502a20d140d580e713e2286e22a8bcb21bd200e0d6922313291b764278851035e0ce44ca81b3105241dc4fd894b0d2627e428990fb03e611ac7a487bb136e269c3e882f9025609ec2f39283229616ac4ef8085212110c622a832d1f8a))) (q (q (ReplayFast.packedGroup 6 0xd4e0c6806716222aa42758b0b02660d4c3fb8729035a2b644b444eb835a0634374806712d2029c6c684d702a214dc5888aa918821bec805850903560c8c175445988ae116226dc175093f393c1cb87210e5d125e2f385e915fd10be03380a7015a258a0c6c42f00ce2c4c0d98987014e063405d8342831b019c589817515863ba414484d7092e06cc4c380a704f6127c31c934b09323a2c1b9812d1646063426984690b5e1c94393845918fa1e2438c87d116660ee408283dd072239ca24fc067162606cc4c3849702ea2b0c774828909ae23c413d8d8d0a4a029c26d87411d1604b409d8649093e2f146208c7922061a3414b449f9716127a26dc98704f6029c0338b1302ea3ba41448b2308d216bc22c8b330a660f7424f8c411ad2357c8058d9d2006224224fc5251a02307c3539102892f2b0c59c864100ce2c4c0d9871b130d11660ba80c9020a1c5438b8cab1c5a136c918442f80ce2c4c0d78a5a87030cdc174842f06ba0e0221ccd71158110be69b83611a590e5e19b8da4870b4b54565438186c635121becf07159d0d4e3238f6486a30ba485442eb8a4238da158cc3119d6092464c42718a6e10e2080c5271e75019e29480670d820d3c3769258811b27ec30285271b3236b48fe85dd0ca1019e76082ed0202019c17d82b080cf019c507808d02023ae452984cd1ead04060468067143a04041388a2c820302340338a5b143a0bb443e887b2152294c08082b184f233aa080c687068e1814080864f0c9236442b241018a4a135c0b28e8c811b3b04080808d00ce296c4988a590a420bb417582b1145a05ec33e832509de294c26b814304fa283c17d868502921d6c75d82830ede391c7638e1e85630bb41a78e3509860ac413e8a0e85d7019c1768a59011a24c452d810105d628b419284ef06a6294c3b784d70286391c70f86391d1e428452442eb80ce0bb452c8521069e38d426182eb141e0ac603f8a2b0ef20ac2175c06714b2019c176887b06b61dbc3b887a920ea3ca45298a4325fe21a452442b1825a294c1cb90a682030ac413c92df069e0bb4033887b10fa287452c8641020242a471a8a530dde202c6f98f0909a6283c521837f10290ac6033893d14b509c6158858b14a5040652c8a2d0eca2872046c067069e3f82033c08d1cfe02340d682ed065a019c57283551c9a1db427584dd1ca6308c857897c80cf040414d832d1d4639344ad88af116619dc0338ae71d722b82080c32d05da32c475183551c9a499c54d876f0ee213ac33b812d14aa42a471687a915c2428c26b85251d1a125c56d863906f619fc33740a397de03b4628408d8a52028c08081ad04e2023475c88290a3613340a882ed06a2256c192917505d61dbc3b8893f1c5a1ea475b897524c24a121a8c1ad1d7220a42668687033a057c0a89313025634a44048f57095e2b8a138c08d035a06744be815f069605441a7898505da0e044ad812b0d261474694893f04e233a41ad89790ee236343d49075105102361a881ad129a0bc4854882909ae176c292808d12b50d460d6894d05e20d3c4c2864106fa06141c28e352152198c8ad88291b0223847f987d712f230fc2f590e118750406051842f033a057c1a584591d7206e4266851b093e0d4417d82ed04ee029c1ad876f0ee21dcc71687a90e3229040c688b1025a040475b8ad486a309dc05382ed0d8e05ec19283508d8f3d5c539449f88b209dc05381ad093d14760ce815f02a204ac3498e350f6234a222cc277069e1bbc68144338dde2bea217c0a302b609dc05381ad0a6e10cc22c81b90a361e842178a9a88b3135c37d8c1e8867029c13b843305da067498985db018206e43d08abb08ae3c84082443382b60d2c0d68537069e1bbc36d84af18821bec90b892e8147028c65d410182a212346e1805d00f61b7408040a388660a6c13b80a701d60bb422c921b0a36127c574817b064a028a24fc537030a4c4c1a2868d063a0c6c12b8793170e307c15b80bb1c123bfa22cc2ed086609dc0538907120a054459c852108b20d6c574876f0ee206141a2812b10d21ea436380e08867029c56187a1166e135c28e8525086602345744433814e1e8459b82f104ee241c4828ae5262620b459980c11a2a18e43ed849f09a610cc6d58b228a3b029c56187a1166e0bc40758907120a05441a78b390dd214743b28c41100e2ba44708d8d023f061408f45db868a06143498f8b0c0a2b940af93130a6e120426b85251a2a20b43f4850b0c9234842ed4d77827e47a2416cae502be4c4c26b85251a2a3a321c0c32505da13bc41493030286135c290882d02a21db43b787610f2a391c6d08e69050618e43108e9d1dfa3a3c27b8979035603840608381088e25d265dc1ad130d1b1e36388071b1a2cda5f1cd150e8128563348cfa91570424047905d044d1f5e0538cba8df702ec291910286fb0df44a646c7a0ea2ce2340c5231df919fe2698ad48b17135c292808c86fb256c3b2898486b317fc5f1419385da0d620a6c37d1b61028e13b88aa80cf0bb4751832d0a3613343eb8e9924ce1db43b7877109d61a0433f8131025e1d647298e2d0f521b1c0c9866f0ce2162c05186430df6019c0a6907c85d73c0450a82ea8e37179c38d87a69ae735cc7cf8d769be70bb43ed4d939be6438a046d3030eda1dc43ac87a905e20c940468d93025a) (ReplayFast.packedGroup 6 0x3fc0798c5a82c31eb46a640299a0600a46ab864102c245dc1ce41618052355c68186410a3a162c2e5816117862f142bb8597227e2d4c316825f0802104c70a81c106221a3434886b91b6636722c5c029015f355c3428d02805314741ce8d0302c20fa4201840b1a9a3104014858b006a160c52f917703aa357c10a8cc30bb6359c12f8c61011203bc05788d88bb70e742c5851d0b0600d40ea8215198607a40b0840b1882100c6a680291a060fa42ed8c61011203bc8aa80af8dee02ba2edc39d0b1614742c1803503aa087c69b8215198605842058d0314be096c1698d448b1714740b0840b227d14766818d651b4e0e7436d8d651a06147432783cb8796176a28ecd031aca0f263088d66873b340c0b083e9180a0e741e4851d1aae03fc2b88c4114be162c6af820f076e191c63082570b4e330a323c01f01124b2438580ae8b1730140b08d03073a0f2428e8d570ae2310400f8a5f01fe0fa42c58cc3009207d430b8d6704be318404480af0e061c322c5c5d10b0606f42ce82170b161fbc7028ddd08760fdc12a8565051a323476f84168ae303fc1f48411224a35341d88641004a07a459e82171a6e330c02480630e021df41bb85711ad20b443a88d2a8a3b160c0de816107d2100c2058d4d1882297c01280f90ba214746b3825f18c2011c04480af0e1a1c243bf870f1906357c2cb80cb08420974348451d82c2102c62080f90806353401286151abe147466185a5809207d492987470e0a01822c5c5970b96160c0de8263042e39d46d982610d2114762ce82171c010f266818d6507920f9e1268c40879335941ce8d0311f6193c602816107d210146a686111ace096412e8cc31a8a1eb46af8b3d05a634da1cecc0502c21b6c89f8d031952080401183e9081610446ab8d4d01fe15d41d8837716a61e0c383888900c6318402486468717187c6ab416182c2357c1c586dd0b060f246814161871645dc0b0438ba27e058408a80ba82c30e2c1ce816087933f2c2ee439d8dba3cec5b2438b82c2340c36e90c7225a0f249808d5707ce0f441c58387073a14742e68ec90bed14762c181bd14de17e21f3ce170d090f2605d8c0507ce046428e8d5682c344fc60287190b160f240b083d1007a38445a9416182c21b721e4c3a70dba44fc6818ca90402008c0868c6111121bfc6f581611abe236430a83c916a5162e2c58d5707ce169423283e68a3b14742d2c45f13b5162e38c86dd227e162c0868c6102c216946af4719817644fa38bc46b122d1b7636e86eb988235941268d028dbb340c6b286db12e2090467046db9a061b1e9598d648d0b185c6b345a599523014681820100464bf444486ff16a637ac46c86150793330c12c8d6682c315dc21c408782c2021c1e485a48cff00c408b915e8acf11ac2b3466da1e2357a327c61d1aad191e12b8cc28c83187c6af45dd8c2a359a2edc59704463d9a2b3c45f0bb50fb62b383ed1bc1176e232896e8b1716047e3451d876e0ec46af932f1a990f9e28e83e70232355c681861d0c3e185c6b28d5f1c2e359a294c1191aad14764f585e916ca14a489f44398bea17445a943e7923a340c21c83e7050209fc4eb89a919360ce44ff8d4506ca0cdc28e80e7132d151630a8d5e8a533cec6b2451d9a06318407780f31882301401882192302099a195c32b066e2c4a21cc439035a10e448e83e70a3a275c1408d028a3b247419f80e718c2340c1b280f301de09fc6028c41135200c410c80b70126099a28dd121163a116c59244ef88b625e21f3c4791aae1be41f344eb93de0dd44f244db924202ac4f7449f8296213221cc4391392265c3af89d68873265c21c89c9203627fa21ccb8f132e27f44f58a9113910f9e4bc8479164a115c6ab43818bce17a459643058a9615642f942f3a17e106420a84ff22110bae566863f15a10b768ff82b38b5e44ea129c5e91875071e6d686bd258231ba0d0c363053906360c681b305b906360d08175031a071c24f894c838f068416e8381031906860e387d70176068416e82b3143a0d4417482891862149421c82fd0f3e305a0e3c2dd038e06bc49841c783420b740538527035e28743d0828908720bcc507827b05fa2fa20d0c18d03420f9c16e81c7035e29620e3c18d0cee06843eb80bb05ba0acc4988a1d149217ac84b82e90fea1d2c61882fd141e071c12941a1831a0c144a6898505d60cdc182894d03422612182c2dd031a0c140d784db14b10c160c6830505ba06840d78a1c83430b740c682b306a20a24291843903410ace0d782dc834319040d082e91eca134c3f98a430eaa1ea43a0866d025a16ac15981c7141e0bf45f243e78fae0f9c0ba872c85e7071c1798273192510e626b83539b9e23aa182c87908710b760c68067060a0d4c0d68a3b00ce2bf40ba88e305b911be31c837d825a12621a9c1b5060a019c1a98b0b00ce2aa457e80ad0f410d4e0c6837d060a0d4c3468537030a256403388cd068a20b45728649013e36121a9c3050176019c57e80ad0dd63102182c4eb036a019c51d817506a62aa40c68ee916160c142a28ace860b019c4668d8d0902149c467868d01aa0c1458240d588de0f7406a8eec89d713ac0338aa9161606b43b4896889d7019c0d6896906a612040c6837d17420f745828f63138d0df6033837d15510d4e0338353147605d45888ea50319)) (q (ReplayFast.packedGroup 6 0xf262698ef087171e9c912928284fb0ba44dd4265988e302407c8d1084c315248694161905219144a3408b9c8e022a080c06704fa0a0448640fd88ae4bda07dc0f701fa2f3a065c0fb1815022e28c906480c7117c4b14029815e30141e48d03005203ac07c80f301fe31040b08c608053340c03180291986098c6b3854500c6032c0148b63198500a6057802900ce032c6028d0303ea24ec54080630116355c22980d914f9022e0148067022624ea031c0cb1a060f24031808b1abe18546b3825916a6449452f408b80c6032c70c83c880c7301463080470196340c1e48cc303ea022c6af88d90c3e18543a38d571ace1c143b9840b224a3f2c654858100464bf4031408b980a340c66181f501960f24897808a8197340c0578c050792032c08080eb01f203fc62081619aae102c0da80e708f104060b0810104ab355c3208d0282c30f242bb81011aae032c6818c050c2e15c46b341018196340c08082631ace1514065810104ae040410b8b528203032c6818c050792330c0808d5f045609540b08f3a84ab297c047810d20b904066028cc300920f242e280cb03d2340c057802900ce04046b392530e8e1c1412a85d10bea102c201866d00c109565a98a5f0442043445541018b96165c21b825f0c160994348875b103e043484740cb9a06032c6af838b0196357c68185dd020209641e485cb04c104060658d5f1a0630141e48cc30b8a187c30a8d571ace05847e540cb83d2340c0808d670116085c21c83c916a617442bb913f081617d2045cd0318c2359c1e48577180a03cc0238cc322aa185c3a38d570e0a1c4c3bf808b0ba217d420587e71881022e1e48ce114be022c20580ca82030404661821704b22d4a080c5970792172c2bb8c6102021cb412a81c10aca18b470b8daf1b3a36cc1f6860a84ab165c1e485cb1a06297c5a9862d037a1d52080cd030b2e0f242bb8c050a8616ea057c2551a0602bc6af856d0bba09645a983c90b06449408042559a0602bc6af85dd015e09542b642619a060f2452f877116a5095612c870916a502be2b6826104aa02ba21cc6171aad09561e4857704aa040420591250871095610b821b06ca09545a942618792098470c40cb8196108423a456d8ada330c68185a70b7e359c30b8d570a8a0f242bb83c911fa04061e48b65227e416408087288b7f330c2b685a7180a340c1e485bf04be2d4c36d8a5e8b7f0f242bb875f0ae2355a2d3cc051a0607d41e48c610f06357c2bb85a71ace494c30b87471aae1c143bf85bf0e6e3ac4205840716ca1ca489f47839a0630140fa83c911b2187c3a38d570e0a221c3b9cc05188244fc9648ddd25f9169e89783c88a870e9c0fa83c907821dfc6a686ff0e0200946f5877d22a6150c1bb83e91c2d15b62d38d030ada355c30b87731acd15c668183c904be3f2c5a9857114bd1dce1328ed28adb0f2468185a7198630142b68d5f04561b6c2ee825f16c915b6681804907921d7c6b392530e8e1c14681811303d20f243b9840b227e15b452f477388fa0e9c1e08d4d004a01923afc5cb086e165c3af860a82c30fa420181608b4f340c2d38d570c3e357c30b8d67079217143b9477f874e0f0444480251a991dc62058eca8b4f31842d38c05079217140f487710ee7172c3af85970b76182c6d985f48ee331846618d030792359c135826f24a628dc3a38c410e0a1f9a2d3ccc31a06301407981e90792357c11586db1882297c2d38f3b08064bf23a5c3b70e9504f609e8df08eab160c86387550ac91dbe226846116091cbe39788528d231824132869087db18240af81c107d91da666a8c650916337a3afc34106ca0bf4897475b8b9606f42c186908eab19446d7474b9a9e2ff41da8d468a372c5c28d4745847e30da397c06711991cb61b7837119dd1ca62e890ff03aa001c8eb83f706ca0b04750471b96d22e1c1248b508e07023c7d946858d0a2e1a36dd0c720964492327cc13186a122c61f43e78c9e2fbc60f80fb19f10a7e609829f185907be2c28d99017507ae0f781eb195d0f266b28d0311f60f9c12c83c884c3086c13083648b17162c67d8ceb04222fba101c20319162fbc1048cfa8cdb009400f8c34873b0e743818bee8c8f001400780b48adb08847f243e79aca19b46b28d0307ce340c6b2871b03d2184430e8d671aae165c6e58d4d0db6088c1108c051b9a0e9c2b68c6104be23ea2b6c0250ada2224380877d0bd20dda051c64701451c9e62e8241189d1c961bd8dd28e43024c82e47038e0633e238dcd651a06369c6b28d03049a092c6209187195107be0f581ef19151c3e27a8fc08a3b157c1b887c70a390aae1558d548e1b11a44114293a22a0a4a02cc3dd00b10ede3868d49076e2fea386c3af07622ffa249c4af254d0fb612e84928113022407683ec83df07bc5f740a38146307a384c21504261c22381c0f518a113160b6815d0989193e381864e8e1715f43a241ab82aa06aa384d18f06c91c0e07f80f9186d0e761ce8bfd01ee2f5a37bc3150c6a0a6236ec03b00861072342c02716a1193e5e980fd17f9191e3238bd301de2f5a323c0f301f2303202ac05501d1176e5de8ba909162d722c5c58b17fe082c698458b841e08345fb408784963562029c0530062045c043420384062f7c1078ca28407080c1008bfe83d7320410081eb17cd14761b78bec873b) (ReplayFast.packedGroup 6 0x2c3c75f863f155a04ac7968a851b7a047a045c145035e1ba40a8853700ce022c26b83ef030a4c4c57280c102be34542378b070f6611543da87b70f821e543c6871d0a421a5457a874115fe02a47888dbb02060e441b9805d1b1e0f4c252849a8d2b120422391370d2a2bfa290c7b30f821c740d78ae500ce2c1c22a815f2626030426b81510a2a04ac08f8d8d0dbe2bfc2908a8288df4c4c572815f1a2a03040c284d701d606bc29b806721f63bdc3da87950cee2a943508aa10e8211bc55146a18902111c89b8aa30d2b0f642918ff30d2a142a33bd31315ca057c68a834509ae06bc0a8812b023e363433b806701c611dc6ab467780f61c4c73b81711c1e3b7a290c0a91e2e040c7a3820f1c510fbe0a281af0066019c56892031dee1dfc54a408b828a06bc019806707de1fdc0458ae502be4c4c0608345035e019c26890fb1dee1ee43e087a90e3a1a8458188f9154e11540548f1710f6040c4568a7e811700cc0d780670fee06bc5729313018203ac03380e30a2a1fa429e87b50f2a148433b808a8a43019c58188f91efe2bc2045c515011614f21f7c1af0066019c56882eb24063b520a2c1af00ce1fcc1f784d7035e0544033853b15ca06b40af896512d63bdc26889470256047c0a289630892148229dc033035e14ea1f7c1af00ce0fbc3f946a18cee241229dc1ad0a850fbe0d78067035a25ac1f7882888df1454350437d825e49520b7c7a91e5224ea071d299253d037609692751d1d00ce268817b035e14540338033035a0df406e853b0f6e1ee47168e470f52038c771846f02de4cd473e8aff025a12267988ffc82df06bc0bd8033035a0df428a84d100ce037429d87b71c5a1ee43d480e31c8e3b8c4b5816f1ff911be28a930e81c7019c0d781ad01c63c9c4a3437d81c606e40d781ad1e4e019c1a8894681bb11ac03187411b1a04ec06e41918dde00a2019c4d1035e145403381ad253a14ec3db8e2d006604b498e403386fa06e426b81ad032216bc28a84d100ce06bc94e853b0f721ea40a88ffb08fa11bc29290e305ca00ca237c6ef1aad0df60d681910a2a038c0d7806709a24a7429d87b70f363c5424488970f721e240bd896f109a067455241918a2a134403381af253a14ec3dc87a90f6e391c3cd8e2d01c62a847718f151ffa2bd40dc863906fa39f2019c4d702e23fec019416f88de0642071c1ad02f605bc75c89850e65037640f845300c603744b280e31b651cce0a88733250a06b426881af00ce1ecc3dc87a91e4e15b213fc27f11c90376222846b08a6018c3c28965003a03746d9416f8e6606bc377816f010a00a20b7c1ad035e019c0b7812d028606e44c18f2712d505be0d6873309a206bc28a80670ebe06e43a080630a761ee43d48f0100ce2a0c0b78a7a80c711ac031475f835e145403392330ebd1cce399812d035a14542688067035e4a7498b473380ce06bc0d6929d12ae18e439985151fde0fb24abc98f1d7206e44c482fb0a2a134403381af035a4a7429d87b90f521ed44ab82cd0e9e3c9c1f6834b033a31c44348964931f14542688067035e06b494e853b0f6e391c0d780671e4e4b3c4b549898a2a134403381af035a4a7429d87bb0fa21ee43d489570b8248844c486871ff2263c23e8d4e931f149c35e907b1fd126262e086ef1abd255e0d781ad0a2a1344033929d0a761ed4729873312ad225e0bd851500ce1fa44c488971b29262675e8aac930b04b44b7497383863cd24b7c515032241a46ca49579d5e25b249ec1f315d524e62e084d9210524be1b1823092532d4c55a913e920b1ecc045c08b0f6d24069188fbd0209225e09988968fe31fc403248fd9e0229aa455c0bb1b6649fc13188aa91d725cc69b48e588c229c236dc1e104b2367a066c5150199086628986da8067135c01940538432014a0abc72d02ad1c36075870c8e070434381454585121512471ceb91201233e8b2821c919b05f46d448b38026239203ec2f700f9036e073815f01b522be7a489388d2f1a5c81248919e9229da444cf491285221e28a80a708d640c23efc32f0fbd21ee0a89285027204fc06d8df690f3054425784bf0dbe036c32c932890d3132423f8eb505aa3b42429c2e50f79213622984c90b5e0e4c1dc848b1fdd20b62648f409047215403388ce881f1c8c4ab43ff881e0ffa40ac45515f1202e51d8067132d1f7e1ab876d1cba1f7a403cb1500ce28023fbcad126262b940608b0d235e2c1a3fac1b312651a7e0ba869e8f434b94916477f89a21e8431c877f05d51fce0d6896c8fdf249c3aa8a2e8f3f31ac686848b1a2d1a7e2f3879f0d3e38fc47c47e98992458a3d8c1c303820c8445147a18a2638c23cfc5e7015a117c7dd478380f201123bfc14309ae2cec74783731a6a2b223b9c3731b762b223b8c067244626623afcf49150517ae91189888a4317ac05685210a761edc3c68e471fee425a340c6390c7e1a023adc1af13311d562908b288d031a0414447299fde2552391c5210e4643ea389c4d51a0d1c260ba83311cc91b6e94790fa8d23195426a8ce48d1f0d1c872403382c600ca336c7a9267d181e2d78d728bbb27d40338b068b8b28f403389988b7f0f6c2ff868e8b4f2cfc13645718c0e436a2b6cf011275151651c80671329150e4a98067122114664948067121510e65198067131d0fb64b080671229))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc3da87b9025a1ea40a58f2d0f4619ac33789370b560ea41728948819f002c492863b1265033629c8a4481530094066407d8366006414484c908fe145429580cf05f204ac03e8d890f6a1edc3cd80a906720514349894b02963e3c3d180c1072205bc0b08dbd0cb236c20b0c5151e9205820b7c54d0a3905864a0920b0d3d051619c851509920be46c487b70f3602a43dc87a90f6a04ac23f852b106622240a5882b0f463e3c372811f0722030432c830881fb054c7f585a080fb0a2400c81b3019e04ac17c800b0a2a204c49a833d0d26252c499863f1fde24ac721879b1dba4a3409683730c0a12346d8807b217a05146e4821700f9033e0d98019051213248a284c900161454409881105f204ac7a48923019e14f43dc87a90672047c18481df00de40d407e822f039a0e7c1d285ba823f072c03c83671aed03f607e8659125a03048d740fd81ca09fa067c00b0a2a3d24595892280db0ce416491b5059a0a3414581cb1b62033c03681df148e09bc1338597204d038e37290468153070c0de8c548033006414480a901fa038c0ba811f051202a407e80e302ea058431581b31289038e00580e282c3370454e40fd8152006414480fd02ea047c14480a91b121ee43d482f9099214540d9895d0c7e347c7c8812d06e622bc394866b0b564ab208fd2d900e902a6054811e828b1a8c6e4411f80322e3c144800b036648cc499410388e6170200cc019020606cc4af41038512410c00c80fd801606cc49340e386a2284a00cc289207e002c00c81b3126902a681f828881171aa48494033a0860a2200cc82d0511002e01981af001600640d688a710a1018e2358a4e8067002c0a88019035e06b4428803300ce1ec426887b30f721ea4031808b0152251c07184d1035a208468a848881c707cc4b540a982864a142b6408b80c6135c0058019035a06bc03387b30f721ea43da879509a221440608693030a00cc3d8853712c2022c4b28d93035a20840a8812b21e61b7c2b6408b890244dc22383d9248e258a031c00b003206b40d780670f661ee43d484d110420d2401987b102c215b443d800b003206b40d7816100ce1ecc3dc87a91052208434980330f622584265811e8033002c0ce801909ae00cc0d78067035a254c62c87b90f521edc3c6846b09a22b2c0318eb9152a49e456392751d161dcc9a5406380ce2b44377808b00c6491454a40638286018a045c47b1aad0066005819d006606bc033800b035a254c62c87b70f362b3478a8a950f721ea426888a50f6200641a5887b11f9006601981af00ce2b2c00c800b035a254c62c8acd0f761f443dc87890f521ed43ca846b09a222943d885370a2a2b1c23d85af16da22641c98ac90bfa0ee4293834b06e615ec43486650cc6213463d8d9905e5006601981af00ce002c0d6895318b21edc3cd8acd1e2a2a543dc87a908d6134456884fb025a018c0ce801880c7054494288fc80330bac3778ac708f6181a005c00b02a200cc0d7851500ce2b4c00c846b18b21edc3e08e2d0e3a0d1448040419fde39048a54019835e002c03387f28017002c07e808b0a4a496c020842d0d1a00640758151035e019c5728d2902761d041f1806301c5022e00c804108d62b94054401981fa002c26c80410d8206bc28a80670032022c75c852524b610b408183e9028a04ec0d68e8d128e18e4174806320f1051600c8a56820710b400c81ad12c62f8c98940fd80822b9408181af0a2a019c07e8b0311f20f6c76687b70f1a482207ec1031b121ed40a280eb00821b040d7806708f21bb498980bb0182029c79f80fd15f105161f488f90206362402087c10e3a11ac0a241038d8206bc03380190205002e0208ae50015038e26b804101521a3407586c1035e14dc37d80a70dda3122005c00b035e03ac03380e30a2a14fc3e0871d0082051636193128153145429f87b500821b040d780670116231498980c106b1002e0208ae5008205440af80a90d1a002c02080a90d1a061436081af0a6e1454033810312b206b41ec896112ca44743da879525464c4a054c6c1035e019c0a28019835a207a005c00b003234a2020c46f035e00cc033816f159a228c36083ef0a4a496c75c8a950a2a14ec87c87b90f521edc268815108d60e148e38521159202a41f886390cd641e433985ab05ca01021c2c46b21f21eec3e887b5114a228c3608acb070a3f141ac8f73064603045358feb07ad05be01981af00ce129456585150a7643e43db879b1e2a2a5423784d90f821c7471681510a422b24786812d250a05bc4298a6a8a43419c23744a5806606bc033851521f21edc3cd8f15152a11bc3dc87a90f6a134445188a51f8a3c04191887b14d50fc626b8499269604b41b983f088df14ec01981af00ce2b1c28a90f90f761f4445186c107de119c36086ed0b5e3fbc31c86b70bbe4a0213fc3a30cb105be0a88033035e019c0b8928500ba09fc5354103820606b40b0c1af00ce20a44a381611c79040e29d8ae50a76022c34d81af0a2a019c0d692950206259208fc12b030a06bc0a8806726260d140d6811f063a4a541f68d8904ae1ee4608816e820713248d785ff08a6030484383232645022e0d7806701162c5408181f31559040e08181af00ce022c0198ad3028a03ac3748676820706bc033808b162a43ec3dc87a909a223540198ad302a2) (ReplayFast.packedGroup 6 0x284a020c0330016010450f80030a2a135c26887b30f6e1ee471687a901ba39f2019c0330006148c77e81430c721d0403e806315ad01f628a800b0066000c2918efd0c72050c3a084a3019d00ce02580030a46135c77e81430c721d04019807d02ea1c8a03ec00b144a018e3d985af249e1ee2025c04b00c606cc4ae406389a24b5c3dc87a90096000c0d98063248a2512031c68102861d047f6895480971344824800300161454020893310fe4bfc52284d7019a16bc3dc90e30f523fec0a182e9143d010600184d7006713448df87eb0f4100661268cf88007006414484c90a2a14f43db803302ea1e6c78a807b171e000c020804b266a2ae2025c2890992145429e90510065010600c846b0512132428a853d0f6e38b40198175014a1eec3e887c10e3a1ee43d4807b08fe14ac29380410d1a029c13d8887018a041c06480c70b5a16c42d780650dfe0e6499e404180660a242648515003214f43db879b1e2a1ed403d8b8f0006393c2508a9e80670a242648515003214f43db879b1e2a01ec5c7800300162884020800b142e145401985bf1431010603d852700f6010434680030512132428a80190a7a1edc3cd8f15001611ac3dd87d10f821c743dc87a9014e09ec06281070b56170c2d8805d14060bf41188dcf25764ab2020c0030512132428a853d0f6e1e6c78a800b00f62e3c03e40338a2a14f43dd87d10f6e1e34075827b109e221a001c01908d60a2426485150a7a1edc716800302ea0294075803300f6252c3dd87d10f821c743dc87a90f1a1ed46eb847f0a56029c13d8063201e041c06380c3025a04bc02e804b017643ac0a58f010f4a0dac17c8c2508fa11e41d38dc300ca010437f88ed0de1012e14484c90032029c28a8063018e032429e87c10e3a11ac13d810702ea1edc71680a50f761f443dc87a900f61a3423f852b0a4e052c78087a5018a16341d6804b0dfa1c1a020c623241217f41ec91bc8007006414480410fba1454264853d0f6e1e6c2478639006601ec4a587bb0fa21f0438e878d0e9238b419c846b0d1a002c28a80a704f6018c0c7810702e613a40bc8177008e0c7490482330006177c6d68527149a21c40544003804a09ec1b4928104a2320c0db8002815311ac1b485150151010614484c9003203ac28a853d0f721ea417c846b008204c409687bb0fa21f0438e847f0a56029c13d80630176041c023805d1e02309423e8479074e370c210806502921bfc3d283990b5a1644312404180660be400c80a70512132428a853d0f821c74235827b020e017403180c100161ee43d4833900f61a3458c8527025a1eec3e88fe31e0203142d585af0082123485e8b450299031633591b32501010619c8b19141221bc32c811f1b6100ce14484c90a2a14f43db8e2d00823da403d8b8f018a0a2409780190992145429e87b71c5a01040ba80a50f761f443e0871d0f6a375c3dc847f0a5600cc45d88b9112207a40a58f8f20461e9406380c30dea1bc43e486ff08d61454053827b020e012c7ae8601229500ce0198040818b0514020c07b171e006414484c90a2a14f43db8e2d08d61f0438e879b001609fc00c82890992145429e87b5026611ac3e0871d05f201ec075800b026204bc071886710ca28c4053827b00c6041c0208a251e9228140628a29115630aa099c0190512132428a853d0f6e38b423587c10e3a1e6c03d800b0dc604cc13fc48f06d2038c4328a310153029c13d8063020e063c02380a882670a240978131025a006426485150a7a1ed43dd87d100f61b8c3e0871d05f203ac005846b01c6219c4328a31014e09ec031810700ba3f8c7a480c5145204cc05d8a270d4a1d746138669185103160238e530f2a3eac06287f0826703041ee8db31ce616bc51240e38992145429e87b71c5a290203eca131d7a288203dc289001601ec14d81331c3a3ccc3ee407b80f601f400c80eb0512132400585150a7a1ed43db8dd70f1a09fc50f817501c6052c7c7902301822af45068609156e46e41ec920881c701ec13f800b143e0a24264851521d62b1203dc2f302ea01f4071833d24a21a4c13f812b05f2006414484c90a2a14f43da87b91bae1ea40a58f8f204603040b780a7201e04b4175848d1b6201ec6e184c3200e18246de8f01151d0bae14484c905e6052c7c780c100fa038c19e801901d60bac3048a0d200e11f495542eb80320bcc14484c90a2a14f43da8dd702ea052c811827f163e23dc47a82ea85e701f407186050d260cf413f812b05f2006414484c900161454440853d1e921edc5088e2d014e36f46d8815303be01bc6e682271b8604b47d7919085d7052c14484c90a2a006429e87b508fe14ac3d18f8f0186031c2d78fef072a190c31e846b0992145429e87bb0fa2029c940900f0bc20df213fc7550031038e17c80e300fb09fc175807d02ea145414484c9003214f43dc87b51bae11fc295914515d6052c1a08f8f2046030456f86090f4a0e442218ddb04d90bae0a2807c84ff01f414480190992145429e87b71c5a1e9a0a2c7090511033e7f78a4480fb0a242648515003214f43db8e2d01d6002c28a8a410fdd0066144807d0366051470e8289003201f40d980cf1296051483b895082c3149c92f41458016370449240cf836601f41448c951c7a0a2403e81b3192a033c264847f0a56253c7c890fb1a3e)) (q (ReplayFast.packedGroup 6 0x14940af836f108a20dc413884100fa035c05c884b104621248d087b51ca6415c244885c80fb01a40258525108a0db42108eb9265a20f431c82f106d2208a03dc1970096057c1b6807b00ce06d405c88c1088e32b4461851f08b602e446085af009601a475c88231ed638a203dc07b108a01f42108371009601a40af85330d0e25640b9819a80fb05e403dc07b20ee208a03dc8d500ce2172025c07b0096156c2aa854d0be201f405c85bb016e230446988c30b5e17943778d78816f019c2a6807d017201ec2ad85f10096216442585e50dde02da05cc069031e057a05bc5550a9a16ec35a8d7880fb012c411807d00ce216421283ee80fb012c3778443001a005c03d80b70a9a156c2f888d31186312c422404b80f6012c2ad854d0bf244b448188551cc623a203dc8f300d1012e006801b0ac6005c008804b10b2002c8c69077029624240b792ea80971344025807d00f6212c22f90f50f6e1094860842880f701a42ad854d00f501f6034815f06da00342ad80170a9a01f2025c06902be0db4006855b002e1534025807da25a02d429185f30de5012e034855b0a9a012c03dc5230859012e005800d0ab615342fc824f03b2012c731887280d3041403d806911a6232c31f807d1186157c2a686570ab617c43778ea680d301ec08286ef0a9a01f42ad85f10172157c32b815f06e201a468d8d7f0502186c2f28d7d104a45ec8f8406980ce01a205cc067020a216203ec3e9017201a403e807b020a019c47c863f11a501a6082800d0036005c00888590c7e01a205cc07b020a1bbc082855f0a9a195c6b4407d904601ee03d885502d2179c05c855b0a9a04142f985631aca01f437240b98ab6153408285f302d201ec0068017017202d4289815f06da1064236880f05e6212205cc017001a02e42ad854d020a17cc03d844082d3041442c807b820a01ec481852d0abe153432b855b0be648f2082c48300ce094c23784bb0906094c2378169000621f46d18e4f0bfa1c5421d8d9b088a03040d98105105d120e129846f10ba20dc83b885484a711bc0af836d001a0dc400b85550a9a123c1448169036202d4241800b105e029c12986cb08da44ac2dd8c3884a7029c005855b0a9a23a42fa82528907003400b80b506e2156c241854d10aa203c24890450f6a394c7578841174217d4220449186da0dc422284610d96212a247c82308de003400d80170022002c42e80690a1e002c422815f0ff62b94420446f88de12262af85630a9a1f1c006801b0ac6036c6cd446f88de215400d8011001a005c0348b8f108a158c41b8d890f821ddc03e8421254911be5c78067119613342b18823001621b40a58f8f02df03040b744478232042c3964443901e019c4104441901e309c425442d8be64ad2210c8450502203a1aac10b011e3eb482e82ca860f0c94142830706a9103e26883f1864a4c0c14283078eda1dd43b08e83060e14f21f7c4d1092243ea1f1c325246d0ee60198eb900050c1e26f84dd060d0eb63e0877725490ea612f8c06874b1db43ba87951d0645221cfc24119b2337c3348cd0873317a41cacafd00ce27aa1c4c06713cd0e16005884286fb2254033883a86e72214033883886d7344c68c8d7b0c3e35d21b4c4d10fb50d9e08d810f0e5a432219ecc8519d50c261278e1b18dd0be62be8dd485e7179c13d914a85d706344dc427f8d5a0b1a128c86110c60072119c3330662266a10cc523265906de06c8cc8831f11c45b941798ac601f20bbc70d0ace13bc4ba416990ba000c483414d922e002c4bc41499242000c4c34145937601ec560413398c6327c2458ca68263186467d412f866e262a039c073239d047e4de90eb1315038e071890a822327fc083c2ef0711038e83b892081bb144472a4041843e0102067cb8f03190336001818c818f143c43a40c5939a272483b898c815302a44d440c39d9e3eda054d16913590296229846b1231018e28787bc8097000c019804b0d2614d426b81b30df618140d98693067a0be40a191b70256135c03180a50ef23f8c2618153200e18240af83e3148e3f546d884f71f4a05a2052c69300f201bc0428db10a9a0dbc2af837102be23cc3e3811080c7181419e82f9028646dc26b80630c9a19543e38d39098605c48b6916b04d208dc3b54063859a018c164407d82be03640b7406385724c92019c07d02f6018c019800b014a292c99a87f4814b128c03ec06300fa2a74268800b145e05d428a87b30f6a1edc3dc87591c5a1ea4174814b1e923ff46da867114ea3c6456b85ab05fa0b7c042905280fb000c0a1806309a2002c517817500662b7428a87b30f6a375c8a2814b1e923df457592eb14ea0c8c06081b312ba1e7456f91bb0c12130c25f928508fa1102031c0630cfa179c10c40638016018c0198791144d018e730879102ea00cc0d9840e80970be4372804b06460d92025d0fb0f6a375c93b404186c602ba019c063014a00cc03e804102ea012c3d987b50f72375c54e814b05d2408c8718adf07762b5a052c07d00c60104019804b03e6056c0ba8c590f6a375c0a58f7d25d6408c19180c1152e0f743048443097e1b8203ec07d00c6029203ec06300fa3bdc49e40a595d601040258515228a08a46d184cf08aa17f456b927f15bd01f6031804100663dbc54f40638082200c02540418066002c0208a2f03e6) (ReplayFast.packedGroup 6 0x7b65be8b87047a2da20e3c1c7012631ba0f3cd3b0ed209042118d4a83a31ffc1a9405980b2182c7ba85a680b30164006826683432f14704408b820e0684645808b0142093c5938ceb040e07b489d8e19195d022e0d981e70142041c38d908f049e45f40e886b10115079e08380a1227e1a340d08b8f067233d414180a703ce0cec05441e7820e0284847824f171e068438d917d0d620ce467a82830156029c34683130a1626a44d1846b07f233e20d0c0a1020e1c6c847824f171e45f412481d10d621aa40d09093061632740f381b304f60a0e4a183370832248a0f3c10705de0d8c64c41d18142041c89f41a18142041c38d908f049e2e3c8be86ad0d621aa4849833b03a206840ab41d1820e0d8c163415784ea04465018a65133a49cc53441078876041c2c391170ca637448c281110d5a2c6c0ab81d1049a349c1b082cf1a7d074658d8c77059e338a0abc1070b0e461488b86531ba230b421d810702221ab42c3918516360d841678c328223041c2c381e6820f10ec6ee81d102ae160c89281d517ea001c01f88ef020e0d94144844306160fda083c1b30876055c2c181d51bba00fc47781d117ea1b8c1418111029206bc5bb8003127e041c4984111835e10ec0e881570b062fd40ea8ddd007e449447782890dc60a0c2ef842b090609cc40c80a7022236243dd87d10851120e14480a908df029c13d8818885710ec0e881570b062fd40ea80071bba00fc89288ef0512110c1fb8f3b06261aa437185df085602a40018a0e885709cc05b88192692029c4c989971336115c2ff842b085316c42e441e7a2da02ba0abc157230a15242a3854b03ce2a1c8c3843b073f10a494d839f088334cc0fdc6691ab1079e35b81bd0d1a36b40b0897106c243720abcf530d6e07446ee836102ae1a3477791910859055e6ee8157007e11020abcddd088206cc12381d51bb637743fc857d02c6055c23e81671f99055e0ea85490a8e1adc371843b06c2091c6ed8ddd0ff2079c305857d04b207ec11d8099037a055c21e83d1095a4d2c0bb8d4f1512000c05441e7848e07542a4823b001e151c0f391c483a343fc88981d10972091a0e8c1d10012001c0e9854b0a9243fc7a98295089f1a3487b90b2887737743cb8711087643fc889844088771c4421d82b506723b7c1b18ea088771e5c6ee871111de10ec003803b08820fdc223c289088729b469d864f047e31942458cd4888323bc216443b86c632d2216c40f051110a694d8a1519d510966668cc70cd2332a210ca99077208cc0624419927e002c486429182520c4c8c98290881f34ec327824d18ea352c2458d6287af287419b8ac2870b3544650824b19f108168b981c880cb08148b8806481bf175c0be400d801a037a0b0c00d02c1030e00680c280db0034036437d801a21ea1b8c00d0db50dbe006887883df00340f740d5801a03520d5c00d03550236006808c8633003418c436d801a23321b4c00d26510d7e0068bc681c300340704341801a291a19fc00d0ca105560068154866b00346c54321801a36c2038c00d00e10c7e00691fc85e700342e942f1801a3ed2155c00d2231094e0068dfc84a3003481b4243801a1a2a035c00d00d506fe0068ef4833f0034767419b801a3a5a0cbc00d1b89063e00683d682ff00346cc417d801a159200ec00d003905e682c913e82df358430a8d5882d3153c91c40879946021c67d412f825e26f20afc4c109623de2082c2ab1941036651a80671321033e93d8af308a22c1205cd29d25c225a205bcb8d1dd62d6a03ecc4d1886122c60a407b8a46438424e40758df201d4229845712f101d637c897708d62c92025ce9d01b5006e00d804b00ea0e14025801b10d601ec468807509a222544218dc10f6623243db87b91c5a1ea493a9249093101ee00d804b112a07cc03a404b80f6019c42b807d0096019c05b407d80f6012c03a92510646019c0e081c310ae02e442d83210d2620d403e849e8173494419181c1037a3e142898c530bbe31ba03dc07b0172019c03a885b20ee20d203dc0670382070c067807b107d035e5e592a0817302e4067c0750036103c1be40b980ea019c0e081c3107e0c849118834816f1d9441f407d8382070c0b9817f063e20fa03dc18516cd01d600d872e80d307040de908e80970df400dc1c1037a423c637854f0aba01a42fc841100361584870804a80d301a400d81c1037a31bc5a981bd03860d7c03d406980d207040e1831700ea06f40df915704ce05f406c843710362d6423588b080f71ab414e4069838206f463791df038206f48478c6f0822006c0e1819f0d5a012e5bf82191235006e0d988171736224c025886100360d0444f83351135006e5cd8893102e07040de81c30035012e5cd8893102e07040de81c3067e006e41d85850036029c88882428037205c0e0883b0b0a029c60e40179372019c0678aa8802344545fa897f03a900360af853300d2012c292807b0e6a0034008844f106d0046006807b0096215403485250e6a145a006c0690096149403d873506da01f42688eb9265a18e400692d7016e1ee47ff88a0801b01a4025852506da4cb431c8eb900fa1454005800d0036005c008825105d23fbc83c886f088a1e1205bd27300fb01a40258eb900d2012c292807b0e6a063203dc07b00fa019c436800b104501f603d80690096))) (q (q (ReplayFast.packedGroup 6 0xe1c0de84870952377415f855503762e7c5ce8b51080a024c00e8073042e22a215fc05b1bba12041c384b309520d34201860116fa23742db808507a90ab657f810d80ce27b205bcb871772185c5d6405b80b602dc08685ad044b06ec5a8410d896a12a411280b7057e043425983d300b618045be82b90c4a073410a861303760ab446e41bb83762e1a086c22500b618045be80b7058600fc31281bd0a0213fc2428487096613c425491770afa037c1e78f3b0d7a043423c800d191d04360d985f080b702dc01f8625037a12cc254851f0aaa4aa404985e5021a045c02d83d30a5b085c8c3451f816e12cc254851f02c60f4a28fc0b70b5a18940de84b3095245dc4458217079e3cec2ae826a855b3f2c2d440b7816e0ab411284b70aaa4a1489242ad8c4a25c205bc6850449009e05b82ad004e2d5a156c0b7004e2d1c2458b54844b1204254862b113a089401a908b20fe147c156840f063a06e42d042ad8a5a190c31e8b47055a2d5a112c4a909660f4c2be83cf113a18ac25b81d91d5a08946e146438a5a2d841568bcc8c7b177c126852d16b60ab45cb462b896612a431583d30c7715f481c462b8c4a12cc2548c45079a045c05d46258bca11cc27f84b309e212a4312841d0b0618ac1e9808522d918ae2c1860116fa237482c85b7020e075483d800707ee18143768b988c4b179420584730c471c842aa46218c022df2309cb4f169a0b445a4460196a208fc5c345f18dde2f0a2f2c4b309520f3c8bb83cc884b336411f8cfa8747117c38b408b81160a942f285f7211e160c0ec803500521ac4356853e8117022c2fb43038fae27ac055891c8117180415285e50be2022c17b86130c422d941b086ad062e29b41d181b320be0c0c68e86691a490c0e181903319ba18542124621854a17942f8808b211e180410b8b6506c209a2309d08f057239c414483870847108c8474601854a179484785831f9517c62f282a50be217e61b08b648be317e47e582a50c0217c4303cc390c2a30f22f8c2a50bca282c2fb85f1020e17e47e585f5037a2d2c5b283630d621ab46f4853f20fe09a413681df0346139a300c5f91f9617dc2f88107042e179413445f98b0617c62f282a5211d17962e882a51e7617d42bb857f0ad72dec89d8669227e0d8c158454799ae1d1467c453fa11e43bc021803f088d139e1298097055614fc0c540418082041a20ac36104d90a960d980ba842341fc20a41698422139a099cc6f02661ab40b485f71d62151c1528d9d25fe389a152d08f18de04cc35685f708162d6445b82a48a8f423c63781330d5a17dc2058b591f2a173475885e1116e07b458091091c4e1d046ce82a58bca44f2099cc6f03da06cc580908f06c604cc2df857701760d8447085ef016a02442f08d830ad60b340b1892f0a8e402c32382a48ad7056c2b591e28267423c2f08039026517ae2f08de919b617d43548e088bcb184c30f8cfe8bc31ac420985f68267423c636908f05120d3469d8769047a04ca2e9c975000624522e4c0850719158e0948298814b1724052845713e50e8e6a185631a5903961d180e5087911462e9845108ca2aea2e9cab308a62ac22e4c0a51239170e0839058802308ec2a485590021016e25b84b3090e016a2dfc0bb016a104c0488d830d52336a2d6c583007e07522d3ceb123fd16861a789b08b2317448eb45658aca2d4a2c6d32b257915b60498f1c8acf1a348ec90b28acb23ec8638b6489970964637409f813e435c63744318ba217d21a7c067069e262c91189b8869f10c403381ad121e26e41a784cb064a064a218c06700360d3c0c29313035a0d1457286970182243c4da89b9050210c44de815b180e1e3c302825f10124ba43d584e90c66456c4d981610b0e17bc00483088ac719a469e439782960e5a247c549091d158606990cc81bf070406f455f85f635da2aec03b0e0514be4b9801a89cb070c318817c86832c641a044e3890e22ca1cbc52f09ca138c1cb452f8a5e1e9481d455b95de019c4ee455596fa2e1c1208bb481f7091c82e8c6e80b7016c00e40f585724792078cb69176a092c5c340cb81962ff407880fb17a9032e07a80ca8a9f30045f7824b17bd1536310891e8a7f04a4164453b80162682299cb93172a142a296cb4f118e2e8a290c27904f6145a07dc76301f5037e2cb80de8a3f087c3f6451d80ce17ac4d4451792d2002c48944c18c121eaa226c1df003907fe0ff8bf2841f27a44148461089a2cc2078c0f701e22f4207ac0f50981032e60780ff01950826143820f0412322221ac5330869144620387fc841f083c14344fb88be118c4b444e9833e4b121c4c45f08a60e2427444ef89de2c1422b896889df11ac2298964819f033c033849a89d3117c2298af889bf134406b44dd9bd216042fc413b82760072265c9af00ce2a52260c763181e03b461244bb8bae08ea25ccacf00ce2722258c57d2072091a256cd3f19a6090467a40d182aa034400e44a585a632fa251c5831bfd127e0c283452165126e24d89f308a2278224dc46508a62772248c6270f961502247c55107be0bc2244c03b006a0472241c06700162c4220acdcf082910ee67a8c33047e334a20bc1bd003a0d7c0218416885b492c2fc442b9c724a320fcc1f9195d10a60db826a88470aec15c8442863b126c21642838c8e02d412980930639) (ReplayFast.packedGroup 6 0x4c20b7cd4f0c3633e20abc16f19f904a6303823f0c2a3372082c42518710386165801a80db00ec2c185be80b3009c2f986e3093e055a02ac09d000e142c158805b08f61862013c055025200b4013803b0386024400e85090116041407a90c7224a2dbc32381b100da062a02ac027005a022c08280f5082631b420885830512176c2f585350dca009c01681b30e4200ec805808b01ea104c200912516de070c35484ab066a05c41b082a4804f00b407a808b020a071c35886e3020e0d8402c84fd04fa009c6e7907f11de001c004803505fa0a245af80e10d9613fc1ee82950aa6371c13285cb042e09bc0d981af00aa370a132c10705fa00d46e682570912032c8e981af057903861fc8566804f09f40e386e30d6200b407a805909fa0d8404586a9020e04140e182b503960a2c14882b104160a2407080270a21038614486cb0c320f7400e80e100da12340a9806f02e2131c15e827b1032029c0528d0b04ca122c63442bd96ee05242e9800312fa0e5c49842b187fa100c3a6895900b60b82148c0f5097a233c1448b5f250a1d3a13ec1c70d6200b402c84fd06c2022c2f686a90dc601046ed83f70956001c009809920fe0a6494585531dda424c30584bd0c4a09ba02cc361005a022c08281c70c42282c2f686a90dc61ac429f907f04fa100c3a682910252070c14c85530562060c02c801c8563108421d42a5842a099a148c621038e1aa4505808b005a0414358853f20fe09f43a6840307fa03d41b181c304a6123477e82e084fb082c2118288838f071c016827d011610346fa830520b217345058621060e04a41868298838f00b40e382b504fa010c045840d057204140e18df509460c1482c85cd1416188418381290532094c3729007095e3a3c246874e812f025c136427d805a022c0e3820b0572041414490590885082e2918752838f0c1401690bb20fd0416846863105761ab49618dcf00f500b6082802d01d3423c12785d1116900b6152836306c2041431881c307d2071c637918901e2024c148831506260ffc4db838504fa00b42bc80df09ca166c2ce866104de042c08486471f5a153c11380e90b821d0405280030416106422b8a8c805b0e146378093010e06cc7d6861f19ee15a4016427d87be09f2148c1c718de024c078918906c6041431881c31bb62a1c15e92c1052209f62a4850b091e148c32b41c7838e385409941c78ce6041435683611f0e3e5209fce15062a3822082c1c7011604143588413211e174408fce870ad5041633a908f020a0c5496080130ded04160e3808b0ce619d4847917f0e36070c288874d21263bb430c8219061606bc1b1810502560b340b1813f064201c481a85c10ad504161b182b103660a245bd86450a1e000c264863f04fa1b8c08f8b7708d60412322c6770c8a26e455d827b014e115c61246778c8a253233ac1c70ce6022c20081331c2a024c18a84ab0cee382425e86748cef12dc33ac1b31e3a3eb41b181708ce704cc27ec50909fa140c27b8313212518660498f9a85270a4c6b141c786c6071a26ec2af19490a4e653824b1a01071e1278293038e149c152429398de0a4c1858313062a093c04984dd09bf06cc7d6420b867a082c3e144dd859a207437284dd18de093c04980f1231206cc309830901761b846c689b70c12000c052838489bb2b042f38cfd04f606cc4a6429398de093c543855905250eee10c88d684e33414138861b0c2235b2138c2711ad50c6601a907e860f1d3426e42e797f245045ee42718c2a35ba0a6c8e311ad035e06289bf09a20bb406b40c5818a27245c789cb0a2606cc48884d10bce11ac13d90e722961ed43db87b91382391c3d49245135e05341dd89c5035e1a044c691c30d3903160d780c4829b244404589c30176309a0a0c2e7029a05046da83ec82830b9c37786ed029a457426c814109a20c1c715854310520d240c28525269636fc2da414d85ce137a0a0c2e709a20a6c0ad801b02a20c1c715854310520d240c284810a4a3c2c1bd8271029a1b8458486630cca18e418c8d81093104ee0a0813a8b1f34bc28f44ef88f64d2423e44c1a6761b82171cc41049a3592114cb1108d6276400585c50452177406482e284532c444ec851504522bd43df87b51bae002c2e281751e9a3df47e98807064613045684229962211ac4ec800b0b8a14542778229100d13be1dd8aff162219d41dd8aff13b22c4400593190b890776052806709dd00b61d78c870c32097c12c8c6b18ae3244659802d03e201342c792c703b9055630b8d6081c30554070466f895e074232ac2211d59091604c808f048919461358de504cd193e12d825f0af5193654080671351190e2e686988c7b33ac1508ce28c5706f40e08c6e8c4b0ae40b8821522d5184e26184af1e3a3eb40b846018c3e34ea2f8c45708d22bba2f2c517036906ee4b4896d0a2e06ea1cbc393072d172e01a8cf2815710bc05545a98d1a4b022aec76f072914ee28490928157244c05589d08a3f070411b84e88a3306d4278c53b150112a66ac87ad1a950f566c180fa81132fbc60f8cfd19f631440448cf683f32fbc0fc8cea87a733dc5f78cfb0f5a32ba161c5d70b9631ba15fc85700ce23420ddd0770a3102de037801c80e7222c05b405b80b601cc6e782fb1bb901ce03992b10572016c25b92851bb901ce02d80430902)) (q (ReplayFast.packedGroup 6 0x5fc782401b8036005a058c363004e09fa00bcc6f01c20344847840b0822005c04083d0802f005c63785ef16a61ab4354908f01c2149c05880b30816087408581ed16b217ac0cd81ad0316033c06a92911bca49420d0c5af02db2bcc00589ce82ab019c0058b0481a331bc5a986a90d5a038400b821d211e07b40aa81a1016638240b6819b06be06942e091ff06ce078c2cb859b01a2062c0f282cb061a15820d2c6ad016605b435484110349066e10e81210335069610e80710272066e27182ca82db3f7417d852e81c3423c0b68c6f0d521ab42f785ed002e149c376821d03da121470480e1033e06d432385bf034a068c2bd855f0b4505b60da8c6f223e102c00b8d5703361a240b6419b8a4e1ae4325816d881607bc0ee80e702b903de3e380f682bb0f748404155a11e102c6374147874215c200bc01b16a6005c376401b82662d4a00bc0170dc62d4a00bc687211e31bc0d081ed08162d640aa815d16a61ab400d810b002d006e05984110a6a382400d816d03160d7c0a382a7103a0c342b082fe82db138c09082a682bb06d40aac1ed18de14d4343908f1c12301c0c08401081606842938b81035a3c740d181a5073a145c2a18e6701dd005e00b834f08ca114c9578aa081c3070c070413f94d6019c4cf40f7833e15ea077c5a1069e002c55440b789fa04fa030c24303361ba2026c12b016d00ae030802b1ac201345da862b19fa07ec07b8d65034e317407980ef180230ec0188155079635640b581b51a6605740b6820d05021464042806f08f6063c369843482ab33f40d38c5d01de30ec07981551801069e0158d6104be03dc026802b1ac242d4123840504c632fc67e843708f60fa40fd81a71ab212a40fb8c010502021428c41a781ee01340158d611aca42d41fd8409086e11ec0fd8bb5176e165c1df83c7036a068c0d38db71b8d07c601d81f081ef33f46a880f718ba07ec02681b501ce07720f8c25f18dd014e6c18f1c8057014c6008cfd00c203e461d80f318ba00ac01d804d20150186026842304f233f2029c02b22ee356430a8cfc805732940308487005608046008051049e07a45da8bb70cfe35640f8820700a632fa100c20119f900ae0308c6f091632fc12d8d3f00563004169816b1a6500ae2458cbf00c209141278c6f19fa121c652804d176a2edc01192530e8608147d6873b1a9631d401585751ac6072414d82a31a4e123c0d1930111c226dc18a8dde891f01340fd81b48917018412b8c6e840b10147e14157807a402a030ccfd040a317467e8157180203cc65282010046011c1278c6f012601342d28061197e1c0439d83970916352c699857503920aa47d68c74891733f430a8d590436013483d83631ac9014e0298d32840b185c6a84157849e05560188309009b01346b08cfd02aa093c30b81191aa1055667e804d1ac2081465f815503d207d40fb8c011ab2185c8f38d5082ab055462e8cfd009a35848aa87470e0a185c0ab8d51091e461c08d848a891f35441118119091730040aa849f18b90816026883102ad01360268cbf040a20c46ac8cfd009a32fc12c848f048d081602684cb197d0136245804d0232093c123825d1a7e0b5c1698d271a660ad432a404d89160554026811d049e088c385404d9aa21294637825d1a7e045460082c319fa07d4245859702aa317402680eb05a634cc25582d71a4e12c41028d62896315e42724205994a008c2b9820509ba059463a44ab874e0ec46e98d4a894b07ec2458b3d1a66359437686d505a634fa245cd59094a300467e811b0915129667e815518ba23643a3870503ee123c24fc7e71875123e08c848b8c3e35420aac11302a9121e6a8861719f9055608582471aa233f412f81548883019c4ed44238bca07ee6b283631a660d8469f8423049e0b3c1698d27197e1d4441881fb1ac5108e6b28361090e122c2208422891735941b08d3f06c634cc1678d27005a1c84220c10b1aca0d8469f83631a660b3c693802d090e1d446b1826f10621102243cd6506c234fc1b18d33094a35941b08d3f06c634cc12c82cf18de349c4188751073d108e637842304d90a2e1458d62885306d4035c43300d606d4213c0bb0b0a2384428878f101202348ad406b80ce06d428b80a70a42307a01cd08d0072423c2e88f95211a00e4356913e807342342bf8039084e1aac359806b0e6e17d421485d1160249ba035c4270d56423403581a11f59121658081ed221106860498091160207b4704406b884e1aac356908d16a60704058806b090e04840d0406b80d600a2213d08d06ea2d4c0998426885312140f681c10ba205f20f2c55700723eb40f28428891314944ac84ab00ee0d4c58044278dde2d4a212c72718a1108e01d900a88330a642ac823a85cf14d46ed85630a15082610482e6828f08640a343ff8b3e47721facddb1b9e1b7420e8093234d030e2eb80c285df0ba41778a6087e733e463f8cfe87bf12bc8024397880a00f42ca43758afe0c2a1a0c27b192a0a4a185c5d10be50c1e11781e1046207340cb834085c327dc91189d4857b019c21c922313c10ac65838aff1622109c57a42a587e60fd41ed8b0306ea2bba14ac21f22d90a463068cfe851734041268c3e84fb32346ed4265965e17fc592416f842e05ba0e3c24718de00ec84584b1073d05be6718ceb05a232ba098c16f0c3a) (ReplayFast.packedGroup 6 0x179c1c0803313d9025e05f92710bf64a141c6404b817e066c1b08041020e012c6ec85fb24e207340e58097019a037437b80130b51037677786bd051237bc2074097812e066c05f8107009617ec0e58041048e33141b084ad039a3764371862b04ce09b40f083ff0486038477780bb000606c40d24097833602fc083804b0bf6072c0208247198a0d8425681cd251637647a986e30c562a641338537036206ac0f082431301012e0cd80bf00820d841b1804b007e423404b8247198a0e7c4188266812f025c025812d01ba05ec64b80e303361b8c0d78a9881bb038c04b819b0dc602fc06e8a9903621c8409240dd817e012c076803f01b9049654c81b1032a0d0c4ad40ed8772025a071c19b00820d8425680bf0096423431580e304764b042a8855902c225c406340e3833601041b084ad0126031e0fd8c77049a30ca04bc04b03361b8c1b08041018a025c4ff8333095a031c04981b3035e058c48e899704f61f1461080ed17e1031e0cd804106c202fc062804b012e1b8c4ff8333095a4234315823b258215442ac816112e230cc0d98302812f02fc01f819b06c2010404b84ad018e03760a691a6818f066c0208361012e12b406280bf211a00fc37181070c56073406e80c7036213447578ebd100a143474186bd024a15041218099088a0e8c0ae80a4818f06cc75c80e3018e0a2206ec4d1035e266c25081b301c5025e0cd86e30319012e0cd86e3017e01041b18097009603740c5818d835e06920c5c0030a2a14940c58dcf11e223bc0fd84d5038e18e42f483f51fde2aba06ec04b033602fc04b804101ba238c001418b8ca60b2206ec6e306c6031406e89bd0592194c1448d890f6a375c7e987e281bb03141b084ad1bb6041c0c680dd0316033666280cc81bb072c36e80dd136506362868e5483170d845d380c5095a376c1b1818b21161a9c342850b013a04920c5c2c91b9e0fd447792f50fa5049625692c1234e3bbc144850f1ca9012e0cd86e3017e041c1b08363012e010402580c5137227fc16481cb0d0618e435786530d4e069c14482470d0a13346ed8333174e1b142858801013a1ea425d866b0b5609c2025c0bf020e066c371836106c601040c682c903961abc35381a7048e1a146ed804b04760274285853715322e9a025c19b00820d8c371818d059202fc08381cb034e091c6ed86850d4e1abc325862b06c215442eb81c30132199c0258a9904e22e9c130850b03160494842872b200230cc05682651a81070e12385d70c56070c54c8e9d0472113413741c384e220c413741a7833602fc1b08041198a069c066c0cd150d069e0cd86a70d5e1b8c1b080410aaa12b454c81b10a6e0f52066c7210bae04641378831190d02fe0cd836106c6025c0208c6f049e462401691291bb6028454385d9017e0b140d38b8f05d60334062833313790336066895902e6236a0d3c041033602fc0fd802d06c6025c0d38033038502fe63780bf049d070e16285e71581069e02081fb033631bc1278093005a0d8c04b81b31f5a0b142f389ba833701040cd92b703f5066e02088fb0dd61c8408a80ae812f010414d81fb012e02bc2b28d030dd6092c5438031234a32a204bc363012e31bc127802d0b2602fe04984de812f0d8c0fd829b1b9e025c0ec908b0a9602fc8f08297117a004c123929b017a04ce0f38383051102fe14d809703b2152484580bf150e4a6c31e824119a20a8466740bf96360a2c31e82a1049a30b204bc29b000e002401d803f048e2c6c11d8559052e299c126829e8073164c01c829c8083025c02080bf1c2a05e2068cd031f2e310205fc0bf012e022c5b2840b04a902fe04b80410c5a02fc5b28b53224a00ec10b819a817f025c70a913f22ee02ba04bc041017e022c04b80d10822104c3728df50b9a128c1b086e10cde389a068c0971bea17342c1830b1d62128c1b0808b0dca1b8471384af0a46074420187250a8e0fcc30f8104812f009c1b180d1012e160c185830501160b246e7807b088d025e0d784a30b060c2c6fa85cd01a216b409981a700660d8421d86211416022c04b8de90e9a148c54c854706c21b8425784bf04d2085441881b307ce0f3c1db85d2834f0d8421d85470c42282c04581a7012e1d340e186610936029404186e523aa0f3a0e1c4bf0dc206920d3c1b1166a0292099c6211416022c28881af012f0d8404b92f881a3160c18584a3004e40e41aa8414817f04cc01383630082022c2e88e1507ee02fc2918407081a446c743913b1f2a0a2416388d70c0102fe1fb809d1c2a45fc38d8ddb004e0d8c2858375060a0b1c0ad86428083022c29380410d52034400d8e1507ee376c38d917f017d03460d780d10d521ab4013836106c6069c04585270bde10ec81c82c9174a2e9c0d99108834f1ab4371808b1532069400181a7244e41fa0d3c6e30841069611980c481a31b8c35483610116149c1fb800720fe03440d7842081a32e945d390928083022c293892900822dc42b2800707ed010604585271252041c020840b01a1066e662826a81a302bc6818d5704461902020c08b0bde149c49481bd01a2041c0f0804106ca2d941fb825d1b72066c0d28a9306d5069604585271252041c11180ae8337149c4948b651bb6041c0e58eb9015e021436440e18a4e1af40b080270c6d0346293824301a2192c35c40d18486)))) (q (q (q (ReplayFast.packedGroup 6 0x2346ed405180061bba01bc0e9227d00760018037003a00e612386ad0ddd009e00181b4803b000c01b801d0d5e1bba00ec003006e1bbc0018037004e00b40e582c100ee161c03486ad0d4e1bb4112808d1bb6142c20e841b013a0e341e09337078608bc0ef801d030206d201bc003004e072c03b858716ca1bac18585270d5600a45e1909300d208d4026402d8006194c3778b6520b21baa013c0030b0e42340348dcf211600d4013802d0a460d4c25780290dde1ab437686491a720fd2016d08b006a00a48468dcf004e196c29385870d5a10741fa865d000618c437683471919009e2b282470d5a0c1403d92b8802f000c0de81c1002d004e4fc83490186301a008c259012d000e0d98003004e0d8c1b0802d006e1b8c0089251062e323434690b306760274009808b0ba200e435680b100a2016409784990432125409d840301ca114488d405980a2009c1b08003186601641248c9c80b3317c0134051804e00dc00986ad06c2000c0168011062e42cc04e808b0d1a49441b18f1d0c2603847548027006e1b8c1b18011000600b41b090b3062e02747d68f1d002602c4346833b00723b7c3568c6d025e022c2f785d100b20444676888f17e1004e01380370022000c016836121660c5c04e868d06761b8c1b1824f22520c2405d8fad1b1a004a01bc003004e0d8c016836100221b9418b86930f1e0c6c04e803701763eb405a8f1d0c263f8c1628593007a363437081450512196c16182590c12179c276805106821e7a028c0bb08163a1c6f1873114c6114449b8a030716267201bc027000600b40088361062e093c2e88375023d009e001913f006e024c013403780062d4a013cf1d015d004e1628593025d00366ee87970e22103a001c003002637740838011006e009c02885c300de0d843728edf191a1a4c20e8b19017e06f4304851f2372073c006406f806e009c02880030b861baa028c0110bf20c5a01bc003224a461c8c28587006e1c841cf403780060044009835d056a1c8418b4013a226004a00cc50b0d56336a001c1251da6004400c81cd000600ec0de8cc50e420a0c0cb81e104cd0066001803b1b9e431c446872120ba02ec94d83bb0265000e1b181bd00321b8c091801100260c5c76f8c8d0d26072c82c831b1632031c0c4825300de054c3bc80dd000610743a783c1060d000e222801302a61de41b1812308fa00dc24684d91f9a04b42d58217051201440018d890fba1eec3e8854d184e4a0c4f640dd837a106c025838700e205da028c3810606306c16b8c2e80331b9400880131296041c17b80dd06c2009c18b90b30d1a2c6409380ed039606f41298edf067608dc0ef836d04de2ddc028800d1d7209ec18380a5051216ac0a486270bbe006435e847b0b6e0cfa0a4c7cd0faa375c7298e831b12265c6c389fe824f072c0de812704a503b60098107039606f4008802701ba0d848598253062e0bdc076812784be03f2076c013020e072c0de8011004e03741b090b304a6077c4a5868d16320bdc19d836d04de003475c800301da05242ff812704f625f20a4ca5b130e116459941278bfe25f452880a7066e3082076c0ed19ce33c41678d0881db000c13d89311b46052206ec01301da041a013c0130022049c08381cb039a0ae434682bb01ba009c15a9046824f004c15a8123057602bc8bb88ea824b0ce400841238dca048c368802700260aec15c81bd002235743048589063a049410584d508ea049a091c6e50022009c123831506c2004c15d82b9037a1b84257823709d2162418e40bf88f202fa076c82b0021004e091828901da05740a680130dd505766e791310b1a110c82c840e829b373c8f290591bea197c221412382461bac0a6858d024605346e7875109ae0c720a6c12300270d8c58d83610025048e0768dcf01164794182807a81db373c076831923ca048c47786ad015d048e076907f0012001c04585270bda0044091844f004e44ca091c10705fa03b483f800702460d942c885648247041c07691e51b9e009c3568011030a05cc17e894b024606cc0a64123802206140b98289036604bc091898b1cca26e2091c00308de2532076c1070022091c17e812306260c3c076412f825e000c1eb414d8512299c13d8ee916ed049e28d804a824b0a246e8840e824700443468dcf024a0c6c3a88dad0a4a0a24091840e824b0d8437540e3849a00aa066cdf520b217342e78a0b0c42142a062ccd1048233aa05fc0750095025e01585e90066186c1e9404b8056006600c8c368083179c01540339872093467d4011833602fc0208011048e00ec6628361095a155402580c5006607ec1c0809714ba2b9c071833104ce09b452c88310d9a06c409880fb030626da062c19b008200441b084ad0096031419880970eb5004605f819b06c20104008803b01990046008819b06c20d8c02080ed9636004e0fd80c7059e30b41268ce28023066c02586e503360d8c02080110832024c14c854b017e001c0ea86330c560d841b88012812f179c0fd4013963607ec07680c6802302fc2fd8dd903360d841b180410026002425d8011012e3314390826f0232085c64340ed85a61e4c1268c1881c72ce41998ae6812f066c1b18041002608ec2a480bf1bb217ec00892c109760a3c093800924e24a2c02583610dca1b8417384af063a025c29181fb0bd2) (ReplayFast.packedGroup 6 0x54e0018542829f000c195414d8006125a0a4c003085d05160018850827f000c991413b800638d203bc00300ed04e6001915c8267000c551412f80062bf2095c00312c5049e0018b04824b000c585412380062c4208fc0031619044600189d0820f000c4ec40fd80062aaa077c00315a103b65f78bdf047a2faa06dc7af0456013a06bcbef0c2e300a056c0031b9e02a403b874c8153120402d874e80d718bc31a82c880bf1d2c1e8808c80bb000c3778b6502f21baa02cc00300b2017437785d500d50176001805f033a02b401b834b00b202340d084d300061bbc0808bc11a8a34dc02e82d5094d017e001808d033a02b41c9803700b20b9475b87e10f160f2402e819080b3000c067808d09a616bc0ce80ad072601640278f250fc21e2c0d6805f0a2d016600180cf033a02b404681ad0a2e01642fe80a901de0ba475b87d90fc21e543c587d1113102a6067808d033a02b405480590bfa054436881ad072600dc1a585af0d0e01ac18082fb01ae0f2402e822d063e157c07686d706d2036c07e40ed8f8e073488a40d78006145c3c487cf0cf5016600180cf035a145c1a5808d09a616bc34386e10cc6199402c87890f161f3c3f08eb70cd60b9431c852f02c21d7403d40598d0e0d2c3708663095e06740d6847b019e02340568393006e01ac1e4805d01da035c17d805881af000c18080ef0982035a076c00300ba0c0414c80d701de0dbc17d822c81af0a1469140cf811a134c03580b90fca4cfa05cc5af011902a60548bc9011902a6343905b0db101ae03580d7017202a4033808d035a247423480ce80d7035c054806700d627f206bc0a9011a0bb46da40cf80060d249919251180e06140ce869704be11ec213911b09d2160c02540b9800602a403381ad0a86035c25c40a9800602a40d685168153000c035808d01d602a434981850692301c3b380dd017216bc1d49007096a13bc28f842704f6012c2bb8d0e815b000c0aa89d28153000c4df800b097101ae00180a9097206b4054808d000621446038349033a095c03589d7123a27cc13b84d305da0d6c5c28cf5195e1db416d8ed08153000c046800b099e144c05489bf0a7216bc33687b88153000c34d8432811b000c05480ad00ce279407684390696041c06783ed0502211c08883251382214460380c104be2bec97487ab0282276c04685a08223000c05680cf07da064c08340ed8006033c1f6810708d602b414083ad21bd033e00180ad035a0af2054c0a9015b000c08389cf019e10e43d987b90f521ed46eb84d102ea14540a590771e923f4c7be92eb15ee29e45638323018203b40568aa11b823ff4578863909ae14949a08e8c815b000c08389cf019e10e483b8af70a2a3d2453c87b30f6a375c7e98ac702ea3df4191814b25d6030407687b70f1a134429588bf1d7202345788aed007211fc2f480ad157e1e8c15283d907223f7a076c0030d26041c57a8e3503e612bc26184bf15421b7c32c812b064102a60018067020e03b44f1811f138202a40d68110823f019c1948e552422143c1a78eb913bd02a600183ed020e134495087b502222b94054931281db000c03381070a26397c3fd8323065e270421c80ed035a039c99140a981820d640544111a0ee10e2083c00315e6019c4f0410180060642076c0030872019c07689e517b62782076c06713c203b44ef84d702a2134405490fb07de07cc3dc87c10c720d3c3d4877702862cec99f93031d1e379c2d589c113b60b346038349035a3e8422482fb08ee05ac12b81c5009d03b6033932713c1032600186e68153000c2ad405f8b6611a402f404f800602a409f8003009e019c32680c9135a3abc4028e83242236241a789a71d7203b2054c04f00ce03240548003009e019c06489ad065a193498981ad15ca030448689a504ee11541d2832681db26ac001804f00ce03244d6832d1cbe1932064c003009e019c32684d1019206b448692a10f821ddc07683e3027d03b6001864d009e019c06481ad121a04040a8834b01da26ac1b98fa115f603040a092e9069e02344d140ed8d36032400186ef01da04fc2ea804e81db000c3778afb01931474027c00309e2041c541804f000613c4326810701da281c4d087b30f6a375c0ba814b03321bbc3478a7d0192114c49d8d57023600a2083c003134213c432687b30f721ea43db8e2d0f6a1d646eb80ed140e05d428a8373020e29ac1a3811114fe120475c852514c20bbc1bc814b0a623ad40cc86391e3206d453c80c109320b7c040813b02b2076c8cc4111800603b40838a6b134213c432687b30f6e1e6c3c687b51bae134450381750a2a14ac1b9847f1e2a29840468a7b0296117c0cc87a301820e440888a7d0c12220a088c0030c9a03b40838a6b06e6023453d845f13421ecc3db878d0a2a0f6c55f410780062684278864d0f661ed46eb8fd3140d03b600184f1140e0e3c32640e980061bb2072ccf917de0ec467b40e1806200d412740dd8006120c4ec40cf800605b2063c4f7030a424a061c24f150e31ba05fc003230502c668180f9188102be12c822e8117000c2ae8461102901ee00189d100160e52037c1531bd901660a7813902e100e600191f308be119422040378006033a00ec003003a00e45b2401d806e161c00e916d0052000c01b801d1bba161c0e9806900a2149c356841d0dda)) (q (ReplayFast.packedGroup 6 0xce0f483a7049e15f495e81d900a2237c4f480d3081d00b60518473003e00ac2f4802d13d20e9c02181a1049e091c058800d163602b4207803f057207542be803300c6186c12c816c815b007c127800d005617a42f181a1014603ac31c80ad0b1609d441881f8815b02b454540b1805617a42f18473074e03ac0f480b101a718e40ae80ad815a10aa058c1e9005617a42f18473088a0e9c075840f025a05747c480ad804a44e2016c01f005617a42f380a308e6010c12784d5005a4d2c0c84043803e00ac12782471bba373c02180a90782018c12c82fb045d02a600f82470056028c08e805784be0502021c01f049e379c3a785231b9e007477e401f803e423c02180b1232e02c4046801f00ae041405280ad076a02a2058c01f0086028c23985f700521ab4536908f0b063f2c1d38057020a03ac0948bef030202c4066c5b1009d02c6109809b8cd233aa02bc0430146044c014801f211e20c40c64043803e015c06b80430b4e423c471874e8087015c00f908f01ae3774110809b07fa010c051811d0b06188450580690b6e00a406682f10d5a068c06980b0819b028c04d80d7081a007c02b908f1bba0dec1108dcf008604742c18069060a033432b81a301a6139a06bc1010146026c00f80d7011a015c014908f0b0601a42f68a0b0c42057c07c817d0d5a04f411080e91d2a03d46e1413d8d46423a07cc5b71271026e00f908f0b0617dc04d85cd0be9035e2a380e5015a0ec4054cbd3047e2faa04dc0571c2e007c2a3809b0152023407280d7076202b661a823f19a902a602b919f0152026c02b8e170146007c2a3811d211e160c3108a0b00d208842fa85cf200202b4285802903461ab4058803f088649b44f481b9089627c2058c4e703b102b635880288153028c069811c8137007c051811d211e01a40218dcf1bce0e1c09e81b680af028c08e801f211e160c3108a0b00d2017c0218dcf00ae379c1c383df09aa381c73c80a9015a37c415581bf01360662056c0570bed02a627a85cd048610b202bc05f003e423c2c186211416103402b850919b61aa40144057803e423c082854700ae128c30f83f280af028c08e805f003e423c05681a31b9e010c6ee80690152015c10984e70d5a2d92054c0a3020a151c075861f0b5e307c5f781fd195d007e05185d1003e02c402f811d0b02095c04c80d30bea0c2c1fb85a9015203e406d80771b9d02a6054871a81f301a43a680db0086094a058c01f014601a401480b1080e100c239801d011a03e42c190590d52053c0b9818b0a2213f42c780e883172ecc5d583b5168505ce2c185d10476424c003807703b1053e5a08ba9076a2ec207cc0a3005202c400f871b040604048bf83f90806101c35490930a220c4406d804f04b208c41b681650f0502c60518029003e17442fa85f71e76160435886a90e3645fc89d909301d2036c12c85af258a023489a8e4481573cec89f401f8ba23a1c00f8b41168615dc2fa852717de2f4c1248bdf014600a43549093015617442bb8069033e147c0c582f901f2047200fc5770ba2028c00f808d01f2047404c825f01620fda07cc577018f11cc2fa401f8aee174405180eb00d20e9c07c811d1d0e17d42938029003a1aa406380e90b76165c2ce86050a6a424c5a88bb916f2007c2d240c78ba23a1c35485770bea100c29384450b56177c5c58b8719ee144484983b3018e13f4187858f19ea12440a7817281f302641fb857704be02c628f80ab81d200a2051c013034a02c400983e7015606ac1fc81a501f2028c0d78a0b02021aa40d38510835f174404c825f0476096c0d780c903632e8401341af8a3e17bc0b841ab802606ac0518247013202ac00e80510a4e16a435e41ab802602c40d240ab8026028c1f3847901ce009a053c01304f6307c67a80a70156417c19484da81f32e1c07c8b50834f068c01341a584f62fba031c06319fe186c6ad40a597de029467d41a197de09345e94183a2fe142a0c0ccfb195e07f460f416d995e054e1688ce2828b16642cd84c4828715dc218414182a618740a1412b809e04540a0802b023204c40a2804f022a050408c88310e1600ac027815302da300c0958cfe82db183c015415382a633e20a2c04f022a0504015811918de07ac12c81450c3a054e3088d52828b013c08a814118de07ac12c802b023233e40a1c60f19fd050689281eb1c32080a097c3b1193d04ae0fa8cc0814b0ed467b40638c22183467d405987360232009c0130302019c490841f1239004e013818300ce016448e80a502a60d24031882900260d3c0a08afa8027060c03380591d72050c0098741122d018e0c182ed00ce20347158063069e0df402740a58306019c48e805902560674052412b8306019c40684d121be0fc43dc834f0f523c04027834b06f9033e40481448027019c48e891f019e2034268805121ea1edc72390a1235a054c1a7801302861a42030c16d025e11ac09540038006018207bc00301ed066e00184288333000c2444197800608a20cac0030561050600181408323000c156418d800619420c5c0030c9d062600185f0830b000c51f40ab800602aa0c1c0030a2d060600181ba82f7000c15f41798006201a06cc00301b105ce001880a82e3000c3d5416d800613ea0b5c00307110586001839482bb000c1cc4159800617720aac0030b89) (ReplayFast.packedGroup 6 0x45c02b40378d62355a012c0330a4e1494012802b02ba17a403d80d9022227a40ba8a228067149c35880ab16c900962938025002602ec13b8c1e804b009413c811919f100960128163000100960d680248053012c08d8032804b149401285450052149417040298a4a151429389e90a1a019c0ba8d970249009601285250a4e00a4358824f070e103a014d13f070e01f2012c5270d661abc87486c7007e0b8a005c02500ce048c0148179004a002c268914502a900a6014802500ce00dc07e80dd02aa0d1c84d80ee805300a40128067024600dc07e80dd02aa056c0bd84d121360d443d982e901de047c3dc813b0f52198c3388d850b5608dc0cf819b06fe19e201bc02500ce00dc0cb8012806f0094033812324ae00a4040802500ce03740aa8175024614540bd8fd31efa03bc191813b0cc605c47a486030f8e013c12881cd10ed00a60468029004a019c09184650a2a133c29e87b50f2a375c06e815502ea052c7e98f7d1fce03bc19180c1141a05c40ac85fd17b213847684029804a019c091808d0a2a133c29e87b51bae03740aa81751fa63df4077832302e217f43048194804b00940bc8107065a00a40aa81ad0026064c4fe40299706009608389fd0ee227f408382ed035a06740098a1b02b1008610f9124803f08c4027820902d20a1c0ff8be0802b01e4026401183521d5a001c1d701d247b407b400180220004001803d082216041a68015017a384404880950bee1cdc12181988007000c0d680010006004408c805f003e06f403990c700ee00ec01485e10b0617ac284926f0122141c2968b3d021604ac0758335004210fc012807102424a12012c08d006e03945fe8d471aa632f401285a4804301dc2c181bd0946165c010812102ce01c48f7401f8022000c00f811900bd007e014800102021ab435480110bc2000c095801f0382050c2058073008645445c58baf0c2e2eea021c4010166174470a81c10aee02dc704831101aa163c78f836c803f00042bb80290202004400181ed1602006c2f58e170a0e0464080801b16b2007c0469001005f05ac0b0844b0047049c03389f280431ab40bf82c9051a239a00fc0e501da2d6400f83b1047a327a001c0110026000c1ce805f000215dc014827b17162e1c0d385ea800700044b38010800300840088003007600048054021809201940088003005e010c011852d014a02340108001005601ac204846d0052417401380911b061d9c26c86cf25f6371c031406b800202ec008406580420004008840501750126000804784f6004a021c0030002188c008402f8002004c13d8b8a80470044001803b0042000405d905d0e42402c2048d8300560044010840500860004009842501e6000c1f480230c762cf40628caf0afa18ac017806b05e609aa017c2b902a5008e13d83d280070004009827b18de000c12c8cff0056008c30680868047000400886470006008c0f48b748047008400880010176000c2ce854f18de095c628804701263eb463383e90056322c2b78023072e33dc027821b067a0aa493480650e7e0e9c3c0802f1b3a34ea001c01100420004637839719ee322c049854f005607ac6578003011a02941da83b3075602ec7d6804f0812319c11380890b6a012404792690ab218a43188739150e338c35f83012391023e657857905ca2e145c4865d056e338c16c87868113319c6458293093a34ec15781b918ce322c0118c6f005649a439c873d1bd61c7c09b81351a76338c2bc863101be453c67f40498af2322c14d82a320aa338a001c3a703d600ac645856f0a9e008c0088021000231bc1cb8cf7012603c431580bb196e3eb406d804f07d21d042dc85b706ee009c681805100061e045d0873f0186171c0e440218002004c0158011073a023c010905d201603ec2a7803d03e203fc67b8cff07d6095c3bd81eb11fe32ba016c4f900ee0842010c02d074e00440008013073a023c0158cf917fa09cc1208fad19ae31cc12f8d5304ae32f402492530e8e1c14010402d80220004009839d011e0234016905d070900b6000802d002600441ce808f01fe41742a7402d80260e74008815701c9000601580330002050409885971ba600ac0198131005a000601980eb005618ac0088029025607a404480b3028204c42cb85b90272000c080852704860cd407486d10002090430e838519ae223432580de80030e9c67c8b8717de0ef40008cf70e021df41f5400380063bfc028408980660044014802b02ba03a402b915902d5015e0158cf9070a09044b88cd680872fbc1208bea807f25c447d403382320042016c08d00560394016861d17f900b6015808d01ca092c016812f070900b601582f90281007e66a83b119ad004600f804300221c3c00e8eff0201004605181ad003e00ac2f385e9005a0044054815d011a133c2228043049e036447189e90066044470e901102ea04cc0968a23081e093415d82c1014a05bc2e04033803e00ac0ae80a30bd200440548475049e179c01688e313d203640468445220e1f043bb81130086019c13c808919ee0d5c3ef8eb3064640b4275402d821a0532008c01f0146004408e824700ae00aa008c043003e093c123802b005a00cc756801100c500ce021801f049e00cc1108213012d00ce016801f005617a42f180a3005211cc1238043034203ac01980af00c5))) (q (q (ReplayFast.packedGroup 5 0x4418c858300ee005c11a86211e5e0f942fa40178002001403480110632160c01a8015802a0752008c0050022446c84785d100d2000c00b913f003217bc074819f019d0066001817700ea039c0124011800a423c0068003002211e400b834501ce00ba00bc003004d0046002871b00060fe40d84009800a0004001857722ee1c6c84785d1002217d41fc81b1000200148bb908f22fe1c6c00680088023001400091772236000c0098469011a0014000917722fe1c6c0a280851c01001600080030ada00040188003002600340028017003617bc2058411080245dc010802d002202d40368091003209ec5b54011a2ee12cc02d885f087a0234008827703122eb2008c5030a022e345c883af0a65001605d8003806e007c0018011211d000e01b801d001a000c38d917f000a002684986a9227d0016002801d006e000c8bf871b003e15dc2e885f500521a342de859b0b3216742cb826f061e1444262811c800b043c0004003803a007c2bb85d10bea00a401b8069001a45dc0ea8ead000a001c00480330226096c20b827d0576000c590403382060472014c01f002200dc89f801d003e15dc01b908f0ba217d4006917f0e361aa4849807f0066047412f8028806711cc01940298a3e03a200fc037003e023401482b2803f00a401d871b003a423c8bf800d227e1aa4849803d08e608d4238809f003e036c28581870ba2031c2c08bbf1c8a1364037832102ca011201ec03b0052423c08e825701b500ee014913b01060332014c01d0002160c01e401d806e00a401c801d007e0332014c0370022093a00ec037049e00740468de7007600a4008803880530ebc014403f8106000200ec037048e093c006801d0d7a36b4282870f07ea4cdc75c874e807b01fc8b64033a27e03a4302824f05ba0232017c537027e1d9c29d84b7197100961cd800d078a10f47e586090a0a15fc0c2400d89e6149c012800d005e45ec019403b986a038c67b403999f6038c61c4011a2ee0002006c03b0a4a149c01c8387004a111427a8013017600f404686eb048e00348bb80cb0926009c00880e8801b004c01e808d017611141c384d907a20f34042839b009e022c107800d05ea2c6a01ec46708ba058201dc527007213cc0128583088a3f2c0179001006500e6012852709e600e43588719227e042c0178f9d006500e601285270072004c030846300ce0e8c0b04039849e00de08a80008067023401c845b02c1009601280a10066093c2928527070e0094019803701421bac00086af023602840a4897b02c6103a019c025014200ca01bc037004a028402540258a4e009405d85290a4e009405d86b10002) (ReplayFast.packedGroup 3 0x376c84585870029000e0008005000e093c070800303aa02140028007049e00048bb80b90071000e0028007049e161c0028007048e003435e86871b5a000412791770072000c01580a70c3609741484007800e024c00080031e39001e0028555000e0004001800d027200243438052801303a4003c005001a1aec3468007156a23ea003c6eb000b000c00980050022005c2e8823b0132034400b80110ba208ec04e80071bb6002400280010006003435480190632160c0ea817300ee3cec25a88dd028e015200cc71b0305005e0028b650d5a0014847858300020a540048105000629b4023809a80230014000800d0d1a)) (q (ReplayFast.packedGroup 2 0xc05f8151031e0d2c06440098002002400340179aae11ac22b80228027039c009401588d2355a009c3dd00b210f2008c0eb01690036075802680130454009400780060172002c5f700070014003824f000637742c4800101c2238c2e44003800a001c123824f00020384315800d00061c3c20e83e10d7a) (q (ReplayFast.packedGroup 1 0x40048007002a00240038001001a004c00b400d801a0022003c00300a10006003800f0f320002007c40b11f60004004840b01c218ac008800f0212) (ReplayFast.packedGroup 0 0x30016000400280408003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28287 : (runProg 6 (evenMask 217) (s28287,get4 s28287 0) p28287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s28287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R Z5192 u78 78),Z1001,Z1001⟩,⟨Z1979,(R (R Z6852 u30 30) u94 94),Z1979,Z1979⟩,(R Z2813 u23 23)⟩,⟨⟨(R u76 Z185 76),Z4248,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u56 Z1221 56),(R Z5377 u112 112),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7402 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z374 u16 16),Z4692,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1466,Z5767,Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R u109 Z657 109),Z4892,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R Z6454 u88 88),Z1772,Z1772⟩,(R u113 Z2554 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5246,Z1030,Z1030⟩,⟨Z1996,(R Z6974 u88 88),Z1996,Z1996⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1311,Z5608,Z1311,Z1311⟩,⟨(R u43 Z2214 43),(R (R Z7455 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4767 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1518,(R Z5802 u112 112),Z1518,Z1518⟩,⟨(R u45 Z2339 45),(R (R Z7697 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3451⟩,⟨⟨Z750,(R Z5078 u78 78),Z750,Z750⟩,⟨(R u107 Z1827 107),Z6552,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2613 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1099 22),Z5279,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2047,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2047,Z2047⟩,(R u60 Z2959 60)⟩,⟨⟨Z300,Z4556,Z300,Z300⟩,⟨Z1348,(R Z5645 u112 112),Z1348,Z1348⟩,⟨(R u107 Z2239 107),(R (R Z7536 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3211⟩,⟨⟨(R u76 Z500 76),Z4797,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1607 87),(R (R Z5994 u30 30) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7773 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R (R (R Z6597 u30 30) u64 64) u94 94),Z1875,Z1875⟩,(R (R Z2679 u120 120) u124 124),Z3764⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4202,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1192 87),Z5342,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2064,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2064,Z2064⟩,(R Z2998 u124 124)⟩,⟨⟨(R u87 Z343 87),Z4620,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5738 u112 112),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2306 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩,⟨⟨(R u76 Z599 76),Z4859,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u80 Z1661 80),Z6218,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2519 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u87 Z969 87),(R (R Z5160 u78 78) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 (R u22 Z2738 22) 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5199,Z1005,Z1005⟩,⟨Z1984,Z6872,Z1984,Z1984⟩,(R u87 Z2833 87)⟩,⟨⟨(R u1 Z195 1),Z4284,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1279,(R Z5385 u112 112),Z1279,Z1279⟩,⟨Z2155,(R Z7424 u88 88),Z2155,Z2155⟩,(R u109 Z3137 109)⟩,⟨⟨Z380,Z4732,Z380,Z380⟩,⟨(R Z1490 u30 30),Z5773,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2327 109),(R Z7664 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u109 Z664 109),(R Z5057 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1779,(R (R (R Z6459 u30 30) u88 88) u94 94),Z1779,Z1779⟩,(R u113 Z2558 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z5261,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2015,(R Z6980 u88 88),Z2015,Z2015⟩,Z2893⟩,⟨⟨Z262,Z4524,Z262,Z262⟩,⟨Z1321,(R Z5612 u112 112),Z1321,Z1321⟩,⟨(R u107 Z2226 107),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3186⟩,⟨⟨(R u65 Z449 65),Z4774,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1576,Z5826,Z1576,Z1576⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7703 u30 30) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3456⟩,⟨⟨(R u80 Z758 80),(R (R Z5083 u78 78) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1840,(R (R Z6574 u30 30) u94 94),Z1840,Z1840⟩,Z2626,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1107 22),(R Z5287 u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2051,(R Z7026 u64 64),Z2051,Z2051⟩,Z2978⟩,⟨⟨Z309,Z4566,Z309,Z309⟩,⟨(R Z1356 u94 94),Z5709,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2243 43),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3237 u59 59)⟩,⟨⟨Z512,Z4829,Z512,Z512⟩,⟨Z1614,Z6046,Z1614,Z1614⟩,⟨(R u113 Z2507 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3528⟩,⟨⟨Z907,(R (R Z5143 u78 78) u112 112),Z907,Z907⟩,⟨Z1881,(R Z6669 u64 64),Z1881,Z1881⟩,(R u49 Z2700 49),Z3821⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4212,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5351,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u56 Z2068 56),(R Z7232 u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u60 Z3067 60)⟩,⟨⟨Z348,(R Z4632 u112 112),Z348,Z348⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5746 u112 112),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2310 45),(R Z7641 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u76 Z605 76),(R Z4863 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6314 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨Z989,(R Z5166 u78 78),Z989,Z989⟩,⟨Z1943,Z6801,Z1943,Z1943⟩,(R u56 (R u22 Z2750 22) 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5206,Z1009,Z1009⟩,⟨Z1988,(R Z6905 u88 88),Z1988,Z1988⟩,(R u56 Z2844 56)⟩,⟨⟨(R u65 Z225 65),(R Z4296 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1301 u91 91),(R Z5403 u112 112),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2178,(R Z7430 u88 88),Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨Z386,(R Z4757 u78 78),Z386,Z386⟩,⟨Z1507,(R Z5781 u112 112),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z7676 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3384⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5065 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1784,(R Z6470 u88 88),Z1784,Z1784⟩,(R u49 Z2587 49),Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z5267,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2021,(R (R Z6992 u30 30) u94 94),Z2021,Z2021⟩,(R u113 Z2928 113)⟩,⟨⟨Z277,(R Z4534 u112 112),Z277,Z277⟩,⟨(R Z1330 u30 30),Z5618,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2230 107),(R Z7507 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3198⟩,⟨⟨Z477,(R Z4779 u112 112),Z477,Z477⟩,⟨(R u27 Z1584 27),(R Z5838 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7736 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩,⟨⟨(R u80 Z811 80),(R Z5117 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1850,(R (R Z6582 u30 30) u94 94),Z1850,Z1850⟩,(R u60 (R u56 Z2646 56) 60),Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1118 22),(R Z5293 u112 112),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u56 Z2055 56),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2990⟩,⟨⟨Z331,Z4582,Z331,Z331⟩,⟨(R u27 Z1362 27),Z5715,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7588 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3242⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4837,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6066 u30 30) u94 94),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2511 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨(R Z930 u86 86),(R Z5149 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1886,(R Z6719 u88 88),Z1886,Z1886⟩,(R u113 Z2714 113),Z3829⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4221,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u22 Z1212 22),Z5367,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2082,(R (R Z7257 u30 30) u94 94),Z2082,Z2082⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z357,Z4652,Z357,Z357⟩,⟨(R u60 Z1426 60),Z5755,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R Z7649 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u76 Z615 76),Z4869,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6338,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7818,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨Z993,(R Z5172 u78 78),Z993,Z993⟩,⟨Z1965,(R Z6821 u88 88),Z1965,Z1965⟩,(R Z2781 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5240,Z1023,Z1023⟩,⟨Z1992,(R (R Z6950 u30 30) u94 94),Z1992,Z1992⟩,(R u56 Z2852 56)⟩,⟨⟨(R u65 Z232 65),Z4444,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1306 u91 91),Z5602,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2204,(R (R Z7444 u30 30) u94 94),Z2204,Z2204⟩,Z3153⟩,⟨⟨(R u80 Z394 80),(R Z4761 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1514 u94 94),(R Z5791 u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3395⟩,⟨⟨(R Z746 u16 16),(R Z5071 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,(R (R Z6490 u64 64) u88 88),Z1807,Z1807⟩,(R u113 Z2603 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1084 87),Z5271,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2038,(R (R Z7004 u30 30) u94 94),Z2038,Z2038⟩,Z2946⟩,⟨⟨(R Z296 u86 86),Z4549,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R (R Z7522 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u76 Z488 76),Z4788,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u87 Z1600 87),(R Z5868 u112 112),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2456 u64 64),Z7742,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5122 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R Z6590 u30 30) u94 94),Z1858,Z1858⟩,Z2670,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1187 87),(R Z5305 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,Z7135,Z2060,Z2060⟩,(R Z2994 u124 124)⟩,⟨⟨(R u87 Z336 87),Z4596,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u27 Z1374 27),Z5726,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7600 u30 30) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3258⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4853,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6134 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R Z934 u86 86),(R Z5155 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1890,Z6779,Z1890,Z1890⟩,(R u113 Z2725 113),Z3858⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4232,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5373,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R (R Z7264 u30 30) u64 64) u94 94),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R u45 Z3111 45)⟩,⟨⟨Z365,Z4668,Z365,Z365⟩,⟨(R u76 Z1451 76),Z5761,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2319 109),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3324⟩,⟨⟨(R u45 Z627 45),(R Z4878 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,(R (R Z6366 u30 30) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7845 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z997,(R Z5181 u78 78),Z997,Z997⟩,⟨Z1972,Z6843,Z1972,Z1972⟩,(R Z2785 u86 86),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,Z5195,Z1002,Z1002⟩,⟨Z1981,(R (R Z6853 u30 30) u94 94),Z1981,Z1981⟩,(R u87 Z2828 87)⟩,⟨⟨Z186,Z4252,Z186,Z186⟩,⟨Z1254,Z5380,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7405,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z375 u16 16),(R Z4704 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1477,Z5768,Z1477,Z1477⟩,⟨(R u109 Z2324 109),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨(R u109 Z659 109),Z4893,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R Z6456 u88 88),Z1774,Z1774⟩,(R u113 Z2555 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z5258,Z1031,Z1031⟩,⟨Z2008,(R Z6975 u88 88),Z2008,Z2008⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z249,Z4514,Z249,Z249⟩,⟨Z1315,Z5609,Z1315,Z1315⟩,⟨(R u43 Z2216 43),(R (R Z7456 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,(R Z5810 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R (R Z7699 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩,⟨⟨(R u80 Z752 80),(R Z5080 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u107 Z1828 107),Z6554,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2614 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1101 22),(R Z5280 u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2048,(R Z7021 u64 64),Z2048,Z2048⟩,(R u60 Z2960 60)⟩,⟨⟨Z302,Z4560,Z302,Z302⟩,⟨Z1353,(R Z5646 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4798,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1608,(R (R Z5996 u30 30) u94 94),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5140 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1876,Z1876⟩,(R (R Z2680 u120 120) u124 124),Z3769⟩⟩,⟨⟨⟨Z164,Z4204,Z164,Z164⟩,⟨(R u87 Z1193 87),Z5343,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2065 56),(R (R Z7193 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z344,Z4624,Z344,Z344⟩,⟨(R (R u27 Z1386 27) u59 59),Z5741,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u45 Z2307 45),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3294⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4860,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u80 Z1670 80),Z6296,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2520 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3591⟩,⟨⟨Z972,(R Z5163 u78 78),Z972,Z972⟩,⟨(R u109 Z1931 109),(R Z6794 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 (R u22 Z2747 22) 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5200,Z1006,Z1006⟩,⟨Z1985,(R Z6889 u88 88),Z1985,Z1985⟩,(R Z2834 u120 120)⟩,⟨⟨(R u1 Z206 1),Z4288,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5392 u112 112),Z1286,Z1286⟩,⟨Z2175,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2175,Z2175⟩,(R u109 Z3139 109)⟩,⟨⟨(R u80 Z381 80),(R Z4751 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1503,(R Z5774 u112 112),Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R Z7667 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨(R Z665 u78 78),(R Z5060 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1780,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1780,Z1780⟩,(R u49 Z2576 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z5262,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2017,(R (R Z6981 u64 64) u88 88),Z2017,Z2017⟩,(R u49 Z2902 49)⟩,⟨⟨(R u22 Z263 22),Z4528,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,⟨(R u107 Z2227 107),Z7474,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3189⟩,⟨⟨Z455,Z4775,Z455,Z455⟩,⟨(R u27 Z1578 27),Z5827,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3458⟩,⟨⟨Z776,(R Z5086 u78 78),Z776,Z776⟩,⟨Z1841,(R (R Z6576 u30 30) u94 94),Z1841,Z1841⟩,Z2628,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4160 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1108 22),Z5290,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u56 Z2052 56),(R Z7033 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2979⟩,⟨⟨(R Z323 u23 23),Z4568,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1358 u94 94),Z5710,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2244 43),(R Z7573 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3238⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4832,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1618 87),(R Z6054 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2508 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z923,(R Z5146 u78 78),Z923,Z923⟩,⟨Z1882,(R Z6688 u64 64),Z1882,Z1882⟩,(R u113 Z2708 113),Z3823⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4214,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5363,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u56 Z2069 56),(R Z7234 u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z353,Z4644,Z353,Z353⟩,⟨(R u27 Z1418 27),Z5752,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2311 45),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4866,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6316 u30 30) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z7808,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z990,(R (R Z5167 u78 78) u112 112),Z990,Z990⟩,⟨Z1955,(R (R Z6809 u30 30) u94 94),Z1955,Z1955⟩,(R u22 Z2754 22),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1017,Z5236,Z1017,Z1017⟩,⟨Z1989,(R (R Z6908 u30 30) u94 94),Z1989,Z1989⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z226 65),Z4426,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1302 u91 91),(R Z5410 u112 112),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2201,(R (R Z7433 u64 64) u88 88),Z2201,Z2201⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z388 80),(R Z4758 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1509,(R Z5782 u112 112),Z1509,Z1509⟩,⟨(R u45 Z2332 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3388⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5066 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z6474 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3679⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5268,Z1042,Z1042⟩,⟨Z2022,(R (R Z7001 u30 30) u94 94),Z2022,Z2022⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,(R Z4535 u112 112),Z286,Z286⟩,⟨(R Z1333 u30 30),(R Z5620 u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2232 107),(R Z7508 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3201⟩,⟨⟨Z478,Z4782,Z478,Z478⟩,⟨(R u27 Z1585 27),(R Z5846 u112 112),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7737 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5119 u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1852,(R (R Z6584 u30 30) u94 94),Z1852,Z1852⟩,(R u56 Z2647 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4170 u78 78) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z5298 u112 112),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u56 Z2057 56),(R Z7112 u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2991⟩,⟨⟨(R u87 Z332 87),Z4584,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u27 Z1365 27),Z5716,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7597 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3244⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4849,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6068 u30 30) u94 94),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R Z931 u86 86),(R Z5150 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1887,(R (R Z6722 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2718 113),Z3830⟩⟩,⟨⟨⟨Z177,Z4224,Z177,Z177⟩,⟨(R u22 Z1213 22),(R Z5368 u112 112),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2088,(R (R Z7259 u30 30) u94 94),Z2088,Z2088⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z359,(R Z4656 u112 112),Z359,Z359⟩,⟨(R u60 Z1428 60),(R Z5756 u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),(R (R Z7651 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨Z618,Z4870,Z618,Z618⟩,⟨Z1731,(R Z6348 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7836 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z994,(R (R Z5173 u78 78) u112 112),Z994,Z994⟩,⟨Z1966,(R Z6824 u88 88),Z1966,Z1966⟩,(R (R Z2782 u86 86) u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,Z5241,Z1024,Z1024⟩,⟨Z1993,Z6955,Z1993,Z1993⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z233 65),(R Z4450 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z5603 u112 112),Z1307,Z1307⟩,⟨Z2205,Z7448,Z2205,Z2205⟩,Z3158⟩,⟨⟨(R u80 Z397 80),(R Z4762 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1515 u94 94),Z5796,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3397⟩,⟨⟨(R Z747 u16 16),(R Z5072 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6492 u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2604 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1093 u86 86),(R Z5272 u112 112),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2043,(R (R Z7005 u30 30) u94 94),Z2043,Z2043⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4551,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1342,(R Z5633 u112 112),Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z7526,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u76 Z489 76),Z4789,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1601,Z5972,Z1601,Z1601⟩,⟨(R Z2457 u16 16),(R (R Z7769 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R (R Z6592 u30 30) u94 94),Z1862,Z1862⟩,(R (R Z2675 u120 120) u124 124),Z3761⟩⟩,⟨⟨⟨Z139,(R Z4186 u78 78),Z139,Z139⟩,⟨(R u87 Z1188 87),(R Z5306 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2061 56),(R (R Z7139 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u87 Z340 87),Z4600,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1377 27),(R Z5727 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2299 45),(R (R Z7601 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3260⟩,⟨⟨(R u76 Z594 76),(R Z4854 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6186 u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨Z936,(R Z5157 u78 78),Z936,Z936⟩,⟨(R u45 Z1892 45),(R Z6781 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2726 113),Z3859⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4234 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5374,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R (R Z2100 u112 112) u120 120),Z7266,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R u45 Z3113 45)⟩,⟨⟨Z366,Z4672,Z366,Z366⟩,⟨(R u76 Z1453 76),Z5762,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2320 109),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨(R u45 Z628 45),Z4882,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,(R Z6400 u64 64),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z7847 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z998,(R Z5182 u78 78),Z998,Z998⟩,⟨Z1973,(R (R Z6849 u30 30) u94 94),Z1973,Z1973⟩,(R (R Z2786 u86 86) u120 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z5197,Z1003,Z1003⟩,⟨Z1982,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1982,Z1982⟩,(R u87 Z2831 87)⟩,⟨⟨(R u76 Z187 76),Z4274,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u27 Z1255 27),Z5381,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3127⟩,⟨⟨(R Z377 u16 16),(R Z4706 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1484,(R Z5769 u112 112),Z1484,Z1484⟩,⟨(R u109 Z2325 109),(R Z7662 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u109 Z660 109),(R Z4896 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1775,Z1775⟩,(R u113 Z2556 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z2009,(R Z6976 u88 88),Z2009,Z2009⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z258,Z4516,Z258,Z258⟩,⟨Z1316,Z5610,Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R (R Z7457 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4771,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1573 27),(R Z5818 u112 112),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2361 109),(R (R Z7700 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3454⟩,⟨⟨(R u80 Z753 80),(R Z5081 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u107 Z1830 107),(R (R Z6570 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2616 113),Z3718⟩⟩,⟨⟨⟨Z87,(R Z4152 u78 78),Z87,Z87⟩,⟨(R u22 Z1102 22),Z5283,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2049,Z7023,Z2049,Z2049⟩,(R u60 Z2962 60)⟩,⟨⟨Z304,Z4562,Z304,Z304⟩,⟨(R Z1354 u94 94),Z5652,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2241 107),Z7552,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z505,Z4827,Z505,Z505⟩,⟨(R u87 Z1612 87),(R Z6028 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z883,(R Z5141 u78 78),Z883,Z883⟩,⟨Z1877,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1877,Z1877⟩,(R u49 Z2682 49),Z3771⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4209,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1194 87),(R Z5347 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2066 56),(R (R Z7218 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u87 Z345 87),Z4626,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1413,Z5742,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z7638 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4861,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6304 u88 88),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2521 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3593⟩,⟨⟨(R u87 Z981 87),(R Z5164 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1936 109),Z6796,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u56 Z2748 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,Z5202,Z1007,Z1007⟩,⟨Z1986,(R (R Z6892 u30 30) u94 94),Z1986,Z1986⟩,(R u56 Z2841 56)⟩,⟨⟨(R u1 Z207 1),(R Z4293 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R Z5398 u112 112),Z1287,Z1287⟩,⟨Z2176,(R Z7426 u88 88),Z2176,Z2176⟩,(R u109 Z3141 109)⟩,⟨⟨Z383,(R Z4752 u78 78),Z383,Z383⟩,⟨Z1504,Z5777,Z1504,Z1504⟩,⟨Z2329,(R Z7669 u88 88),Z2329,Z2329⟩,Z3375⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5062 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1781,(R Z6466 u88 88),Z1781,Z1781⟩,(R u49 Z2578 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,(R Z5263 u112 112),Z1039,Z1039⟩,⟨Z2018,(R (R Z6983 u30 30) u94 94),Z2018,Z2018⟩,(R u113 Z2921 113)⟩,⟨⟨(R u22 Z267 22),Z4532,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨(R u107 Z2228 107),(R Z7502 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3195⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨(R u27 Z1579 27),(R Z5830 u112 112),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7733 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5087 u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1847,(R (R Z6578 u30 30) u94 94),Z1847,Z1847⟩,(R u60 (R u56 Z2633 56) 60),Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4164 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1111 22),Z5291,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2053,(R Z7036 u64 64),Z2053,Z2053⟩,Z2982⟩,⟨⟨(R Z326 u23 23),(R Z4570 u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1359 u94 94),Z5711,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7576 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3239⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4833 u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1621 u91 91),Z6058,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2509 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3553⟩,⟨⟨Z924,(R Z5147 u78 78),Z924,Z924⟩,⟨Z1884,Z6694,Z1884,Z1884⟩,(R u113 Z2712 113),Z3826⟩⟩,⟨⟨⟨Z173,Z4216,Z173,Z173⟩,⟨(R (R u87 Z1198 87) u88 88),Z5365,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2076,(R (R Z7239 u30 30) u94 94),Z2076,Z2076⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z354,Z4645,Z354,Z354⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5753,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2312 45),(R Z7644 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4867,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6332,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7809,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨Z991,(R Z5170 u78 78),Z991,Z991⟩,⟨Z1962,(R Z6819 u88 88),Z1962,Z1962⟩,Z2768,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5238,Z1018,Z1018⟩,⟨Z1990,(R Z6916 u64 64),Z1990,Z1990⟩,(R u56 Z2847 56)⟩,⟨⟨(R u65 Z227 65),Z4430,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1304 u91 91),Z5598,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2202,(R (R Z7435 u30 30) u94 94),Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z390 80),(R Z4759 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1510,Z5788,Z1510,Z1510⟩,⟨(R u45 Z2333 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5067 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R Z6476 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2591 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4122 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1082 87),Z5269,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2028,(R (R Z7002 u30 30) u94 94),Z2028,Z2028⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4536 u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1335,(R Z5627 u112 112),Z1335,Z1335⟩,⟨(R u107 Z2233 107),(R (R Z7513 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3205⟩,⟨⟨(R Z480 u12 12),Z4783,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1588,(R Z5855 u112 112),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7739 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z5120 u78 78),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1853,(R (R Z6586 u30 30) u94 94),Z1853,Z1853⟩,(R u60 Z2648 60),Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4172 u78 78) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1185 87),Z5301,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(R Z7113 u88 88),Z2058,Z2058⟩,Z2992⟩,⟨⟨Z333,Z4588,Z333,Z333⟩,⟨(R u27 Z1366 27),(R Z5720 u112 112),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2270 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3246⟩,⟨⟨(R u107 Z551 107),Z4850,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6074,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R Z932 u86 86),(R Z5151 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1888,(R Z6736 u88 88),Z1888,Z1888⟩,(R u113 Z2719 113),Z3831⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4228,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5371,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z7261 u30 30) u94 94),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3105⟩,⟨⟨Z360,Z4665,Z360,Z360⟩,⟨(R u60 Z1431 60),Z5759,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩,⟨⟨(R u45 Z622 45),(R Z4871 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R Z6356 u88 88),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7841 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z995,(R Z5176 u78 78),Z995,Z995⟩,⟨Z1967,(R (R Z6830 u30 30) u94 94),Z1967,Z1967⟩,(R (R Z2783 u86 86) u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4008,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5242 u112 112),Z1025,Z1025⟩,⟨Z1994,(R (R Z6962 u30 30) u94 94),Z1994,Z1994⟩,(R u56 Z2856 56)⟩,⟨⟨(R u65 Z237 65),(R Z4452 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1309,Z5606,Z1309,Z1309⟩,⟨Z2206,(R (R Z7453 u30 30) u94 94),Z2206,Z2206⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z402 u88 88),(R (R Z4763 u78 78) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1516 u94 94),(R Z5797 u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2337 45),(R (R Z7688 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3399⟩,⟨⟨(R Z748 u16 16),(R Z5075 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z6498 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2605 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1096 22),Z5275,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2044,(R (R Z7006 u30 30) u94 94),Z2044,Z2044⟩,(R u60 Z2949 60)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4552,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1343,Z5636,Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R (R Z7533 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z495,Z4793,Z495,Z495⟩,⟨Z1602,(R Z5984 u88 88),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7771 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R Z6594 u30 30) u94 94),Z1866,Z1866⟩,(R (R Z2676 u120 120) u124 124),Z3762⟩⟩,⟨⟨⟨Z141,(R Z4188 u78 78),Z141,Z141⟩,⟨(R u87 Z1189 87),Z5312,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,(R (R Z7141 u30 30) u94 94),Z2062,Z2062⟩,(R Z2996 u124 124)⟩,⟨⟨Z341,(R Z4604 u112 112),Z341,Z341⟩,⟨(R (R u27 Z1383 27) u59 59),Z5730,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2300 45),(R (R Z7602 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3261⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4857,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u80 Z1657 80),(R (R Z6198 u30 30) u94 94),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2517 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R Z959 u23 23),(R Z5158 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1918 109),Z6783,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731,Z3860⟩⟩,⟨⟨⟨Z183,(R Z4236 u112 112),Z183,Z183⟩,⟨(R u56 Z1219 56),Z5375,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7399 u88 88),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R u45 Z3115 45)⟩,⟨⟨Z369,(R Z4676 u112 112),Z369,Z369⟩,⟨(R u76 Z1456 76),(R Z5763 u112 112),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2321 109),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩,⟨⟨(R u45 Z631 45),(R Z4884 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1770,(R (R Z6414 u30 30) u94 94),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z7848 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z999,(R (R Z5185 u78 78) u112 112),Z999,Z999⟩,⟨Z1975,(R (R Z6850 u30 30) u94 94),Z1975,Z1975⟩,Z2787,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5198,Z1004,Z1004⟩,⟨Z1983,Z6869,Z1983,Z1983⟩,(R u87 Z2832 87)⟩,⟨⟨Z190,Z4276,Z190,Z190⟩,⟨(R u27 Z1267 27),Z5384,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7414 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z379 u16 16),(R Z4708 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1489 u30 30),Z5772,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2326 109),(R Z7663 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R u109 Z663 109),(R Z4897 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1778,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1778,Z1778⟩,(R u113 Z2557 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),Z5260,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2012,(R Z6978 u88 88),Z2012,Z2012⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u22 Z261 22),Z4520,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1317,Z5611,Z1317,Z1317⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7459 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3185⟩,⟨⟨(R u65 Z446 65),Z4773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1575,(R Z5823 u112 112),Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R (R Z7701 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨(R u80 Z755 80),(R Z5082 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1837,(R (R Z6572 u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2617 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4154 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1105 22),Z5286,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2050,Z7025,Z2050,Z2050⟩,Z2965⟩,⟨⟨Z305,Z4564,Z305,Z305⟩,⟨(R Z1355 u94 94),Z5708,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2242,(R Z7568 u88 88),Z2242,Z2242⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4828,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1613 87),Z6034,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2506 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨(R u22 Z894 22),(R Z5142 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1880,Z6613,Z1880,Z1880⟩,(R u49 Z2686 49),Z3773⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4211,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5350,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2067,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2067,Z2067⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u87 Z346 87),Z4628,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1414 27),(R Z5745 u112 112),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2309 45),(R Z7640 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4862,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1678,Z6312,Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R Z986 u91 91),(R Z5165 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1939,(R (R Z6797 u30 30) u94 94),Z1939,Z1939⟩,(R u56 (R u22 Z2749 22) 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R Z5203 u112 112),Z1008,Z1008⟩,⟨Z1987,Z6895,Z1987,Z1987⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z221 65),(R Z4295 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z5401,Z1290,Z1290⟩,⟨Z2177,(R Z7429 u88 88),Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 Z384 80),(R Z4755 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1506,Z5778,Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R Z7673 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3382⟩,⟨⟨(R Z693 u16 16),(R Z5064 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1782,(R Z6468 u88 88),Z1782,Z1782⟩,(R u49 Z2579 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),Z5266,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2020,Z6988,Z2020,Z2020⟩,(R u113 Z2924 113)⟩,⟨⟨Z269,(R Z4533 u112 112),Z269,Z269⟩,⟨Z1327,Z5617,Z1327,Z1327⟩,⟨(R u107 Z2229 107),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3196⟩,⟨⟨Z466,Z4778,Z466,Z466⟩,⟨Z1582,(R Z5831 u112 112),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7734 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5116 u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1849,(R (R Z6580 u30 30) u94 94),Z1849,Z1849⟩,(R u60 (R u56 Z2645 56) 60),Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4166 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1114 22),Z5292,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2054,(R (R Z7098 u30 30) u94 94),Z2054,Z2054⟩,Z2989⟩,⟨⟨(R u87 Z329 87),(R Z4572 u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1361 27),(R Z5712 u112 112),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2247 43),(R (R Z7579 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3241⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4836,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1625,Z6062,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩,⟨⟨Z929,(R Z5148 u78 78),Z929,Z929⟩,⟨Z1885,Z6713,Z1885,Z1885⟩,(R u113 Z2713 113),Z3828⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4220,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5366,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2079,(R (R Z7248 u30 30) u94 94),Z2079,Z2079⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z356,Z4648,Z356,Z356⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5754,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2313 109),(R Z7647 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4868,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6334,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7812,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨Z992,(R Z5171 u78 78),Z992,Z992⟩,⟨Z1964,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1964,Z1964⟩,Z2777,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1019,Z5239,Z1019,Z1019⟩,⟨Z1991,(R (R Z6937 u30 30) u94 94),Z1991,Z1991⟩,(R u56 Z2850 56)⟩,⟨⟨(R u65 Z231 65),Z4432,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1305,Z5601,Z1305,Z1305⟩,⟨Z2203,Z7442,Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨Z392,(R Z4760 u78 78),Z392,Z392⟩,⟨(R Z1513 u94 94),Z5789,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7683 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩,⟨⟨Z724,(R (R Z5068 u78 78) u112 112),Z724,Z724⟩,⟨(R u43 Z1801 43),(R Z6486 u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2602 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4124 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1083 87),Z5270,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2032,(R (R Z7003 u30 30) u94 94),Z2032,Z2032⟩,Z2942⟩,⟨⟨(R Z295 u78 78),Z4548,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1337,Z5630,Z1337,Z1337⟩,⟨(R u107 Z2234 107),Z7520,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z485 u12 12),Z4786,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u27 Z1591 27),(R Z5856 u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z6588 u30 30) u94 94),Z1856,Z1856⟩,Z2664,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4182 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),Z5302,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2059 56),(R Z7114 u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2993 u124 124)⟩,⟨⟨Z335,Z4592,Z335,Z335⟩,⟨(R u27 Z1371 27),Z5723,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7599 u30 30) u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3252⟩,⟨⟨(R u107 Z556 107),Z4851,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6094,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩,⟨⟨Z933,(R (R Z5152 u78 78) u112 112),Z933,Z933⟩,⟨Z1889,(R (R Z6739 u30 30) u94 94),Z1889,Z1889⟩,(R u113 Z2720 113),Z3854⟩⟩,⟨⟨⟨Z179,Z4230,Z179,Z179⟩,⟨(R u22 Z1215 22),Z5372,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R Z2097 u112 112),(R (R Z7263 u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u45 Z3108 45)⟩,⟨⟨Z363,Z4667,Z363,Z363⟩,⟨Z1450,Z5760,Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3322⟩,⟨⟨(R u45 Z625 45),Z4876,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1754,Z6364,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7842 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z996,(R (R Z5178 u78 78) u112 112),Z996,Z996⟩,⟨Z1969,(R (R Z6839 u30 30) u94 94),Z1969,Z1969⟩,(R (R Z2784 u86 86) u120 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5245,Z1029,Z1029⟩,⟨Z1995,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1995,Z1995⟩,(R u56 Z2859 56)⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z5607,Z1310,Z1310⟩,⟨(R u43 Z2212 43),(R (R Z7454 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4766 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1517 u94 94),Z5800,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2338 45),Z7695,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3417⟩,⟨⟨(R Z749 u16 16),(R Z5077 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6534 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2612 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1098 22),Z5276,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2046,(R (R Z7007 u30 30) u94 94),Z2046,Z2046⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4554,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1347,(R Z5638 u112 112),Z1347,Z1347⟩,⟨(R u107 Z2238 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u76 Z499 76),(R Z4794 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u87 Z1606 87),Z5992,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7772 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R (R Z6596 u30 30) u94 94),Z1869,Z1869⟩,(R Z2677 u120 120),Z3763⟩⟩,⟨⟨⟨Z160,Z4192,Z160,Z160⟩,⟨(R u87 Z1190 87),Z5341,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),(R (R Z7143 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2997⟩,⟨⟨(R u87 Z342 87),Z4616,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5736,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2301 45),(R (R Z7603 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3262⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4858,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1658,(R (R Z6200 u30 30) u94 94),Z1658,Z1658⟩,⟨(R u113 Z2518 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3578⟩,⟨⟨(R u87 Z968 87),(R Z5159 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1924 109),(R (R Z6784 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734,Z3861⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4246,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u56 Z1220 56),Z5376,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7401,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z372,Z4688,Z372,Z372⟩,⟨(R (R Z1461 u91 91) u124 124),Z5766,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2322 109),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R u45 Z634 45),(R Z4889 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z6416 u30 30) u94 94),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z7851 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨Z1000,(R (R Z5186 u78 78) u112 112),Z1000,Z1000⟩,⟨Z1976,(R (R Z6851 u30 30) u94 94),Z1976,Z1976⟩,(R u56 Z2795 56),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28287 ok28287)
