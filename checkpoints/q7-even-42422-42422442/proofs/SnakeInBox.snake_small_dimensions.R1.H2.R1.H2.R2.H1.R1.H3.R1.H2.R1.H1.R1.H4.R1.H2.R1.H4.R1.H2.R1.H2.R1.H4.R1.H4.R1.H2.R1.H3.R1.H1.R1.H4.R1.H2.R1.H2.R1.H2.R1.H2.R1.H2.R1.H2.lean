import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s29906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927851479636181027) (lf 57349) (lf 57349)) (node (lf 1071961176328683662) (lf 918839885421969472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 134154714497220) (lf 1153051256509267982) (lf 134154714497220) (lf 134154714497220)) (lf 1153061709118619886)) (node (node (lf 1006739467) (lf 7822239229252087496734) (lf 1006739467) (lf 1006739467)) (node (lf 34638576115755) (lf 950352990869733412) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925315) (lf 114361827065936) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 2080595987) (lf 7600923341861002149928) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 846770197561163784) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 8781587019075087368230) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 127005875298439) (lf 837769594571014198) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468997) (lf 103365233393676) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 1071984267280367720) (lf 16846332147) (lf 16846332147)) (lf 878304193461829676))) (node (node (node (lf 1597587) (lf 954876383787122766) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 9371864833728054919240) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023635) (lf 9002812830075578630164) (lf 2023635) (lf 2023635)) (lf 3285391)) (node (node (lf 5301854223) (lf 8855301933377975222302) (lf 5301854223) (lf 5301854223)) (node (lf 9224227824150619963546) (lf 17181597884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 7674593222366639472676) (lf 6778560549) (lf 6778560549)) (lf 3375433)) (node (node (lf 10738679956) (lf 1080956277868068904) (lf 10738679956) (lf 10738679956)) (node (lf 8412634141899923931268) (lf 1044938476770623496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 140750106214442) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408255)) (node (node (lf 11342749833) (lf 918834387863830582) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 107764756545548) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 9003074065242245660740) (lf 2023667) (lf 2023667)) (lf 878307492667850806))) (node (node (node (lf 11074183301) (lf 131949717749827) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 954875279510765644) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007643) (lf 801730904363253796) (lf 1007643) (lf 1007643)) (lf 3408153)) (node (node (lf 10134659219) (lf 927828392979054622) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672799) (lf 1062924286097981448) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577798375) (lf 8707691955289546227748) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 12953329823) (lf 9371783753541599313964) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 8781695088973470040072) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 936852088934760504) (lf 17114718443) (lf 17114718443)) (lf 900806791725080606)) (node (node (lf 11611234443) (lf 864793391358541882) (lf 11611234443) (lf 11611234443)) (node (lf 1071971074416623758) (lf 140753058463756) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17248985273) (lf 878307492936286266))) (node (node (node (lf 7305658333200028598407) (lf 9371702681051725103134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925158) (lf 116011094310920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2097360) (lf 882798996190953514) (lf 2097360) (lf 2097360)) (lf 3211559)) (node (node (lf 450583) (lf 774711503206318120) (lf 450583) (lf 450583)) (node (lf 175926223028280) (lf 882793497022201864) (lf 175926223028280) (lf 175926223028280)) (node (lf 16175145189) (lf 8781695104366632828964) (lf 16175145189) (lf 16175145189)) (lf 3178857)) (node (node (lf 774711505958748292) (lf 918828890305691692) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1044949476249747592) (lf 12617777164) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192107241) (lf 1044939579771912254) (lf 132507192107241) (lf 132507192107241)) (lf 878296496611885096)) (node (node (lf 15906349229) (lf 9371873833230728282170) (lf 15906349229) (lf 15906349229)) (node (lf 16174948559) (lf 846770197963816974) (lf 16174948559) (lf 16174948559)) (lf 16846250171) (lf 107214866972730)))) (node (node (node (node (lf 1138821) (lf 1080973874818842696) (lf 1138821) (lf 1138821)) (node (lf 1581225) (lf 927847084676726848) (lf 1581225) (lf 1581225)) (node (lf 729159) (lf 103364831641620) (lf 729159) (lf 729159)) (lf 1148555360443678910)) (node (node (lf 13624270987) (lf 7084387480700872769566) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957909018) (lf 950373881725190182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 134153036365940) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 1269907) (lf 9371810772940340330536) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 7674647250169005228040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930667) (lf 846774597889441834) (lf 68727060930667) (lf 68727060930667)) (lf 3449251)) (node (node (lf 22542605918217) (lf 7600923349557583544374) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 103365501861900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224480056519836713138) (lf 1099008064067895404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927836086473162787))) (node (node (node (lf 1409359877) (lf 113260637421646) (lf 1409359877) (lf 1409359877)) (node (lf 3825623061) (lf 9371873840927309676616) (lf 3825623061) (lf 3825623061)) (node (lf 2023575) (lf 855787293226024980) (lf 2023575) (lf 2023575)) (lf 3514795)) (node (node (lf 113810124955783) (lf 7600959365160463040542) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107373) (lf 1062965523690389572) (lf 12685107373) (lf 12685107373)) (node (lf 15638241445) (lf 6567806592340562624548) (lf 15638241445) (lf 15638241445)) (lf 3539273)) (node (node (lf 12617777300) (lf 7379517379178834346028) (lf 12617777300) (lf 12617777300)) (node (lf 5302198343) (lf 140750105935880) (lf 5302198343) (lf 5302198343)) (node (lf 1957999) (lf 846777896961245234) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 128104447385737) (lf 927841587118587958) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 130854501072908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783987) (lf 1153049061915164752) (lf 17114783987) (lf 17114783987)) (lf 918834384642424867))) (node (node (node (lf 1105927) (lf 139648916504700) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 1144026463994871884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 1062939682751217700) (lf 1728667) (lf 1728667)) (lf 3522841)) (node (node (lf 12013756563) (lf 9371900839435329765406) (lf 12013756563) (lf 12013756563)) (node (lf 105015911309471) (lf 7010402333927667777544) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 882808892064038948) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 319523) (lf 7822284272944942678060) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 855761998686830604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911055) (lf 1098981675520393272) (lf 16040911055) (lf 16040911055)) (lf 927831144039825438)) (node (node (lf 8633913990596238000266) (lf 7822320309438543102010) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 7674512145478718750734) (lf 62127843434573) (lf 62127843434573)) (lf 140753999134904) (lf 918836589504331834))) (node (node (node (lf 335881) (lf 7379472335485979164702) (lf 335881) (lf 335881)) (node (lf 1515577) (lf 14161510412) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 828760198708920370) (lf 876647) (lf 876647)) (lf 3195179)) (node (node (lf 10671546503) (lf 7379517376979811090472) (lf 10671546503) (lf 10671546503)) (node (lf 21475369016) (lf 1071944681372106760) (lf 21475369016) (lf 21475369016)) (node (lf 16175145129) (lf 846770199574429734) (lf 16175145129) (lf 16175145129)) (lf 3178861)) (node (node (lf 1026915284114751620) (lf 927836089560449068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 129753110380556) (lf 13893214411) (lf 13893214411)) (node (lf 16175194345) (lf 936856487249707076) (lf 16175194345) (lf 16175194345)) (lf 837761894164414504)) (node (node (lf 1400975) (lf 1080966173472718906) (lf 1400975) (lf 1400975)) (node (lf 1080978823360118984) (lf 882808890587643918) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1711436586065756252) (lf 900827140743299136)))) (node (node (node (node (lf 1138823) (lf 927853678659469347) (lf 1138823) (lf 1138823)) (node (lf 131954281644200) (lf 9371900858127027437632) (lf 131954281644200) (lf 131954281644200)) (node (lf 974931) (lf 6789140490831622602772) (lf 974931) (lf 974931)) (lf 17249067249)) (node (node (lf 3020005387) (lf 7822257243650597011486) (lf 3020005387) (lf 3020005387)) (node (lf 103916399648923) (lf 1044951123436044330) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 140750240350270) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 10671579275) (lf 900812292772921384) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 7674674271766769500168) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429645) (lf 8707691958588081111082) (lf 68726792429645) (lf 68726792429645)) (lf 3391869)) (node (node (lf 57727112241161) (lf 9371810780636921724982) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 103366038798348) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389566549) (lf 7674728344649111994430) (lf 8389566549) (lf 8389566549)) (lf 1080958476085649452))) (node (node (node (lf 2483134469) (lf 1080980466318344227) (lf 2483134469) (lf 2483134469)) (node (lf 7852154901) (lf 1080973870054113352) (lf 7852154901) (lf 7852154901)) (node (lf 729161) (lf 1062952876085444628) (lf 729161) (lf 729161)) (lf 3293453)) (node (node (lf 1006739465) (lf 9371846796239801221150) (lf 1006739465) (lf 1006739465)) (node (lf 35738356244511) (lf 1098994321514725456) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 8781415881189735350308) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 10551960982613777399822) (lf 8855256905078282829868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 1153025967338799112) (lf 15503843527) (lf 15503843527)) (node (lf 62129856897103) (lf 882808893003563058) (lf 62129856897103) (lf 62129856897103)) (lf 819744752982736926)) (node (node (lf 8560118005452542083208) (lf 1080963974449463350) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300559) (lf 1044939574134423564) (lf 114912858300559) (lf 114912858300559)) (lf 16577781943) (lf 927848737836482614))) (node (node (node (lf 9597689991) (lf 6862945487022662680606) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091751) (lf 1080977168588996686) (lf 105015777091751) (lf 105015777091751)) (node (lf 137453047988378) (lf 765703206855852070) (lf 137453047988378) (lf 137453047988378)) (lf 3473695)) (node (node (lf 5704425491) (lf 6715389554328785485864) (lf 5704425491) (lf 5704425491)) (node (lf 140200551866527) (lf 846758102933078024) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129453998121) (lf 1071960076413943844) (lf 62129453998121) (lf 62129453998121)) (lf 3391835)) (node (node (lf 1368227) (lf 7527172396562072010796) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 103364025286668) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856946281) (lf 8707718987882426777656) (lf 62129856946281) (lf 62129856946281)) (lf 954870333990141982)) (node (node (lf 59926403964941) (lf 7600977394952135344186) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 855771899660582926) (lf 7583965263) (lf 7583965263)) (lf 2056315) (lf 954865381221548067))) (node (node (node (lf 110512261111943) (lf 8855211861385427648542) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825655849) (lf 17181597708) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 140749435043890) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 1543675913) (lf 819747499480105000) (lf 1543675913) (lf 1543675913)) (node (lf 12953559225) (lf 7674584199774221926408) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 882808892198256678) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 88859811120682653817520134) (lf 1080958476891324460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 828752495148040204) (lf 13893197963) (lf 13893197963)) (node (lf 17248952557) (lf 1098986073835339844) (lf 17248952557) (lf 17248952557)) (lf 918826688060915747)) (node (node (lf 1958055) (lf 7600959383852160712768) (lf 1958055) (lf 1958055)) (node (lf 1990867) (lf 1071960074937548814) (lf 1990867) (lf 1990867)) (lf 2089087) (lf 927848738507571264)))) (node (node (node (node (lf 1204363) (lf 1080976068271767619) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 7600977402648716738632) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 846770198366470164) (lf 581655) (lf 581655)) (lf 3187075)) (node (node (lf 1171471) (lf 7379562407478526738462) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 950373882933149752) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1099008062188847212) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 10805797013) (lf 918826691282436136) (lf 10805797013) (lf 10805797013)) (node (lf 125908377247941) (lf 1153022668803866632) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307900154029) (lf 1044938479052324906) (lf 130307900154029) (lf 130307900154029)) (lf 3506557)) (node (node (lf 11342766245) (lf 9371846809433940754486) (lf 11342766245) (lf 11342766245)) (node (lf 114362968260804) (lf 936849882931986444) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023543) (lf 1153049060707205182) (lf 2023543) (lf 2023543)) (lf 1144021519279570988))) (node (node (node (lf 4630814725) (lf 1144030862041055267) (lf 4630814725) (lf 4630814725)) (node (lf 7852040213) (lf 8855365009061525962828) (lf 7852040213) (lf 7852040213)) (node (lf 1007699) (lf 8781587009179482718228) (lf 1007699) (lf 1007699)) (lf 3457297)) (node (node (lf 149538950201356) (lf 918821193724297246) (lf 149538950201356) (lf 149538950201356)) (node (lf 69823350956063) (lf 103363219914760) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 8707664933691781955620) (lf 7449944167) (lf 7449944167)) (lf 3440975)) (node (node (lf 855771900802187414) (lf 7379535393577343860780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1646665) (lf 8707800026287440527368) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 140750106279986) (lf 140203907735787) (lf 140203907735787)) (lf 864780749256523806)) (node (node (lf 10994736873683535806474) (lf 7527136375461634375738) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532717199) (lf 140750642249740) (lf 131405532717199) (lf 131405532717199)) (lf 17249001705) (lf 107214598537270))) (node (node (node (lf 10134610055) (lf 7600815249972386922526) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669479) (lf 9372026969911710318676) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 140748629737510) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 14295408773) (lf 7527046293573482151976) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 765699906710355976) (lf 17114325151) (lf 17114325151)) (node (lf 13282128667113555558440) (lf 8560226089090658467876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162467)) (node (node (lf 3020234789) (lf 900814491796176940) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035209) (lf 91270202834956) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577312605488510992464) (lf 8707908139066776682552) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107212987924510)) (node (node (lf 15906218155) (lf 9371864826031473524794) (lf 15906218155) (lf 15906218155)) (node (lf 7583965257) (lf 7674584203072756809742) (lf 7583965257) (lf 7583965257)) (lf 17114816755) (lf 1080966176089964602))) (node (node (node (lf 900812293645844612) (lf 7084369466302363254814) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362543145) (lf 101165807853624) (lf 4362543145) (lf 4362543145)) (node (lf 1990887) (lf 1062950677867495480) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 1261056277933637652) (lf 837761897989619752) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 141300197695649) (lf 7674593206973476683784) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846266603) (lf 1071960076548161574) (lf 16846266603) (lf 16846266603)) (lf 3375473)) (node (node (lf 15503532199) (lf 7527109351664846848054) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 936838887815544844) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952529) (lf 1071971073140834384) (lf 17248952529) (lf 17248952529)) (lf 819749701120606252)) (node (node (lf 16040583339) (lf 9371846814931498893376) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632900) (lf 1153025967741452302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884494345342271550) (lf 105564056027200))))) (node (node (node (node (node (lf 90119) (lf 927851479636181059) (lf 90119) (lf 90119)) (node (lf 1417385) (lf 9371864829330008408128) (lf 1417385) (lf 1417385)) (node (lf 117112082825364) (lf 1153052356020912142) (lf 117112082825364) (lf 117112082825364)) (lf 1153061709118619838)) (node (node (lf 2885787659) (lf 8855256897381701435422) (lf 2885787659) (lf 2885787659)) (node (lf 34638576050203) (lf 116011094540324) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925283) (lf 127555966599272) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 2080595979) (lf 7822284270745919422504) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 7674611221371986198536) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1153035864956862502) (lf 16846250155) (lf 16846250155)) (lf 3506545)) (node (node (lf 8486322021408760414342) (lf 9371783759039157452854) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 936839987327189004) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 1099005865044639848) (lf 16443662515) (lf 16443662515)) (lf 864785697394393132))) (node (node (node (lf 7158066364012550996100) (lf 1080977167783411747) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 7822347338732888768584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728663) (lf 846777894947979284) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 10671480971) (lf 864777998195752990) (lf 10671480971) (lf 10671480971)) (node (lf 9224218816401005428890) (lf 17181409375) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906709733) (lf 8707610890496253411364) (lf 15906709733) (lf 15906709733)) (lf 3408201)) (node (node (lf 103364831690900) (lf 9372026945722454507560) (lf 103364831690900) (lf 103364831690900)) (node (lf 8412670170696942895236) (lf 1062952875280138248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080994218401956012) (lf 8707718980185845383210) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3441023)) (node (node (lf 15637749925) (lf 9371864823832450269238) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806735) (lf 114361826410508) (lf 61028331806735) (lf 61028331806735)) (node (lf 2089207) (lf 1153051260133146692) (lf 2089207) (lf 2089207)) (lf 900819985864507427))) (node (node (node (lf 13221666949) (lf 131954482577520) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930791) (lf 9371900864724097204300) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 103365100175396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424537)) (node (node (lf 10403094675) (lf 9371873817837565493278) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 140746615259144) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257863) (lf 9002839860469435924516) (lf 15638257863) (lf 15638257863)) (lf 3391829)) (node (node (lf 1319071) (lf 7379562415175108132908) (lf 1319071) (lf 1319071)) (node (lf 99135164195684672269221896) (lf 1153049057083326472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943823) (lf 1044938479991849016) (lf 16040943823) (lf 16040943823)) (lf 900827138461597726)) (node (node (lf 15772000427) (lf 9371810782835944980538) (lf 15772000427) (lf 15772000427)) (node (lf 1071970524325265550) (lf 1071986461069115404) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443580601) (lf 900822184887795747))) (node (node (node (lf 1122313) (lf 6715389548831227346974) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 950373879711924232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1704096) (lf 1044928582776586282) (lf 1704096) (lf 1704096)) (lf 3227943)) (node (node (lf 3691241495) (lf 9371720700947792756776) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028280) (lf 936836692550746120) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241481) (lf 1153049058962374692) (lf 15638241481) (lf 15638241481)) (lf 3211625)) (node (node (lf 1026915284316102818) (lf 9371864818334892130348) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044949476249731208) (lf 104464342564876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192107217) (lf 1062953978281427006) (lf 132507192107217) (lf 132507192107217)) (lf 819747502097350696)) (node (node (lf 1062952877763674276) (lf 8855392020763685584954) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432137) (lf 7674611224670521081870) (lf 14027432137) (lf 14027432137)) (lf 1144052310303654074) (lf 1144016570873266234)))) (node (node (node (node (lf 1204357) (lf 109964250021960) (lf 1204357) (lf 1204357)) (node (lf 1974441) (lf 9371873836529263165504) (lf 1974441) (lf 1974441)) (node (lf 974937) (lf 1062937482922655764) (lf 974937) (lf 974937)) (lf 17249067249)) (node (node (lf 11476885643) (lf 7379535385880762466334) (lf 11476885643) (lf 11476885643)) (node (lf 105016045559979) (lf 950360687853895722) (lf 105016045559979) (lf 105016045559979)) (node (lf 8929278100447367282850) (lf 17181409440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 1269899) (lf 7527172394363048755240) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1153019370268934152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 8707664936990316838954) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)) (node (node (lf 57727112241189) (lf 7822284278442500816950) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 855777391849848844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 140753327587436) (lf 2007157) (lf 2007157)) (lf 927836086473351212))) (node (node (node (lf 2483101701) (lf 113262784905294) (lf 2483101701) (lf 2483101701)) (node (lf 7852204083) (lf 8855392028460266979400) (lf 7852204083) (lf 7852204083)) (node (lf 135254024700054) (lf 882808890990297108) (lf 135254024700054) (lf 135254024700054)) (lf 3547567)) (node (node (lf 13892706439) (lf 7822320294045380313118) (lf 13892706439) (lf 13892706439)) (node (lf 105565801365676) (lf 1044951125986181200) (lf 105565801365676) (lf 105565801365676)) (node (lf 16443613413) (lf 6789167521225479897124) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 1302559) (lf 7527091331768779194412) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 7674701293364533772296) (lf 13893181639) (lf 13893181639)) (node (lf 69826572574827) (lf 7674674294856513683506) (lf 69826572574827) (lf 69826572574827)) (lf 878294296917508126)) (node (node (lf 12416524425) (lf 8855392018564662329398) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 134153036005388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880247) (lf 918834384642531382))) (node (node (node (lf 1006706695) (lf 139651063988348) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 8855392031758801862734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1071946882005975076) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 1080950780309930014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866551) (lf 7674485120582419595272) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 936852087592583204) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 352291) (lf 8855301941074556616748) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 1062927584632881164) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 140750106329144) (lf 17114718415) (lf 17114718415)) (lf 927848736225869854)) (node (node (lf 1417261) (lf 8855337977568157040698) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 738678309348737038) (lf 5436465229) (lf 5436465229)) (lf 135256306679992) (lf 927843783054671907))) (node (node (node (lf 598025) (lf 7527046288075924013086) (lf 598025) (lf 598025)) (node (lf 4362543159) (lf 116011630624780) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 103366039699506) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 12282224791) (lf 7527091329569755938856) (lf 12282224791) (lf 12282224791)) (node (lf 12953575613) (lf 1098966279136378888) (lf 12953575613) (lf 12953575613)) (node (lf 15638012073) (lf 846777896155938854) (lf 15638012073) (lf 15638012073)) (lf 3244397)) (node (node (lf 10846928731713944436742) (lf 9371873825534146887724) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772262603) (lf 130852622024716) (lf 15772262603) (lf 15772262603)) (node (lf 17248952559) (lf 1044942878306795588) (lf 17248952559) (lf 17248952559)) (lf 878304193193394216)) (node (node (lf 1958059) (lf 9372026955618059157562) (lf 1958059) (lf 1958059)) (node (lf 696403) (lf 936852086116188174) (lf 696403) (lf 696403)) (lf 1711436586065690716) (lf 918839888039215168)))) (node (node (node (node (lf 1204359) (lf 927853678659469379) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1080969472007602240) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 846766899831537684) (lf 679959) (lf 679959)) (lf 2105585)) (node (node (lf 5167489035) (lf 8855274911780210950174) (lf 5167489035) (lf 5167489035)) (node (lf 138001394393267) (lf 1098994318964588586) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 1062957274937262148) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 12550660251) (lf 9371846801737359360040) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 8560117987306438590472) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 855787294702420010) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)) (node (node (lf 31338833158153) (lf 7527172402059630149686) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 1062947375842476044) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662549) (lf 8560226103384309628990) (lf 16443662549) (lf 16443662549)) (lf 1080971124496269356))) (node (node (node (lf 4630618117) (lf 1080980466318344259) (lf 4630618117) (lf 4630618117)) (node (lf 3825508373) (lf 9372026963314640552008) (lf 3825508373) (lf 3825508373)) (node (lf 761931) (lf 1098981673104474132) (lf 761931) (lf 761931)) (lf 3326221)) (node (node (lf 5435940877) (lf 7600977379558972555294) (lf 5435940877) (lf 5435940877)) (node (lf 69823350956091) (lf 140753326932051) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547813) (lf 6789203550022498926628) (lf 16443547813) (lf 16443547813)) (lf 3539277)) (node (node (lf 10551960982613777367054) (lf 819749698503360556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 7674728314962298044424) (lf 13893165191) (lf 13893165191)) (node (lf 69826572574799) (lf 1044938479589195826) (lf 69826572574799) (lf 69826572574799)) (lf 878301993499017246)) (node (node (lf 1400875) (lf 9372026953419035902006) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 1062953972912341004) (lf 131405666967751) (lf 131405666967751)) (lf 17249001717) (lf 1080963977066709046))) (node (node (node (lf 10134560903) (lf 7084306415907579953182) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091735) (lf 9372026966613175435342) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 828753601639153702) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 172037) (lf 6862963506918730334248) (lf 172037) (lf 172037)) (node (lf 12819292319) (lf 7674512142180183867400) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040712) (lf 1098981674178215972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490139)) (node (node (lf 1400995) (lf 7600959372857044434988) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 936830091722391564) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856946257) (lf 1153025970560024632) (lf 62129856946257) (lf 62129856946257)) (lf 1080953531370700830)) (node (node (lf 59926403915789) (lf 7822338323837052616762) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 1062937482520002574) (lf 62127843418185) (lf 62127843418185)) (lf 8523849851) (lf 954865386523361338))) (node (node (node (lf 110512261111941) (lf 774706005648179230) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362543145) (lf 950352989795991572) (lf 4362543145) (lf 4362543145)) (node (lf 1876163) (lf 103366442352696) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 3825377289) (lf 9371765736944066543656) (lf 3825377289) (lf 3825377289)) (node (lf 12953559201) (lf 8781388844198808289288) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 936852087726800934) (lf 7315742763) (lf 7315742763)) (lf 3211631)) (node (node (lf 10847144912192639614982) (lf 9372026947921477763116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772246155) (lf 103365099159564) (lf 15772246155) (lf 15772246155)) (node (lf 16175177937) (lf 140750643232836) (lf 16175177937) (lf 16175177937)) (lf 918826688061136936)) (node (node (lf 1564815) (lf 7822320312737077985344) (lf 1564815) (lf 1564815)) (node (lf 1728659) (lf 140750105985038) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118) (lf 954870336271843392)))) (node (node (node (node (lf 1335435) (lf 1080976073842098252) (lf 1335435) (lf 1335435)) (node (lf 133603213631667) (lf 7822338331533634011208) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 6789203541226405904404) (lf 974871) (lf 974871)) (lf 3195139)) (node (node (lf 5301723147) (lf 7527136360068471586846) (lf 5301723147) (lf 5301723147)) (node (lf 7010609527555859234970) (lf 116012436914256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 140753864228980) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 12684894363) (lf 9371864816135868874792) (lf 12684894363) (lf 12684894363)) (node (lf 117111747289221) (lf 855787292420718600) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497500845) (lf 1062952877561839658) (lf 130307497500845) (lf 130307497500845)) (lf 3539325)) (node (node (lf 12416524455) (lf 7600977392753112088630) (lf 12416524455) (lf 12416524455)) (node (lf 129756332400842) (lf 1044936275599491084) (lf 129756332400842) (lf 129756332400842)) (node (lf 8523800691) (lf 1153051259730493502) (lf 8523800691) (lf 8523800691)) (lf 837769597188259894))) (node (node (node (lf 10000343173) (lf 1144030862041055299) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460663029796) (lf 927853681746493516) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 679963) (lf 1153051256911921172) (lf 679963) (lf 679963)) (lf 3490065)) (node (node (lf 149538950201352) (lf 9371864810638310735902) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638576148511) (lf 855758700151930888) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 855771900802187406) (lf 7600896322462261133356) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729796874309) (lf 8781587002582412951560) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735783) (lf 1153051258925187122) (lf 140203907735783) (lf 140203907735783)) (lf 878307491057238046)) (node (node (lf 90068884532266470469812234) (lf 7600923351756606799930) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416656582) (lf 1062963868517138444) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17249001657) (lf 1144014371850010678))) (node (node (node (lf 13355835527) (lf 7822176178857304195102) (lf 13355835527) (lf 13355835527)) (node (lf 105015642841239) (lf 1144030862041382996) (lf 105015642841239) (lf 105015642841239)) (node (lf 1040479) (lf 801734202898137130) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 116558232961156) (lf 7600833269868454576168) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588751548574) (lf 828750301493657608) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16175145191) (lf 8707800041680603316260) (lf 16175145191) (lf 16175145191)) (lf 3195235)) (node (node (lf 6778363941) (lf 9371846803936382615596) (lf 6778363941) (lf 6778363941)) (node (lf 1044949476249747652) (lf 93469226123276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1657386792662171728) (lf 1153051259327840312) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1144003926154002462)) (node (node (lf 130303739125925) (lf 7822347331036307374138) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858317001) (lf 846767998940528654) (lf 114912858317001) (lf 114912858317001)) (lf 17114816747) (lf 1080966172667043898))) (node (node (node (lf 109962438189190) (lf 7379517371482252951582) (lf 109962438189190) (lf 109962438189190)) (node (lf 12416639145) (lf 116010826072120) (lf 12416639145) (lf 12416639145)) (node (lf 1892547) (lf 140749837697080) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 1261056277933637640) (lf 9371783751342576058408) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 17248559265) (lf 8707610875103090622472) (lf 17248559265) (lf 17248559265)) (node (lf 15906726091) (lf 140750106181670) (lf 15906726091) (lf 15906726091)) (lf 3408241)) (node (node (lf 100616656707719) (lf 7600896327959819272246) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 1062939679260966924) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818464107210014928) (lf 1098992670905106512) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 819749694678155308)) (node (node (lf 16040419471) (lf 7600977398250670227520) (lf 16040419471) (lf 16040419471)) (node (lf 102762089264516544363790356) (lf 1153029266276384782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457101795695841518534718) (lf 107215269625920))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080973869248479267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581229) (lf 7822347334334842257472) (lf 1581229) (lf 1581229)) (node (lf 134154714497172) (lf 765699907515662356) (lf 134154714497172) (lf 134154714497172)) (lf 1153061709118554302)) (node (node (lf 2885804043) (lf 819742001921966110) (lf 2885804043) (lf 2885804043)) (node (lf 11584834533905444192282) (lf 950373881590972452) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990851) (lf 129754989854828) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 3959676955) (lf 8855301938875533361192) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 1153014972222357512) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8781695105466144456742) (lf 15772246187) (lf 15772246187)) (lf 3539313)) (node (node (lf 1384489) (lf 7379562420672666271798) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 801734195516096524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 140753059151976) (lf 16577880243) (lf 16577880243)) (lf 878307491996762156))) (node (node (node (lf 1089541) (lf 1080977171206242382) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 8855365006862502707272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 7674674278363839266836) (lf 2023623) (lf 2023623)) (lf 3326211)) (node (node (lf 13892706443) (lf 9371810767442782191646) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 950373883335802942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 8781397866791225835556) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 12617777306) (lf 1144006672785571880) (lf 12617777306) (lf 12617777306)) (node (lf 8412670172895966150788) (lf 1071960074534895624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1067481769849749676) (lf 8781713122063677227050) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473791)) (node (node (lf 101716168319113) (lf 7822347328837284118582) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 127555966140428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023655) (lf 8707908152260916215888) (lf 2023655) (lf 2023655)) (lf 900819985864613942))) (node (node (node (lf 13221798021) (lf 1144046257687216240) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680295) (lf 1080976069077368908) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 855774099891798052) (lf 1728715) (lf 1728715)) (lf 3473689)) (node (node (lf 12013707411) (lf 8855392005370522796062) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 720654014831771656) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 1153022670682914852) (lf 15638257831) (lf 15638257831)) (lf 3424597)) (node (node (lf 1581217) (lf 7527136367765052981292) (lf 1581217) (lf 1581217)) (node (lf 99135754491495030974873608) (lf 1153051256106614792) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203773452495) (lf 1062952878501363768) (lf 140203773452495) (lf 140203773452495)) (lf 918823944785068062)) (node (node (lf 12550758539) (lf 7527172404258653405242) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 140753326931980) (lf 1712209) (lf 1712209)) (lf 17248886969) (lf 900822184887869498))) (node (node (node (lf 73735) (lf 6862963501421172195358) (lf 73735) (lf 73735)) (node (lf 9076653869361651826838) (lf 140751649439752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2097312) (lf 1062942981286101034) (lf 2097312) (lf 2097312)) (lf 3326247)) (node (node (lf 10671546515) (lf 6863008542915004121128) (lf 10671546515) (lf 10671546515)) (node (lf 21475369022) (lf 1044923083607834632) (lf 21475369022) (lf 21475369022)) (node (lf 15638241449) (lf 8781713118765142343716) (lf 15638241449) (lf 15638241449)) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 7822347323339725979692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 107762877497356) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 1098982775300456510) (lf 16175194349) (lf 16175194349)) (lf 837761893560287267)) (node (node (lf 1400999) (lf 954865383906115642) (lf 1400999) (lf 1400999)) (node (lf 16174948557) (lf 846777894545326094) (lf 16174948557) (lf 16174948557)) (lf 14020088513050675347548) (lf 1144021520219095098)))) (node (node (node (node (lf 1335429) (lf 1144024267454660680) (lf 1335429) (lf 1335429)) (node (lf 1974465) (lf 8855392024062220468288) (lf 1974465) (lf 1974465)) (node (lf 729111) (lf 140748226986004) (lf 729111) (lf 729111)) (lf 2105599)) (node (node (lf 13624500363) (lf 7527109338470707314718) (lf 13624500363) (lf 13624500363)) (node (lf 138001528627387) (lf 116011094589482) (lf 138001528627387) (lf 138001528627387)) (node (lf 1876069) (lf 1044939577892864062) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 1532059) (lf 7600959370658021179432) (lf 1532059) (lf 1532059)) (node (lf 97926681115943859833552900) (lf 846777894142672904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 846777896424374314) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)) (node (node (lf 31338833174537) (lf 8855301946572114755638) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 1071950177184858124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566579) (lf 140753461805166) (lf 8389566579) (lf 8389566579)) (lf 954857689941966892))) (node (node (node (lf 4630585349) (lf 1144027565989544014) (lf 4630585349) (lf 4630585349)) (node (lf 3422855189) (lf 954873080487510088) (lf 3422855189) (lf 3422855189)) (node (lf 5973385289) (lf 936852086518841364) (lf 5973385289) (lf 5973385289)) (lf 3178765)) (node (node (lf 13892837519) (lf 8855337962174994251806) (lf 13892837519) (lf 13892837519)) (node (lf 1564735) (lf 1062965524495695952) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 846770199440212004) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 10551960965571011592206) (lf 7600878308063751618604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 8560145008904202862600) (lf 15503794375) (lf 15503794375)) (node (lf 62129856929871) (lf 9002839868166017318962) (lf 62129856929871) (lf 62129856929871)) (lf 774708756708950046)) (node (node (lf 15637881001) (lf 954863184882860086) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644899552838074382) (lf 17181409292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114783975) (lf 918841538581725238))) (node (node (node (lf 2617319431) (lf 6346436652957855711262) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091763) (lf 954876379022393422) (lf 105015777091763) (lf 105015777091763)) (node (lf 1663131) (lf 1098968479770247204) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 1220629) (lf 9372026940224896368670) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 8707502788712033533960) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 1044938478649671716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599)) (node (node (lf 417827) (lf 864785694777147436) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1071934784021839884) (lf 128106595147973) (lf 128106595147973)) (node (lf 9372026984762366017742) (lf 7674701319752812838968) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 954849988058570782)) (node (node (lf 24741897609229) (lf 900822188377571386) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 828750301896310798) (lf 62127843434569) (lf 62127843434569)) (lf 140753999036600) (lf 927843783054745658))) (node (node (node (lf 4899282953) (lf 7600833264370896437278) (lf 4899282953) (lf 4899282953)) (node (lf 466999) (lf 116012436029452) (lf 466999) (lf 466999)) (node (lf 1892581) (lf 1062947379332612146) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 12282159239) (lf 7600878305864728363048) (lf 12282159239) (lf 12282159239)) (node (lf 12953575609) (lf 846766899026231304) (lf 12953575609) (lf 12953575609)) (node (lf 8855486620552901755048) (lf 7674674288259443916838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309933)) (node (node (lf 10847144912192706764834) (lf 8855392013067104190508) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13758980235) (lf 134151156957196) (lf 13758980235) (lf 13758980235)) (node (lf 16175194321) (lf 1062957276816310340) (lf 16175194321) (lf 16175194321)) (lf 864783498371137576)) (node (node (lf 1564839) (lf 1144016568390221882) (lf 1564839) (lf 1564839)) (node (lf 1745107) (lf 1044938477173276686) (lf 1745107) (lf 1745107)) (lf 14020088513050675347548) (lf 918841539252813888)))) (node (node (node (node (lf 1335431) (lf 927853686511222860) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 9372026958916594040896) (lf 3959873587) (lf 3959873587)) (node (lf 778263) (lf 7674584206371291693076) (lf 778263) (lf 778263)) (lf 2105537)) (node (node (lf 5167751181) (lf 837756400431480862) (lf 5167751181) (lf 5167751181)) (node (lf 138001394393259) (lf 140751649718314) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 1062977066146562152) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 12550627475) (lf 7600977385056530694184) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 8707691939896383438856) (lf 125908377215173) (lf 125908377215173)) (node (lf 110016382146554406048989228) (lf 882808892466692138) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441021)) (node (node (lf 57728185999397) (lf 8855337975369133785142) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 103366441500684) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547861) (lf 8707800055974254477374) (lf 16443547861) (lf 16443547861)) (lf 107213927448620))) (node (node (node (lf 2483200005) (lf 1080980471888609364) (lf 2483200005) (lf 2483200005)) (node (lf 7852204069) (lf 1144024264971616328) (lf 7852204069) (lf 7852204069)) (node (lf 1007709) (lf 140750106034196) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 5435940873) (lf 7822338308443889827870) (lf 5435940873) (lf 5435940873)) (node (lf 35738356211743) (lf 140753327775852) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 846774597486788644) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 86441664369572064459407374) (lf 9371765739143089799212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503777927) (lf 1153029265873731592) (lf 15503777927) (lf 15503777927)) (node (lf 13503584177088541573222) (lf 1062952878098710578) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 837759151492251678)) (node (node (lf 10994520700901422022666) (lf 1144014369366966326) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912858267791) (lf 1071961172301299724) (lf 114912858267791) (lf 114912858267791)) (lf 16577896681) (lf 1080971125167358006))) (node (node (node (lf 11208302727) (lf 7379454321087469649950) (lf 11208302727) (lf 11208302727)) (node (lf 135802505339063) (lf 1144027563506499662) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 1044926383753330726) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 696341) (lf 7084324435803647606824) (lf 696341) (lf 696341)) (node (lf 17114325175) (lf 1153002877594271752) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040680) (lf 140750106165284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3318163)) (node (node (lf 1466531) (lf 7822320301741961707564) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 140747420631052) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913489) (lf 8560226100085774745656) (lf 62129856913489) (lf 62129856913489)) (lf 1080971123556745246)) (node (node (lf 11611234469) (lf 8855355991966666555450) (lf 11611234469) (lf 11611234469)) (node (lf 5436448841) (lf 1071944681774759950) (lf 5436448841) (lf 5436448841)) (lf 8389615675) (lf 954865381221621818))) (node (node (node (lf 92368171745412) (lf 9371720695450234617886) (lf 92368171745412) (lf 92368171745412)) (node (lf 532537) (lf 116011094409236) (lf 532537) (lf 532537)) (node (lf 1876131) (lf 855785095008075832) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 1261038683465875464) (lf 7084387486198430908456) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17248559293) (lf 1153011673687425032) (lf 17248559293) (lf 17248559293)) (node (lf 7449960491) (lf 1044938478783889446) (lf 7449960491) (lf 7449960491)) (lf 3244399)) (node (node (lf 12282306727) (lf 1144008871808827436) (lf 12282306727) (lf 12282306727)) (node (lf 8634004080183119200394) (lf 855774093314916364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 1044949475376562256) (lf 17248952553) (lf 17248952553)) (lf 1144021519011135528)) (node (node (lf 1958079) (lf 8855337980866691924032) (lf 1958079) (lf 1958079)) (node (lf 1744981) (lf 7674701296663068655630) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014) (lf 1080969474624847936)))) (node (node (node (node (lf 1597579) (lf 112163273277516) (lf 1597579) (lf 1597579)) (node (lf 133603213598867) (lf 8855355999663247949896) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 846774596413046804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3252619)) (node (node (lf 2080497671) (lf 7600923336363444011038) (lf 2080497671) (lf 2080497671)) (node (lf 9224227824150620029098) (lf 129756533588076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 6272640672762163413028) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 12684845205) (lf 927833890537193512) (lf 12684845205) (lf 12684845205)) (node (lf 8412670172896167502018) (lf 882808890184990728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080994218402152652) (lf 1071960076816597034) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3359103)) (node (node (lf 15637749927) (lf 7822338321638029361206) (lf 15637749927) (lf 15637749927)) (node (lf 129756131049668) (lf 1062950674377408524) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523800679) (lf 1153052359242137662) (lf 8523800679) (lf 8523800679)) (lf 878304194132918326))) (node (node (node (lf 11074084997) (lf 1144030866671910996) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460663029780) (lf 9371873843126332932172) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1007691) (lf 747687708834709540) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 149538950184968) (lf 7822347315643144585246) (lf 149538950184968) (lf 149538950184968)) (node (lf 69823216705591) (lf 882780298318807048) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 846777896021721124) (lf 7449927719) (lf 7449927719)) (lf 3490127)) (node (node (lf 855771900802154638) (lf 7822257251347178405932) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120437257) (lf 9002947931467330224136) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734831) (lf 855787295641944120) (lf 17114734831) (lf 17114734831)) (lf 900806791724818462)) (node (node (lf 10994736881380117200906) (lf 7822284280641524072506) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 936862535504150670) (lf 1071971067906097164) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577798329) (lf 1144021519950659638))) (node (node (node (lf 11208417415) (lf 8855193846986918133790) (lf 11208417415) (lf 11208417415)) (node (lf 105015642742935) (lf 1144046255204171888) (lf 105015642742935) (lf 105015642742935)) (node (lf 778271) (lf 828755800662409258) (lf 778271) (lf 778271)) (lf 3326245)) (node (node (lf 1237015) (lf 7822194198753371848744) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 103364831543304) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 8781587017975575740452) (lf 15638257865) (lf 15638257865)) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 7600977387255553949740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936859236700815496) (lf 97867272699916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792662138960) (lf 882809993186279486) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1144021518340046878)) (node (node (lf 12684992677) (lf 8855364999165921312826) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 7010510423617259749390) (lf 14027448525) (lf 14027448525)) (lf 17114816699) (lf 1080971125435793466))) (node (node (node (lf 109962438189188) (lf 7527091324072197799966) (lf 109962438189188) (lf 109962438189188)) (node (lf 105565532897448) (lf 14161510560) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892515) (lf 104466222415934) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 1261056277933621256) (lf 7379562412976084877352) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 565315) (lf 8781397851398063046664) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 8560226090190170095654) (lf 15906726059) (lf 15906726059)) (lf 3441009)) (node (node (lf 12282290311) (lf 7822257256844736544822) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 1071946878649925644) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 140751448539216) (lf 1990771) (lf 1990771)) (lf 878301994438541356)) (node (node (lf 16040386703) (lf 7822338327135587500096) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 8707800029585975410702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358953199) (lf 1144019869408149568))))) (node (node (node (node (node (lf 1106053) (lf 1080973869248479299) (lf 1106053) (lf 1106053)) (node (lf 1974445) (lf 8855365002464456196160) (lf 1974445) (lf 1974445)) (node (lf 1098995421161226388) (lf 828750302298963988) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153061708850118846)) (node (node (lf 11476787339) (lf 9371765731446508404766) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909034) (lf 950352991003951142) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990819) (lf 130854501482606) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 1302683) (lf 864783495753891880) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 846774595607740424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 1153049059096592422) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 31338833174565) (lf 7527136373262611120182) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 828755793682972684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846315699) (lf 1071986466303623276) (lf 16846315699) (lf 16846315699)) (lf 918841537910636588))) (node (node (node (lf 872488965) (lf 1080977167783411779) (lf 872488965) (lf 872488965)) (node (lf 3825623077) (lf 927851482723237960) (lf 3825623077) (lf 3825623077)) (node (lf 1630359) (lf 9002839851673342902292) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 10671480967) (lf 7527172388865490616350) (lf 10671480967) (lf 10671480967)) (node (lf 12953559227) (lf 950373883738456132) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 1153012775078117412) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 12617728148) (lf 7084369473998944649260) (lf 12617728148) (lf 12617728148)) (node (lf 1630279) (lf 1098981672299167752) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 1153051258388316202) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3506559)) (node (node (lf 128105521160357) (lf 8855364996966898057270) (lf 128105521160357) (lf 128105521160357)) (node (lf 100948774286038799349235726) (lf 129754989428748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023607) (lf 8781695128555888640080) (lf 2023607) (lf 2023607)) (lf 900827140072210486))) (node (node (node (lf 882795696851320965) (lf 1144046259834699888) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 93694038668630720082395158) (lf 9372026965513663807564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 1044925284241702948) (lf 2056403) (lf 2056403)) (lf 3490073)) (node (node (lf 12013723795) (lf 954849990743326750) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 846754804398145544) (lf 12819325111) (lf 12819325111)) (node (lf 16577847527) (lf 855787294299766820) (lf 16577847527) (lf 16577847527)) (lf 3490133)) (node (node (lf 303139) (lf 7600923344060025405484) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 103363622584332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718439) (lf 1071960077756121144) (lf 17114718439) (lf 17114718439)) (lf 918841536971112478)) (node (node (lf 15772115115) (lf 7600959380553625829434) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 140753461166092) (lf 44535523156041) (lf 44535523156041)) (lf 140753999134952) (lf 900827140340645946))) (node (node (node (lf 73733) (lf 7084324430306089467934) (lf 73733) (lf 73733)) (node (lf 9076653868811560468630) (lf 140746615939080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 1098971778305130538) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 12282159251) (lf 7084369471799921393704) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 1062937482117349384) (lf 175926223028280) (lf 175926223028280)) (node (lf 16175145161) (lf 1153051257985663012) (lf 16175145161) (lf 16175145161)) (lf 3342697)) (node (node (lf 1026913085091496068) (lf 8855364991469339918380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 127554087092236) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074449) (lf 140750240579646) (lf 132507192074449) (lf 132507192074449)) (lf 837761900606865448)) (node (node (lf 1564843) (lf 9371900854828492554298) (lf 1564843) (lf 1564843)) (node (lf 16174948553) (lf 7674674275065304383502) (lf 16174948553) (lf 16174948553)) (lf 1711436586065756268) (lf 900825489529700416)))) (node (node (node (node (lf 1597573) (lf 1144024269602144328) (lf 1597573) (lf 1597573)) (node (lf 16174653609) (lf 954868682440998976) (lf 16174653609) (lf 16174653609)) (node (lf 680007) (lf 6567779561946705330196) (lf 680007) (lf 680007)) (lf 17249067201)) (node (node (lf 909820593553129611) (lf 7600896314765679738910) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399648939) (lf 950367284923760682) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1062953976402378814) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 10671579283) (lf 7822320299542938452008) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 7010591485112017682440) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 7674674290458467172394) (lf 62129722466349) (lf 62129722466349)) (lf 3375485)) (node (node (lf 57728185999399) (lf 864791192335286326) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 140748897206284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389566565) (lf 140753864458356) (lf 8389566565) (lf 8389566565)) (lf 1080958476085461027))) (node (node (node (lf 1409392645) (lf 1144027568137027662) (lf 1409392645) (lf 1409392645)) (node (lf 7852154917) (lf 9371900862525073948744) (lf 7852154917) (lf 7852154917)) (node (lf 729173) (lf 1044938477575929876) (lf 729173) (lf 729173)) (lf 3244301)) (node (node (lf 927828394254614662) (lf 900806795214782494) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356244535) (lf 1071972723750453328) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 10551960982613777399830) (lf 7822239236948668891180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 8707718961494147710984) (lf 13490512007) (lf 13490512007)) (node (lf 69826572574823) (lf 855787295239290930) (lf 69826572574823) (lf 69826572574823)) (lf 878296495940796446)) (node (node (lf 15637749897) (lf 9371900852629469298742) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967755) (lf 936853181466918924) (lf 131405666967755) (lf 131405666967755)) (lf 17114783927) (lf 927841589735833654))) (node (node (node (lf 2617368583) (lf 6715371534432717832222) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 9371900865823608832078) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056347) (lf 140748495519780) (lf 2056347) (lf 2056347)) (lf 3440927)) (node (node (lf 172051) (lf 1144001175227432990) (lf 172051) (lf 172051)) (node (lf 17114325179) (lf 1152999579059339272) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 1062952877159186468) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 1351843) (lf 9371810775139363586092) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 87970862497804) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 8560145035292481929272) (lf 1974385) (lf 1974385)) (lf 954852741804097566)) (node (node (lf 59926403964965) (lf 9371846811632964010042) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 103364831592462) (lf 5436465225) (lf 5436465225)) (lf 140753864818872) (lf 927848738104918074))) (node (node (node (lf 4899282953) (lf 7822194193255813709854) (lf 4899282953) (lf 4899282953)) (node (lf 4362543159) (lf 129756532932620) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 1098976176351641650) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 819742003734659206) (lf 8855256902879259574312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559295) (lf 7231862342004387381256) (lf 17248559295) (lf 17248559295)) (node (lf 1925227) (lf 1153022670817132582) (lf 1925227) (lf 1925227)) (lf 3342701)) (node (node (lf 10847144904496058220550) (lf 9371900847131911159852) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 801730896981164044) (lf 15772278987) (lf 15772278987)) (node (lf 16175177961) (lf 1071964476071067716) (lf 16175177961) (lf 16175177961)) (lf 900827139132686376)) (node (node (lf 1368207) (lf 7527172407557188288576) (lf 1368207) (lf 1368207)) (node (lf 1728707) (lf 1062952875682791438) (lf 1728707) (lf 1728707)) (lf 1711436585663037532) (lf 927847087293972544)))) (node (node (node (node (lf 1597575) (lf 1080976068271767587) (lf 1597575) (lf 1597575)) (node (lf 92487031319406406267060242) (lf 1144019866925105216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 974919) (lf 9002749779680795328532) (lf 974919) (lf 974919)) (lf 3162371)) (node (node (lf 9887797121270128132100) (lf 9371783745845017919518) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816351084699) (lf 116011094655026) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1071986464424575084) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 12550627467) (lf 7822338313941447966760) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 8781478916191355863048) (lf 117111478853765) (lf 117111478853765)) (node (lf 110016824868412175078228012) (lf 936852087995236394) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473789)) (node (node (lf 57727112224777) (lf 900819989354315830) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 855785088431357964) (lf 130306155323589) (lf 130306155323589)) (node (lf 134706416615636) (lf 8781587032269226901566) (lf 134706416615636) (lf 134706416615636)) (lf 1144008874291871788))) (node (node (node (lf 4630683653) (lf 116559172304980) (lf 4630683653) (lf 4630683653)) (node (lf 7852204053) (lf 7822347340931912024140) (lf 7852204053) (lf 7852204053)) (node (lf 761883) (lf 8707800032884510294036) (lf 761883) (lf 761883)) (lf 3440913)) (node (node (lf 5435924489) (lf 8855355976573503766558) (lf 5435924489) (lf 5435924489)) (node (lf 69823350956087) (lf 87970057125896) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074085041038983332) (lf 7674647265562168016932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207)) (node (node (lf 720663361889681550) (lf 7084387488397454164012) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 8560226073697495678984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143666995278) (lf 1098981675117740082) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 878304192522305566)) (node (node (lf 10994736881380184383522) (lf 7379562422871689527354) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 113813078204559) (lf 140750239547404) (lf 113813078204559) (lf 113813078204559)) (lf 16577896633) (lf 100066497888310))) (node (node (node (lf 13355786375) (lf 7527028273677414498334) (lf 13355786375) (lf 13355786375)) (node (lf 101717107859607) (lf 1080980467123880020) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1062940782262845478) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 14295408787) (lf 7379472340983537303592) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 738678308946083848) (lf 140200551833759) (lf 140200551833759)) (node (lf 108807456308923179341512744) (lf 8707718976887310499876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 1351717) (lf 8855337969871575646252) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 90170691190796) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722695761) (lf 8707800052675719594040) (lf 62129722695761) (lf 62129722695761)) (lf 89620801880094)) (node (node (lf 12684992683) (lf 918836586887086138) (lf 12684992683) (lf 12684992683)) (node (lf 7583965261) (lf 846766899428884494) (lf 7583965261) (lf 7583965261)) (lf 8523833403) (lf 1080966172666970147))) (node (node (node (lf 109960357789828) (lf 6863008537417445982238) (lf 109960357789828) (lf 109960357789828)) (node (lf 466985) (lf 116009886548010) (lf 466985) (lf 466985)) (node (lf 1925351) (lf 1044936279357980728) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 1261056275651919880) (lf 7379535391378320605224) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17248559289) (lf 846767998537875464) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 1062952877293404198) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 11342766215) (lf 7084387493895012302902) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 882795691481792524) (lf 1679437) (lf 1679437)) (node (lf 16175145169) (lf 1062963873886077008) (lf 16175145169) (lf 16175145169)) (lf 819749693805658147)) (node (node (lf 1958031) (lf 900825486912454720) (lf 1958031) (lf 1958031)) (node (lf 64327135043605) (lf 8560145012202737745934) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544365527102) (lf 1080971125838446656)))) (node (node (node (node (lf 1335443) (lf 1144026468625399884) (lf 1335443) (lf 1335443)) (node (lf 837769598262853778) (lf 918844283468480584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728711) (lf 7674647256766074994708) (lf 1728711) (lf 1728711)) (lf 3260675)) (node (node (lf 5301723143) (lf 7822284265248361283614) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150620029082) (lf 17181409363) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 846768000416923684) (lf 7852564517) (lf 7852564517)) (lf 3342661)) (node (node (lf 12684894357) (lf 9371873823335123632168) (lf 12684894357) (lf 12684894357)) (node (lf 7822338331541218279556) (lf 936852085713534984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080994218402152620) (lf 1098981674580869162) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3383707)) (node (node (lf 12416524453) (lf 8855355989767643299894) (lf 12416524453) (lf 12416524453)) (node (lf 129756332400836) (lf 104466221613068) (lf 129756332400836) (lf 129756332400836)) (node (lf 8523800631) (lf 8707800059272789360708) (lf 8523800631) (lf 8523800631)) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 131949717749795) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 8855392030659290234956) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 765702107344224292) (lf 614427) (lf 614427)) (lf 3375385)) (node (node (lf 1204243) (lf 8855364983772758523934) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 936823494652559368) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040927463) (lf 7674674287159932289060) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 855771350710796430) (lf 837764097012875308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259970569) (lf 1153035862943596552) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485263) (lf 882808893406216248) (lf 140203773485263) (lf 140203773485263)) (lf 900809546275553310)) (node (node (lf 12550774955) (lf 8855301948771138011194) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656526) (lf 1098992666072973324) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17248985321) (lf 864793393975787578))) (node (node (node (lf 13356032135) (lf 756691607138664478) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 950352988990685192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248690337) (lf 103365502828586) (lf 17248690337) (lf 17248690337)) (lf 3162407)) (node (node (lf 253975) (lf 8855211866882985787432) (lf 253975) (lf 253975)) (node (lf 175926223028280) (lf 855771899257929736) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257833) (lf 1153035864822644772) (lf 15638257833) (lf 15638257833)) (lf 3342691)) (node (node (lf 125905692598437) (lf 8855355984270085161004) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044945627757707400) (lf 101165807632396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657386792527921232) (lf 936853188714823742) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 774711505823563816)) (node (node (lf 15906218149) (lf 927843786141843514) (lf 15906218149) (lf 15906218149)) (node (lf 14027448521) (lf 7674593210272011567118) (lf 14027448521) (lf 14027448521)) (lf 16846315707) (lf 102265521143866))) (node (node (node (lf 1138699) (lf 7600878300367170224158) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 129756533358700) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 107764757299268) (lf 1990891) (lf 1990891)) (lf 3506487)) (node (node (lf 1269787) (lf 7527136365566029725736) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1153012773199069192) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 8707800042780114944038) (lf 16846282987) (lf 16846282987)) (lf 3457393)) (node (node (lf 15503646887) (lf 8855274924974350483510) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 140748494503948) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 1062977068025610344) (lf 7852679219) (lf 7852679219)) (lf 837764099630121004)) (node (node (lf 16040583311) (lf 8855355995265201438784) (lf 16040583311) (lf 16040583311)) (node (lf 134704470204565) (lf 8781587005880947834894) (lf 134704470204565) (lf 134704470204565)) (lf 141304358953151) (lf 1144021520621748288))))))
set_option maxRecDepth 524288 in
private def p29906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec33587070cb605740c2827c9667382c32b449783662ccc08684969c6305542c18222966700d4531c1550b0e088a24bc1b3004a2bc4531849706ee389c5998abf00722b2c71b8e308d3b1b5434e4e37804a2bc40e68df09c6309fc0128af1028e025c316870b0cce2c7c14781b516052b2e0418081160607a456544979c6e125a70cc65f0cad383e0128af1028e08440c281ad166e06d424a866b1bf2057259dc15508e2088a24bc03502aa088c238847f1c32148201ac1b3004a2bc401a8b1f051e38f201acb1f004a2bc40628ad3006a06cc10e80c904fe051c5318663051e0a4c5818239167a125c59c81b70cd61c1c32d815d030a170c59b8e3103162be224bc1e10956165c20184511c4e13ec29241b39c7600945788147167608fc1278af9092e06cc59b84950976062c0ae8e0f0cad390e11c8b1f1c832b4c08f8ae2967f15d459f4e3f8976136271ecb03039a2afa71dc1cb163e0bc41554e39865e008a71ac083012d38be17e83f706152cee0aa802515e2088410f8583018a2cf411c8ad28cc70094578849f167a009457884950cc5125e0128af100622afa02fc05f15f2195c0128af1006238dc59c849b15de061c0c58b11166e06ce2e28b3e80bf1a5c32b81b3004a2bc40188a6302a22cec59b84c51c5e2c2471a8aef030a38e45998497167238ec59e823504722c44569824f03062ddc02e805f0b0a10aa71dcb33030a160c2b784a305fa13b419c830b07ea165a24bc2fd004a2bc432b803115de0614374869709e618641c184970a9e0c2459e8339094a13b271cc151004a2bc471b81e31c722cf42e18b1104662b4c06282a90db138e625384c502a200945788a63046a08e45888ad3049e060c5bb820700ba16146eccdd909d938de0f08b1e8ac315842764e35804a2bc4246849f09422cf459985830b2e170c1ff8b1104662b4a717cb3b166e00945788227045e2c442e18b3c96771ba432b802515e200c424a8aef030a06545888b1f03c20bc459c8e2f0aa207c459d4e2f89e6145430c8377166638bc584824f04f938ce02f81829c63093c0a885830b6e088c00980c70306132c2154e2f804a2bc4116822f15a62cf46e9c0431ba5045608b8115004538b6335861d1bd9185e30b80048c37186c0024e2b895e147a714c2fd093a0fdc1864dab829e36aa713c39508a1389607d862b8c561922711c44b0735059e0a784a902cd38860a781669c13016c215432585fe0c92702c4bf09d91866279814b0c3137de2598163829e058a30cc083070618626f9c14f1be51bbe06286d88c33145437486190cce06e2313c6270ddd197e385865e8cc7170c59b452781060e0c29381ba8a2f053c02284b502cd125e24b82fd00660e0c18685910a2d05a60b4865e8c3b187433146df88d6189c36f4df19bee2c0a0dbc4f3036d15fe28e84ef89f213ec22841818916008c0c0848b004616c40b6c0ed04c905a630c86e109a900960a78e050afe2c447048ad3045237c411b802516122c0c59e81850332068c2c1814b09662be459b81690976002c36c8223157e09fc11f816d09de387e33086698e1a19a2012ce051bf62ccc0a78163004a0582277c083037a13bc27a84f316762ce42b2851e8ce315c428f46218c4219c270ec10d053d386e0a781689c3315c459f4e179c1618b270ac2ff008a12d41904e1385fe011425a83229c2305240b64e0f8c32197c0b64e0d829e12a40b14e0b8e16199a704c0411c0a15fc588814f02d211c425484b3167a08ac5848b771c0f169c2e54e0583ba2c7a701cdd1024d37fe04b86ed0c631b54318469b8e0e1a6a36cc583044915fe0cf814f1bf62ccc6ff8163004b01045698abf004a002c17e814f08e2123425484af09662cdc59c8b3d07060fdc18686970d36186430e865f0db218bc2bf8b031c03020c0e880968aff07ac0f481e516762b2c57c84f10972013c0a4846b02e615fc11f8223161137fe0cf8dfd829e05826fdc14f008a12d40b24df98e0e196a6fac505011a07226f8cdf115a637d4588819f02c6058423784b300122cf40e48231161237de1478b1e9beb08a411b8b1f16122cf41478df38966160c112800b02d137c6020816102d2067c23884b316222cf41158b1f16120a3c06282249bdf18b404b45278a2a199c38586e88a47148c23785269bdb052c027816e9bd718d46f4c71f0c9528e620e864f0e121b32512ca391bd228741e58a249bd30f5c1e88a189bcf0554084810d044928e61ec83d5079e28e26f2c04d097605ba6f1c10b1bc3023422846a78e021a9a6efc3ed0855377630984649bb70f741b483bc826f041c09b4c9d8292051c0a58c9c9bb30d342154dd789fe15326eac5e10bbe122a087c10f027e044608880229ba70bfc1ff84b1064914060a784b502d113fe28084ff08a13746084810b00451af638986c28c5318a435e4415883610542fa4dcf86560da41ed83bc9b9b0f7c6e5c32b0781372619583df0779371e2ee86049b8b0f8c2304dc38bba161c1124dc181f636fe325871f0c7d36f62fa8dbb8ca61b5c393429d8a0a114214dc29d089e0a6a6dcc4b909ea14da087c0e5021e04fa6dbc113027136d613582af042a092a6d9c215047936c62aa85531afd36be08381389b5b038c0974dab808205a25bbc0c504452bbe0a3815c957b2bbc018802b15792bbe5bb802715dd) (ReplayFast.packedGroup 6 0x1a5431e4afd8e3a18da579cb4115e6062c57e4ebf8e3e1ad207ec03b00e903d607e840d01e93af6324845907521a5435f4ebb81f23ae638e868c88030fb42004af987da2be237fc7010dfd3ade21485c88ebf11743af4b3f8562037c1718b3f1cad3ad672d868a9d670afc6dec45b1b7939a622d8e689d6303ac089813e9d5f0da42284ead86a210aa755c36508a109862998c8684bf097c21482609b7b36f40974ad385962b4a754cb0905c919ee082824b051219ec341c7130d0519e638f86788a8315047524ea786521b2e38f86cb08393a962d485ad09153a8e2208e729d430f9c23046938d2a1a4a74fc7250d771c0435d4e9d80d603ea469c45d0582234a74dc2d11b6d058672a8e9b02c139c60a1884c9c8f035407b4c4f9baa313a64dc23701ed0b0e08382c2992309d41714c8987e21142627c2c7053e0a8410d8e70981b131427648d580d600d2468c06b068d213607582d31b5d1b0e051802282c339540b086c311aa172423285a702862344426826f1819238e2d385c891c3174c73943e587ca118246ec06b01ed234e2e988d31b59195634a865491b731cc64482351885058672a81608cfb1c2433e471d8e12190a388c5a50b42122a0b0c8d511b6238c0b0884d057209a422d86c301be23842e982e30d121a2c346871f0e261c2438e8e470e22190c2fa84370bd2102c2c880f911ba03342024c0d91b6238c15c88e10ba6399c73948d39b7639ca0b0c14302c11d7e6f8812e849b1c4c38885ea82c33a6c46a88d3109a236c47182b9192209f43618c9b0ebe09346388231045e3034627804102c1234e4698e9b8c260842735c2b71d352c26584871c91a7235413488db11c639ac15682cd11a6175c74e82d311a13a7646d88e31d37399c73a4e6b9cd636ba74cc2cd1b6d39ae64880eb056e234246dc8db1cd53a5e2ed85d909153a562ee82d10c1110161f6840488030c3c2004e938946147a748c3ed0801087e062821e9d1f36fc07c4e8d81be395a46dc60d11b53a2e13482e89cc30ab417248db91b621342d18e6105b23a2629e86069cc30b74108407d865e10aa03dc07b000e01f272cc5dd0555236e06f88db0bba234c15884e18c96395a26dc4e109b5236e30680df0b46180c15688db0c97192c38f8e538d120b922b0c4bf0946158246dc45d1cae04cc46980a111b60b3c2a5860891bf133c13485cc91b3085469c48d78b2616543b0c5410a8e122a361ce5511aa396447185a31ca6183413a8d4b04fa1b0c16a86028d87394c72c88e30b46183436188dd0b2a395446a87610ebe164c46b88df04ea352c2e18d8511b2113c73048d98c0236342ed85510a3e362a46bc60d0b4614e426d86070b9a0b5413e46c381aa3a2421788e108aa0fac72c88e30c1a162c1fe86c30e261a8c23083c507ca0f9c1f088d911ae236c183832900d60d0a744ce5504213a1e08681269d0b09d41744e838c1a1192740c5d50bd139fe10a8d2e9cfb17a429dc7110e261a2c17245398a7214ec2454e7b84da092a723c45b1c8d0b0e16180eb0271391e325871d1c8d39e613a8e789c9710bc1f58e4a9cf30fac21780df01aa03e431f86410e3e1c4c32586c3025e10dc1fe4e778e3e1c7273ac45b0b3e0adc2fa4e7388b6167c16085f49ce3071c2454e6f859203ac6db4e599cb239ae72a88d49cb32384729858b1cb211942e0827518e539662e9845b0286213413a80df1cdd394e2c5875f0ec2396446e88e11ca6046c0a2814311aa0aac426827508ba037c73588e30ba639be15c82e30d121a2c38f87130c961c440978e6d886e17a2735c5930b46177430686010c0638f416584bf04fa1732734c5f51ccf1c7438f8e658d120b8a731c1050baa1174071821505760a2434187130c9a04ba730c5471c7939362cf82b71c99394e7298ddd0421396672c845511c1396672c8e5507d6162c232860d11c20aac471810d16061c6436b86c71cbe10bc1fe4e5f819a048272cce590286213272ec32b06c1396e38987109cb3395446a858b01be10bc1f588e108aa09d406a8e4a9caf11741588105025d39560a28e538c2a1192728c6c70dae1c642f44e4f8d861c4c35146c58e121b12726c45b0ba62c0c2fa87110e261c82725c3fd01f2392636187130c81391e097841b0be93916167860289b7168c26d848b0bb614e43004e41814202ea71ec3ed0b2a13fc2454e3b84d60b8a71bc58b0bd1194e36b86529c6708546344e0f80c602ea6f8c2e3167f192c584c71f0d112c0e2e985e886e70dcc228415d8072057257cc30f08052b8e1b88dc895a717742d78602959705442658e32957f11fc24180c90449191e36b86468e0f128c2904035963e00d4584802515e208b472046ef8116114201ac0351622196e58f8ae3004a2bc4119865a8ccf11fc28f466385ea0aaa32dc11f15a5127e0aa86ee892f13d40d941bb80b210aa0d9c0850371017e2d384eb0b9500d658f8035049e2be40d9827f0cc60a3c58181bb092e2ce455f802515e2051c57c81b70cd61c1c32d86670e160bc4018808300be05740c58b37167e383a24bc2f1004a2bc40a381e1157e00c456581b50cd61c1c32d815d03162cdc2b78e0e837706cc71b8abe806b06cc0128af1092e2ce401a81cf1be100d624b8b39004a2bc401a8e31167a127c0d9827f028e2afc0188b1f051e0bc458184f30106)) (q (ReplayFast.packedGroup 6 0x2843c18785180201f40578019011203bc7188451085634ec19682151baa24da03ec05900f93d162d385a3124e253c2e98edc9e8717342e382690b163d0606a8e4a9e7f174c2f54f3d8ba617ca79dc5330be53ce621285cc9e6700fc1cf4f019c9203d2169c2d31e013cae21e85f29e4f11042fa4f1f838a0a82785c63f1d4737a473b8dad9d4636b277fc29908a137966dd85f48c533c74314471f807601da314c6291292252c35a87830f0a1c7c1ec83d7128637944a2471f929a18a44a484610c1a253c2e983ed0286219c38f894300d610c401a8ef7124e169c3868f2a9def39cc79a8d9f8c561ca238fc94d0c522524230860d129e174c0a1886701be252c35a87830f0a379427589450a46142c22b871f1e3e026476e892704f6017c77b85951c36336c1198d77023e3bfa38fc073062e39e2314c14310ce252c4a6862907b20f5c1e88943128a251c6e2832b1b9e026422a842f01be1ad4275860d06b6253c18285d31dba249c02f858b1ca20fe235cc41d0d6f193c35c86e68c53253422a83f50286219c06f894b0d6a1184306894f0ba61c7c4a285230a16367c55684eb0d6e01cc78f80991dba249c13d85a700be3ccc2c5842b0bca3c2c31487189e3f25145fe80a1128e0cac6e48dcb06b60d942948305070a1ab437d855a8e3f1184306894f129a050c4338f271e3e18fc73b88e1124e169c35a827b0c821af422a842f0e3d3c7e4a1806b1e3d391e2178e469e4f253c4a68455085e1ad479c863f0c8239dc35e88e1124e09ec2d3805f0b160fe41828f269e73252c22a894f0d6e018c78fc42f01be391a76ec2c11e3e39ca35bc6b509d610bc1f580df08ba0d84193832b128e14cc05083ab0d6e1ae435e841d1dba167c79bc27b124d0ee627f83b906e93cd6070826d01f53c2e193832b1e153cce213842906b6172c25883249deb0db41cc4de5861e3bd457c807300e23792798c06b01753cbe19483a69dbb39e41b08305084a3b741fc4f0b9e16251a6cfc3f5128a250c0358307006a367c796c03f063d3cae38980769e53037407580fb04da249a38fc71f1e4f0e641cf836b0a3e1394792c4ab0b953c8e255851e9e430dac228470181da1c0278fc7270ca604ca78ec61308c13c6e30083af08a13c6607280229e2f174c2fa4f158a16156a77dc4eb1df60d7a789c945129a252c291850b15cd3bb64a2894b1dda2532788c4b106413c3e1b483ba9e1b175c15d8dbc9e170d9c1d34f09887e0e9a783c49515dd11ae311846a9e0b129c1904f039c9203da780c17504c905b60bd816c9dff252c4a689450a46142c61b4501808a140277ec36707493bee21285ca9df3010c1904ef7929a25144a585230a16355a77ac30f1cf13b9e72483fa9d6705d412f4eb18726114273cc4eb06c538f61c2843d0bd51c7e182871e9bcb0e6406b836d00451c7e06a83fa8e2700ec01f84028e1b03b4385c05708551c2618c8e908e03039c01146f7870a0e9475f86aa8de3164c71e46e788b23b9a293c4990a4d136e30584da8dbb117473c461983a2186236dc26b1b650576250815c836705240d9466383c2198a36bc1911bc906de0a581b682631174098416b829205aa10bc14d042d05be0a4816e82e705240b941b9829606e20dac14b036906f60a581bc86130bf4184430b85fa0c2a186c2fd06190e9e22c83a687fb0fac1fe43f987d60fe22fac45b0be904d622e8134825b1174096413388ba04ca2fbc45b0bed17ce22d85f28bf7116c2fd43ad88b20eb21d5c45907550e9622c83a4875311641d444438dae110a31dc6d70c751b3e38686ce8c371c3430d46998e1a1a6232cc70d0cb11abe38086ae8c731c0431c441d8e121072312c7130c491ab638986ac8ceb1c4c33a46cd8e3e1b32340c71f0d011a1e34386f68da71a1c373469f8d0e1a7a30bc70b0c2d1b4638586f088d71b7423546cf8db611aa221c6d308851b3636784428c4b1b44221441d8d9a1072002c6250009187e30f80049c53175c0828eb282e305240b84df581c604be22e812e8bf3116c2fc421f82aa087a6e1c0371c51125e0a5849680bf09ec02f46d982aa1b62578c1551b850c7617f831c86470bfc191458987e21622065c3f3019505960a78164830705440c1440787da101a201c3ed08050dd61818374863f0bfc18f432185fe0c8219bc301066d07260a981c8804b0094578422582aa0892111c155044508860aa822096ef05545bb42c985923ac2161c1410585299e0a98df48d6b0584108861307ca37747508461128a050c4a1807b078a0f84433806914ce251c194836701420e9c35a871f1de718d405d4ef1807e0e62777c03f00e93ba606f8ee89ddb148c775c50b18f13ba606a80f89dcf04b421f83a69dcb004c06d4ee386d20e6a770c06901e93b7e195842a9dbb162c2e54edb8b96133c1a44ed9846e08e465e46fd8b463912352c3e308c515762ae86fd0d493b5e38c86b18dae1ac276ac6c70e313b4e25484ec9c8b17747224ed188ba037c0974ecf8e3a03ea34ac7090d49190e32187090d1a0b8a324c64906861a543544ecd8bae116c15e859f0be90fee1f583fa9d973aec17446378d4a1c2431b4ec986520d1a763cebf0c691bf638486fc9d8b1734261842a8dab168c2e44623800a1b543114ec381be03e2760c06901f536b622e82c11b591b1e36b86c68c7b) (ReplayFast.packedGroup 6 0x110e22187189f5b11547254e8f81c63a3c6fa4a79865229e2728ce5107f93eae2ed86088cef0ff433b823c9f5337e43174fa7885e11542c886b90d8a1c547404fa58a2617aa6d9c6771b653e8e06080ee9dcb001c7724fa180823e7e2598e1a9f3b002400c80da9f37037c7478ed09f33010c1924a7980d629e27cbc45307f9130626184c1085507fe1de81ff07753e566c78d39045e33527c9c0e101f10fee18383fa8b0b16145bb4f918b062dda7bdc4551ef53e3e04281b49f1b06fc1504f8b81422fca33bc6c70ced3e2618b80d908053e1e03d8ac289cf139c1ad4f7b81c216447bd4f859cb619327c1c00900ed3e0672d85e89eff1a7c0024f7d80d202ea032c6df00ca0012715c4fd1c553dee1368e4a9ef31ad408282bf0bae193432786830e3a3dde07b80fb04520a227bac0d504da03e27b9cb77024d3dc601f83249edf0c0c2284dc78a7a371a7b6c06d01753dae2c88e809ed30b142a58606843312fc74b416d82ea05b412f821900453d9e2e685db0bb212fc252848a8cff19fc33e86531b5b1c8c6d64def8012380a30bc6171bdd3d9627585cc9ec7071c1504f61814204b235ac1050d69197634f865c8a7f151429f848a9ebf14cc2e98e770da217dc04c82ad02793c360718f0c9ebb175436648e181c623842cf841d0e45250e4a1812c9eb70ccc0558dda9eaf2e6411a8b789e5312c418e4f138c1a1b5277bc5dd0c113bb621283609db705d40d84ebd86560eea1a4c4d100da0d224a7c44d0735253619184ad0735029e05180a70045252e19486e69293182c4a3c5a30b9925162d186008b13086c2c444e589ca122a4a1c419074d249e15d81051be9219e299878387560ea420c843f02591b4673b8ebf0ba614cc2f9841707551b2e37086d10a690b5e16b81388d93037c0508ebd01f11ad615f8ed087f30fe4314ced50bc902a605483c50c52118a054c94d0c5202a4204840b0862250c35284631e0611944a283df129618344a3894f06ce14cc2e983a51d3e17ca054c6291bba1b244a4894d0c521e0c0548457128a118c35283dd12863d5c4a380cd01ae0ca453c8867020e3b6c7488943128e0ca431484650c1a17042d9894f0d963bb449340a98d9225243c186291e523d5c06c80cd08ca02a44a5894d0d6a25142918f130a1601dc02b8ef719311ad631486c912921194306894f0f06118c7948f5701ae03344a183dd128e0ca435a8e910b8216cc365892714f2219c776c0eb1cde04dc6ef86d900b60cdc265826294f3037c05080f70d6f1c7435b46cb88b6038479a826d0b3e18fc53c86ca8d6b253431486c912921194306894f0ba61e0c2318f291eae03344a1830507fe1ad477688669eaf18a40908129021a0aaa794c6290d922524232846301521e0c4a5894d0d4a25142918f130a160d441aa8c990806033477bc60d0b66253c6ef85d301ba179407b83158c561c6a054c7830d9225244a686290b160c544a184051d22033406c830508c61194306894f0ba61ad443380a91ddb041c76d40a98c523c4c1f4807701d202a409b4edb860a18a41ee8125128e0aac1948e6f0686249c354862b1e691ad635a80df1dee03dc493864504f6169c3538eda8f071b244a4806b12860c5403589431296253431486a5128a148c2858c9912962534314806b12861a944a2850b0a46119403186b51e9e13ac2e08eed01e609b4605892701b205d470d81b0862b1b244a4894b07da253431486b50b1610147488401019a03641828315128a148c02f8e1b08ae142c4938c4901c209b411780f9190a31b4320811d05560a4c356845106ca0e12364c94d0c5211543648f2901aa16443c180e101be249c4338e6f020e0aac0924f298c5201ac4a18f0387ce118a1a3c32901420d1c35b47839e060ff2364c783129a18a4232860d129e174c7ab8867020e035435c86c10d9239dc31580f71e52106c09c82ad0be93d660758136868f1a541a34f578f06253406f8f4d81aa3c0c35c4783929a18a403589430d4a148c03183f50c52118c1ef894708ca252c35289450a1629fc35a860d09d6253c2998c970f06219c08384ff0a9a11b4196835f064a010c09047838c5202840fb8bd28d7311547a64629929a3d5c4a1843100d61e0c31483c50d7225241f08143128e219c19480a101be1adc34a871d068603dc7a8c305019a100a79bc41901f51ae622a87830d6a13a41f58f57128610c47a88629078a0f840a18f37128e219c2cc84590652028406f86b89eaf1e0c1f386289eab169c2e64f53807e01da7a8c6290af21e0a7a7c595062a3a427a6c0d50b220ff27a1c4eb09ca0c8279bc6b51e8617340708f369e1b04147864f4b80a201da373c0a10dcd1e0e0a187829e8b0b6449bc5dd0c051e0e3c1894d0c52117c4a58867126e251c1ee89450a46142c7a24f1b821a177478d4f45928a250c218806b156a2d147a289490e2601dc19980530856169c2d18927129e174c77b4f4587ea0c1c7968da2926f037c3c18943086201ac4a6862908be0f1419480a10d6e3d1434a871d068e237c07d478382861ad4275862907be251c1f18945129a115c4a5850b0a46117c43380df01423d142e685c71e8609ec4a483ed0b26165449b810d0f053d262ee8f46926f249c49b82ab0442085469a4f478c061804156852902660ea43c2c6bb0ca11e0e493894710ce))) (q (q (ReplayFast.packedGroup 6 0x14e43088600881f0d9c05083cb208e04b420790c98c4a1932863c3050b163a42862c0d50f25430e2d782d50c0d43062e985d5138540d61b39034a17f115c28982e30ebe42f63458441049942ee050812d0f0a3f0285cc44d024d42de0858450a16b113c09350b38e024272858ccbd1a5208b4611509188da4242682c48509020c0c68250af83b2148a856c31f008604a257ecafd017542ae0208e20a15312ac29050a78a1e157a33fc0950171092e33f82c1049541f6020907ca14b11bc23885e2a147031411250a186660fa2788c4051e22100a84fc3550e260c8284ec32f1bbd0e3e27e81c887130e24219838e8b5316a438b509ba12a12b422885e10a393c161a98f04a13312d46d55097821a17741505095895a13ec28e50938a16412a848c4770a39423e02080daa11b144c4b945818b02178a845c05100e9302e63c8c0b01e62b9a844c1df0a45421e0ba80e784be09940738224a10b05f4132508381be3d82840c5af0c0d41fe238847f0a393d7622e8f5ca0fb12bc70d4e8f85823a3a83dc4b31c4136b63278daca0f30ccc1e150778156008a83aca350d6a2732839c06b132d0ee61dc8e88a0e3144c04a838aa0df1ecc3da8022a0db12b47cc4fab9fc63eac28e4de18bba3784150506b8a26179a834c10d20cf0aa409250658dfe1a3a831c0df1c51400e15a82b113053eb68018fad112d41861708eb50bcd3ed622b853b1f6939761ef8e5ca0bf31f422f8d5ea0bb37c4099505b98ea117c6a650598d9e1bca823c367014204b43c283a698e7411c63950579d6a0ba282ac2b90ebe11047344e8f81c203e4747863f088239dc7395053820a0ac43af504ba09631e2826d04d1909414606b80d90045413e28585e6a09b362c22f8d76a097356c22f8d56a093143c28989e8a08f350422f8d4aa08b1ac43815043859e17747c6c10d05523e32820c10b024940fe6b18d1b050234d281ec30107de10aa7d7c01907e63eba81dc50f0ab540e60858371011d3eb61588faca06f129c192503587d6114c3124f5d820a3d72819c7310e66008a818c7570eb2008a816c2cd1f8d3ff61ef84629fa3142c289887087f7114c1fd4fad855e0acc4434f4d8b223eb276ec4571f6939462178f4c994b038c76e452189fa14825c2c2b71ff9092611b8248850f12c4143481d8ba639d2361c03d17090b5e07582d68d7310bc35c415d828e0572342c5330d8617da302c2890d0a1a0c3298721205916b61e083bf06663f422d4c6ff0abd0ee62d685a91d2e14e4302408981120ee237bc3670ded1e566a28d89046a333a3c3c7870f2a207428788428f27164472847878f0e142c28987928f0f206c28687869683396c5814af396822bcc0c88197194934162f18450984f0bfc181839c982f303c6138227182d33860d0816496832d04682818919c140be6858d168b6f0fbc18085b7085540b6082902b857e17d4814c41b025d139e17f830109cd14860ec8520a04f085463547f38fda0c1c3f950258c162512314cfe30a3a13e430043fd88aa18a41fe4f1587ae3c527b3c175058e0992143c3ff06450a1614384410509139626f84e48bdf18342d18f130c0e3d9c30145e78bce10d42f750238a1a156a810c6550e5217da80fc17504c540760aa815305451b5e0a486d6a037015403a501982a60724240802282d738640b55017820a3b4280ac2b31119404e44f8307113140467fc88a4a01f0afc4bb500d8cd612f4805c04f0c3a05ca30cc4990c31402602a8182a00f13cc0dc500589e214526dcc3a31b713c362cf8f0ca0070ae415b82b310ed400615f89089fff0acc4304ffd85820af44444ffb809a3faa7fcc2bb13853fde1218e109feb02140dc4ff3809a05c27f8c4f503713fbe0278fea9fdb0ae447d4feb897a05ba7f4c54f1fc53f9e28c848a9fcb37b470f84969a57013c25d816e996f135c612c6d30cc92cce59981b8849308cc66942478492106c1234c1f80562bba60ac03115dd0b2605682c884b7096c6128cbf045a34aa12dc25b183e08cc65b425b844e08a460a40c7818e096c1114fe389ee14727f0cc3719b608cc6ab4fdb80a63f6a7efc357094e00fc1914fdd894612ac2e34c55807e129c1ab8320988f2b9462a8189188d3f6e01d80789ac332d468481cd172134b66108cd49a17332c0e68ba29837342c60d8b89039e2dca60dc1d11835342e5d38ccf039a346a65dc1d11aed32e66b18d1303a22e7a659cd6105023462654c3dd08c130865d681cd1a41306e0e98cac970b06846fe4b6f970a2dbc0e781cd17252dbe65c81d116dd2e166858ca903a62e12607cc1b184232ec11b8c0e984308d41198c20983734b460d823919653f662578162828305047e64fd78c0a181c2d68e969eff3dfc1854fd5808201142014fc9821a0492361c43d074903a60728fc91b5e041c09d80d901d21b0a7e9c17909993f461b880229f9f03640944fcd820e049209ecdd102490446072813d027603a40884fcb9d4a181a7e4c1070241150630185410c093f1e089813a9f8b12545778e1902dd30266358c09045a310a072c0e51b5d3f0e08381229f830d9c1d44fad81aa3eb27dfc1bf05353ef629985f89e3303a478c4fbb80d603d27dcc6a106853a9e22c8ea69f6f142c2f54fb58a1617542f54fb3822602b409d4fb180c60d727bdc0d51ef53ebe084837508a1) (ReplayFast.packedGroup 6 0x41c2886c46d2219479e2188e9ca3cb169c2154db1a3ca36c46ba85511aed47966bc8d810aae361a6e0c069085e370480b4d498326063464f4c239a92308a76cced9045608d465a4ed9997a08bc6944d499db235228f1c1a31c1947861e89094a3bf159c81251dd8052124419f83f7061644d689a84d89fe700ac7f98e1915dd46a60cf91a8a3b7077436151d9807606ac84551d7851e08928eac49b03a630528e9c53307a2174c8e8cf150df2473e75f8e771dfa105c2f951cd8a26142c4b646058bae041415f8604a3970f8478e51c98b4639163068e44a38f3c8424551c587ba44f28e1c1431cdd470630991bf828611928dec0df09c1409626d85d9204946ee16a85ee9e4f102c79351b981d6462a8dbcd8b19aa46d60e78d208183030406d51b38572459472951b18e263c428d7c4a30b9d38b671681b2a35b168c303490f80d2243a8d5cc7d0502317a8d4c1dd02c53e4e1e183e89a6f34dc6098cd3046232d269bcd37183a08bc6194d37847208b469b400382de000c0dc4e9d84de3e4a634c4311d39301e603821f18d142b61bb83f5060e42b45704f019e020fea8d3c0d51e021ae27c0c4371f01092e2cf824aa34b335461a822d1a71468e299918ea343217c42e850b10ad38de71b8404a1ff053c87f8e208443160c110519f89261b5c8cec3090d3219828cdc1ab00e946660a289f4a32f34dc66982271a9146560838f6ea327169c8c8c27b1ecd463e75f8e770bf536ee15c85d30bee36ec768518d84ea3d32897c4fd09f20a82795c4030b2d3a7e01e8166982330441188cc28277041c09d4a399d7e37a489745fb87560ea420b8f2a875b0eb42fa87230e4e1074329843b02690eb62208439147204d2098c1330262106420d843f08820eb474f85faa317050c6d746018bba18028c4c027091e0e0c8c3c33f06114616754881c9ed30abc1714c9185723242307c60f0b463da28c1c4e309ba3a5a8c0d181057e0ac4505518193760ae44f05133938614cc4df50959d7e37a48994783814237a475f8f09055a181c2948782a00716543844fad84ea2cfa2d5d0031f59022622680888b1316ac2c44395872a42521fdc42d07f53dce6f38f7282db0b1c0b6413d9f9e04f2470c45b11c1252e1e7894a8a4f052c2935111a2220e628bfc06b1eed45f62ea85ec9f630c3c7c48af91dea033406b8e391f6203da8bdc4170bf545e62c18596a2ef09dc760517599363a028b9c437160540ae0828e771bd2175c815517181be39426cbc2b90a6645926c9cd971b2a15446c9514981c6452235fc0a10d7e0ea28b7c27305d145b61728f090d1145ae196835aa2d309d4136898e9f0311047c0868aa2cf13a42e651659bd239dc2fb85f9088240a28b1c58322c312cc2cb515f8ba639ae1358e6aa2bb09ec2e5515b8b2243da8acc4d11685243e035890ea28f0ffc8a351578956165a87cc47309020c0c87c4c9b993603ea8aac5290749454e1f983f1044545462fc84170d09453e31f80faa29b373c0fb83daa2970a8422881e903d6107c1e1514580d245128a4c59f1b79451e791839ca28b09c407d4f099d7e37a4050813302621064784514381be04ca8a0c0b1166144fe289838a811f0db40474f6f87de3dba89ec369077d43b608690ec928714342f5443d9d7e37a4220843d1285219e0508866a27706fc0f15077814a41da89cc44d073901862128060a26f135c18491358d321b8a899c0a10f053bc6286855e95e33bc4093401980322bc21edc36907b63af2898c06b146532262458dd5191144be0508942a17342e41cc512d966e33640c48cfca2570cc42155129899e156278fc1151e3e008a893c1050f7d449638e8ec2a24712b4192501d821a40727fcd00f1ff22642890c1cf18bd101e6fe851701b2101a143c043050d447e34386649fdb0ac47f6511d808237f2801c2b92005446e15882b9139d44662c58404a22f05540a9829aa22b010483d43c786520f1c1a15113895a12ac74846bf8d7e19540965111895a147a887c50d18f1443623b851e9de311347788dd0a217113409251098906147a862c6c70d7106ee22a90c480b7016c0dd51078ae2148a882ce1f037925364a68398a2070ad4071875ea20337ac05d50ff88e6008a846c50b211943f6832855ea1f73ae417450f985fe147c1ce40478636011a87bc50d0bcd3f561c290c70bc9192e18b80478e263f54023412f8c9604ba859c30f15f23bd48594e7d8baa39f287ac3dd08c542ce7c490b320a143ce06f8f4ca1e303347614e3d88ae38f2525d0e11495403e160900e874f0d9c1d350ef8552048a282c50508a11e1605083670f0943b615481269def16bc1658ef6a1d70b1c7c64fa588ae3e92874c4571d01439e1b380a1074d436e1eb809521b6433a872c105056237c66f88130a1c70f7c23046b38d261aca3c2c1330f0a0e9a6f0c5af05aa3a22282c5dd1bc20a841bac50506e94386050836708ae117408282b10baa04c4207864d0826189286fc0a10171383e6e68e5d0132383a1d3c3cb074d371e15a90be94f729ec22846118c220b3c6e350dd86560f7c1ae4e39860238e286dc0b90c7a1aca5eacbff08be2f5286cc6c11f2d435e04a8bc4a1ab14a41dd50d38b5e0b5430450d18c7202ea744c6111d11433e1eb80950a1e0e2a866c2030151432e30883e108c1103e22e840e8a73)) (q (ReplayFast.packedGroup 6 0x11947fe892b0152153c291850b04223a0c4ae8daf04de038415b82b50f321e5c43a80e9169d36be49691d31269257623183c504f609d4825492b92ba18344b080a912c6174c29991b310d63aa415682b71b5e03ac4954ea99d5217da6f2ce19183d259e72a8f030d4a02a44af8ffd12ce3794438884d1ee1379605480df01423a0c4b889730ba60ae48fe8133082e37927b8c7b31d0625c48af897285a703ac2d382d2979709d45e54ee984ea3ba246ec43111b93d5e2188a789e030ca48fe46b781420f3c19480df0d6e31a2779c43100d60d1a73fc4b11ee12efe7ab8bbe853b0a741524e498cf236d2234c02d08d138be00b802101de40f26d9c59101aa1ae41368db2996f09bc649c64318d1319e2d191830b99318e13a91a698c3352457b42198b4646b410c860298bb24fc59f887298a7112409242c585aa0b1413e4c4b8076036a61fce4907f530360708c68979703547804b6b81c245125b3c0a1212a3bca203cdf7080d2d961578e7e910710bc441467b842a19ea57ec06b15fa31a25a7cf4d12dd1b8e63489588acb13dc2b28f2289a730342698b4e82d312ec0c7816889a7134c37181d116b62d9226bc4b909ae324c37044d3981a2d3c26986e303a22d9c5acc1cb23c52d3e37181d116ad134e61f86e303a23034269833f16ae476c55b44d38dc630fc5e58c4b0932074428381cb18ba37f48ed8b6d00822adc5a780370d2e1a7432f86e50dae2d640f88b6b0aa212e42694c518322314a625c6e303a230345ab4c3d832231425e5c6e303a230345e5802d16ae07440d08ab697972f2c25d86e303a230f46068bcb097612e46254bcb98c21b8c0e88bcb187b06645ac4bcb981a318c6308bcb03de30f2631c18518c61b8c0e88c0d1bda2d640cc8b56989730f40f88c4a98c7126433091210cc931860c28c510dc607446068ab703422d5a62dc6e509b1314625d833f005a12648cf86d70a1e32da61fc5071ec930160e58dfc806f00dc7174b5b83961402371cc0d187e072c371850118c11b8e2838c0d187e481c602819f15b20c1462e8c6720e21b8c5ad4c05981a30fc0e58c0523c6318a602cc0d187e072c88e920715b2303461f81cb1bf631846028b5b23121a5c32f8dfd001637dc0b18c6708e241c41188c5b044608fc1278c51009a12ec0c88170a0e341c46025209839600f46fe5207981a30fc8b6c1cb0d8544d60298074a17f12ec0b4c04f02d130360e781d316b506760ce8c0c98bb072c6fb8fa11f3e00f489a90bf033e302c0e88c5ca26b2d3c55b819f01e62d7a890c6990da60c2428784d69ecb3d945b050f1a2423212383c56f0e0d43be25d8168a17f2b9c0e88ad899c300f46704dab884a171a62fcc5f039a310a371c1cb1b56123425786e298bb31740798c04a0bf072c83e8128984b309426c4c938cbe1b5a371c1cb23c6009c0208dfd030a066485f81d1192a324c82f8c57097613643718699012a0c2285fcc6518c631846289189067e12ec89a5071846e3172833c19f0b9d417e64a833f19253d9664281d118bd395e19c80769b7b417c6b341bb885e06ea441c2b1020a220a209c2b922c9104620984111b7917ee32a87290ca21aec05085330bf51056390864d0bae105472b4eff8b4e09ec7b2465d89420c2c32e815c9d730ae48b28e649367102c07d406580ce01924d8c71f024126ae15c902b1ca5269e19483cf0755267e1b39070932b168c30590250b8d24de30685a3126d263614b8efe92ff171c2e484e504f924c675c80f48c930c1432448ef89d60d82324c64901e9220e13a87b581aa3e6a3d9c9b10f6609a44d38e55131a050c3da88830b32168c06f905513651ed63d9920911de09a44d3920712fe050c44180df1e9a26ac72289b3132a080c49847b3934e481c4bf8e55131a1ecc3da82750286220c06f8f4d1356419c498899513660b3c2f74995934e050c44180df1caa2634174868d0e3a31a44ca868b1cb61ecc2e990551f4a102c4cf83e31f61419e904820311dd1e4e13a80fa885b11542168792934f481c4bf810d20ce269a798c46309d60fa24d3d20b217e481c4bf8e55131a1ecc3da89a7055a462c06e80e9231a26aa4d3c5d312620b94345868f1cb618e47d2899f21ea1a944d38995079e40b404c8f30a17f39544c68883217e3a0c23189b3078a0f7415c916d134d42fe441899f1caa263474189b30572481c4bf80df04ea324485f90550d1a24c4205871d21e243ba904ce55131a09e403482e90d1a1c7407a80cd030a481c4bf8e5521da08426e0c0df04f23702903d2071106050c904920b9d0626ca904ce55131a481c441869184ea050c08385d505660b8c734868d0836102c38e8e5f01f118ee31d8690a40f39547d6898ca40b129c2e3520388da12fc2cb85c682830a9c0a05201812a2da28ffd10b0739461e0aa815104bd11a62499186800712f427a80028367197c7058ded08d206ca896c1ad09d9055e0ab8ca1032244b20abc157032e44b20b4c16902dd47f615c80df0f092af60168abca3f7128c28e51f985b202b4304844b089e0f0c213813ea3ef454c5bb858708a11bbe53384fd0dde07228fac2ad1d112cce27991d501062cca8f9c4f31c5947c601891ef89e6020c04b91ed9c2e06e28f5c3f1044944fe0f983c285af041c16b4ed7a0d6025476b913ea1df043487751e988ae) (ReplayFast.packedGroup 6 0x16dc23280af023e02845f2482f81be09d464890550d1a102c89248218ba606ea2fdc3d10bf51ee604a8bba8f43050c3d082610f72208474187e5105e212c13780e119861744174868b0d1a396c38e8c69101e1a9440f84571f6d20863dc87cf237d1ee62f891670e96120423d88210a9e15349078bcb0f71483e007801723a6483c35280770a662ba40358bcb0f4d483e3d68bcb84de2f2a410c5f105ba377490747a19caa47048b382610e961f043d087f707a2050c3fd88210ba217743ff920b0a661c9437f902320d202a2908c50b10951abe35787171f49483e3d988471086457c3fb520d84ea03d2905c5330b3e17ca764c4d11d9137c61588105014237c2903c5d7056614cc75444438baa11641b38442a2f7339c5e281cd1a4d454604c8136a10701b401a503388063e847484f6f820a037c823476f80d601a43b74f458142175c1e883aa982f10c48bf4c11820a420a607cc17181e08ac1178c109c2f0c0c1f7811d08a119562cb85ce8c4b07d4301426184c2195472a827f0c4a1cea32ac2610e96195472a87fb0e5304142ea8457081f037c2074655820a04ac130874b001e007400b80a1015e1ca48ca8e550fee1fec06f83d10baa3d841d587ff0c1a371403b86548e5339543f646558fd201ac56743ab8caa1ca432886bb0a660afc8bd83aa9253385c80347cf8c1a184c423462587de041c8df860d1a09139e1598c2688230f9c27342618f9e3dbc7a291510baa39ac81983ef1ede09fc3e7874b1a0a03fc7a291510baa1164007801704c20d9c22b892908221d54309893f1bba1cac03a811b082b01a4594441185661054208862484c30fbc7b7827f0f9e1d2c6828f4522a20bfc240847b1f4e3eb43a38751232a100c2a68755023204741305033801e008400e80171c5e40cc2cc9062a32b184c1f251519f5a1d727a2c4850f9e09fc2408f449edf1f3c13f8481090a3eb43ac8f458bc64652169c27b05a5309e2eb85330bed20be8b387bc8f9f3eb42d187b10f9e38bc17f800f003a005c306903d08c23a0c06e80af078a09d48c687510806047c5d68c7317e609ec89a882b81622ca23f8c2d50a5242023e7c7b11f5a1d623d8c60d237d1d2e3d8882f0c1a168c7a287cf1caa1fc48df874a904304347b747b18f6220aa3a5cfad0e9520562d3903c8f63174c3d881bb10411ec62e982ff1d22162c3d885e90bce115c2838c2710291ec672a87f10e1e1c6c73b8693103a1ec42d3915119221d2a7a2cad31e8a38ba8c4c10d05b5330e0898f6e982f303c60b8229045a330a74fc1a91d3d43c68788c42a2cf169c8a8c0eb20792e1e0ba821096e32dc45c381cf1739451615889ea9de7037c77946878d0e19ba890c4ef1d2541c630685c69ee307546704f1f834a41ea73dc533239d1c8e76687230cfa0af42cf88729c8b038465b4e3ba0ca156a62ec2751925315e32180fa97970adc7f28e648dc7037c751826f0dc525d61b08363062638e24b8c1f5238925a6386871300e925860358bca92b3407478f493f8b4e09ec7ac49378b4e13a413d85cc926704340939051038a029481c487381c2085473d46e38c7e31a21a3cc571caa050c054887301be1b8c4b8861307ca3a8478e896112b20f141f0843100d625a435b83471e0209a4267894912e91b8e62b8e55015241c40a188731266058413c8c5d126e391417386e312e924ce62b8e55015241c40a1887301be38ec134827b20a624cc49f82b51c8a3dc44ba507198ae050c4398e550152169c2d1893312ea36be15b8ea31b5d38ee62b8e550152050c43990710b9a183471d50719caa02a4275895900d641c413a81af163141c662b84eb12b20f64035845f035e00d27acc61322cd1b8e371868892bb0f444ae4de59bca3fea62bce5501520b7462b8e8310e638ee4ba8e3b0dc6394a62bcddd12e23a0c4ba8c571c7724dc159893e98af153c0a1884d237e24cc741897518ae36be3448e3a98af18544b88e771fca25a437188730286315a371c0a90dc609d43214c57815a40b47ac8c568dc702a413a80df1b5e1b8a7f2ce771d7e14cc1e89150926f0ab449b89751fca185405482b9056e21cc8e189329fcb0ab449b897508ca46fc43982b9028a02a27b8ce550152037c3218c6912b236bc7324f318c263a826d7cde922ca04cc2948099014237344b44c57927e3b344994953884e23ba495ce55015124a61e4850b0ba63cfc29991cf0e1d110e2218edc826314cc2fd80a1026114ae495852b1bba255a295c92b1caa02a42958951125221a4741895b08c60f141ee895d12a524a67418e55015224ac295895112b6118c4ac83c507ba254c2998daf127239bc62b826f125136be2e982b31d51315e737902d1252026415b918f1cc914ae49589590a16153c1bb85231caa02a410881851d06256c6d788690572323c0f981f503ce07b45e98c9718ca315c297852b1c5936be2e9884d1cd624a24b3c0ad205924ae4b38e5512552d3e0fb81f50275257606f80a1057217ec099492b8a9e1a942918ffd08ca24ac4ae8b4f0a16323c10881f503ce07b40f981851e62325c6328c5717a6325425c8fe4969f02a423183c512d22d3c499884d10e6037c05081331d0617ec4ba4b4f84de0b9c3448e771d0625d4299859f0bf1257623280a912ba2d3c3068974969f0adc15c8933109a21ca4aec2ad0d4a)))) (q (q (q (ReplayFast.packedGroup 6 0xa423542c985920adc15c891713390b262e98e67133a0b244e989ab122f39c445a42c99eae0b2451b8533147e174c733899d04ea0b94734868d0836102c49f871d1d82245a164cf570a52174c733899d059222d406f8c9104ea1a246498de91436450c04c8dcc9e6f174c6ee84631e6e28dc7fe8a1b1ebe399c4ce884d116a037c62e4f5f85660adc15c89d3133a0b2445a4f578ba63aa279bc3a11e6e0fa2733ce7504de399a767c2e51cd21a3420d840b1d9d3cde23186a5078a0f9c51f895d179622d44ce8e6f01d6274c7af82b31ca51abe35787509ce735fc66681d3174909362e98e73049a1c82795c5330ba6115c2858367239e1aac3878fd49e530afc6134ec9886201bc764408d811a114278fc155029e34da76cc18b19d53ade5a88c3103a23062688cb2919aa065c6c24cc1975a362c0e88d20995709d413688e696e332ac6888b71039a33026b2c30106060eec130445988b240d2088c4d318f1029e053811098cb134c6324d3d8b4e0992697c10d0541215603588549a471be42ad4a638536298c1504cd79236248c2858924995f010485184711c4130a669e8cc7195e08d41198d65093e30a2657cd3d198e089c6974b8b8b46180a5baccd7171632bc0e88b749717074c0e78b8a99af2ecc66b81cd1a4532ae5b881d103a632aa74dc42109fe1c4274ace911df21012715c4310d2a1c7479b83429c3f15448024dfd893200cc1844df5814222626f7c495032e2bba6bcc1cd150534ce0418189039a219a694c4d316d231940e68c489a0b174c6524cc584a610aa661c4a9034613b2659cb1b16020a0458347618bb2176c3b08fca98d714343d94c338492428c4cf4c23a35631aa601cd671a720a046904a87a22a2a1a539ca7315ed3006889851c97ab12942ca85c68ac709b42b14a9395263ada252c4a7094a3a42365c48f09e21b2c26a4aa78b463c4c549c4a50b9929ce5398cf4952310bc33b4a8f8b2a1012546ccb31a652a2e15882b513012a1e28b84b31e552a06888852294ef1a043444a73832e327a52fc3f323d516a628585a91db91b868148f168ac70854694437f86fe2a9c556437f86fa0dfa26cc5631fc5069e01e81a500e9059e0d3816682e329dc540817103ba2a320b8ca77150205c46fb8bd514be29dc54081711f4229cc0cf80f3151505c65ea8a7715022a4c6008c03030a06640cf81a3150e2a2c548849121322a4425d8a5f009a2a3c19f84d90dc2197c1368170980729dc88e8a80980329dc540844918022a2c6018a91095246a40934c0394e629dc5408c011516067c6fd8a8f07ee107c5ea84cf06be297c1f6890e98032f5452f80f314e52fee25985ca97ab29dc54086c314ee2a045ea844903ba049a5eac03d07da0fcc06d4b19867201ea584c1f507852a5625c84d894ef2a5411c8a76805b0cfc0164a9595262c2454585c115292c261198a7794ee2a324a6c44507da253253bca73023e29da4a6c94d063d2b3e25e8fef1553447c29b43fd885e0ff2553c383154d0dfe1bf8aa8957b0fb422843b7883e0edc2284a7985ce2c242fb42499846092460982351865267e76c919687ab0f544fa486789ea3fec70f81b8907b0c747949204903b01ac5a2402d805a467a3a8c4570ea1104621884108cbb00e432e47c1803a1f02293c1d10a4d1e9e25087a683b7076c71548158b4641c2405c1e1220d1ffe0318abc806f127401b4089888a02221bac03d1e3d023604683748303461c0c047f387a2219a3f2c3cb208d1f3e1eb903a8f8f0f5c853424b81c6092a3e0c01b1bdd149e27985268f7b11547b547ad8572403a3d3c03906191e862d284df0b9916260bf82648523177c2c440c98522032436c477596320624662413988a2108c09c447f88fe11bc2cb476b82c637f4237800903911d7624d8c1e8ea30f2c4cf474b86720cda39bce9b08523a522dbc54b23f110461e78a7887df0fbc68242618b6e1e8413087370e96120420891c908f615343ae87590eaa14cc1e891d30e8e43e415490691b1a117c6bc441188221d0c8ca87470c260bfc007801708ca01dc0358b35060e1d44201811f165116de2db876b0eea39548e487fe8eeb17c42db87a10e96120400e847b002e39543ba86130fee153429980af01420f445ea47759caa11841e287a70e9616dc05080170f42007405782ff0eea465420887e90fe62fea3d3c5b70f421d2c17f801d002e100c06680af01421dd42088f570fd11dd62f8874b090211ec3fb854d0a66300a3b5c5b704c239543e045b784c21d2c2db87a70eea1f943b58de10fb91dae30685a701420f443c18635017601a4035876b1dfe1f1a3bac7a70b6e1e843a58481003a11cc00b87750a9e472405780a107a2212c3d6881f0a3a142c5fe8c0108be2f4a3d6c00f002e1eb41f1880f00ee01ac562845f159d1eb617f830307311dd63e78ad3108e104449f880f0eea09e435b47a7857216dc40a80dd0e9602840998de90f3b1a2464845b784c21d2c0078021003a005c2db879d0f4e41bc8e4895d0f7904c61e881308f4f1e9c30887bc8f4f46543d684111e021e9a2dbc7a104c216dc40587e10fca0ad41f7881d0e4e194c68280ff1be9202e2d18e2e8b6f47243a585b7109609bc5e586b71086104440545b78f42008400b915f01de38bc13787a10e960bfc00e80171ef620f42018e910b66) (ReplayFast.packedGroup 6 0x27dc4e087fb0b46118403580df202e0fa4594864f00f61c74634854b04d225142e685d90bb507ee6b390e300fa3fd4504407d8a1618a46c54019954228044ff89b90baa403415682bb130e16bc84086030a9627ec1e880a11afa2fcc1f4807d03f602bc00c8c02a01b037c0828d67202e193432786830e3a403460b89eea01b438c4fd8ff5814207cc5f94283828a0a0a7a1c4571e7d3a7644d850b114514be77f885c850714bc6c5852303963fd4141865d1acd0a0e6c590af1a42148c0e58a9f04063fd46b3828300f62ca4037c06f1c863a74159806910c13a76035888a80df390c7f6806f22350a0e8718461078a3a748068f431eba115c80a88c3112e0a0c2215015a3a60acc4474f5da02a22ea7a1c89b114a474c44e4e9d99ae46041b38e9d1eba3d0a74ecfed22de02840348e9c9ebb115c86085eb0e1e3d748f589c28a5f14bc32e8d6703ce3fd48a2cd2103a22eb232ed1f32342451450a452f8cba14ba7a1d00b142d19768e6850f0a1a1974524452f8a5e3fd46b3921304063d0a909c3470a16335c4354f4380f62ca47a1920f0a1601ac457520f80d6229a7a1ccd70a16402c7a18a1699af483c50182b113b114be871852f19ae359c16d8ff503963bfc1084cd7a3e6460466b91a1142a27ac8708a5ca3e7228446682b31125468615c82bf137d335e9078a468cbb275c4d588b88a5f438c8f98211039619742978ff51ace335c806c89511460acc4674cd7a016285c4f68a5b1b82335a805c2bf057227027fac2db03ce07d40f981ed047e34846c68bf319f6403424b452f8422072c2858509028214bc44691a11166226c45d85d50a6609e41598a788a5f484c9078d6705b607d40f981ed1fea08fc6c68bf319f619ac297900aa427280c4ec8dc112353fd60f381f31a423fd45f9465d88c23e247a7865ca3e73bfc16d8d67040616ac8e680a88cbb084471081cb19aa19746c285511b1a07dc0f881eb17e633ec69084bb031647ca32ec3f506720d4c1ac8e911ae62ca42e1865d0326352a907c2b9057e26e20a2c1451915432608290c8a40b123c87751f98a1a144c523501391960f444604f299d220e5c231466788e2199a281c5030bc51c86809889a88b3175c22c87211e5147ae4df89bb22660f248e74fb7972a32f40e68d0c988732147db8c4297272e5465e81d31a892dee8898fd48b63363c7188d388b1316c42c44b6d8a1e2f125aecb7b045e2e4a5abcb5716da34a4117828f16b934d666782271a6947368e6850d0a1e28028e6ca130a2627fa68eccd11752073468e51c78a262f128a4c2c12291129674a84a50b9529062998a40a357078436d4f3d8bf614cc7b087f308361aec3928f3c9c8701ac03488fc967b01a44844025804a390c59e5133a26626ea8d4c3d114150be617c8d669e570f247954e9f9d3e2ca28cfc5070db5465e04c902c9fe7117c01a4e1f83123fca2d6cd650b5937be2478e1e9667073c5994db98aaa36e2015c02b1bdd37f61c18dfc952710a45494aa78c1a2a9a3e0c0110f8119ee15d867a9daf115c76b50ad867242b21d6c45b07590eae2eb83aa89af064426b47b5885e1ed27b7c3cb1edd055e03181569b830ac46e04ef3879e3bca8b5cf43119d459e1d18ace822f045c1b68c88a25701a401a50338a0240ca16cc2d90a81449603583cf0179447e0ab80348ec31a2474243b5876a10aa235c301060611aa2a0c7610a814446187839ea20f431c8274f2f8522101474880430b4e09ec79785ca9e873eb44f64f2f89be3cbc7a1417b81da05ec131429d9baa0a742454f2f822a40a21a2c3d906523cbc1d280b10aa20d1287cc0df025d43468af87b2a14f0b6c2d58d66a1330ad44da4a37946e47341a3496987da25a2838c07b165116de2d185b6a0df0f6446a504780d201ac489893f133141162758e5d14a510066e283e3061e10042c985bf22d640a281ac06904f203ea27fcabf09fd40a61f69003201f37548e34f218b4a1c446ea8f20a00b3abc2f08dd50e2244aa75dce6905c6106c2058eba9fcf0fb4889857e9fc70ef41304ee1855e3b827eac4ef0a3d3f2e29491b29f83073c5e24fb783a62d82264c4c91bad348e1e885331fca348a7b5c3dd1e1d3d7e34582e89eaf117c5944f3783d234822c2c58508553b1e2c5805e833b128c0ce4e9da1a21a3a724c51b1fcd269e4d38ec71d811b6e1ee8ee28cef09bc87d8e9c8ce73a5c4a2440d842a1b6c33b8673081a102c72445db8bb613920bcc1791d2d3b261e68ec89dc309bc3218e9c9d8301ac1e780ba9ccf037c82a4e25856e39126a9d05b1aa52fee2eb8ea894ef106c6344a438f9e41148674a4187923f0251fcec900de38943544a37a39a143c52b46298b463f743144a1b84ee3b824fec44b089a0a7a4e9c5cf0b42165a4cec53316cd245e109860485130abc10a82e114ee0a2245ac44b07310be617c8c7c89c312a45fd446b87860982164c5a30c110b0e06688dc82830b2445a814302820b243d888b482830b2445a8a4308d627f41618141133a1c8c4e9446b94823cdc52142c9859239544fe42c98592290c306846b133a2b4c4e982b101be183456984e113a50b261648a4088d709bc07190532392274a014c0df0572174c648858d0b1e09d4344868b0d1a39a43af8de90826396c38e840b0b3a040408191431e7e326c76184f10096)) (q (ReplayFast.packedGroup 6 0x37bc37686310dd2197c04b86d719f5025e00c837703ca34845d68083004e025a001cd8d00320ddc6f786e91c16197c66a86271a42125c5f981ef19f6062c00146cd806238d2313c01906ee37bc3758df919aa079467d818b23aa2eb224dcd8b09363a7c5d6801906ee009c31381a303aa383224dcd8b00320ddc66a8bad0062126c313d1ef1a41159e49480968937362c24d8b29175a06bc0f48bf3016635f428ac35900f5126e66a849b1b1a2eb431381891bc906a61ac85670351096612c842a805f020c2798c350a2a00bc6ff4657895e077c67041b38366195c0ae46cb83d219be0588bf28c4f33ec301c0b103de2fca0d4c4bf03523b4a2edc18500f5149e0d7807a8a0b072c29141b7810602040db424f92a228742868a1e843b02dc6be41b79e6e2fca07ec3551ae500ae0c58d848033006410e802b01fa05162b9846081fb081c750807b1652153c086827f1b1603f40a28cfb03de07c40f28bf31b1a348404284f1037a19bc31381b71bf614120dbc54f19aa344424d81cf0aee1b3428a8d7d06f635ca0a2c18919aa447409340fd82c245142a781e503d207ac67d8bf31b1a12f42788fef159e19941d186d31afa15dc6c2848f09a900ae0158145042100ae0df8d210396043413f8aa1040a06dc0ef84ef175a049c66a8083036a19ac6fc802b165201ec07e805508c233ec1ac83551b0a35cc0c5815c805709fc0df8d2103962eb404181b50cd637e40ef8cd5005647ec6c241b79a42072c6c581b70cd619b46fc869b0c62093c19c81e3175a37f428b8d72849f072c03d8b290a4e33543ae8d110312064c67d8d4b0b8609f41278f948a4f072c70a8bad1ae6020c0138383012d0876105821c8a0b35cc2938bac843b0064104821d040602a429191cd1b1508760c2827f0de608742ed8eff1542043428285db1ace080c2918d8b030a13ac6c286031b1a07ac6eb829b08f23dca301c55109721ecc15b86ca8a0b1774282421da22e080c2918d8b0f0e043410e860323261e845498c4e8c0708fc0cf8603050733540e98bac843b080c2918d8b030a118410e819b035a067c0d58cfb1b0a3354594848f0dae013487786610aa219646c6802b03d646d210ed1171ace080c2918d8b0f0e04346a5821d17e60ec40f781f7229633ec6c685df0bc2090c27287b30aa2361210ecd4b222e043404c821d2296177c2f084e50b9a10941e181eb1ee60a6a10ec3a1222e0614225836f075e27f41508d8d03ca13c467d8acf0aa236140d184e519aa087414146f383e607d40f681e717e6363467d8d2109ea3fbc04291048d9b129c77c81268c0706ac0cf81ad03362ca466a8d8519f6125425d8e1e8b63115c29ac02916063ad46484415807a422a141c235044e16c200cc28300310c560e582108507050c6454019803210547508283047e0c54301853508c224fc1f0807b165201ac03490471216243447b9063082e47f229acea1127e14d2301cea10a7b24fc221c07b05762ca218acde105050aee034885485070c5485382bb05050c56750854f0be214f46c691ad062a110c1058534862b14f48d682ad21960c5430188771c8a222a301c2610a7a1b348128603129221f445382690dab038464946cd8e62391439f4603a04a26544a4858b04d20b8c345868d1cb61c7487488af181a221218ac53d0b46432c13088791136222439c8899114614d40708457132a3d642c582691d020c54634453580f6390c5944443855a07cc0f381ed05ca2fcc6908cfb0d12013c04284f5097a37a429a86f50de618743348173124e06f220ac20d00310aee16d8ff91acd0a0e45282db10f22e146b341fb83e233ea00cc145003101f676e8f851d190066141801903f601f43a988cb116e224c3aa85d505760ab415787b30a8216bc5ea81bb11890aee6b38461057609bc7b480e10d161a3472d871d21d231a42c588ad102a13ac1ac841510b901f63018443055a01f444a87590eae0abc4428541210207ac60184710b5e2f5485188c701aa30d2221c60300fa1d5c3ac8d670c52362c16a888503ea038465b8d8d128a110c45746038e8e1d1444688b90baa180c15682af10fa15042d78bd503760502301cd670e8a1d1c3148d8b05aa21f40fa80e1196e36344a288a7088715448c18d8483f707ec301844313d1180e30182ad05621f743ec80df0b4617bc2a0826917aa3d344f146038c0611841e2827501be0b8c344868d1e121c744ee8c6921c6272a301cd671cc60aea0fdc1fb00fa180c15682b115161f7c3f085af210246ec1eb854b04d2277c17487830d11180e6b391bd07ae037c17286891e12277c87189cd05aa32dc4c04443967e0ac41378d6705770b543d941fb83f60ab415882b512f242042a581f71f1627420fdcd67237a037c0f98bf30142274487182d5138a32dc4bc4019953e2a8c00c88a11d3a226c45188891b16115c1eb85d51dba35f438781fb01fe110c3668bad113a0de41ef8d73113212b4190806b007e2ca20fdc8a11d3a362c55084ef0afe47ec2558814803300640fd89bf1426037c08285d508ae11842078a0707be27d4218806b0576405c156854b23590aee326864f1cb61c742f480fb0b1609a436a41fb83f60ab415d89c1235a037c1eb81050a52152c85d8a0885770ab428582bb1b15176e51283e91af90aee2d18fdd1f5507ee0fd807d0ff2) (ReplayFast.packedGroup 6 0x2d45368baf058e0a344d08eaf1351012e8b580050096085a26ac4d5167e0acc2eb88b911820b8c29991cf0d11135644a89df0572365c732421784ea0ba411d8689167e0acc2eb8fe51cd2230420d8ffd042d012e002845f0236012c13a82e90d121a3c73b863904762cfc15985d709ce22e47348a7911820f5c20d8529006a324c03488af10be13ac707423b85d21a246f4889501be0ae44ae91b32286324c4ef85290132373483a404b87de09d417486891cee012c59f82b30bae139c7348a791182106c29483db042f324c457404b85d21a246f487df112a037c15c90551d4632c46498599130227948599074800b184c41f88411196037c3068a5d05723eb44f4810d05520d1c13a90f919620b8c82a84410202040c52b86890d161a34205859b0b3e167475d83ed1bd2104c33a871d01f603340699143080a2a3c025858b0b7e17047ea861f0c46001431086e5042e08ec0ad81590dbe13542788d5884ab0954662473791720b461eb850f0f71022608385dd05a21cdc09c8089027534960358bc29a2703547654d118e1e45ca670ca090d6e27da65dcde90132450a29dc53b1f492e3615c85d321f2324421b8b8d0d1532c615c827501aa43e42208eba99170d9c76b4c779ce22602630ce5b1f49317e22b814098a31adc4e74c359146418c4e04c2195b6314463b4c1f8286118a4d9c0df05720b94346871d136641525e1cae715ae074c55b4bbd819a2e3672d8e3696f301ac4894b4d97b202c45bc4b1f963e073c0e68bc28937126c5a680b717fd2df66928b8d03a632c258fcce503a22df224dc0b501622ef219ec48f0935096619e8b1e84af095c12c4bd797c207345eb4c15982a2ae260ec2331a812c7e6ba8b1f067e35a260acb01039a2bb25e7cd19039a33325cfc10723112b3e18083031fc52aa60088f82929b0d5c01f84ed129a3f6c2604aa380ae0f0a54fc00d003e036a0b8c1711af229a2549c4ab235d2a2e6668ba5039a3462539ccc71a2607345cf49d198be2d824cac6870a6d249e4938adc92a31a1c6dc4061885201824a4c06b15b924a668b8cbb1745249e5b080b1179d1c2e029870a921702cc5f2485595ba2d8405b8c808c4b168c312894490572c0459181d115711f866868d45039e32f23eec2351af51e1e3c38c6119d51e1e3c381891a9232f23c3caed030e2c32379c2db040119ee33d86f31a86061c666433d867a35ac1a08b1c867b0cec19e8b208dd31ba46bf46f58dea32d41148c128deb089c1198c1c8de71bcc33d466d8cda35da379c18f031632f234fc69f14e51bb65f78b4703a62f5a375c1d3173d1ba666681cf1a311a7e34f818b03222bb2365cbd7039e2f8234fcccd1642062467a467b99ea327c0ca8cea8cdf35dc66581d3174519b668b81cf1995195e0e78ce88c6703848c6463185fe100a263c479098e480a313c0df2319180e8c0889c826f3c6409b413f9e3204fa118c231172115a613d8f548acf1c0413145618b4e09f202cc0af00b2382225aca0d1ef6284a190c0e30cf50c2606f806b19350a0e08480da843b13c48b3405980b202ba0dbc26d0f6503f619c83e8805f12e425e8cf4804f0ce41904019897a2aa47fd4003804e00bc32b8b2900322eb410e801906ee000c013802f03be195c59491e31b0a07c40db8cfa805f000c013801906ee3354017818501fa2ca40f88cfb031636142b0833906ae35cc141803909420c24690869f0c662eb40fdc1cd0d9903f666a818903f500be66a8027000600641bb802f16520a0c6908bad00620734366862f1bf22bbc0ae84951ae636140d783570ac100be0178d7d016e2eb2017ccd5004e00641bb83971ae62eb425082831a4207343668fa9183d009e00c83771b16009c6c2848f175a180c2b481850ace2ca407e8d7d073e155c25a8dfb1ee242ac0e5802f1a4103f60018567165215a40c280191b162eb41bb81f703d62fcc690808103a2401c33686311c0200cc07e807a8ad3000c6c580271b0a2eb40f88cfb097607c467d81f717e607ac69084f303a238b22b3cbad0cde07dc00141b7805a35ca013cd8b000600642b484bf175a180c66181b7000607ac69081d1010600641bb80270acd180e00c8bad1b160ddc66a81d3050647c4690428383d6000a0dbcb2903520d5c1cf400380320ddc00181b70cae2ca41418d850c0633ec5d6802d1ae608761cb821c8c07000c0db86571652180c5d64283800606dc0ef91e2836f335414181b717e607a461041b799aa189c6c286cb19f6062c0a380031b1a00641bb804f1fde198434c8bad036e00c441580b31afa0e5c6b982fd0f4e186c1fa80bf01a2312c61a46cb99aa0a0c0f28c208c4f0a0c66a86271841135e25080390312013419e919d1fd50a0e66a84d71a42363427a801906ee0a0a26bccd509ae361424a8d8d03d22fcc0f28cfb03163fbc3308659182a2eb226bccd51b1a00641bb862709ad0a0e5d681b70505189e001856f19aa189c27e8e928c4f000c6c6801906ee072c0ec84d7975a34840db84f5050747b4366400380060a0c0e586c3012d0a0e0018d8b0506451224dc34109ad0a0e59486cb1759025e1418d8a800736346c5801906ee126c6c28def0dd21bac705869b0006025c59481a1007a189c690849721162fca313c1a11ee2075425984b51b1e35cc6e1911d1869025e6c6801906ee))) (q (q (ReplayFast.packedGroup 6 0x1544468824e8d5f0aa408680050c26174c357830905721d543a9887104ea0ba43458e5b1f4a1ccc45b43098ba60c243aa875310e206ec13a82e5118a39a4345841b1cb6324c7d288ad080222da184c5d323660b9429486890d161a346f48e771cb61c7478b86e10836102c21b81331e7e17a404c91c51b9a219c184895690cf3e94127827518d11abe130810d0ba6210415c8753117e21c40dd82750d5e231417488b708021a34456871d00d60f3c07a8035019a117c090484184c2174c4208753117e21c40dd82750d5e231473488b70802106c64988ac90831e7441fcde91cee3c5c370841b086e04cc0508827104614d2399c3dd0dbd1a460378613000a0aa4868915f014e1a447fe90f50a461cc415c887b10fa3f4439b4731a2be174c172886710811a468af82a9021a117c08f869105721ccc39888630dbe148c168887c8d23457c2e982e51d521a2434585291cee396c6b28f1708361a4421b8457025e21f439886de8d23250c71b85e90b2224ba053d15f014e0ae443f88630a660f4413a82e920ca408a053d15f0ba60b9475486890d1614cc6f48e5b10fe24b47688437128501be002806f107e029c738814321ea3ff434882b3230a0acc2e98fb51083264c405c2751cd2106c64946918d220ab4056813a8d2326d44bc8e451389029e73886910be2041c1f7814322be041c2e9897b0f3606ec13a853312fa29e409080d701b20ab405347d592f2474c4bd406f907e0b7403782aa8f9b0edc44791d3111901be002806f0f9a3ff487a87d513560acc2e9827505c639a4345868d0836102c72d871d01f63b7490747d58faa222c446806b0a16202c57347d58572174c13a90f91d761f4607f8e5e8f9b1f344d582b30ba609d41718e690d121a2c346841b1cee396c38e8c271dba22cc63486a511511f362e98275076e223c8e9853305d22234344868d0d4a39dc38e888b0f9729dc2f943b78ba60ae464890f90d121a2c21b8d971cb617a43e687cb005101be00285f10ba6046c08f806f0fa20acc4d581bb04ea0b8c73486890d161a3420d840b1cee396c38e80fb0bee3b742948c6900d20edc90788570b0313ac72e43b78db60f6c7b591c50a3222ac1db858108091f462e987d1037609d444882e9080a1a2c2c58e5b209e179c8cf888c80df117c2e9806f056626ac0dd827505c639a4344868b0d1a106c2058e771cb61c746138edd01f61d2445e88b300d63ec4454406f88be0b742f885d303761f44448888f07a2474c2998035111a3aa457c820300dd1f462e981bb05722e3487c87d10faa21024dac2e510cf142c3458e5b1e8520fe0028613107e012e8af804a907f0014309883f05ba17c432e85d310ce26ac0dd827505ca23147348ebb0d16106c0668e5b19261014456858b0d4a43a445b486785ba17c432e88930fae1f6c424c27501be1d7c420c4370a6920fe002861308be047c16e85f10cba174c17286890d161a3473b8e5b0e3a3c5c20d840b107e38dc21b8457025e22dc3a98fb118ba22b241fc83f13561ef4462483f91263ba44f147c787a23c223dcc2b705722212269c3d123450b4e391804a800b184c00282d30c76183413a814308c60f1415483471cde0ba4346868f0e3a18e43dc89b501c231a451a86a509a629223dcc6890286118c1e282a90cfe39bc8168099015a468c5138e25135119fe23183c5068e1a947fe91970d1e18e434491a30cfe28ea31dc2a90286183413a8a5d08c60f14174863b1cde1ecc1a38e2514621a9452284d3812a465c05c42d3800a134c306814308c60f1416983a714aa3ff487a8a35149201ac4058ae7156e09d41c1875985d21b9e715868c874f1b9c13783a68dcf050c174868d0d1e1c7431c86e70d4a28d4760875918d11b9e174868d0e3a1a2475f86810cf227b416e814308c60f1452486e7050a0e9e73889b4850b038415782151b6a091c142840b082e3cd45b583a71dfa026c43346e783960aaa169c1070286139c3108ffd0dce09bc13c8c770566175c17286890d1a39dc38e85f508360b4c72f88dc85a7244416989968dcf050c27386211ffa0ba4346868f0e3a18e437389cd00d631a405d875981ba4542373c2e90d1a1c743448e770566175c7668e690836102c07d8e7120e518864ef85d71cd639c44d444e79796139c34482e5055a0acc31044e79cee3f9427382ad0c4346e44c044d3800a184c4f4860d14ba085e2eb8e6b009739c43d940058c1a00140258217119e09d4154834705d21a3c37f86390d1a1c743448ebf1bd2037c6348a3509a6118c3528ffd078a292452a809521bd134e425884905520d1c086861308be134c52a86df1cba292426787c689a7037c1e886e7006a0c9c03488ef1249085e15483470c26085c23183c50c4209d4174868f0dfe134c46083dd1ffa148c45c88af0a1e1cde0358ae689a714cc81d855b1172134c35288af00d607ac5744621868e037c15c895d025e0b9421b843f0d161ab48678c5d0c420f747fe8a1e8c4328ec3528a26842f0aa41a3810d0c26117c10b87590eae09d417486890c421b7c29187368dbf0da477183990cce443454084ad201e13dc311c41f1e1d188680988c10a662f2c8c78885006a01a4058885f04f62e6210bc34701be0ae44ae812f05ca10dc21f84410d121a2c7358de90d5a450c86782170c3f09d44d942178162) (ReplayFast.packedGroup 6 0x27c241dc3d900d62c4241cc50d05ca04bc21b90bc8cef142c72d91070f5d18ce4588fad139d188e1b486db150213dc31184ee8a6327747848892845f02c45e94089948e22dc81589d480df397c20840058a62050c3068463020e01bc11782a9000a0f8c09080cd1ce209d417486890d1a19e438e80f500d6273c4cc82af10e6102c33b4005845e0aa4306808900de001431986b384ea0ba434586bd1cb61ae44f38edd028118ce11782a90c2614c40a180050c1a118c1e28107011201bc7f38e710c661704110827521261a5613a89a31c662762319c1431d221014182858f84ea163c28587af1ebd163e13a80cd05ba268c4ec8215180e0916101827c845f184c16e8531028600143068463078a022403782ab1cde163c1f1822f048a1644319883b21ed18ce3198934848b39bc51789af04ea03848cb8afc845f14c40a18613000a01bc044860d0b1e08bc122852b04ea01ac56d85c115d5091613a858c845f0fb408390031faa40cc0a190f504c20b741558e6f08c60f142c58e91080a0e448fb8abd052a0a348c58fc701ba0264117852b04ea2bf2117c50d16de2dd411780e903de328c12287ba8b1f050c16e82ab1cde148c2c7869510720ce47fe852b0d6621268ad883ba18a1c62359ca4f04ea1d4435982e89073142c41c85910d723b5482748398e6e28ba34ac1410c66268a2c7c52302860b741558463078a041c1f690330d2a0ce47fe858f0a551a560a182dd055639bc0838121019a1a5441d904f0e32191c41c850b240120ee08381430242033434a850b01ae40cc2c58e911d2a0c14238822316ba1ebc3208095107314ac49a87cb84ea30323d7c6ad1cb638f234ac9a3144210c433b464987da40cc2c7cd29011b0a54046458d85d23ad487b4531811201bc00286130c1a1924296c45f0236047c34083458c1a09d429682e90d121a2c346868f1bd23afc35e8e5b0d2a18e435c878b15f21014201858b060a179c283839b1dc60d943d788b111860d14892452d8c1a0aa436f806584c209d417486890d161a3c35e8e5b0c721ae403290f70f2e21d44b5896f0d6e10044ad40659bd2162c2c6858f080a20ec41c88c9149e037c1e880a123c23d8429685310176040408180648d031a0415487918f220f5c3c746818a4609d4174868b0d7a396c35c868112c625bc88c904e8d030b4487b911902811926044806f0d0243d4352860d000a184c13a864905d21a243468de91d7e1a5438e82750f5e22c4461806b08623b2456d8f3510c209ec44347af9f5a037c4f0894b139d192613a90f50d4a183423182a90c9221d429586b712d5192608682750a1a0ba4324868b0d1a0e5c35e8e5b0e3a048435c90f7019a162c07a8e9100d628ba340c60d000a118c1e2808900de1a043c8c2750f1e142c174868b0d5a1af472d86b9209e38f4863878a8f1f22ec7d689d88f1723247d689e68d031834044806f000a184c15485230d02258c29587898a161cda340c2a90a461434324c2a905ba09d463c8211033e17046248c99045e31b41478d28811302243c48107028601bc002861321ea1a943068463226228cc5298275078a469c218832915b6048452c85c1019a192474840898f1202240378613050b050c3068a4708c625cc13a83c5055227ac73887b301c23da4344868d0cf21a0475f871d050a31a45298ffd14651e26044806f0c2618343bcc8cd12e63eb415489ea81130b7400281cb055601bc30987790f6609ac3c4814301121a943068a3301c21a4687d8c6881130224423884501c246343488a588f13184c3bc87b305ba00140e582ab021a01bc3c4826b0c1a291c46680e11b8d1de616e800503960aac086806f0c26470c3bc87898dbe09843068845119a294c13a80df0d6e4634519840114b11b7e08683dd06d23b8c1cc8a8105fe120c36f47798c2601bc0e587790a460014289861303960b7404a8275173a1df613d82108ef3183452345b190e21e443c785b112bd1cc62e9827505d21a2c72d8fa5116e205c40c853585722122037c06f0552001430985350d5f050c2e9915f0d5e39bc3bc877d03760b34074892e8d5f050c357873104c2457c73785d3037609d4174868f0dfe1ccc3d7869113491cc673790f51ffa1cc41568fb28d5f39bc8684691859a03a229ac06f000a184c34886af01f30aa408685d301f20ae429a82610eaa1cb443681bb04ea474c299886f05d221ac20086890d1a21a473b871d0f951d5613085d3037609d4174868b0d1a1a3c72d871d0dfe43dc7d2858b0e661d2445e88b3080a10040668fbb11511cce29983d1204514d608682a901f20ae42e985350e5e1cb413a82e90d16396c3a7873310d51d3e2858f428a6b0aa408681bb04ea0ba4345868d1cb61c7487b8fa50b1614d41ee90f506d2047c1cc840505fe1d3c36f453582821014066811f01ea3ff490740f98ba60b9475486890d161a342998de91cee396c38e8f170836102c07c853510da06ec3aa45358ba61b8421b89430f161e2429a40f985ca1a2473b8f170816106c346871d0d16396c2e9824f10b61cbc39681bb04ea03e44378c93209e21a4200886a90b7456c3aad0f701f3162c13a80f91936324c0668069080a216c02f88aa849f0b943448e771e2e105c205841b0d1a1a543458e5b1bd2174c754852902661b8404c8437238a373479f850b0aa6)) (q (ReplayFast.packedGroup 6 0x1472a88a1142a26fc0648f0d0f6609ec48280df20c601a4815840b229d03260028e550146184c4df88a1142a032422f8f0d205618143d9863f0426037c83185a718d2102c4fa80fb00d224144a9901e8193184c72a80a30cba0a3463a40ad90422832051c6131caa03240a18463078a028c2e285c10b76041c0028121048a0aa48e180a904fa067c0cd82cd205a3a640f481f7015a026421384cd01ca141c29186c9072604e42e888491076156c37c86fb09a61af450486b91409039681680ad04c20b34072810710e60a9407487fd0a661fba152c261019a036c0068043096e375415282131076285c50884550b222a42439cb1f16f9212650b81bb142120ee29989c48f6b208450242459caa028c06482ab1ce20912366c87f0281140653b8a16893726e4391898684a334a453f808c8193032415480a31caa17142e080050936117c08f81e1080a234445f824504f61b340ee85010f6a09440fa8af30aa6447a3dac0690f6a00d2280c50104a207cc41d8035158202cc566483b82ae02dc05a8b4a8f6b155c596449b8192078424d46cd8d9a241a364c4051e5204747f3449b800a395405185c501920aa424d827b0396075c0ee86c9045e1ed456f8ab715ae2b64572825103ea2ccc2a88af28f6b01a442989071212390c098850b0d4a3ff448a422f991e2b9c5b481f3045d1b2644386630d92142c0348ab715ae47c456c46c998922b9c0cb8c948cc7214c80088f489370b6c3d686630406126a331c1dd191a2b7c0cb8c448937214c47388f51e1a2422160c821113d03260028e550146184c2e080c908be046c08f84050936141c2918623149e1df41608d230cc5126e0518e550c26170400285c50192047c202845f01520b441558a4f042209ec24d82c11a46198c36f8e5d20de27ba331ca0913123dec50242c192ae0b0443c8f7b113d14065978bb3016e3652160c9570582037c7a6898a8937473428686db142e228c50489570261032623180c90a463ca435283dd055604344c9806f914a27e40378a0a819302a423180c90422067c24d8bc3045e2da224dc1e91a5103268e6850d0276228a051c0a30192050c146c1f304bb2b6c5af80b11799032612e845f1caa184c06480050552028c145810d04220a3429183ab134a1b7c36491a8851b02a449a8b71239a14041cf425d800a395406482a90152184c23180a3051a043412e8523072629ea12ec1e70221032672a80a3055a00140648a171386229412e845f023e405c326883b1cb627e476e8a0315f2234212ec0051caa028c56d81f300d62f344fc80a11ffa282a064ce55000a028c064845f0556047c12e849b1402270445183d70c0a084c0ee825a8937028c72a80c9000a117c155825d0936198c49a46cd90fe240a24dc2ad0a163a7409881f503e620ec4fd8dcb13dd097622f866306ee072c49a81f503ce07cc0ee86cd0aa6126c58b40c99caa0014155825d0146118c06486630242033472a800505560f14156904b0a16250c74e89b9020a037c714840b1f35032672a80050556032412ecadb00d2080c48340c99caa028c16d84630cc63954155811d01fe0f142d382ad1caa0014825850b0f6a10142df80c904ba07b4131425d84ba250c610820311fd1ed64a1889b0f6a050209dc6a507ba3382051ce55000a184c42481072316108c2148ae9055225ec60f83c5028604ec8c588730ff60aa40548143014607a45754873855221cc0544aeb820e04845b8814f00823c62574c849020e050c72a800507de2ba43fe80e911a12ba608383ef2372050c53b887f12fa2ba43df80e895d31c8c3cf80e894ef2704391898e92fb26f4391898a9093212408f811b1caa0014309897d080a16fc53b82a9015240cc1d58b7104222a660f281b094ef3954309897d1092047c20285930b7e100c08d845f000a0aac53c8a7720b6353c2ab8d5094ef29dc4434a7987da3f9c28c85e31c4d29de0e589350a1607740eb86cd0aae2c4c05b8b9a8d9b2c445cc8cbf1a1e01a43668fa90eb925f6424811b08be3954002861312fa0aa410886c9149f285c45290f314211b261548e55000a184c36485230dbe26941e889c5940a208450449a595322c445cc91211faa02c42578be703de06c2364c0051caa0aa40548613126a473428686df0736228c5078a0906ca0354217853307a21b224bece55000a234445f905b161e02dc5cb47ad8f5a40444c84887910e285a49acd57162a02dc5ce4849926a2124309810d05520eac0028e55015231e48e6850d0d4a1b7c4d2484998ea395449a8005055202a44be8a17109228424bec2a9021a3954002861312fa148c35286df1327264c4d2cce11145264e2e989930ba606ec502806f13e525f61548211015225f44ab8eb3051e04424c9c1bb113d25f688780a892f744847928fd492af228c160898e926b395400289350556080c59e8ada926b39543098005126a0aac3318c75110e118c1e2904b0a16255c74e86a520061b6c44c889d040601ac2998853162e13447028b1292af335c4a1c6a515b6080c72149359caa001445f8c7487570fb45bd4135820a0eac09a492d925a226c795889c925b335c795918091a3285c43f8a10917f219c43f8887a016228a43fd0c10375219e44f82bf13791eb63d6886690e71434825486d9e8a1ad2433cb8510f1216e03589f91e7a) (ReplayFast.packedGroup 6 0x397c07a428b855240cc002871307da043408f8a8f0806101431885bf0b8216cc2c98b7100a6054c1458295051e07140e3807700ea008c200829d069e3ebc2aec5491fa5156e4d988c705d2035449844b7855204340028143026e0ce478186a51ffa14ac29186af0c92050c00281371e06470c154863b04ea12dc33f82e0896f0ab415b8db7135a03742178d1280a7014c02b8dde826f041c09b8017136104de08389b11552001c00a8051026d12964c3827111fd11667a98398887b0f44720442d869e377a1d8c6d10df10b4e082845880df28442e9806e854b280c12dc821028109163648a1083c31c9c4fc40a3938626e489991cf137501be50881410ca62812002c0051caa184c03781e10286228408f80a304d2284c12289ff08ae183450a85d304ee09b441089050f6628342028e370b7e1c3c81589bf055240cc76d424583c200143098e55142601bc08f811b08be028c3068a1510422834201840515f2164c4fa806b0cb60f3c50386db0c460aa453c41e18c1a01bc08f811b0286117c72a80a3000a184c0f082a505520ec47f38403080a16fc1228a171406142c1eb82d2848b09144e0888711461814815811101be08a431f8e5d11ba27da122c4050b1609a41228e5d1e22385400586d904b60f5c1ec89ee848b1cdc12243b191a208bc45f83b1138228044518a0f0c0a40ac06a842f045643621d8c26921821b3428583d71e861c3c73b85f71e2e14a42cc82d320fe455c2e591fb06de13bc20f83ba85a72ce40798c36854b078472a861300de117c05180050a460aac05482d104220394837919312a627ba0f0c1e105523954309806f023e046c0a1845f014600148d5822f07da100c2028af90b66164c53c839b06da016415289f107b201ac32d42a587a2196c079806b1bea2f22122c5e70e1e091444e902b137509161e884d30cb602c45dd422f91a222fc25b811083c33954309806f023e046c0a1845f0146001431180a904d209140f09033080a08442df8eda83c302a40908a171146283c504883b014203541e88bc903ee30e2090c0e9114a282c50880a107a2456c0dd843d0e1d03a615283d10f6901be3068e5501d2028c037884d0ab50396136898680df001472a80a900de184c07289ff012a02a48e6852316d103960028e55014603a430980e51cde118c12e9169078a259c16940e980de395405180050c2603a41548121142627fc45089bf08ae183450a902b0c0a1c3c1158b0282431834074806f1caa00140908ffd1caa0aa4051800503c2285c4e089f70bf6228a0f0c0051caa08bc4fc8a0300d6142c0f08ae6845f00140518e5507620aa41178e9d0a16037c4dc89ef20561574302422f9caa028c00281e1055209a4605822f0b4e09a415688bf094a09dc24f8eb30cc50ec615487ad05b607841d88c8e82430aa409082a908a212dc2168737925a3a74285813113f511468608a03114a270c5058457020a103a216c2a9096e24b40f0822e87633a742858a0313723c344c340e9800a3954054806f0c26473429180e9142627fc3068a151e861c643588751140e3ff439b89f481d3183472a8613000a028c037846301d23ff413482ab021a148c05491cd0fa210b41d7c211170e0b1c8c9825f08460a3c1498451075e0ec4100442d815209a48b48c0b019a09b42168985206634923e8c73713f110b62e986c908aa10b444c8727849a2612364c1411316115c126889e81d3148c05491cd01d20fa2329c53323a103a61348c0b01520844275824500be3e8476d406f9caa028c00286130d4a183487a806f01d2281c3298e71036d194e4fa8a15055226fc450841104521812074d0f50d4a03a4738855b84ee080c655413988662c0a074c2a90272169c074855b0243221c08840e991a227e44528a0b07da01ac20880a1019a2b1407481208ab7156c44e89bb13e217ee815860501be157603584310c7e08a407b455b8ab609dc10188528ab717ec60889b71e7a1f4420844b7a18220ec45f85f70e4e194c25b889d0d6a26ea25bc87f113e30444de41398f5a140416d813904da21e2037d0f50d4a395405180050c260aac03789f5140e12dc4508e6f036d12de3068a15142602b4819806b082208cc56b406f9caa184c00280a30c1a0aac23183c521ea01bc737825d22d20b4e054850d055639bc08682a507560a342998b4f192d01be0028e550c1a43d423183c50d4a01bc50b89f711462824035899c80df00140518e550c1a43d40548463078a0914155810d0d4a0b4c152806e85a7395430980a3055643d41308269206608448c98edb058e03b42df91871e5d0a962e9850d1076408c37c86fb1d7e39dc72d85f31e7e105c2198455074a2812122c25d051a09148b4428d84da262212ec26d132109162e987330df239dc269920b014221e209ccadf00d6216c08289b68223285c4518131141103a6085805881cb395415540c989a2157476440a38c1a395430980e50146001450980c9028628543fa87f7059a03a405640e58192001472a80a30c2626fc1698a148193001472a8613014628544508a130ba6032408682a90152084407285c104f6067c3d984b5194a10141d5811f178602c45ab40e5814600143098e550152284c50a80e5023e2084506840520660eac2df8a9916e103960548a1304ba07a4410811107562832064c6130146))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c025811d0c2a0aa405491cd06ca40cc0868fe70fd61fb414980050e26117c08f828b2362100c202826901ca0d3c2d98fe11bbe0f44380864913f50a4e03780df023a184c088804b0c2a00140318a1513fe115c14989bf20c640ac205863f0e1e45d2149c6130c2a0a4c025811d13fe0d9408682a91fce02a48e6920085270444025811d0c2618544ff8457142a174c037800506ca1c4c1f6811b023e38dc20184050e1e1c6418285c10b6640ac75186b100a626fc3d9807505520b1c0548eb3239a02541498eab07190d96037811d0c260444025861502760a94056850b051a0aa4054852301d303a4900428da18223442f5870f0e3240ac36386b9137903a602586150152148c318406f8c1a01bc002871307da0474088804b0c2a03a4146873b0e72226c4528f2b113a0d94444872310f2169c02980771dbe192438043658096185403780e9051a2294088811d11363a747a187170dfe1c643588f2b113a0f5c00287130c2604341548fe7015210d48f490231ffa0d9429480771e962a8a146c6150222184c002811d0096050c083813708c63ff47f3835506a23a442e085b31bbe03ac14685031dd6126c501450387da012c30a82a9011a02a48198b70851b09740728f2b051903a630a81110c2601bc08e804b000a285445089ff0ba6050c09b845708c63ff41e2835506a2281c74883670b1616cc76b8b031bbe02a438780eb055239dc0518ecd0f6501be3068111023a184c0258615000a0b041528143026e118c7fe83c5015a01bc07480a9055221fa074c0e90c42282a056c0ad142910d60258615114218c444d413b88aa317a08ec615000a163c306843507da1c4c801813b00ee3d2c00a801700aa014c38885b30b4e16841b58405023a2af474d8f210a061bca21ac60d000a163c30981110096185403182c101be10d45068a110a5a174c43389bd0c77405c082902b20c6193431f840b0d063dda21ac6150096044416080df086a0012296c6150096044415486df024202a2160c2c1114910d60318e5082772be408f86a482231854025813b1402184c509800500c60f5c3068a170222118c31d8a0f0e2610d445180df0a023ff478889f700ee033446e80530c7e169c751898e8a03228c50b899d141110d630a804b0c1a285c1eb8005026e14b47fe835506a210d45048e910a6616cc8e78ddf0df203ac3e785010ca70aa4054463b8222012c30a86130276183450b8a0114260014031842f08a6035429688a301be03dc31f86411bd23afc35e87f307f628247fe89f68a5b18540258a17000a04dc7fe8a090a5a02a4154884d0a01044602586150c2604ec3068a17142628041eb87f90ff60014031845f0286046c08f88a30c76283c38991b11fce100c2028631069e16cc0548ddf055214044438701022219260528ae28c77037c06a8e4716a618fc04a902b01520aa44e0463188be0b42296c3670a66290a1a2c3d1133904ee002858f0c26012c30a80631146037c29686a513ee183450b846321ea0d1409d8a090c7e45a42088e470b4e03341478a0e8a5b012c30a80050b1e228c06f861300c6047c3068a17068a18fc7238a0f0a5a0a3a1a2c04b0c2a284c6f48ebf20561fcc4e08345141117ee6088deb0879163e0a186a5026d0e9e63188c88097183402542858e260a121a2c2a90dbd0a3e3898af9050b014c03b404b8c26012c30a8005074e0a1414782ab03961de41a280630f2209d463186a505d21e2c34687130e3a01dc07a8053019a14b62d98404868b012c142828f0c260e9c30a82ab039614b43bc428f800a018c086828f050a184c1d3804b08be047c2c78681074e184c2c7811f08be0434142804b0689163e154810d0c260e9c025800500c625cc13a8c6314b20eac1454285850a0e9c30a85fb055600140a181370c26118c1a88355078a1a94083804b0d663f9c2018e910b8216cc24f8ddf01d609d42c7869518f20e0c5af42858c2a17ec15581cb0286001409b86a50c26012c14245fb8096184c1d38143000a04dc3528339055214ac29191f902860ce4154852b1ffa1a9408380050d8609421d3c04b0bf645ac2fd804b000a050c09b8ffd074e29522fdc61300960014031810d05520d1c13a82e90d1a1c7407a80d50bf6296a310c5911915156e13a86b6896f17c415c82b30cba3d7444791d31129097e0e0903884b70f8c859404b8ab6012c12d85d3000a018c25b85d3000a018c31885d31cd6018c43b88210c46169c44882ad12d2014c389817504f601dc12f80e70b06017a2adc6150be2184c025825b000a018c14e84e78be2139c13a823a89cf175c25bc2b30c450a7632e88cb237a27a210bc4171f71012e10b85d3000a050c09b8f031ffa1a9412d80631cd6012c31182ad056646e43ea42178286001409b8f031ffa096c10b84e70c41085e10b89e884b7001403184b70c26156c2e9825b0c620aa443880f922be218a12dc10d0c260aa412d83ab000a018c13a829c84b7156c2e984b705520014031825b061218c615c862384ea3b3a184c82110dd096e13a855b0ba6184c25b82a9021a096c15c82e31cd21a2420d8839061220fa12dc55b0ba60ba412d8c610d15096e2ad8613096e0aa408686230dbe096a311c755104223122adc613096e0aa4086800500c60d1c13a855b0bf70eac14ec28b051f09d4174868d0e3a) (ReplayFast.packedGroup 6 0x8a62b98fc0842f001475082110ba639ac10a83090572085c410892e842f24fc163807b02c201a459842158ae60472108c3e1000a3a840328347012a29c45aa808d0ae615dc2b68b8f178a2f045e381cf09722dfc3618e1515862ee4079806901e201ac1c091dd1e8228b208ec095238d04467218f8681f3062c57f4089800a019407c814108ca044423083c5023e10142018a8f0b260c1484f80891e2238540058211023a288403582750eb10846032800513de01ac5618af515aa08b458586d923ae0aa458281cd015104760028465023e01942308403060a10142c591bf078a047415c8c9121f21a2c21b8b40823b09d49078759114d02260028465023e10142c591bf08c201941f3808914061e3c5238275055216344b14089800a11841ef83e708ca047c202858b237e019404489ff113627ec79e80a109a63442044c5d300ca001423083e707be46fc1e2811d096e09d473482e3082e1a2475f8e7701121a143e681219f5a22ca08ec005237e019415480a70e62257a088c00500ca11841e28a01149246fc45c82750572037c3af82e308821a247678f0900d628ec1ef8a1e81cb226c07289ee81f3001403280f907ea0a948df88210c4e22ea07cca01149246fc65888b881d3114c06a83071dce3ba2069c0a9012a01ac1838ac31e5a2ee2067c6771ebd019672a806481931e0c36086b8813f289c516878301aa18fc761409b88aa16443de8e7d0e360ab43498e8b0bdd01be16a854080cb0014232811f08c20f7408e8065042237141bb806f00d6026c2d1809f01be0d945048e51140a08a4201828f1cb20e5c56a8ac3168a142406981cb03ae2c14700808323d9027e2d1806b04c21ce445186fd111217540dd889f20061014147854105aa21e411082151615026e0028dc50422019408e846107ba119408f806f00d60f14280809b013e08bc20183050192282c2fd89c28193037c0358431019226ec81582171c5103260508533134d027e00284650236153c15480a90a1a0484114903307560a548bd409b8862227445282c1065214cc2018405060a162c1a186a102221a8a037c00508c20f1444c89f713e2028403789f90b461e0c38786fd136e304432886bb0f7a398c4f98985080a162c74084330fe20ea2037c0a1026214cc26982bf0df226dc811865280cb0474108809f00ca0a2c035800508ca047c23083dd078a0ddc05e82ab039601bc04d827518c60ba445e868d08060c14715409b80d611841e2827518c60ba4346868f0e3a38ac31c82fd060a026c201874c80df09843ab88c1112a01bc44291bb218609ec29480c910bd02f600286fc80cb0a2c035800508ca047c23083dd078a019405e80cf074e100c13a8250819f01ac2e982750c460ba434882b30d12106c4478e771e750196002846107ba119408f811b078a0aa403288cf118238942998275110a032434885a710be03748c840bd919e23049038894813f084408e80e90b46001423083dd078a371404f8fad0dfa271c3c18760813f0014232811f08c20f7413083c51b8a0ddc39e87410e7e22bc454827505d21a2c346868f0d7a396c38e86390d7222ac8018229080a3a5c2e885dd1cb2162c44581cb0bd210dc144887b01360aec13d87a0813703d405d80bd01a6033c04f809b0c2d03a6002846107ba37140748fad069e03e41db863281f300146e2846107ba03a41a78465023e046c154806580ca029e154854f01f2029a1a7ca3512ba289a074c54f116222bc454915f0a6621ec07480f911150a2e06f82750d2108a6002846108ca046c08f8abd0722100a108c0051b8a0474114828b042227d4450834f140e1adc7798269099e251a1a7c005195108461458229023a001423083dd0b46371437e834f04220d947d689dc86cb1adc46f8ef2842300146e2846107ba1bf41a7806b04c23a0c08f83c50ea609d41088c63118a400c20183051c561a3417182ad0a810d3e45682d39f5a272a149c0df056a32da145c00507c908a6002846107ba465408e8dc50452233450a8a330ab6294a114c00508c20f741e29195023a3714145865d052627d44df88a1140e181435b822908210a4e72985312056175c40588ac85170014232811f023611841ee8261078a465408e8dc505520a2c3fa89f51426228450380ad0d6e3bcc1f6900304d2133c79085cc851708442e981bb04ea210415c88ad118a01ac201825185d20c143734211919628c42ad8a50827316ac3d6411d800a46fa088cebf1cb604e41d240e985662fea072c0df014701ac728406f84de03841578c9280af285c50089c11426283c50482d31145012e02b8dda800b183414986150222184c00283650e2601bc06f811d0096039422b850b07ae03a486085eb0e1e1c64323821101463ff47888077019a014c46e85a703c1028e860812b08a240ac05142118222039422b82930a16185402580e9218217ac38c86b10e1e37a41eb806f000a0d9438980df0256047408d811f07de46c42018405060a0d3c2e085b3070a377c21f83671da204b415687ad0c0602648c38ae30e0103a6149811101ca142c1b286150c260474025810d05523f9c07480a881cb01bc06f811d0222012c30a800500c6280c2e980e51372335c31d40e5823a185402583650c26001408682a91fce02a481991cd0516118c10881ab18f203941d782508517)) (q (ReplayFast.packedGroup 6 0x2843c183670e1e3d1c2e885ec819328340648a0683c327ec0648140822300140328089237e11841e28e83011a438c04d809f04c2047c2d188a10e72226c74e8457014e078444f40a78d723dec2c886c510f21c5456981110bd9027e13085a30ff228044518a0901be02841b38f470ba2177463389c104d204147b786bf082e14a419091ad05aa263a04dc00521c60224741811f08c2027c04d840306a60d2c04485a3000a17341348e83023e10142c58bd504c2023405382150422168c2e68261239205e43ec90e11049085604485a3000a3a0c08f840517aa01942d185cd239205e47d687c8814f02242d180050b9a09a4741811f080a162c5ea8261011a46fc05382110ea605e2053c0891d06047c20285a3000a17340328bd504c246fc3a281788137026c06f809f000a438c1308065011202348e480e904ea463410a807d04221f4c2c580a6842b292c4f140e981be46340a0409b813e0014871826100ca02240468461078a46fc8e4809b01d2162c10a82750421085644988c51b66318c3d980690a5d084682b904e813705044468745013503a640a8f13014e133c134874501d21d4a0f0cbd5080610141a9834b02f2173204fc00521c60224741811f08c2168c04f8bd5080610141a9834b03c2168c2e6826904c247240bc88291be21f7a0f0c0890b4600142e68e83023e10145ea8261237e1d5c0bcc5a311ae15044a28673058a05e4266409f813e0014871808908c20f1403282610b46472405681e1014e162c13a8211042a293444189de842b037c1b380a11e8e17447b0840f0d7e1f9432784530a52105c33e89e5218636d44d6421181be10dc0828f4113c9078641b88830fbd02b60a0888313ad027e00290e304c2022423083c5237e019445c88c1118e027c154889504ea10bc06a845306ce1d5c053858b1c963e5c20684190d82221475f91552185029e40a8f1309c6086427582c4813f001404486fd055502360448e83023e001423083c5237e168c03290cb1d42098404f81e12196023405685a301be08441b2806b014d08464f980c913e102b60728899015a228a04fc089219609840028ea11d06047c2d18065013e07865ea84051e22164c00684db0a720ee42e68e59041e0b1204fc00500ca022423091bf1d42027c86583c50b4609d406781e101be4634108836518d218fc6f48e8d0c22276a108ca2306ce43840508f491391078613a85a303c225846f091f50daa22020f0c8ab18c63dec15d893710f5033e0a08c63231a037c907409fa1960f142d1827503c204b404f80cf06ca293204fca2d085e027a0f0c8b914760d9450f40ad80d602b2072ca0101ca0502096c8af12c2231a08dc221080904462ea8888817b02f404440f19c760ba2074c50b21fa0ba2044ce550111034e13b8f4c819f10c407440ad88621c8444e889f078e393c35c40a79ca22812046c8a313ee282435b83650b4e45a2044c08901a60014232811f023646fc2308065011a029c15480ad142a285c468850b08a2100c5478fe707be427c40e89f8815b0f1406784570ba602b42028403151e3f9c2c58305213e17a438787191bd21ac4088850b1e562f1461d8385168a10fc03580b101e204b444c90e311390446450902b137d02b622b82c1015a142c14640cf986a221c45189c10222106c20585d72056405c08283df0c7e19344fb868322fd029e0548523239a435a046c0d3000a46fc032808d014e072c15487790f2245aa053c00508ca047c23083c5237e019429180a7211a047461d877901aa09d4067896e814f0d1c52e809516d90236069800508ca047c23083c5237e019404680a708ae174c0f084050b1617a438d869304ea033c32e82e283c320840f082b91f5a26d44f141e1918a22440b0c2b31369029e1e2829d09ce01ac13a823b09aa26ac1ef88ae811b0014232811f0236118403282a9014e0fb42028403151e40cc2c5909f011a115c581871b0d263a12046c0650a4600141a38095178a2dfc561850f039e01ac5c78a3107be0232053c0650552148c0028465023e46fc0b0811d06120ae4053824f0b61029e154800508ca046c8df80a7108105861a3809516aa2f1406a8a3681a70584002846107c246fc03281e1142e034c22841e1800a11841f08ea108ca047c1e291bf03c20aac8b5845704221014201858b060a083c10a82751f5a31444f042159162225c15d82751d0238ac38a42118422037c8c6878a842323244b088b083c3001423083e11d42119408f811b237e019415481e107da40cc046822f10ea256c2ad896a83c300147508211042a25bc4b0895a82c30584002846107c23a84232811f237e019406982ab03c2101420191b11e22164c70a800b044a083c7218ad515ea08b458541e18222115c45f82c1051a141c0f08937104225f20f0ce4300f60a2412882db0b4e20f2088cc35114628244e084171edd034e002846107c23a84232811b237e019415480a9012a29c4088808d126e2e3c069903304522dfa069c0a90516115c160851303c2034c122428b941e034c4fb416182c2081c155428980f62cc4410890e84a32cd456183831689085e4e6896113c90586002846107c2119408f811b237e0194154821707da40cc202808d0b1608bc1a384571606393438d869302c224dc3bd87770a6a218a0b0d16f02c108be04a8b7f171e) (ReplayFast.packedGroup 6 0x1d0c035820309da4564395438181be0e04235809904ea2bf440782b920b90e0629483812366203a1c0c52904ea037c75c8c69103e191437f8f15109508a62d18e830c1a40f40a180ad01dd01be03b82a70fee091c13083dd10360bfc86e880900d6122423983810452211c2d185b70c1a01bc717438184c20f7440d82ff21ba2584404422985fe20d44218e910702115c2c58b410c8101de130800f002e01d403b83df09d608a21c8c0d524190e0617f8403019a4832154c00f090211cc28f8e1b000a0aa2153c2a705e60e42153c0170042081400e800f054e4064054848108e60e0412385770a3e08240b28d288703005c0108205003a003c153901905fe120424284730702178c1d28e1705e20bd42018654874b0814054800f090211cc104816521e2083428f42a7854e0e4610282ff001e0c0c24084730412059415485250a3e15cc1cc43818c1e09821a3c00502490b7682180a885530aa40f14247959e07dc6b241e383c6306c054409b84f6026a0a6c6f1080905260a4814d048d0b5e0708f7481370a4404d421f858e162462740a9815224aa097c0051f91046e2a48f6a8153046c05482b9068e174c13a8c91037643e475d868b025e10dc5de41379b9e0f6c04c85292042450a08dc3470152174c002811b028604dc10f8865021a0b5c3098ea110d201ec093893f019a218c8f38d9f1ce90b5e08d814301520d1c2e98e6b10c60b5c22f82dd000a09d43be8d4a85af046c0a183470152174c4388e6b10c6169c09b872f0e5a0b5c13a81bb05d204bc345825b0702396c7a1886a85af21c4002886900f60f6413d82751a81087e054811b026e018c1a382b305ca1a243468e770e3a3c5c20d840b0f2504de0a18005026e184c750886900d62ca209bc1430e5e1cb41a385d3000a21c473588630b4e09d40dd82e9025e1a2c72d874f10d6096c434806b1eae41ba08dc005025214ac19c83470152174c00283431cd629f44a488630e3e169c38640a98152046c4a08fad0152001443a82d70a560ce4035813715b9046e054800502360b5c7e4411b8152046c097827501be087c348895a843f043405487970f3210044b18f3101520d1c4b983ab211a0f5c088411b81be46341a340a98c1a39540548e830286046c09791c9068e09d48798fa710c9046e23083c50b463954741814301522f548e4827507221cb40378865000a218c46c821f02350e4672a80a901be2cfc3c0877f0a820ab417186890d1a1e0c38e893b18d2438c49c438d9e6625d21c0c5070a16444443542d7828621d2097c12f12da0e0478e83e112c904be495834f10de0d1c16b896f0ba639ac49789ab127a037c15c82e51d5204bc34584371cb60b1c2f58553014d0e061a7886f12560b5c4b78f3112aa46547808140869f050c1a1c0051f990b5e4958005239224f41a1886f0286041c295812305ae10c40668ee1125d0d0e8e4893d0f1a2cfc134826f154e1834037892e86430f441e789f486130b1c88b42c19686062468342bb8aa2154c6d442ab86d60e6a154c1eb03d211aa152c3c9022e14cc37c8558853b164c1484295a202450a147c0df1ef10a366df88dc851702845204289a0561c3c3a7424f8b2203541fe424599de2bfc0c98ca68483117486490168477267c10f8248845f274c2e6422986020bfc1ad4221830e2bd210bc3d91ed908567858b6a84230cb419883e883c3088c4cf41d789ee15320bcc2ef1a9504ee63d8c7104823162096c5c12349045e1e48e7a80cb0f240324111800a4132074c00518e503962108f20819f006c08b40c9886228fa05ec5a51d89029e0028dbc813f297c27f409b89ca172a046c5e11ec501be03780ad04c102261ec8ef0800b39540024065812a02841b380b921b618d421b8a38800b019400280c9013646fc04f80e508c202341f480891d06033c09d80a701be03a428580bd022226f473180ad1315044635c85911ca21b14035871522fa26da074d19901462832053c13b11423a74053889e819f27dc4518a0f00d6037c06a8c3f1c8d0326002806508c2023404d83e901123a0c08f85a317aa100c2028f1105fe164c006853f128a46b4339844b066244fa056c54b2185027e056809f0112168c002809b00ca20f4230808d07d218a4741811f0192033c03e850b023a30ec5e28ab51b46024c78d82ab03ae07746938ce7036a19ac6fc815d04e608e410840cf81be00140448275231a28ac634863f1bd23a3437e89e2819302b404f806501d102b604f809b0112001403280ad1f5a1bf410b40ad8dfa02b204fc065000a46fc04d809f0112168c230808d07d218a4741811f019e03242858c3b156a3c6c155827503ba084411c8ce6819322b44b088c4813f04b445c409b81123a0c08f800500ca11841e2808d21c6026c8df809f0222032420285a308060d4c2e6834b1bbe03742c58bd504c2078422b82210a1608543f78178844300140328089237e11841e28e83011a438c04d809f0b460444064811f08060d2c1a985cd080a2f5413087f502f1078604485a3000a019423083c51d060234871809b237e027c08880c9023e100c1a583530b9a10145ea82610fd605e2064c5a30276078413085a301be0324285822109d608a405083671e8e17442ee9183224e103a114ca0501a62402110c0df0b4620542e6858b04d208547a68a04842b))) (q (q (ReplayFast.packedGroup 6 0x10321d8c3d107621cca065c0cb0045011e06c80468a030e7c1cc84af06d60ff227fc493067612e489b44ed94121644502425f84ee2412129c20109a607620e5c1cb04a502a612f80a8880f072c20344e99f7e02a2102c2050151139e0e5910c89cb072c33344db839640ca1d3c3a7015113560e58fd489a7072c37744b783963a4a24dc1cb15010e3e0e5838e8917072c3b5448983964472243c1cb0e0d12160e585648907072c6fb4481a0d202a223ec1cb228d11ee0e58f9e88e7072c791446ba1da02a222ec1cb20f911460e58fd8886b072c7d04433839637ea216c1cb14cd10a60e58df28833146405441df83be02a2207c1cb1c3507760ee80a883ab075405441d983b202a20e1c1c3015107060e080a882c7072c0b1416583960592107c20f0151081e10380a8881b072c29241c983960722200c51b0151057e0af80a887fb072c28f42418bae09021f7c06b14610f96176840487c343ac05443cf858e42121e3c3090b950ee60108138829b169c1758264801f003c0a6409b801e026a10fc00f043d0ede007907684b7003c12d43b3801e2bc21d7c00f1fad0eae0078566827f003c09f43a9801e19ca16cc00f05b10e9e0078e48874b003c20040e5801e03921c0c00f20510cde00790048613003c3884303801e319a180c00f12650866007821885ff003c46b42f9801e477a179c00f12b10bc6007918285df003c64442ed801e4142175c00f0e010b8600784e485bf003c2f74115801e045209ec00f027905b6007816c859b003c75242bd801e3a5a15bc00f1c050aa60078dd0854f003c6ea410f801e043a149c00f0915008e007802284a711d48844247848e065476c4247993e063c65e423b9b4a33fc0c78d56837f06fc0544221848e08ec08682210f2a094c05481250852172c214829305f61722149c22909d245a41368c6a84a7088412382530f2909860f581e284a702a465e81d31729091e110913b047509163ee8cca845309dc6554221847609244cf80c516ee177c06d810d1d22108c7138145a0fe15c40a240cf801e033a101c33909d90606255917882f309143ba818d044104ee0458124826f3a4406d41338f66143c28689a0825b100c2168f1081df41244ea850d13ad01de007897f003f04b43068005029e05548d2812d003e1774227800502f211841e291bf00ee054c0a7847d002a078c28385731fce0f8c1ee83370b46377c7d180ef230e42041348529026603c47d687d8826703c43a940ef85aa04b200fc00502f246fc230846502a6053c00f8119157a078c1c985731fcd007e002817908c2007c00a84030b462e2c4a281331bbe04dc12980ee826f053c0aa813a826711f400a83b306960cda03bc077025a04cc09b85a308c2080c1148ea107c20602114c0050906054c0a784750a3a078a101c3e307ba06063f383650fdd04de306812c826701dc3d88738825b01dc0968181026608a439c8005029e055409b810d222e40742238247040646942e0813b827642c2101c077045200140a9814f019a080c39c87f502621fbc0029117058e07d40f9879f1b9a09b474784310fcd091e0028153029e11d40aa8f950c2607cc0f187f50afe04c44b887ee82f3121c23a8178826f1ce43df82470fd6175c8ca87f520c6102c098828f0fde01ac09b87e6848f037c831840b082e0a3c3c2806300d201ac3f7876d0b021f9a114c07704520014166911684531efc03b87231ce21e7a096c18102660d3c096875704521d4c13a85d305c21a24345868d1cee396c38e85f50bee1d3c20d85330e8a1d248a68c690e7d08a60028153029e080e78e857303c504b60998181000a09d40a7815505ce005c0668d37025a42c20e7c203015104ce0c0800502a6007c0e78133020e08a43f182cd14c508a60a187bb000a055481341338f7601dc3fe800502aa04cc3f182db16c904ce3dd875b01c601dc3fe826b000a054c00f810d14c6407422581f305be1a246f48133052602844068dc91059073e03b8181000a39c43ad81cf06121f8a0e7d1bd0ff90606002807702a60554156829b03021ff43f18b6505621eec8dc875a8303054c0aa8005055a0a6c03b81810f7e0af415f879f1ce21ce20c0c15302aa0014156829b05720adc15987351ce21e6a0bcc597153e3c7a09dc14f02aa1bd203bc07705ea003c03b82050152121c241814f003e003400d847502aa0bac178818102761edc106851f0f66143469d8d5b044e339a09dc07705e20bcc0a88155027501de10280a902a605540bc8483029e11d412380770452300c65a81cf0ce240fa0bcc2ef029e055466a8d39044e0bb40bc424782a6055414d82050152053c006801504121d9c0ac807500d22bb2114c07702a6055414d814f05020be4614407782a6053c0aa8d09195a089c68682f7180501be7c680a8804300140a18fc2802f1a3438e86891cee37a47688f271d85003e00791cb04c1003e1308021002e08a4130800f020e050c4b383ee801f01bc17f826100ee4374153848108e6003c3f4806b07b200d41ee87ed0a3a1fec2858ae708be2d12007c06f00ee003c154401d8ba64082007c24705fe098486e848108e60f141ee838108be1474007830115ce007415c9211103d0c06101876e803b09841818301052a2b7c04c8b08801f003c010801d002e1d0c3a3878920610e0623d84730702) (ReplayFast.packedGroup 6 0x15e433685750dd214f40f6848d0a9e0c0c12381f8887310e42bb85cf096646da21cc439236d0b66002857105b2352a208c20b041a09f20fcd0bf03f10be616d82f88413082468643f7832e062c57d437d86fa02dc58e437d816e0df45938ad107ee05021d4c1e903c50566106820b04fa0562181c005040e083466a8cc70ad615c42ba81e703e60b6c6688ccd195a14f413f815b9b721a1c28f4159840e082c0b182d9060600141038cbd02b2056c1d487e10ae2352a1d4c0050a9e07ac0f481e51a8e2f94675804f22ce43bc2788d430ade3512181c20b040e00140b18d410ae62e4a17fc2690dda153c04b85790aea19bc33d821d81662e045d4821d174d0be609c8cb885e3358c3758cc685bf15dc2bc85ce85b308341058228858b01ec7218034857b338c653819115e908662e385610b9d03ae134822901d634f2108c4930922123c6d041f98cae33da05eccf31ad230f46ba40ad9caa007c17c860d0b46001423080bd19520bc487180ad0b9a0b7c0f984110a8a07e466181e2815b168c30680bd015a09f429b82f1000a152c2c08606818f3d348d380df00d6226205ec219003e18342d180bd018e131c15e8fdd0966031c064c00504c1031e05e860d0432001422d85d90b2e45848ab8aa70b46181c0f3857b058902f63068461078a46fc10c801f05f2168c00283ed17aa164c17f86070c02116c1d48211055a113c18185cd0f4202f40938285098a2a1c06e80c7019a430c11480c90f0e0b62064c0c90ac6414c3c3884e85ff086400f82fe8423183417c82190a8e066c2e18477000a11842d1845b0422112c227812708fa073a2a3c27d0a8e430a15ec2bd0c4916060f3857ba36e073a29bc19f0a6d084610884cc8823116c225801f05f218342d18aa70b9a0c0c1d484c31f250bc630682f9195218a216cc5a311fa24041b282d910a50a3606f828d2285086630682f9102a189423082f10896086425384a90b463f74002839d07d2152c30381e703c508667898815035a007c30682c5043103262bd84111116214406488928af7324c4e3441188223c2405088f70c6a3df2178c815003e18341788624845b2a5c541822d14e90be600f82f90b463a2410582c48aa7112438582a88a7f1124002855286ff0dfc5358a6f06f629b20eec1cf2229011629f804516b60772022c53f008a0fb422483f301b6049a2b6c1cf0a2d154e09383f307da423a29fc3ed07e6423c224841f0a7e0d7c5ac81dd024d14fe22491db024d14de0d185cc85f730640e68c1284930924062899e85ef11dc23683c685eb155c2aa8d86841335140e88b9481870fcc0618e26840b0ccc05583bc82cb082417d82f5040a14fc0b2853f05f60bdc17a85370a7e083410285530acf13f41fe455385f60bd44e882048a7f154c29f45658e1601d22accd45031e33da2a9c20905f60bd410284890251150602081288a7f0bec17a8c43040914f63658bee8a7700ec154453997ae2d1a0b2c165025114de25588da82cb12bc02081648a630fa4512866e8a5f0014621452b93a2134c6214511980a058c0058b3a85f3182c2d18f1d05f2173227fc50b09e2144482c853688b718344a2444392620b9a21dc27905ce1a2473b868d0e3a110c20d8f1700c603d406685db0876035422d443b84f20b9c3448e770d1a018c38e80f5019a110c20d85f91e2e06147de80d50875110e031827901ea03340c280fb081610bc78b844300f6116e22d80290042231222dc40306aa11843098c1f1195110e20585f91e2e10bc7de843b8a5201ec21d802100f6231c460864b2116372a21dc35507be100c526441d81c610721e7c55509fd07ee0e681fa829b461c0a643c7803e0f1a1a4c3d906910f3607683ce85af10bc16b40a9814a02a210dc2c7222e0a9c14f808d04360a4a0aac1550b060a4a09ac2bf026903261e680c8887312bc254857a86530acc2eb827501aa3aea014c43b065200a43098ea1238222bc0358431239624fc46088850b3e038413780fb0c7e39dc75384391ce910ee6d783290052184c7509195239624fc4d489971e02268220ec41d087610e48a4441d88b6167c20e8dac8653184c8e08ea10652001422143298572472c29580a1228637a4344832904f20b9a194c2b9239614ac01486131d420ca4488452b8c263a848e0800508860ae406f83ad18ba24321d6c0df057209e4173875f0d121a342208e770e3a17d420590348053174c014852b057214ec10340298c263a8401491cb232a00141d6852b8c263a848e080050a550eb615c806b0dc60ca44cd893720e10ca621880df06ca0ca40508599075914b61038573012d14ae105844286e70a9c1b98292805347048ca80050c26472c78e802922be14f443d402985720f140148f090f3900a615c8a191002200c0144525819a00821c6c009001a002c1c6404b86d2012a281c39b085a306a014c4570ba600a42818c908a47081486689068a3f13d404281bc8a37123c85f422b894e253208fc269133e303c08f851b0456146c4cf8c0f023e313228dc99f181e047c11a822718dd08ae1158c4088b30ce41b483dd20de012e22c80510095146621e86351bd23afc4a5422f896608ba03cc33900f1119e15e860883f700c404181fb0c5e18b46fc8e0b15de119c0dc45098b5e099a281c6890d1637a473b8e5b1cda1b82206c4ef095a)) (q (ReplayFast.packedGroup 6 0x62c71f407b800a44e4093402b800a00ac66a4055800a048a024c2d5048d00de0028b8103a233a2018c00502ca00140188d87032200140248ba700aa33dc0188d870166013c0588d77164607240ea81a1035235fc0fa84bb03c6156403d8375034e0ce41aa8211002635b401980370d2e197c0b9823f04f900de00283751b1200dc1858c3107ea312a0f1c0050062361c0d48d7f0976346c01e804f153a05bc33086691f1e09fc81f8caf20f630c46c482371a8a44d413e85a708210726002803104c2361a024c0050062361c1068049164606841304049800a01220c8c1f717dd0156002803103e2361a018c00500622c8c024c0551aee02dc5d34031809206440184049800a01546bb804900622e9c0e480b71646075410e8051034e07cc68d8d451ac613d404181b903de19ac67b861d1fed07260028ba700aa35dc0598bee83230684135405583f2117c0e44049800a06445f78ba7016635dc002818503c60c54106819117de00c40ea8d1b092e19ac30e803d00ea012402a8cf7097a05cc11f85151afe09f42ac41e3800a06445f782f9164506460028249164606440f78cf7031a08ba0c8c00504922c8c6bf819103c509ae18a820c849300c40c28414843b001425e81e383de33da0a3c1e9010300140f14031800a0ea40028bef174e09ac14c803106b2149a018c00503c6333c6bf803103160872018c005174e0a6400281e303ca001414b8d6d05fa333c6bf8ba7006202040f1814719ee013c7f786610cb2186c78380bf062a0c846a28795046634d461886d9007607141244315800a059214bc005052e0c545918355035601ea0b2c1651b150c5600282f981622e9a14bc005174e0a5c14cc0b116450a1e19c8286852f00146a28ccf06aa08cc3ca8287186109ae0028bef174e02cc6bb422f9a8a17140e4421d83ca33da0fcc005190907260028d8a838f00142c88d7a82f7127c14b82991d61059e0028c82826f00147ca4133800a267a001c0050005049600287c0823f01040b341118a0a044205ec4b50f65026e2d3809a812f025c5ad84db02f6000472a8005041a07940f581a3024a07a48b6819f023e117c73c8133085a02f2099c09716b645b472a820d09b604940cf811f08be39e400081e903ce068c0f581e502f600147438137081a02f61df8a250179025e0028133012e117c2974133800a000472a81e90dda08340c281eb03ca05ec00f866f03f20bd473984eb035a14c45c98461077e16fc2dc836f085a026c3ca91cd04d604ca0bdce55003e00140bd81c9041a07940f581e9030a1bb4297845f0cde140c0e381f905ea39cc2df82f90b722e4c04d87950a1a45a20fcc005043907260bd8001000a2d6c280839d08be442a0bdc4351caa136c092c20d16b2067c1178432823f101c1e181c9015a395400f80051bba139409481251f920d3c7db810b1bce07e418a85a702f60bb48ab811e880f0f0c0e48d28878700140e48f65000a417a141c129050604920edc4ab0acd07260ed846503ca3954106801f000a314c1e1899f024a3f240858abf03910f0e00285bf0b6606c438581290a7604920edce550002079c0f581e9041a00145ad81db22da1504231840f08f611c42708efb080e109420683c323fe0fa221cd099119d10d600280968867068c83344119d5a01ea206c9fd0859101e6f3812487ef164c20243cf855a421a1dac3b5015d0ede6238af30aa20fdc624413796b6031421a8041026d0e8e86085d713810df6713840c86f726fc5098fa714190c860d5820c86073ffc42842ff85fe155c2aa8ce485ff336c2a88cdc85f315d40d6831485bf129c6ec42d9859a1822152c5d30a160a92124c01f004638c42d383cc83bb078c21a81dc848f0bac284423185d6099a106c0010629082627c85e2840f347c0e68baa83f32e7c09c8a7282d32ed45d885511765058e1908a0707b227c20adc3b720f2008a0acc5a701da42748508dde8003082c103815908a2082c1038159000a00042448e86800300040ac820b0916081a000c001040e0014660408580d22de2000c20b040e056400280010af224a4219839f0a9e058c2419209180a12242038471010a002c75b837d044a08c2000c159000a081c105815b0002122416390b51a5d056e1679096817b35dc05e803482b30014309852d1e3903ae4fd80a1113500be4f783cb13e100060b48159000200bc1068207041600140f481ef03e609f425780eb041100be105820d000a0564259827d04520b7c0ad400182b205a4257820b040e00042378005041a14446028489001200bc85a8e1c82d3056400281f903ca078c255816883f30564002820702d212ac0f181eb03d20bfc5c985c1012d05a60ac820d04160014238827d02d107864ab8a1682d309240f0415b9a82242c5ca40859b1235c45d586191a3d00be0e482f88003079c20882d9041a0b6c13f81f503e605640028207087215e42ba80011a86351c6868d4102b62f92000c20b041a081c002815903ce07cc0fa841105b210e40fc84330aea15e416d827f03da12342a78247000233a468c8be1009e063c9024001848e13cc0008d7517da3604017851f07462652000c4f3010a2f6c5f58bf117d2063c1bd90ef00020f3a042c169010a33cc67c89510379091e67b8bef02d235fa0fcc2ad03ce104416c8207000a05640f981f50872) (ReplayFast.packedGroup 6 0x142c1eb8111021a00c47f383e1145e17441274135815a005c09a8e71116104d67d6802e81e3141c04040e381c60ad441c4017802e04bc000801708c604d41a780f107d20e840b08805100e272c4568a1d20560074831870f0b3a166c27f8f4282c303c401781bb1116058445341bb805e3eb43e187c50a6903c600b90f5005e03c43288017068e03fc6dd853305a504d601789cd0566175c1778fad1d7614944574017805e04d415c828905de0b9c00b80cd0c4104d609a85d3003e0fac144802f065204340a180f104ea06ec17488ab0d160a7472d874f114e046c1c043eb805e0fac8af87a30f4a14d40a1887a87d700bc09a8daf132d0ca60178029028622b440388050a6a28c2177c275005d0a260a1802f0512222c329802f0566175c13a8329240e0b9475d88ab0ca21a2c0668e5b080a162c45790e920c2467c4534289851200bc3e287c30a6a2732144c9ab005d04d60a188ae819709d47a040c7883e11140ff8aa4805f000472a80cb0ca20d3c44c80a1018e00bc05689f901be27d409a82ef136d032e72a80ad13f227dc2e991cb019626dc72a89f5018e04344f789f70a160a22177ce55018e27bc4fb89f50a1604342e98289849e27cc7f380308197395406389ef13ee472c4fa80ad13f20d3c1448898818f02b472a89f713f2174c32b834f11321f9c7ad82ef238a3dac04c80a5084e0cc46528985018e26dc1f5804705da245c06543eb9caa27dc7d389f2818f39544fb834f021a464c10d88fd200609dc06389f285df39544fc89f70cae0da41a7889901be1f9c29485430a9200744db810d05de07dc6ed8427064e400c4f983eb085e23844c291931c86394200ec6b5057e007232bce550cae02b44fc46579caa0d3c44c8651014246540b189f501be14cc09a91e1136e18fc31080cd0cae286c0e788fc8caf39541a78899232a27d4328853323c21be439989f681e3194432b887b015a22c401488ad0a66474c45383d1240e222c4108275115603a40788047200609ec283850d1c42178232bc651015a22c45e58653805222b2289c51300611946328834f1151194632889c7021a194c32ac0cd024d194e72a89f1015a20bc51446519caa3eb44f8464b88be08422f0c1bf010108a600586d90bc1086672a8218820f041c09f40cb8552032a03ec8f10ca2395403e88e70c961ecc05688f30ec6037c4ae8fad057220e447688e50db60da4086840108320bbc08dc331023501f672a88e70c961ecc05688f311d6142c8e983d7022223b43298529069e213c03e88e504520f7c6e68ebd089607cc03742299caa239c05688f3069e213c474806b045226ca329ce5511ce192c3d980ad11e63c5437c84130ca30d3c427464b9caa239c01480ad11e509f672a827c8c93037c6344641803e00440048f9d056d18ee226812684b3113c1a342478062091c2a8852c800b001412c4633800a42e2141c005050518c60028fce83bb00140ee462f800a20aa29cc0050a7118b60028d1c845b00141164629800a1a7a17dc00505f5189e0028fb68c4b00144944623800a2a32103c005040d18860028e868c3b001470e4619800a2a2a295c0050a550bc600282f08437001410d42f5800a0bd230bc0051829185600290408c230014659460f800a19ba110c0050441087e002821e848b0014122460d800a2522305c0052215181e0028c328c0b001484b44e9800a13a2046c0050119180e0028a728c0300145e745f9800a21522fbc005124d0ece00283b28beb001473945ef800a300a2f6c00518450c0600283008bd700148ff42f3800a0bca2f4c0051a6d178e0028db08bc300148d245dd800a42b22edc005225d175600290b48b8f001488b45b7800a40ba2d8c0051ac116be0028d0a8b570014604413d800a04f215bc005056d16860028b808b3f001464f458f800a29a22c6c005174916260028cf48b0300145d5457b800a35ea2bac0051ae115ce0028ba08ae300145f4456f800a34fa2b5c0051ab9158e0028d728ac3001458e455d800a34522acc0051a61155e0028c7e8a8f00146784545800a35a22a0c00517d514f60028d6e8a7700145924531800a3602297c005175114b60028d8c8a4f0014643451f800a33e2288c005196914260028cd48a0700146564501800a2dca279c005199113c60028aec89c300145a844db800a30aa263c005172112d60028a9a896700146af44af800a2b4224bc00518f912560028b0689230014616448f800a29f2246c00514c1122e0028aa0824f00140934129800a04a2150c00505410a7e002829e8913001458d4483800a35d223ec005164111ee0028d8288e300146a1446f800a2c9a22dc00519a511460028cf2886700145d14415800a2ae2208c00516c1103e0028cca881b00146174407800a2f6a1e1c00515ed0ea60028adc86eb00146a0436f800a2fb219ac005168d0a8e00282a28537001414d4321800a345a18ac00519d10c0e0028d1885f300145c442d5800a348214cc00516010a5e0028ac684d700145ca4261800a2c32124c0051759091e0028d84845f001467d421d800a352a108c005165107e60028bf28277001409d838e83c70db485b41c9800a34ba0d4c6631fda0c0a0d3c005190105c6002817083230cc42ae4173800a34b2047c10b011d017619a842b00ba13320b2c0051996001460e4123892a)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc29784bd09ea05bc3308669041a06b413582350466089c2c084e1098e127c13f81bd00fe00642d7850509aa16d408983dd00b100660c484d707960f5c00c40d182ee15cc01b85010106000402780990de208340688017067e16340ce81ad04d6128c2c782350466089c00f858109c2131c24f85831f220b1c079820109ee12fc14940f382f61482068c20d067213ac1068185009e05dc2b980370a0212842c680d10d2e1a7432f86e50dae16840f88a950a5d0346041804f02ee00dc00085730a0208342c680d10b021bc404c846906ee42a437940d1830a08d4135819b0b4234ac04bc6650da6048a041c037012e020201bc037009e03442d081770ae608340c281a30b1a1b5c19f84bb0926309201bc04f01a200dc0cc8b5902ee03cc1b18177041a01b4048819f03a2020c1b78471060607dc0f9853109ea3fec3308669037a09fc311845d0852103411b847a83a305dc106819f01220cfc36b814b0ae215bc330855d03ee07cc33485310ad613d40de827f0502156422e842909b608dc2ba40f3841a067c1068185012a03cc2a384070b12124c0fb84690a3e1a7425c8c5a81e7074423880f308ba10320e8c095005a15bc079845d09b50666058804e806f05dc5ac803701a2013c0f4833d010602c404a8571005a101a0a5c0b103d215c2041c0b103d20dba01bcb5902ee00c40a580d1006e013c61e8082829715cc0e8855c81a306641064083860607442c6404f882a074c14c80830c2e18bc0bb8561041a02540c281a30332067c23e83c304c212ec027829703ee07cc29d848909ea090c70886610cd21a640de827f03f21842027c1d30c2e08340d1847d03320f0c25d81770ac2124c0c28415012a0a64041814b0c5e0bf40198ded009e198434c861b061a117406841f988ba10a42578dc308dd074e20a848d03a607a427e829703f2121c10680b3034606b401a84f104c208d4119822708de12bc0bd849483f307a42fb821102ee117c00240d181a212ba0e9c41502ee00c40f283c303a611f4106818503d607a429e851b052d074e0e98b5909e105de0bb81f90c5e07a42fb837d0c960bea0fcc17703f2113c18d84330492117c208444f83f20cf60f485f706fa0bec22f824883f302dc058833d03d217dc17d845f03f10cf605b817700620744632862508be000a18dc031041a02040cc803703460f1418d80b703ee163429785e306790df618d841501660a5a18dc0b5016e0cd217dc0350de21502165c2cb1dee07ac3024177800214141cb85f9095a0ff427c82fb0636072c10683ed08c20df4154811902ee10145ad85bf0b8206c217dc001095a113c7098323063a010c1cb856705f50d061ec80350de20f642a042fb802e16dc30b834109ce1864896862701e60bec2704315862a07342d0444f8002113c1cb85048de717dc0b9c45f02e51bc605a80b10865113e2568001089e159c378444f888e113c26a46f180020a243788313021604240e58e3911de0832378cb5b02e2389a1afc35f002d1bbe87180168a7b154429d851f187a14f2376ce190eb9155e1d48167067e155a375c4bb03163f12374c3d707a22452373c56f06ea0cec23845318a7614f419f853086c70f0c2a3833f0b1100161b18005002d1b8e5e880b116c51b860df81dc8dbf397400b407180e2005a36ac1df073d1b462e084048d9b0cac00b46cb9dbe005a364c50d00611b1e3af8f8105c51b0e6aa818719f90116022837e86f739541bd41e19caa07821d1ce55074502f672a80bc858b395416241639caa058a075ce5501d5097e72a825e89db395427643b99caa0ee203bce5500ed015e72a8056894b395425241399caa04e20d4ce550351097672a825c8d83395443346b39caa2e7a32ece550cb91ac672a8e9c8d5f395480546a59caa47321eace5507a91a8e72a90c08d4339543fa469f9caa1ce2106ce5504191a5672a89908d2739544c746919caa280a343ce5511fd1a1672a89fa8d03395444d467f9caa261a33ece5513fd19ee72a8a048cef395450346759caa282a339ce55120119c672a89ba8cdf395444e466d9caa2622333ce551421198e72a89bc8cb7395450446599caa284a32bce55141d194e72a8a008ca3395448246379caa214a306ce55120d177e72a89088bb7395447a45d19caa25da2d5ce551371167672a8a168b37395445045439caa21e2295ce55113d149672a88888a27395445144ff9caa229216dce5505b511ce72a8a0c87d7395450a43a19caa270a1c0ce5513810ca672a89be808b0fb40228e1285df1124227810d0a550b4e02a85ab0212043436c42898002141211ec363002d06ee57c801682c3117c5a141359d7a005a088c637042d012e1ee804b0069038e30680858c9600d2017c5050a25005e0178017000202b4519402f815a038c04280cd08d6005c017813502222664070826f20a6273a042c02f002e04d40888999056a09bc0718443039e021209ac0170269038e00b8a35002e038c09ac34f1161038e01780170222038c4cc4111805e02b400b8a35026a273c086854f238622c406f811102c220e428682ad0062176c23983fd0e1246345174161802e22c406f802f021a203409380cd04ea46341748a2f0d161a3416383e109d219d438e85df042608f450d85a70702162c48984df22b904462a780ad002e28d409a89cf1442) (ReplayFast.packedGroup 6 0x14a0dec45507f1058603683d902c200d20cec4f709350526267819c8207112409341018002011a05ac68d0e3a195407a40678d9a060201bc2b504de0b9c3448de92286027433c81490d1a1c7434586ad2206040c080843f086e03fc7228daf025608fc32a8ec3088610bc03380b5016207140de814b006e2eba0e2c38b070e126417e8f7e837b02b44ec41b78d9a0f020d8c16f035b1b3400b419d860a08f2070c26f01c201a462b419b802e40dc0bf4047869e011a0abc6cd077902460488156833310e42ce402f86ee00ba0cbc5f10745064e19c831c83230ce4191418d86720c7a00bc361002d06061ad801682ff0d7400b417b862e005a0bac353002d05b61aa801682c70c3c00b41598626005a0aac351002d04961a6801681cb0d2c00b407380e6005a06ac311002d034e26e80168197138c00b40bd86ae005a051c359002d026e197801680bf0cb400b404b857e0902023c0ad008e034c465404781a6011c217809b01460fd4025806300d20fbc49083e309d623bc7768427064e10743d9805f02ea09ec76d916304c5012e023804b01460ae405e8a510142450c327871d072102f604d80470096028c05e80cb07b502f615c80170ab6294405e8099238a032e29484130c7e0e4205ec01701aa0a32051c0d314b9026e04d87b3008e3dec16b88cb1e16297204dc0a300d6005c04d804b008e02f406988cb1d8e032a069c04b008e11548c686b90b22037c36288cd0e2a2c0a05ec04701aa012c42e882f1245028e02582750096011c0518c6314b9028e02580471366028a04dc04b00d2011c04d80a398c6232a04dc04b00d209e404d89b314b9026e025804700d2318a025c0470b36196406f804b01a61942025c3eb008e012c04d83e309d619642e986a107ea02f41bd824f0b4e09ec283838d0c8205b204dc0470cb20fd405e86b90d8a1c540b1837a8107234c07f81268097166c32c804701be028c00b40478096166c23983eb008e194403483ed0d42097c0468329021a026c80183a5002e1adc33b80831d5d026e3288069011a0ca40868fe701363e247a78e210bc21a94018409b8cfa1944034808d0652097c350801707aa0b1402783e91b5a1ecc0ac8300811b418c205828e808f012c1f586590ba6166c06f84730d42011c194865d020a405c81590631e1a193431f85990816105c3d98683051e305c031801704b613ac33e8e5d0f0a19da023c10d00960fac32c85d30b36037c23986a1008e1ecc0db88d31b5a092c65284370e3a084c04c80a1049a31a433b8017074a3724352844b02f5011e025859b08e60434163808d01be1a842d3829d232609ec170809b084e3acc2ca81551fa60644294867701ca425431f870f02c6011c12d816d002e0b0c0924163821a0b1c04686a10136162c32c867d20d6073a072c6770d42058c1e583a50cf9012e0bf804b106620c452c853514ad012e0258fad13d227ac3eb87db0a69012e1f680df021a060402580e5003e09d480183a5002e1adc63481930c7e0cdc1ee836922ca109c86a40e58302037c13a80e5009606040c6827507be0cac8d982e30a521a2465d83c0831b012c0cb8275031a064a0cbc819102e14d4522419394a2208c4138534831b47f420b8e668097060406f8a5d04ea012c523818d0c86064c06684050b161b1a0c9c0df1d8603d450d840900c6248c3c29044831b037c072cc93002d012e422810d01be400c1d280e5002e0a1403586b718d2294c31f804b1bd21054059914283030ae415a87b3055a171c08685a704ea18840668181079a0bb418081c514a61adc00b825b1e9e3f9c10d81dd09ba0bda0c0c27504f60604491417f918a06340bf865c831b232c466915f0f66169c13a85d30ea63aec1718e69019a1a2c346841b080a396c38e858b160631a422b801704b622da0bfc10d055a233404688cb22be1ecc13a87530c4203340bf809b10ba060687d8a1a82ff188406c810d068e169c1f687530b2a0ffc10d817f0302087c0a6821d01d20f3421385bf08be0c041ad8ef5144906062d3827b20f6170c42e85650c51032e06f86dd01960ae42298a4682f706fc15140f9857a0b040cb80f882ef02142fb416f89d6005a0b2c3e7002d052e1f1801682672edc8a08bf8816f02dc55d80b3159102de05a80b71691048e5fa8baf01622caa08dc0ed056d044e0b2849081e70bfc0c58cff0aa23402068c1330442161205fc33b067e00d2030c10b04a601841d586b2812f1b8c56f4095872e448a048c0911942337c0c685c5197d02460c981891a061714676408382360a9a03fc3df002d013e38e8e2b1ea203d201bc0ad05b500b626184bf0781006600c8083012213f40008037041a079425b81b08033024403f8019009e05dc106814b016202540d6819b080e00b41b740918032013c03f8037016214e203fc0190106013c0bb803703d207bc0fb81f30c5a180c1068095030a01fc0e683150aba00b47fd86010cc206b434c8627046a1e9c103822707ea06042d8407f830a024464e87ff09e6140c2cf82fd09ea013425e8ffb0cc219a430d81bd017e09fc140851100fe1b3c2be822480ff127436c845a8033034419a81ef01a20cd40bb8573006e140402785a1031200642c6833f03ee14bc04b8ffa8033013c01b85010b420624026808301a20cd40f482f902ee15cc2c780010946)) (q (ReplayFast.packedGroup 6 0x594023817502cd017e006802102ca011c0ba816d0ada017c0308246812b07843dc819880c307c407c405f839e00848df800d02ca011c0ba856d005602040df81e7015a06a405a402b801a15b4064400d80560254004834f004201fc00380af029641b4094845f001a18842ea8179095a05d407281cf00be09f412a8257012e094a02fc5cf0b9a11fc184402b8042052c25681650056070c28e402b804205b40728175029605940bc817b0056073c1a78179015a086400f8dd303f20adc2ea81270c42025c36c802900be07b42f7405f803e017c0f982db04aa0182015c34f08be18541a38129025e042400f802303b202b483f80ed16ee0b6c0154179895a01da076c0ed23c9059e0b381fd006104ce1f9915301b608b2091c2230bd1035e2568080816b36646ce85511b35025e25684d880ef0fb47cc810280db12b405a4021804212b41cb8027032618c422f8027008611ac2b680270326010c1148404804315b403684b1050e0084040812902a6117c23581cf03ca079c0f481eb16320ebc09981a901f2170c0bc406d815a073c03b83c50ada0d3c04081e7037e07a404b845f00d9025e091812880db2c6409981a900da05da03bc56d07da101400f81ff01ae0c641a78081037a073c0f381bf03d2070c0e08b1904060c2417680ad08f21304076813900ee117c04b41bd81020d3c00f81bd090209640f58081008e073c0f281e703d2070c58c8309012e18241db81a8837b117c0adc1cf0431035e0ff840501ae010c1f6856d004e3c1407e808103d606fc056801f214a378c0e7815b037a08620ffc20f0af215dc10c41fd8aa2149a0fcc01301ae0ada0cfc4ad07f906460f481f7039e18b430c85550b6d017e2f7802880bb11e4236805d0b2e253c1cf83ff024d017602f847900ba007c23b82e080bf017c02e847708da067c1e3405f8002011c02f813f8c1e17d406482f480bf073c02ec001041a0e7c28b80811c46253c23c801f0736049c222836d0086079c0f481eb03ca06fc09f90a300861694164823100ba04e411580b680bb010c23684cd00ba017c176819083bb2c440588be6837b117c30541bb8d9a01fc0e881f71ed506761e48367070a1bdc35683270df644a400b41978d9a066a0b0c2dd0051053601d8e568247010c14140b7816e048a088c5a30b9503fe0d5860681cf017c00b40b5872e009a044c427030100de2a88100805717b414d8029805600a403487690eca022405688fb006e214429a88f8806f00a40158069006e39c403e402b805200dc015807d1ce20224014802b015a23ec30f88508057022413c802b05ce1a246f4834f015a039c05a80ff1da2225c21d821081cf022413c802b05ce1a3438e8391029a03341a780ad0052184c023811103ba101416985c108be044c1eb83d9037627644d9888c80570534066808904f20d3c0568029055a0ee42d3802b22de1a3438e83910222100c20283f70b82039c130817d1ddd00ae056808904f2007c0a680cd0772169c014846122de08742458211016a2c642a9803d0a2a05540158257045d0536044827921f603d2088c9e713662242053cb1901de1b3401d81030855022604485ab0052176c03480370ba2169c05683a1014e118c78e8143008e0e0429283d701be474c338803501de1c4c728866281df2c64366908b00ea0ef4222870a814f00a42ed8069014e472c03f804716321344077816115c903be01480370ba2176c053807f2396011c738852501be10c4077830506921aa4315917681df00a4053807f163202242d585db00d203bc18386631d22170c13b826081df00a42ed8069014e01fc58c8ae108be2cd2053c0ad074202242d58671014e059402391d30701029e3388089006e17442d380fd0c2647041b28524811300a42ed8069232a011c1a7852501be02240a583dd0a3219c2044c34f0a4a00a42ed9195008e02b41d08069006e17442d383450ce20da41cc8089084e107c366833105be2c641ec84d1166d022604480ad0742465402380290bb60d3c292806908c20d14338836907320c1401b85d11ed6376c0ff8099014e10c40888348814f07f41b4839902b2422c00b85c501520532044d195008e029c338845906d20f7436683bb07ba0da48ca819d0db500a601481ce805f09d407440298416011c017827b005202b404483810b561a8c28680a70ce211641ee816f0d9a0604703830502c6162c331842f0379029e1c080ad07420ec405080a6811300a4044819713ae03bc02382e50d123f944ef845921ea0f7436681431e1e3f2c44a40ef8d5e0d3c44a4089808e00bc13d85a70a1a00c42728089079e0b92044c50d04f61a2c3478e5b0dfe179c2c58e07099e02240b7402f806e17444c0802f008e02b41a788770272037c41c402f806e00a48ca8978805300dc0e780ef0ba22604014802e81df073c1bb893f01de14140184197815a27b2014c029015a260a095c50b020100de0008037025602b40cb915f069e225a0cbc037112a04ac0568047028627b42318bcb1c4a01fc4ef412b806e029e1a78524806f011c095823f015a04e401b83a11d4604c437c8671014e01fc3668381032e329404c8ddb078216ac2948f14814f04ac11f80ad02720b6c1ec80a683bb145c20191151d21074e0a5846083a30da40ab41cd82aa10aa0e2c03f1fbe02f42308e570b72) (ReplayFast.packedGroup 6 0xa4401440b38a9e47ea058c2f3005102ae8c98028814b153c84840a18a9e0e5204bc0290a9e426a048c54f2111023e2a78dd680df01bc014408b9ece00a203ec115005101ee2a7854c80f30a84014405f853e00a202ec10d0051011e1638028804309fc16d4015802a0c2438540018296000402e8b18800346540a583c50042000402f804700d60ddc57a8ac303f607a458240478132011c26882170c7a1c142af81e901e1017e0a583c500d605da000c34f07ba0004006845f068e17ac30a8449080210642fb8059815e016400a830880bb00040e740218002003401081df00f5008602e845f07ba000400681df073a0dac010805f222a086202fc14f02be0c2429b40218a7e12a408f8041029e0c242e4911505c2164c0608ee500410176000800d03be17aa02dc1cf16310006000916d0031000602d800102e604ba000c05d015a016c0b8800109ca0824758805f02e604a202fc11905dd0176040805b815a0174216805f00b607940f38153041a117c1a78079073a0bc41a381290272022c02182eb04f6099203cc5a70272125a02ec05d00b5017e02d805d08be04ea02ec45f025d016e000805b086a13940ed820d01fe006202dc435091600041c981db131a04da029c5670b6d01262b686d4805711141cc40218612137c0b7874b0855006e20c82aa80231c2c72b4009801a15b40e780010012004401181f303d2009c02480d50376307c84580810832014c0738017084e109420f809b015e006c0f180cf00420e9c2c3802904ce04e401584b280a7073c0008009004607a401380490ada02040e9812502c616e4069801f074e0fc402d842b01820ada024c04707b2003458c88d4804f008c0f480090ada012406b80268093008c0f480090002073c006856d0092307c230908b00a6005c0cd83ed00b602bc02e808080b716e402d405d82163f9a029c41f013602bc085808109de300489140498046003436683bb0156029400481cf00ea065c31d801f05d9008e004800d00460f041df81b7227a0ccc1b8818d004e11d425883e48047003460f8023002200240008047039e00342b6805304020764024805f00ba00d403c8189169901e65ef80b11705017e079911f1b4e33643618da50576025c8cd405d894e02f462a805d040501260088053040206fc01481d90382008c0048001008e073c006805f0092364c05b8b19017901260148153055e06a403e804921a6176485185d480bf00440008047039e00342b686730c6e02842fd8bdf17b22ffc5fe86ed1ff5014e01180110002011c0e7800d0ada0ab40f3805f00a619cc047863680bf017c029c56d001a073c00480110046024401a846100a601d403c809781661b0c5558096816706540c58a8919da025e2dd870a80f333645428ca1031e1c2c2dd8cbe80a702f47ef85b900a601e202fc1cf00be073c0f382ad004600440008047001a15b40478e610d123f940568860811f1f1c050863501722f7c5ec8bff17c634cc14a405f90b202b448f89ab1b5e00a4163807c804700440008047039e00341ec83d707a206dc0118201055a307c0158029059e0b1c02f808f10b2247c6d7807c811f09e4173868d0e3a01a407a80cd08d5017e33786730d0a19d43368163042a10bc33d402b808e0f641e883d700561a140b1867b1f4e196a015c3d1005601a413c82e70d1237a474680ad1186175c7674023801a307c0df802903ce07640e181530002011c1ec800d036e0f441eb81cf004619bc339868501aa058c4a78e2300d2037c33d812705b210bc066867501ee40ac31f4023801a000402383d9036e06fc01483d1039e008c015cfad10b1008e0df802903ce07640e18153001a000402383d9036e0f441eb8011004622cc06a894f1c4601a413c812705b2033446182b30885008e1ec82b1016e02f40b480b317ba2fdc0c790e48023025c015802903de0034000804700be0f640db81e503da00240e78011016a05f402383d902a2030c092808f00460bac1f991e4811f15b4154808f064a3f9c04040c387b205f480d83d107ae05440068017084e043c061808f02421a12061c17d02a2008c80d800d002e109c08782a9018619cc342816300d209dc33d91a70cb5030e006856d0242049c04080b701860e9c15982b10bb2230a05ac00d0002011c25684a70bc5004680d815103060044056800d020e04e405b4097801a0004023805f07b200240e7809680570034000804700be0f6400481cf0056025e26284cb2036005a015c1ed03ca0034000804700be0f640a88009039e406c04b8017094e00aa04bc3d902a215b404d8acb022a035c10d405f83de00240e7800d20360bea004c001008e073c006803f001207bc02f82fa80c31884014405f80860f641eb83d102b205ec0db814100be2452004c061007e000402381cf001a002404b815907b2420a04bc56d001a073c00080610012010c023863b012e0f641eb812502f605041dd805e812f00fc04880348013010c01f8009000e011c31d834f20de04940ac83bb012d018601f8001008e0034030906f02b101860e7856d001a00040238061007e0024003834f008e41bc0d680978dd202bc17d4061808600fc88f83d907ae05640bd814100be1b3431d83ba80bf0f441eb86850c420d3c0148dc1116500ae153806e80430b34233400d8056017c22f800d0042))) (q (q (ReplayFast.packedGroup 6 0x15b4004841f0bd201ec047809f00b90056001845f014202dc09585bb0b8a007c0398015007a17a40938de7021200c200ac565002a0004556407380e601c415b40db8142014c0d58b1880470d3c05b80ad0b7617147ce8ee5015e05c422f8023029a014e03580248047046477281730182036c02983f3022a466c00c8023047905ce021803b047905c67ce834f1dca02bc141803b0bed05a60a8803082cf069458c4157823202e209cc6cd00fe0602086c4ad01fe0022050c5c100050226064810922ad01f638580750076018203cc10d08be055a024c4ad014203fc09a4047808e0d3c03c4047815a011c6d78048808f01f40448046820304e40804001800205e20b2c19d020104de09b810081fb040400080fc82c700040c9415f8002066a0acc3410201055e123810082a70a9408040eb800203aa08ac115020105460008288829f0a2c0804147869204020a2c86d0201045e08b810080af0404000805680cb0194080414185a2040209fc74f020104c621e8100825f00043588100819f040400080ce8193040400080c8825b16a408040b98202000405c41219796040208fc95d0201046e7a28100822304c408040b3800202cc080410fa3a60402086c5e3020102960808001014902860508100812f000404b8100812304040008090821300040a2408f811e0402083cf150201040e76e810081ff04040008fe881f300046e940f78a660402078c50f02010396000869081c3000434340d580020502069c0010d0102fe000867e817b0f4c08040b787ae040203dc07b020102d6268810081630004329408b8abe0402044c0011ce23eb445c4047800202b4023804904ea022407288b88113000400782b9075a246413d8d5280fb00044d04079800222e203bc06300d606c2007c10100020f141eb83d107b2003c0568077004e28ec52484630d9a050c45c83ad123205bc0444077800204040078107019e00c2013c0010202041c364400f815a003a00ec2730439003e080800100fa007c1ec83d107ae0f140a1800f0d0a1a44340865301be073c3438069004e01dc831902b003a102c31f852901ee04d4066863a804f000408083d70ca60f4434283d9078a19fc2528d051e1a092c04c8213036e07d4079400f820200041e283d900fa050c00f83d107ae022c51e88bb0d9a3eb406f805d016205bc0d6818100c601cc03c89a304de0ad462b8443085e033401381410a92003a058c10100020f5c045807d028622ec1e283d908c23eb41e88a3d003e246c13c806900ee268c15a80e1088610bc06681410da21014201817b017a16cc077407780c2000408085a700ba0f6436683c5016205fc0d684a70086374c03b80d3085602d408682ea816300ec07740798002169c13d80791c0d022e0808001078a0f6403e8143003e0f441eb808b117222cc8af86cd10fa169c058885702de09ec0d681811c0e01cc03ccdd300f2046c09640b1820200041eb915f10fa0f641e888b30ba60f1413c80691d9e0acc07f844b0137055c0fb81348117040400083d7075a022c48c87730ee214d2045c10100020f141ec83d107ae05bc045809b0b4e09ec2e58dd303021b3451d8813102214d204dc0011b5e26843d587a90a69022e7d680608113005c031861e80fb0f142314079800239fa02ccb190069014e2158ddf07e6036c081404980022922015c0cd00c1006e223844900f1005658c807501360602000c0530002012400a8053000207ac00481d9073d0056080805300b20004040840100fa0f6400a823d00be051a00ac10107b2014c0e78001003600ac01f816300ea0054772810280570004029801b005501f602981cf01021004000801b00fa0224015c02b02a618ca044c00100a6006c01f8075096a005203ec05300b2000403e823d00be0bea03ec15f0201017e0fb800880a7040409080f9017e083400c807100e6068400080890b6e014c0f384ad116a022c03e80b100be0314030408b80020484080820d003206840448053095a16dc77a80b68113000405f820d0032068408080590322074409080f10356022430c85550c5a121408881388113000405f820d0032040402c812101aa03e403881ab03ce047c25688b5011200ac0c0842507660424087808b16ed048610680190342040402c8001027d02fe10680bf0342006205fc10107b20164000848302020f6400085b7041a000409780bf03560c1408083d900b207ac2f186e702420912097c10107b2053c0f5810100b200042a285e309fa04ba05ec27900d2098202cc00102b2006c02c81af02a202f4015839f0c66128c0a9c03b002a01d20a8c1af163101660ac800100b2051e1be82fa80b3000400d815303ee0d3c0a3800909463bd40158151116a3abc02c415f800241ba0acc20d035e00620a9c001034608340244151800211341cc414f800216da0a5c1eb001104ee04d835e8273153c0eb40538a9e014a09bc54f040503f62a780fc80531b84014412f8a9e067a092c2cb005104862a781da823f153c2b341158a9e1322087c61d005104361b9802882170724014410984fe134a083c54f0a0903fe1f0802881f3153c0e540f389d200a202bc54f04fe015a078c54f09cd03968e1802881af09fc36040d58a9e1392067c54f0d49027e13f809e8193153c7f340c3825e00a205cc54f0afd02de13f838e816b) (ReplayFast.packedGroup 6 0x8c00a80ad0012073c2ef80b70b3a04ac0178667000609dc0188375001a014a017c009015a073c2ef8069002a050c8b884fe802b073c00480ad002a0d0c27f401580460024056859d0256118c2ef8069002a1ca433a807f163202d42ee8ae715ca199c0529113026d006601184330706151200ac01900ba00541a34019801202b400bc0270b39005602e8009002a005c056859d0006006404485bf08c2003401185bf016e00242ce812b0006412c13b85df02de06bc03582508033008c05b80090b3a04ac471845f006203242518667017216445584017815a008c02e8009002d0056011805d001200540b080178b3a097434a80031ef604ac05b86670192412a00ac5a7024a008c02e80090b3a000c09585cb016e02248258277039e177a005c023016e061402c400980160054004801708be2c640e7802302a2033c86b4017804600640a080168033054400bc01500b6002600b8151039e005c28380150016002403f816d00a600642e9802f006d0066011801500c6002c05b81430a26196c07b8b668013008c00b80b70be211840048019019616e405980ff09f604d401e80470cb603dc557403d8046002c2f880170012006406580ff016613ec09a84cf00a6141c2e98153006f093c33d4009814a05440248101001100660118017007a00dc00a800b02860604033842500fa006400a8063011900f620f8001030100de00581430a26005c00a85f1007e10942cc818120c6017404b40178046005400580b7028617c400b845f007a012c01b8aad004a073c306803f0b4a169c2dd9009047500de025803d0016005400b85f1019e073c01180cf0286144c22f80b70c1a00dc01f84250b4e16ec0c08693012a002413881f51a9900fe2b2807d0e2600fc0338056806f008c03180b70846108455580a7006e2d9c32d404b804600f4005801708be00540b785b9038a0dfc023c00b0286144c00a8063011a01f201ec023005304ac01840258282008a00bc0230016050c230807f002e144c00cc10f0cdd005e011801508c2028c03f80190cb6051403280168033008c00a8461014605b403f812b1566368c00c802308ae0514815804b06f2011a00cc0230032005e02e81270052056a00ac0230016005403580b71fe6008c005801500d61184532803d001a2cd400b830702562d1402980550172009402e405580062a4a029c4030232032201ec151019e2d1200bc02314ca2cd4183865708063a442ca815704a1005601180170016117c0298019001a04ac03f803d016e005402a84cf02de032c3398069011629945a286f9017240ac02e405586be36ac0508f3880a7008c00b807f0016117c01e80df016e050c2f8865b06ce03dc088814f212a1afc04a86bb0c7e110439285f3081645dc306816f0ad1005e01180b7002e014c36f816f22561832029c023007a02dc32d8065006a01a42914017804600f405b812b08ae174c02a8053006a01a4339816f000608f400b8427084a172c2c580f90bca020c387866d205602aa029c6cd02fe0124018403d8046002c05b81430a2604bc01e805300aa19bc36686df02fe05bc024863700d22ce202ac02308ae03dc0b2814902a5014e22f807f002a19ba01ec023016e01ac04240258bae002c0a1852b01ae037c35a81050c9a193c08d86830e3a19ec60b807e80170d3c0058025005e00f433740478046174c22b812b016e1aac38783890bca0c142c58e9109d900f601180c320561c3c09f402f821e008a012c5130cb6051406140158046174c22b812b06ce054c08b84cf0d561c3c1c285e5060a162c6d5835e801700bc097802508c61194005803d0a560fb431880110b66005201ec5130ba604bc127400b8a26174c012806b025e002c127852a80171a7c28983ed0016098409e826d066603b42a1402f804a037c01780cd11ba18fc81580c2805f01ac2188055051e0172012c07f08c5008e01180b1008e008e001800f005e008c007800b01d1008e0138277039e038200cc1510239000e00185bb004e028400c85c51d2210142b6800d08c60464064808103d601e200cc0230032123c0948053007a00940e640538006009c01180190b8a04a400680530aae0d7a029cee50c2a123c213834f076a17da012c03b0181008e001845f0033000c2e28019001e009c0508005038e15ec25a80d50e1604ac01881df2336103c01d82390921006600580a104d2009c0068305001e0ba40e3868b01aa04ac3d740159d22101406c806d0061002e05080030b76002c00a834f015a03942e9826901a6037c7a6800f01aa0fb4748840501b2033400c827b017e32946d680eb0e3a01fc03b80f4803303842b28069003200340124015801602b407280a104d210c41a780d301be19247a6863f0c8a035475186a71d2202fc182827b028e0382005c0030b7600540058463091e01fc01e8019001a008a01ec70b029a04a2011c0150016118c03f80030b8a155a005c0150142000c05b812b0b8a117c011803d00ce002c0b3805280170284001812b016e117c0188109004616ec0298b1904f601cc005803b024501ce0998010807b00c425681630091008e09580a1007a101200ac12b0142005474884050046118c01ec119019200c2011c0fd001a05b400c40158142000c01181290142000c01180b7015a171422f80db002a006411e801701ce)) (q (ReplayFast.packedGroup 5 0x560018924802709d4004401185660022006c00310bd002e00188c0800f000c44240058006233a000c07f183e0014000863b01350006002800d0dde1b34008800700021b7c0bf815f01f215b41f6800701da171406840018006002400380050dde1b34000807100a203bc00584210bfa03b442f88cf012a10ea008c0050d9a004401d804302fd00460118003000a02dc3778001001a1d5c366801102fe1b7c0af80f9009215b417680810b8a021c12281dd177d004600681cf00e9001601180090006007c05b8001183e01ac4b08275006a231c1f684610e26013c72b80110d1a004c199805105ce16b407685fd0129000601180090002001405b8017028215b4022804103aa006400a82b1021603cc05481cf0896031410290fe803307cc02081f5036e0f04212801102b1005e0118009000a000405b800d0ada18ec03082b1002a07cc0fa83be802b008c6c88d9507062eba002c0910003008c05b81a7000a005400084ad02ae001400a84ad0c76005c07f83be802f003402f8004802b0204006814b000b002401180b7001a001406382ad0562006c0ec837e80172c640db40058046002405b800d000a00540ec8545081e15041908039013a1bc400582b1096607b422881b30dd6061c0c2848306ea414c01685bd0946037409b86ca8017008c00480b7064215140068f8f0cd637e40ae827306ea002c37785c50271005601180b7003200c2006c151004900160048023016e07cc00282b1096500160118009016e07cc2a2840f09660ad4002803503de11440c4804d02d60572002c023016e02640318051000a02ec31e8705001a044c0a68138801b008c05b84cf0032022a002d1d900c1000e01180b7004600a40118003000a10cc00b8545004e0764049800d0029001600b80a5004e073c58c80370009005600180150641005e013810c802b008c01381b50372040c27a87170dfe041a006c0330212009c335869b03be103c250830b07ea455c0e340038012009c0068017005e008422f856303b2077c16a8509002a19ac6fc815d00060072010c0c3004601fc00b8027001a04b4267803d02aa0d1c2328027069e1124094803b03b2073c80d856500ea422c10085ff01da008201ec615069e04ec05785f6806f128c09b402f80d6009c015c1cf1632038a00bc0230012009c00680a5069e14a407f84f70956128c748802b002e00bc08387030c8e00dc46486490f9609a470389ae806f008c08386fb1cb604fa017c54b01f900ae0118529004e01fc083807b02c21bec72d8102802f008c29481070df61af472d83fb020600aa00ac023004e092429680931fe1002600480ad002e) (ReplayFast.packedGroup 3 0x36000400c806b005500061a780ad00060014001800100160084003800f0036169c0e7800d004a0ab4008806f088e01f2001c01b000202b400980170012073c001401381be003c031801f0262005431a8ebf0046102400980fa801f006c0e7834f001e000a00ac01b000218fc3228de90c7200740988161002d003e00a800f00d2021200ac34f0036073c00180690751000e0008003001a007c05680148037006c0b44023a1ce008a004c3ad0011009621d800880430484004401f823e002200ece8d0011006e0788022803302f401140038006247200bc00314a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29906 : (runProg 6 (evenMask 217) (s29906,get4 s29906 0) p29906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h87 h88 h90 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1200 87),(R Z5766 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z7169 u64 64),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u1 Z195 1),Z5252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1477,Z6298,Z1477,Z1477⟩,⟨(R u113 Z2516 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R u45 Z631 45),Z5375,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6809 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2719 113),Z7554,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨Z982,(R Z5661 u126 126),Z982,Z982⟩,⟨Z1960,(R (R Z6950 u30 30) u70 70),Z1960,Z1960⟩,⟨(R u113 Z2924 113),(R Z7788 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1302 u90 90),Z5795,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2233 107),Z7246,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3324⟩,⟨⟨(R u8 Z309 8),Z5273,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1516,(R (R Z6598 u30 30) u64 64),Z1516,Z1516⟩,⟨(R u49 Z2532 49),Z7405,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3652⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z5413 u126 126),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1780,(R Z6851 u30 30),Z1780,Z1780⟩,⟨Z2783,(R (R Z7604 u30 30) u64 64),Z2783,Z2783⟩,Z3882⟩,⟨⟨(R u88 Z1027 88),(R Z5685 u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1996,(R (R Z7002 u30 30) u70 70),Z1996,Z1996⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7828,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4715 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1362,(R Z5826 u126 126),Z1362,Z1362⟩,⟨(R u45 Z2311 45),(R Z7296 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3433⟩,⟨⟨(R u65 Z434 65),(R Z5296 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1591,(R Z6727 u70 70),Z1591,Z1591⟩,⟨(R u113 Z2603 113),Z7449,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩,⟨⟨(R u78 Z806 78),Z5463,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1856,Z6875,Z1856,Z1856⟩,⟨(R u87 Z2828 87),(R Z7735 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4219⟩,⟨⟨(R u87 Z1071 87),(R Z5715 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2047 u111 111),(R (R Z7030 u64 64) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u124 Z3091 124),Z4516⟩⟩,⟨⟨⟨Z139,Z5207,Z139,Z139⟩,⟨Z1408,(R Z5994 u30 30),Z1408,Z1408⟩,⟨(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R Z7325 u16 16),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112)⟩,Z3500⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5325 u126 126),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6772 u16 16),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u124 Z2665 124),Z7480,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3793⟩,⟨⟨(R Z930 u90 90),(R Z5486 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1888 u108 108),(R (R (R Z6923 u16 16) u30 30) u70 70),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2867,(R Z7771 u30 30),Z2867,Z2867⟩,Z4256⟩,⟨⟨(R u88 Z1136 88),Z5737,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u112 Z2083 112),(R Z7098 u30 30),(R u112 Z2083 112),(R u112 Z2083 112)⟩,(R u109 Z3151 109),(R Z4548 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4608,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5772 u126 126),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u43 Z2212 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z233 65),Z5258,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1489 u30 30),Z6378,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2520 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5381,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1754,Z6833,Z1754,Z1754⟩,⟨Z2736,(R Z7579 u30 30),Z2736,Z2736⟩,Z3861⟩,⟨⟨Z992,Z5665,Z992,Z992⟩,⟨Z1966,(R (R Z6962 u30 30) u70 70),Z1966,Z1966⟩,⟨Z2942,(R Z7792 u30 30),Z2942,Z2942⟩,Z4341⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4666 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1310 26),Z5801,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2240 107),(R Z7257 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3337⟩,⟨⟨Z344,Z5278,Z344,Z344⟩,⟨(R u78 Z1553 78),Z6638,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2552 113),Z7412,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3660⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),Z5445,(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨(R u43 Z1789 43),(R (R Z6855 u30 30) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2787,(R Z7688 u30 30),Z2787,Z2787⟩,Z3886⟩,⟨⟨Z1031,(R Z5691 u126 126),Z1031,Z1031⟩,⟨Z2020,(R (R Z7006 u30 30) u70 70),Z2020,Z2020⟩,⟨(R u107 Z3037 107),(R Z7836 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4481⟩⟩,⟨⟨⟨Z88,(R Z4730 u126 126),Z88,Z88⟩,⟨Z1382,(R Z5837 u126 126),Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z7303 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩,⟨⟨(R u65 Z449 65),Z5302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1610,Z6740,Z1610,Z1610⟩,⟨(R u113 Z2613 113),(R Z7454 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R Z6893 u70 70),Z1863,Z1863⟩,⟨(R u87 Z2832 87),(R Z7739 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4226⟩,⟨⟨Z1093,Z5719,Z1093,Z1093⟩,⟨Z2052,Z7047,Z2052,Z2052⟩,(R u124 (R Z3101 u108 108) 124),Z4522⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5213,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1413,(R (R Z6066 u30 30) u70 70),Z1413,Z1413⟩,⟨(R u49 Z2495 49),(R Z7343 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3519⟩,⟨⟨(R u107 Z556 107),Z5354,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6776 u16 16),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u124 Z2672 124),(R Z7492 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3810⟩,⟨⟨(R Z934 u90 90),(R Z5492 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1918 109),(R (R Z6928 u16 16) u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u88 Z2873 88),(R Z7776 u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4271⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z5748 u126 126),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2098 u72 72),(R Z7138 u30 30),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R (R Z3181 u30 30) u64 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4621,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5778,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u43 Z2217 43),Z7192,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u8 Z250 8),Z5262,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1498,Z6430,Z1498,Z1498⟩,⟨(R u49 Z2524 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R u109 Z659 109),(R Z5388 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,Z6842,Z1769,Z1769⟩,⟨Z2751,Z7593,Z2751,Z2751⟩,Z3874⟩,⟨⟨Z999,Z5671,Z999,Z999⟩,⟨Z1970,(R (R Z6983 u30 30) u70 70),Z1970,Z1970⟩,⟨(R u26 Z2965 26),Z7797,(R u26 Z2965 26),(R u26 Z2965 26)⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1317 26),(R Z5812 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7261 u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3378⟩,⟨⟨(R u8 Z354 8),Z5284,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1575,Z6666,Z1575,Z1575⟩,⟨(R u113 Z2556 113),Z7420,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3677⟩,⟨⟨(R Z748 u16 16),Z5450,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6862 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2793,(R Z7698 u30 30),Z2793,Z2793⟩,Z4206⟩,⟨⟨Z1039,(R Z5703 u126 126),Z1039,Z1039⟩,⟨Z2026,(R Z7011 u70 70),Z2026,Z2026⟩,(R u107 Z3045 107),Z4488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5197,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1391,(R Z5848 u126 126),Z1391,Z1391⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7307 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3464⟩,⟨⟨(R u26 Z469 26),Z5315,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1614,(R Z6755 u30 30),Z1614,Z1614⟩,⟨Z2647,(R Z7458 u30 30),Z2647,Z2647⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5473,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R (R Z6908 u30 30) u70 70),Z1870,Z1870⟩,⟨Z2841,Z7744,Z2841,Z2841⟩,Z4232⟩,⟨⟨Z1105,Z5725,Z1105,Z1105⟩,⟨(R u8 Z2059 8),(R Z7060 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z3105,Z4529⟩⟩,⟨⟨⟨Z177,Z5218,Z177,Z177⟩,⟨(R u12 Z1421 12),(R (R Z6098 u64 64) u70 70),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2508 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R u12 Z567 12),(R Z5361 u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u88 Z1662 88),Z6787,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2682 49),(R Z7532 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩,⟨⟨Z960,(R Z5504 u126 126),Z960,Z960⟩,⟨(R u109 Z1931 109),(R Z6936 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u88 Z2881 88),(R Z7780 u30 30),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z4281⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5754,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7142 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1292,Z5789,Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R Z7218 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3318⟩,⟨⟨Z300,Z5268,Z300,Z300⟩,⟨Z1510,Z6546,Z1510,Z1510⟩,⟨(R u49 Z2528 49),(R Z7393 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R u78 Z698 78),(R Z5395 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1774,(R Z6847 u64 64),Z1774,Z1774⟩,⟨Z2770,(R Z7600 u30 30),Z2770,Z2770⟩,Z3878⟩,⟨⟨(R u88 Z1016 88),Z5679,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6995 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2999,(R Z7811 u64 64),Z2999,Z2999⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1327 26),Z5819,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2307 45),Z7280,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5290 u126 126),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1582,(R (R Z6722 u30 30) u70 70),Z1582,Z1582⟩,⟨(R u49 Z2576 49),Z7440,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3683⟩,⟨⟨(R Z773 u111 111),Z5455,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1837,Z6870,Z1837,Z1837⟩,⟨Z2815,(R (R Z7704 u30 30) u64 64),Z2815,Z2815⟩,Z4214⟩,⟨⟨(R Z1065 u23 23),Z5709,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2038,(R (R Z7021 u64 64) u70 70),Z2038,Z2038⟩,(R u124 Z3083 124),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5201,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1395,Z5859,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7319 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨(R u78 Z503 78),Z5319,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u87 Z1618 87),(R Z6766 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2652 u60 60),Z7474,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3765⟩,⟨⟨(R u26 Z894 26),(R Z5479 u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1882,(R (R Z6918 u16 16) u70 70),Z1882,Z1882⟩,⟨(R Z2861 u64 64),Z7759,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4248 u126 126)⟩,⟨⟨(R u88 Z1125 88),Z5731,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u8 Z2068 8),Z7076,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u109 Z3143 109),Z4538⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5248,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u12 Z1430 12),(R Z6253 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2512 113),(R Z7358 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5371 u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1670,Z6800,Z1670,Z1670⟩,⟨(R u113 Z2712 113),(R Z7536 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3826⟩,⟨⟨(R u87 Z969 87),Z5655,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1950,(R Z6940 u70 70),Z1950,Z1950⟩,⟨(R u88 Z2886 88),(R Z7784 u30 30),(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z4322⟩,⟨⟨(R u87 Z1189 87),Z5760,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2176,(R Z7151 u64 64),Z2176,Z2176⟩,(R Z3236 u64 64),(R Z4582 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4595,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5767,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z7171 u64 64),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u1 Z200 1),Z5254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,(R Z6314 u30 30),Z1480,Z1480⟩,⟨(R u113 Z2517 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨(R u45 Z633 45),Z5376,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6812,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2725 113),(R Z7556 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3831⟩,⟨⟨Z986,Z5662,Z986,Z986⟩,⟨Z1962,(R Z6953 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2928 113),(R Z7789 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4657,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1304 u90 90),Z5796,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2234 107),(R Z7248 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3325⟩,⟨⟨(R u87 Z340 87),(R Z5275 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1517,(R (R Z6599 u30 30) u64 64),Z1517,Z1517⟩,⟨(R u113 Z2549 113),Z7407,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z5414,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1781,(R Z6852 u30 30),Z1781,Z1781⟩,⟨(R Z2784 u126 126),Z7608,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3883⟩,⟨⟨(R u88 Z1028 88),Z5686,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2006,(R (R Z7003 u30 30) u70 70),Z2006,Z2006⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7829 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩,Z4477⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1365,Z5827,Z1365,Z1365⟩,⟨(R u45 Z2312 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3434⟩,⟨⟨(R u65 Z437 65),Z5297,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1604,(R (R Z6730 u64 64) u70 70),Z1604,Z1604⟩,⟨(R u113 Z2604 113),Z7451,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5464,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1859,(R Z6877 u64 64),Z1859,Z1859⟩,⟨(R u87 Z2829 87),(R Z7736 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4220⟩,⟨⟨(R u87 Z1072 87),Z5716,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2048 u111 111),(R Z7031 u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u124 Z3093 124),Z4517⟩⟩,⟨⟨⟨Z141,Z5210,Z141,Z141⟩,⟨Z1410,Z6006,Z1410,Z1410⟩,⟨(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R Z7327 u16 16),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112)⟩,Z3501⟩,⟨⟨(R u43 Z531 43),Z5326,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6773 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u124 Z2668 124),(R Z7482 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3794⟩,⟨⟨(R Z931 u90 90),Z5487,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1889 u108 108),(R (R Z6924 u16 16) u70 70),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2869,(R Z7772 u30 30),Z2869,Z2869⟩,Z4266⟩,⟨⟨(R Z1146 u70 70),Z5739,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u112 Z2086 112),Z7101,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R Z3153 u126 126),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4616 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5773,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2213 43),(R Z7184 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z237 65),Z5259,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1494,Z6410,Z1494,Z1494⟩,⟨(R u113 Z2521 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5382,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,(R Z6838 u64 64),Z1755,Z1755⟩,⟨Z2748,Z7584,Z2748,Z2748⟩,Z3866⟩,⟨⟨Z993,Z5666,Z993,Z993⟩,⟨Z1967,(R Z6963 u70 70),Z1967,Z1967⟩,⟨Z2946,(R (R Z7793 u30 30) u64 64),Z2946,Z2946⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4668 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1311 26),Z5803,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z7258 u30 30),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3339⟩,⟨⟨(R u87 Z345 87),Z5279,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6654,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2553 113),Z7413,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨Z724,Z5446,Z724,Z724⟩,⟨(R u107 Z1815 107),Z6857,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2789,Z7691,Z2789,Z2789⟩,Z4192⟩,⟨⟨(R u88 Z1032 88),Z5694,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2021,(R (R Z7007 u30 30) u70 70),Z2021,Z2021⟩,(R u107 Z3041 107),Z4483⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4732 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1383,Z5839,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z7304 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨Z455,(R Z5308 u126 126),Z455,Z455⟩,⟨Z1611,Z6742,Z1611,Z1611⟩,⟨(R u113 Z2617 113),(R Z7455 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5469,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1864,(R Z6897 u70 70),Z1864,Z1864⟩,⟨(R u87 Z2833 87),(R (R Z7740 u30 30) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4228⟩,⟨⟨Z1095,Z5721,Z1095,Z1095⟩,⟨(R u8 Z2053 8),(R Z7053 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u124 (R Z3102 u108 108) 124),Z4525⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5214,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1414 26),(R Z6074 u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2505 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3521⟩,⟨⟨(R u107 Z557 107),Z5355,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u88 Z1653 88),(R Z6777 u16 16),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u124 Z2674 124),(R Z7522 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3813⟩,⟨⟨(R Z957 u23 23),Z5493,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1924 109),(R (R Z6929 u16 16) u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u88 Z2875 88),(R Z7777 u30 30),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z4272⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z5749,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7139 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3182 u30 30) u64 64),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z5784 u126 126),Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R Z7193 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u112 Z3307 112) 124)⟩,⟨⟨(R u8 Z251 8),Z5264,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1499,Z6442,Z1499,Z1499⟩,⟨(R u49 Z2525 49),(R Z7379 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u109 Z660 109),Z5389,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,Z6843,Z1770,Z1770⟩,⟨Z2754,(R Z7597 u30 30),Z2754,Z2754⟩,Z3875⟩,⟨⟨Z1003,Z5672,Z1003,Z1003⟩,⟨Z1972,(R Z6988 u70 70),Z1972,Z1972⟩,⟨(R u124 Z2975 124),Z7803,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1321 26),Z5813,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2299 45),(R Z7263 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3380⟩,⟨⟨(R u8 Z357 8),Z5285,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1576,(R Z6697 u64 64),Z1576,Z1576⟩,⟨(R u113 Z2557 113),Z7434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3679⟩,⟨⟨(R Z749 u16 16),(R Z5452 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z6863,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2795,(R Z7700 u30 30),Z2795,Z2795⟩,Z4208⟩,⟨⟨Z1042,Z5704,Z1042,Z1042⟩,⟨Z2028,(R Z7012 u70 70),Z2028,Z2028⟩,(R u124 Z3079 124),Z4498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5198,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1392,Z5849,Z1392,Z1392⟩,⟨(R u45 Z2334 45),(R Z7310 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z5316,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R u87 Z1615 87),Z6758,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2649 u60 60),(R Z7459 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z6911 u70 70),Z1875,Z1875⟩,⟨Z2843,(R Z7747 u64 64),Z2843,Z2843⟩,Z4238⟩,⟨⟨Z1114,Z5726,Z1114,Z1114⟩,⟨Z2061,(R Z7064 u16 16),Z2061,Z2061⟩,(R u45 Z3108 45),Z4530⟩⟩,⟨⟨⟨Z183,(R Z5220 u126 126),Z183,Z183⟩,⟨(R u26 Z1424 26),Z6182,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2509 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩,⟨⟨(R u12 Z579 12),Z5362,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u88 Z1665 88),Z6790,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2688 49),(R Z7533 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3820⟩,⟨⟨(R Z962 u23 23),Z5505,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1936 109),(R (R Z6937 u30 30) u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u88 Z2882 88),(R (R Z7781 u30 30) u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4283⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z5755,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7144 u30 30) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3232 u64 64),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4636,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1293,Z5790,Z1293,Z1293⟩,⟨(R u43 Z2224 43),Z7238,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3319⟩,⟨⟨(R u8 Z304 8),Z5269,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1513,(R Z6578 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2529 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨(R u78 Z700 78),Z5396,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1775,(R Z6848 u30 30),Z1775,Z1775⟩,⟨Z2779,(R Z7601 u30 30),Z2779,Z2779⟩,Z3879⟩,⟨⟨(R u88 Z1020 88),Z5680,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6996 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u43 Z3011 43),(R Z7814 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z5821 u126 126),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u45 Z2308 45),(R Z7289 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3397⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5291,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1584,(R Z6723 u70 70),Z1584,Z1584⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩,⟨⟨(R Z774 u111 111),Z5457,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1849,Z6871,Z1849,Z1849⟩,⟨Z2818,(R Z7729 u64 64),Z2818,Z2818⟩,Z4216⟩,⟨⟨Z1067,Z5710,Z1067,Z1067⟩,⟨(R Z2043 u111 111),(R Z7023 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u124 Z3085 124),Z4510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5202,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1398,(R Z5862 u126 126),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5320,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1621,(R Z6769 u16 16),Z1621,Z1621⟩,⟨(R u124 Z2659 124),Z7475,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3767⟩,⟨⟨(R u26 Z901 26),Z5480,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R Z1884 u108 108),(R (R Z6919 u16 16) u70 70),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7765 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4250⟩,⟨⟨Z1128,Z5732,Z1128,Z1128⟩,⟨Z2076,(R Z7086 u30 30),Z2076,Z2076⟩,(R u109 Z3145 109),Z4539⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5249,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u124 Z1448 124),(R Z6254 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2513 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5372,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u88 Z1671 88),Z6802,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2713 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩,⟨⟨Z970,Z5656,Z970,Z970⟩,⟨Z1955,(R Z6942 u70 70),Z1955,Z1955⟩,⟨Z2887,(R Z7785 u30 30),Z2887,Z2887⟩,Z4323⟩,⟨⟨(R u87 Z1190 87),Z5761,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2177,(R Z7157 u64 64),Z2177,Z2177⟩,Z3237,(R Z4584 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4605,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5768,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z7175 u16 16),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u1 Z206 1),(R Z5256 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1487 u30 30),Z6326,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩,⟨⟨(R u45 Z634 45),Z5378,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z6817 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2726 113),Z7558,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3832⟩,⟨⟨Z989,Z5663,Z989,Z989⟩,⟨Z1964,(R Z6960 u70 70),Z1964,Z1964⟩,⟨(R u113 Z2934 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4332⟩⟩,⟨⟨⟨Z35,Z4658,Z35,Z35⟩,⟨(R Z1305 u90 90),Z5798,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2238 107),Z7251,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3327⟩,⟨⟨(R u87 Z342 87),Z5276,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1518,Z6606,Z1518,Z1518⟩,⟨(R u113 Z2550 113),Z7408,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R Z5417 u126 126),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1782,(R Z6853 u30 30),Z1782,Z1782⟩,⟨(R Z2785 u126 126),Z7627,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3884⟩,⟨⟨Z1029,Z5687,Z1029,Z1029⟩,⟨Z2017,(R (R Z7004 u30 30) u70 70),Z2017,Z2017⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7833,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩,Z4479⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1371,(R Z5833 u126 126),Z1371,Z1371⟩,⟨(R u109 Z2322 109),(R Z7299 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3436⟩,⟨⟨(R u65 Z440 65),Z5299,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1607 87),(R Z6732 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2605 113),(R Z7452 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5465,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1860,(R Z6880 u64 64),Z1860,Z1860⟩,⟨Z2830,(R Z7737 u30 30),Z2830,Z2830⟩,Z4222⟩,⟨⟨(R u87 Z1082 87),Z5717,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R (R Z7033 u64 64) u70 70),Z2049,Z2049⟩,(R u124 Z3096 124),Z4519⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5211,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1411,(R Z6026 u64 64),Z1411,Z1411⟩,⟨(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R Z7328 u16 16),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112)⟩,Z3506⟩,⟨⟨(R u107 Z551 107),Z5352,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6774 u16 16),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u124 Z2669 124),Z7483,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3799⟩,⟨⟨Z932,Z5488,Z932,Z932⟩,⟨Z1890,(R (R Z6925 u16 16) u70 70),Z1890,Z1890⟩,⟨(R u88 Z2870 88),(R Z7774 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4269⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z5741 u126 126),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u112 Z2089 112),(R Z7128 u30 30),(R u112 Z2089 112),(R u112 Z2089 112)⟩,(R Z3179 u64 64),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5775,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u43 Z2214 43),(R (R Z7187 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u65 Z239 65),Z5260,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1496,(R Z6414 u30 30),Z1496,Z1496⟩,⟨Z2522,(R Z7372 u16 16),Z2522,Z2522⟩,Z3616⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5383,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1756,(R Z6839 u30 30),Z1756,Z1756⟩,⟨Z2749,(R Z7588 u30 30),Z2749,Z2749⟩,Z3868⟩,⟨⟨Z997,Z5668,Z997,Z997⟩,⟨Z1968,(R Z6968 u70 70),Z1968,Z1968⟩,⟨(R u26 Z2953 26),(R (R Z7795 u30 30) u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1315 26),(R Z5805 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2244 43),(R Z7259 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3372⟩,⟨⟨(R u87 Z346 87),Z5281,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1572,Z6658,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R Z7414 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨(R Z746 u16 16),Z5447,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z6858,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2790,Z7695,Z2790,Z2790⟩,Z4194⟩,⟨⟨(R u88 Z1033 88),(R Z5696 u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2022,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2022,Z2022⟩,(R u107 Z3042 107),Z4484⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5193,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1387,(R Z5841 u126 126),Z1387,Z1387⟩,⟨(R u109 Z2326 109),(R Z7305 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨Z459,Z5309,Z459,Z459⟩,⟨(R u87 Z1612 87),Z6744,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2626,(R Z7456 u30 30),Z2626,Z2626⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5471 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R Z6898 u70 70),Z1866,Z1866⟩,⟨Z2834,Z7742,Z2834,Z2834⟩,Z4229⟩,⟨⟨Z1101,(R Z5723 u126 126),Z1101,Z1101⟩,⟨Z2055,(R Z7058 u16 16),Z2055,Z2055⟩,(R u124 (R Z3103 u108 108) 124),Z4527⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5215,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z6078 u70 70),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u113 Z2506 113),(R Z7349 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3524⟩,⟨⟨(R u107 Z558 107),Z5356,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u88 Z1656 88),(R Z6784 u30 30),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2677,Z7525,Z2677,Z2677⟩,Z3816⟩,⟨⟨(R Z958 u23 23),Z5495,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z6930 u16 16) u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u88 Z2876 88),(R Z7778 u30 30),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4274⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z5752 u126 126),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7140 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3183 u30 30),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1255 26),Z5785,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2221 43),Z7196,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u112 Z3309 112) 124)⟩,⟨⟨(R u8 Z263 8),(R Z5266 u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1501,(R Z6446 u64 64),Z1501,Z1501⟩,⟨(R u49 Z2526 49),(R Z7388 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R u109 Z663 109),Z5390,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,Z6844,Z1771,Z1771⟩,⟨Z2757,(R Z7598 u30 30),Z2757,Z2757⟩,Z3876⟩,⟨⟨Z1004,Z5676,Z1004,Z1004⟩,⟨Z1975,(R (R Z6992 u30 30) u70 70),Z1975,Z1975⟩,⟨(R u124 Z2986 124),Z7804,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1322 26),(R Z5816 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2300 45),(R (R Z7264 u30 30) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨(R u8 Z360 8),Z5286,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1578,(R Z6698 u64 64),Z1578,Z1578⟩,⟨(R u113 Z2558 113),(R Z7435 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨Z750,Z5453,Z750,Z750⟩,⟨(R u107 Z1830 107),(R Z6868 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2809 u23 23),(R Z7701 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4210⟩,⟨⟨(R Z1063 u23 23),(R Z5707 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2029,(R Z7013 u70 70),Z2029,Z2029⟩,(R u124 Z3080 124),Z4500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5199,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1393,(R Z5852 u126 126),Z1393,Z1393⟩,⟨(R u45 Z2335 45),(R Z7315 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z5317,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u87 Z1616 87),(R Z6763 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2650 u60 60),(R (R Z7460 u30 30) u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5475,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R Z6916 u64 64) u70 70),Z1876,Z1876⟩,⟨Z2846,Z7754,Z2846,Z2846⟩,Z4240⟩,⟨⟨(R u88 Z1122 88),Z5728,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u8 Z2062 8),(R Z7065 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u45 Z3115 45),Z4531⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5221,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z6198 u30 30),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u113 Z2510 113),(R Z7354 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5363,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u88 Z1666 88),(R Z6792 u64 64),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2694 49),(R Z7534 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3821⟩,⟨⟨(R u87 Z967 87),(R Z5508 u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1939,(R Z6938 u70 70),Z1939,Z1939⟩,⟨(R u88 Z2884 88),(R Z7782 u30 30),(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z4312⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z5757,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2155,Z7146,Z2155,Z2155⟩,(R Z3234 u64 64),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4644 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1299,Z5792,Z1299,Z1299⟩,⟨(R u43 Z2225 43),(R Z7239 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3322⟩,⟨⟨(R u8 Z305 8),Z5270,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1514,(R Z6586 u30 30),Z1514,Z1514⟩,⟨(R u49 Z2530 49),Z7398,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨(R u78 Z703 78),(R Z5401 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1778,(R Z6849 u30 30),Z1778,Z1778⟩,⟨(R Z2781 u126 126),(R Z7602 u30 30),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3880⟩,⟨⟨(R u88 Z1022 88),Z5681,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6997 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u43 Z3016 43),(R Z7816 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5822,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2309 45),(R Z7293 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5292,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1585,(R Z6724 u70 70),Z1585,Z1585⟩,⟨(R u49 Z2588 49),(R Z7444 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3686⟩,⟨⟨(R Z775 u111 111),Z5458,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1850,Z6872,Z1850,Z1850⟩,⟨(R u87 Z2822 87),(R Z7733 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4217⟩,⟨⟨(R Z1068 u23 23),Z5711,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2044 u111 111),(R Z7024 u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u124 Z3087 124),Z4512⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,(R Z5871 u126 126),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7322 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3496⟩,⟨⟨Z512,Z5321,Z512,Z512⟩,⟨Z1625,(R (R Z6770 u16 16) u30 30),Z1625,Z1625⟩,⟨(R u124 Z2662 124),Z7476,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3773⟩,⟨⟨Z906,Z5481,Z906,Z906⟩,⟨(R Z1885 u108 108),(R (R Z6921 u16 16) u70 70),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7769 u30 30),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4252⟩,⟨⟨(R u88 Z1132 88),Z5734,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u112 Z2077 112),Z7087,(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u109 Z3147 109),Z4540⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5250,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z6258 u16 16) u30 30),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u113 Z2514 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5373,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6803,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),Z7552,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3828⟩,⟨⟨(R u87 Z979 87),Z5657,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,(R Z6943 u70 70),Z1956,Z1956⟩,⟨Z2893,(R (R Z7786 u30 30) u64 64),Z2893,Z2893⟩,Z4324⟩,⟨⟨(R u87 Z1193 87),Z5762,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,Z7159,Z2178,Z2178⟩,Z3242,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4607,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5770,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R Z2206 u110 110),(R Z7178 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u65 Z232 65),Z5257,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1488 u30 30),Z6350,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2519 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5380 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,(R Z6830 u30 30),Z1742,Z1742⟩,⟨Z2734,(R Z7560 u64 64),Z2734,Z2734⟩,Z3854⟩,⟨⟨Z991,Z5664,Z991,Z991⟩,⟨Z1965,(R Z6961 u70 70),Z1965,Z1965⟩,⟨(R u113 Z2937 113),(R Z7791 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4659,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1309 26),(R Z5800 u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2239 107),Z7255,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3328⟩,⟨⟨(R u87 Z343 87),Z5277,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u78 Z1548 78),Z6630,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2551 113),(R Z7410 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z5444,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1784,(R Z6854 u30 30),Z1784,Z1784⟩,⟨(R Z2786 u126 126),(R Z7629 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3885⟩,⟨⟨Z1030,Z5689,Z1030,Z1030⟩,⟨Z2018,(R (R Z7005 u30 30) u70 70),Z2018,Z2018⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7834,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩,Z4480⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4720,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1381,Z5834,Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R Z7302 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3437⟩,⟨⟨(R u65 Z446 65),(R Z5301 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1609 87),(R Z6739 u30 30),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2612 113),(R Z7453 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R (R Z6892 u30 30) u70 70),Z1862,Z1862⟩,⟨(R u87 Z2831 87),(R Z7738 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4224⟩,⟨⟨(R u87 Z1083 87),Z5718,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R (R Z7035 u64 64) u70 70),Z2050,Z2050⟩,(R u124 (R Z3099 u108 108) 124),Z4520⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z5212,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1412,(R Z6027 u64 64),Z1412,Z1412⟩,⟨(R u49 Z2491 49),(R Z7330 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3517⟩,⟨⟨(R u107 Z554 107),Z5353,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6775 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u124 Z2671 124),(R Z7485 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3800⟩,⟨⟨(R Z933 u90 90),Z5490,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),(R (R Z6927 u16 16) u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2872,(R (R Z7775 u30 30) u64 64),Z2872,Z2872⟩,Z4270⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z5742,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u112 Z2092 112),Z7131,(R u112 Z2092 112),(R u112 Z2092 112)⟩,(R (R Z3180 u30 30) u64 64),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1240 88),(R Z5777 u126 126),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2216 43),Z7191,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z244 u70 70),Z5261,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1497,Z6422,Z1497,Z1497⟩,⟨(R u49 Z2523 49),(R Z7373 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R u109 Z657 109),Z5384,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z6840,Z1768,Z1768⟩,⟨Z2750,Z7591,Z2750,Z2750⟩,Z3873⟩,⟨⟨Z998,(R Z5670 u126 126),Z998,Z998⟩,⟨Z1969,(R (R Z6970 u64 64) u70 70),Z1969,Z1969⟩,⟨(R u26 Z2964 26),(R (R Z7796 u30 30) u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩,Z4353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1316 26),Z5806,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7260 u30 30),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3375⟩,⟨⟨(R Z348 u72 72),(R Z5283 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1573,Z6662,Z1573,Z1573⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨(R Z747 u16 16),Z5448,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z6859,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2792,(R Z7697 u30 30),Z2792,Z2792⟩,Z4196⟩,⟨⟨(R u88 Z1034 88),Z5697,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2025,(R Z7010 u70 70),Z2025,Z2025⟩,(R u107 Z3044 107),Z4486⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5196,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,Z5842,Z1388,Z1388⟩,⟨(R u109 Z2327 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3463⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R Z5312 u126 126),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u87 Z1613 87),(R Z6747 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2628,(R Z7457 u30 30),Z2628,Z2628⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R (R Z6901 u16 16) u70 70),Z1867,Z1867⟩,⟨Z2840,Z7743,Z2840,Z2840⟩,Z4230⟩,⟨⟨Z1102,Z5724,Z1102,Z1102⟩,⟨(R u8 Z2056 8),(R (R Z7059 u16 16) u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u124 (R Z3104 u108 108) 124),Z4528⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5216,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u12 Z1419 12),(R Z6086 u70 70),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2507 113),(R Z7351 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3525⟩,⟨⟨(R Z559 u76 76),Z5359,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u88 Z1660 88),Z6786,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2681,(R Z7530 u64 64),Z2681,Z2681⟩,Z3817⟩,⟨⟨(R Z959 u23 23),Z5498,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R Z6935 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u88 Z2879 88),(R Z7779 u30 30),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4280⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z5753,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7141 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3184 u30 30) u64 64),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1280,(R Z5788 u126 126),Z1280,Z1280⟩,⟨(R u43 Z2222 43),Z7200,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3317⟩,⟨⟨(R Z272 u14 14),Z5267,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1509,(R Z6498 u30 30),Z1509,Z1509⟩,⟨(R u49 Z2527 49),(R Z7392 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨(R u109 Z664 109),Z5391,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,Z6845,Z1772,Z1772⟩,⟨Z2759,(R Z7599 u30 30),Z2759,Z2759⟩,Z3877⟩,⟨⟨Z1005,(R Z5678 u126 126),Z1005,Z1005⟩,⟨Z1981,(R Z6993 u70 70),Z1981,Z1981⟩,⟨(R (R Z2997 u90 90) u126 126),Z7805,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4686 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1323 26),Z5817,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2301 45),Z7279,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3394⟩,⟨⟨(R u8 Z366 8),Z5288,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1579,(R (R Z6715 u16 16) u70 70),Z1579,Z1579⟩,⟨Z2574,Z7438,Z2574,Z2574⟩,Z3682⟩,⟨⟨(R Z772 u111 111),Z5454,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1833,Z6869,Z1833,Z1833⟩,⟨(R Z2810 u23 23),(R Z7703 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4212⟩,⟨⟨(R Z1064 u23 23),Z5708,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2035,(R (R Z7015 u64 64) u70 70),Z2035,Z2035⟩,(R u124 Z3082 124),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,(R Z5858 u126 126),Z1394,Z1394⟩,⟨(R u45 Z2337 45),(R Z7316 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3488⟩,⟨⟨(R u78 Z492 78),Z5318,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1617,(R Z6764 u16 16),Z1617,Z1617⟩,⟨Z2651,Z7464,Z2651,Z2651⟩,Z3763⟩,⟨⟨Z883,Z5477,Z883,Z883⟩,⟨Z1879,(R (R Z6917 u16 16) u70 70),Z1879,Z1879⟩,⟨Z2852,Z7755,Z2852,Z2852⟩,(R Z4246 u126 126)⟩,⟨⟨(R u88 Z1123 88),(R Z5730 u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u8 Z2065 8),(R Z7073 u30 30),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u45 Z3121 45),Z4537⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5247,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z6242 u16 16),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u113 Z2511 113),(R Z7357 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5364,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u88 Z1669 88),(R Z6797 u30 30),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2708 113),(R Z7535 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨(R u87 Z968 87),Z5653,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,(R Z6939 u70 70),Z1943,Z1943⟩,⟨(R u88 Z2885 88),(R Z7783 u30 30),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4321⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R Z5759 u126 126),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2175,Z7147,Z2175,Z2175⟩,(R Z3235 u64 64),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1301 u90 90),(R Z5794 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2232 107),Z7242,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3323⟩,⟨⟨(R u8 Z307 8),Z5271,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1515,(R (R Z6597 u30 30) u64 64),Z1515,Z1515⟩,⟨(R u49 Z2531 49),(R Z7402 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩,⟨⟨(R u78 Z709 78),Z5402,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1779,(R Z6850 u30 30),Z1779,Z1779⟩,⟨(R Z2782 u126 126),(R Z7603 u30 30),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3881⟩,⟨⟨(R u88 Z1026 88),Z5683,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z7001 u30 30) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u43 Z3018 43),Z7819,(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4713 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z5824,Z1360,Z1360⟩,⟨(R u45 Z2310 45),(R Z7294 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3432⟩,⟨⟨Z406,Z5294,Z406,Z406⟩,⟨Z1588,(R Z6725 u70 70),Z1588,Z1588⟩,⟨(R u113 Z2602 113),Z7447,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩,⟨⟨(R Z776 u111 111),(R Z5462 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1853,(R Z6873 u64 64),Z1853,Z1853⟩,⟨Z2827,(R Z7734 u30 30),Z2827,Z2827⟩,Z4218⟩,⟨⟨(R u87 Z1070 87),Z5713,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2046 u111 111),(R Z7025 u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u124 Z3089 124),Z4514⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5206 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u112 Z2481 112),(R (R Z7323 u16 16) u30 30),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z5323,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6771 u16 16),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u124 Z2663 124),(R Z7478 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3774⟩,⟨⟨Z922,Z5484,Z922,Z922⟩,⟨(R Z1887 u108 108),(R (R Z6922 u16 16) u70 70),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7770 u30 30),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4254⟩,⟨⟨(R u88 Z1134 88),(R Z5736 u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u112 Z2080 112),Z7089,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u109 Z3150 109),(R Z4546 u126 126)⟩⟩,⟨⟨⟨Z194,Z5251,Z194,Z194⟩,⟨Z1466,(R Z6278 u16 16),Z1466,Z1466⟩,⟨(R u113 Z2515 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3578⟩,⟨⟨Z618,Z5374,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2718 113),Z7553,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3829⟩,⟨⟨(R u87 Z980 87),Z5659,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1959,(R (R Z6945 u64 64) u70 70),Z1959,Z1959⟩,⟨(R u49 Z2902 49),(R Z7787 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4326⟩,⟨⟨(R u87 Z1194 87),Z5764,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2201,Z7160,Z2201,Z2201⟩,Z3244,Z4588⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29906 ok29906)
