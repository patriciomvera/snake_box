import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352327729216) (lf 57349) (lf 57349)) (node (lf 103915460059301) (lf 8560054939110678544396) (lf 103915460059301) (lf 103915460059301)) (lf 134705007206549) (lf 3350935)) (node (node (lf 9597722763) (lf 1004406080526581774) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460787) (lf 93469226237994) (lf 134702859460787) (lf 134702859460787)) (lf 761941) (lf 3408201)) (node (node (lf 10330573028832560988168) (lf 950363986120392742) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557138605) (lf 97860293378096) (lf 106115557138605) (lf 106115557138605)) (lf 1908841) (lf 98967321215016)) (node (node (lf 126456052383911) (lf 1071972722542493758) (lf 126456052383911) (lf 126456052383911)) (lf 13893181639) (lf 136905641320661) (lf 100066161770526))) (node (node (node (lf 4630585349) (lf 1004379691844468744) (lf 4630585349) (lf 4630585349)) (node (lf 4228259883) (lf 9002857861673805905932) (lf 4228259883) (lf 4228259883)) (lf 1777863) (lf 3391773)) (node (node (lf 112161729912970) (lf 950357387842568212) (lf 112161729912970) (lf 112161729912970)) (node (lf 93694038668630720082395158) (lf 6936723459416915230756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 843877) (lf 3539287)) (node (node (lf 156134677839884) (lf 950363986388828202) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341879) (lf 1071954575231483954) (lf 8523341879) (lf 8523341879)) (lf 136904835670185) (lf 1572928)) (node (node (lf 26940786647049) (lf 1099008065611399276) (lf 26940786647049) (lf 26940786647049)) (lf 13490495625) (lf 16712130803) (lf 7084369471799921393704))) (node (node (node (lf 13221798021) (lf 950367282642059272) (lf 13221798021) (lf 13221798021)) (node (lf 7449600015) (lf 7231970431693979353102) (lf 7449600015) (lf 7449600015)) (lf 6510288969) (lf 3162407)) (node (node (lf 3556974613) (lf 122608298491966) (lf 3556974613) (lf 3556974613)) (node (lf 31339772813337) (lf 8560136017098110894116) (lf 31339772813337) (lf 31339772813337)) (lf 7047258181) (lf 3195245)) (node (node (lf 8191210140627843072142) (lf 129756532932656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1144019871287656606) (lf 13429720636300764741676) (lf 7822176175558769311768)) (node (node (lf 127554691580040) (lf 1044909887320358920) (lf 127554691580040) (lf 127554691580040)) (lf 15906480269) (lf 1121531563521933528) (lf 7527082324569524437036))) (node (node (node (lf 9740061028098481635332) (lf 1004407179904008204) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638579237) (lf 846758097833099284) (lf 31339638579237) (lf 31339638579237)) (lf 1007709) (lf 3359035)) (node (node (lf 3691241495) (lf 1044951123033391140) (lf 3691241495) (lf 3691241495)) (node (lf 94300641436780481776877608) (lf 8781496947082539794470) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 16443547813) (lf 3408255)) (node (node (lf 10773348927599370608644) (lf 129756532932664) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1613893) (lf 1144045712696983758) (lf 8265006119719660945432)) (node (node (lf 33538124898341) (lf 765699906978791436) (lf 33538124898341) (lf 33538124898341)) (lf 15101173961) (lf 140204310388927) (lf 105565330604086)))) (node (node (node (node (lf 1161938600137375748) (lf 139651399532616) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304812884139) (lf 846753699786522636) (lf 130304812884139) (lf 130304812884139)) (lf 9003002018649834406036) (lf 3326217)) (node (node (lf 10403045515) (lf 1044951121556996110) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 103364830920752) (lf 103915996881045) (lf 103915996881045)) (lf 14832804045) (lf 3359055)) (node (node (lf 88520954912905) (lf 1044957720237375526) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565801316524) (lf 134148203675696) (lf 105565801316524) (lf 105565801316524)) (lf 13282196222757233557544) (lf 136350717116456)) (node (node (lf 1384489) (lf 1062965523690389572) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 136905641205941) (lf 109961766567966))) (node (node (node (lf 2483200005) (lf 1004392885984198664) (lf 2483200005) (lf 2483200005)) (node (lf 3288653839) (lf 738668407435853838) (lf 3288653839) (lf 3288653839)) (lf 2023635) (lf 3359007)) (node (node (lf 5301854223) (lf 1044951121959649300) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 7010528450110397169700) (lf 105015642841255) (lf 105015642841255)) (lf 942187) (lf 3375457)) (node (node (lf 1279072875734794252) (lf 1062965521945559082) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 882808885621522488) (lf 4228309023) (lf 4228309023)) (lf 7315742763) (lf 1671244)) (node (node (lf 57727112224777) (lf 630578717843881992) (lf 57727112224777) (lf 57727112224777)) (lf 15638012041) (lf 17114783987) (lf 9371765736944066543656))) (node (node (node (lf 2617368583) (lf 1062972116733624328) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381414440) (lf 8781713106670514438158) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 8120901657) (lf 3227955)) (node (node (lf 83418980840614172431630340) (lf 1004393987374891044) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 765703199339659302) (lf 31339772715033) (lf 31339772715033)) (lf 7315693605) (lf 3285391)) (node (node (lf 123708011454623) (lf 116010422566962) (lf 123708011454623) (lf 123708011454623)) (lf 35738356260913) (lf 130307900154029) (lf 6715389545532692463640)) (node (node (lf 876587) (lf 8560136001704948105224) (lf 876587) (lf 876587)) (lf 12322920488879339946054) (lf 136905708339416) (lf 9150503889449974857772))) (node (node (node (lf 9740205152083657170948) (lf 950349690858405902) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538930286613) (lf 9002857866071852417044) (lf 33538930286613) (lf 33538930286613)) (lf 1810587) (lf 3350935)) (node (node (lf 12282175639) (lf 1071979317867429924) (lf 12282175639) (lf 12282175639)) (node (lf 4228276267) (lf 846770192460939306) (lf 4228276267) (lf 4228276267)) (lf 7449944167) (lf 3277185)) (node (node (lf 125906229469349) (lf 134154579509304) (lf 125906229469349) (lf 125906229469349)) (lf 11953940565911115702276) (lf 1941737) (lf 109961363914776)) (node (node (lf 59927477723179) (lf 6272631652368769122316) (lf 59927477723179) (lf 59927477723179)) (lf 123159128408264) (lf 1148553160883421374) (lf 116560447045686)))) (node (node (node (node (lf 1138823) (lf 136353267253326) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1062926485121531916) (lf 130303739076749) (lf 130303739076749)) (lf 974937) (lf 3326221)) (node (node (lf 7453250302387237781643) (lf 1071972719321268238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 97867272749106) (lf 846776247694688404) (lf 846776247694688404)) (lf 778271) (lf 3375445)) (node (node (lf 7969714099905612644488) (lf 1071979318001647654) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592287) (lf 1062952873400696880) (lf 4362592287) (lf 4362592287)) (lf 136904835915945) (lf 1474612)) (node (node (lf 57727112241189) (lf 1098994320709419076) (lf 57727112241189) (lf 57727112241189)) (lf 12101532535098123534404) (lf 1117027414004498612) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 116007603929096) (lf 10000343173) (lf 10000343173)) (node (lf 7449485327) (lf 765690005200125966) (lf 7449485327) (lf 7449485327)) (lf 1826967) (lf 3490079)) (node (node (lf 113260302033034) (lf 1098994317488193556) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802505322663) (lf 855774093315014692) (lf 135802505322663) (lf 135802505322663)) (lf 1990885) (lf 3514795)) (node (node (lf 1288081174635470862) (lf 116010422517808) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 106115691372703) (lf 882809985133166648) (lf 106115691372703) (lf 106115691372703)) (lf 16846282987) (lf 1736788)) (node (node (lf 57728185999369) (lf 747672308155727880) (lf 57728185999369) (lf 57728185999369)) (lf 15772278987) (lf 16577781943) (lf 7822338313941447966760))) (node (node (node (lf 13355786375) (lf 122606285062156) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 738671706507608084) (lf 133602945179827) (lf 133602945179827)) (lf 14564368537) (lf 3359031)) (node (node (lf 810731505810817156) (lf 950357388916310052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 1044926379994775590) (lf 35737953542169) (lf 35737953542169)) (lf 15906709733) (lf 3342709)) (node (node (lf 1008911880453079192) (lf 1071972721737187378) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362575921) (lf 1957999) (lf 7379508360984463310872)) (node (node (lf 128654404575370) (lf 639588116121894924) (lf 128654404575370) (lf 128654404575370)) (lf 16040714439) (lf 17114816755) (lf 9150449850652492824628))) (node (node (node (lf 900803497552822404) (lf 950352989393338382) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864341) (lf 90170691354660) (lf 64325255864341) (lf 64325255864341)) (lf 1728667) (lf 3547567)) (node (node (lf 12282159239) (lf 116009617195046) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 6936777505910978658346) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 112160387203096)) (node (node (lf 1026919682362613892) (lf 1062965523153518652) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111747289221) (lf 16577880243) (lf 116558433779736)) (node (node (lf 59926672416805) (lf 8707601870102859120652) (lf 59926672416805) (lf 59926672416805)) (lf 1990867) (lf 8523620417) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 9372063005305799114848) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 7231970430594467725324) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 974871) (lf 3408153)) (node (node (lf 112711552835723) (lf 950350790772703252) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675319459988) (lf 127554087092280) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1826975) (lf 3490133)) (node (node (lf 972865490711117960) (lf 950357389318963242) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523358271) (lf 1099005860212703280) (lf 8523358271) (lf 8523358271)) (lf 136904835899561) (lf 1490998)) (node (node (lf 31338833174537) (lf 1071984269629177960) (lf 31338833174537) (lf 31338833174537)) (lf 15638012103) (lf 1117027413064843444) (lf 7379508369780556333096))) (node (node (node (lf 11074117765) (lf 122604673761288) (lf 11074117765) (lf 11074117765)) (node (lf 4228210703) (lf 855761998687109134) (lf 4228210703) (lf 4228210703)) (lf 6510288981) (lf 3227941)) (node (node (lf 10134659219) (lf 122606956314666) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 846766893926121508) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 133056612319460) (lf 3228009)) (node (node (lf 105014166282383) (lf 116011093688368) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565935550622) (lf 9003056046445689634876) (lf 105565935550622) (lf 105565935550622)) (lf 15772246187) (lf 86871619387416)) (node (node (lf 128104447385737) (lf 765686706665242632) (lf 128104447385737) (lf 128104447385737)) (lf 12249052438445024641036) (lf 66528306077753) (lf 116559507521576))) (node (node (node (lf 13356032135) (lf 122604942131212) (lf 13356032135) (lf 13356032135)) (node (lf 133052988022930) (lf 765693303735009300) (lf 133052988022930) (lf 133052988022930)) (lf 14564270233) (lf 3211577)) (node (node (lf 954862087250813060) (lf 1004406082002976804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023593) (lf 1044926379994841126) (lf 66524816023593) (lf 66524816023593)) (lf 16443613413) (lf 3219847)) (node (node (lf 10773132750418941878276) (lf 122608297689144) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12953567420) (lf 17114718439) (lf 9150395792063801491480)) (node (node (lf 26941055131685) (lf 666609713886167052) (lf 26941055131685) (lf 26941055131685)) (lf 15101190349) (lf 115457101795695841518534718) (lf 113261777895476))) (node (node (node (lf 900812294652502148) (lf 78070896066574) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 91270202982438) (lf 64324987297813) (lf 64324987297813)) (lf 6510321749) (lf 3260741)) (node (node (lf 31337759285257) (lf 116009617260582) (lf 31337759285257) (lf 31337759285257)) (node (lf 499757) (lf 8560136020396645777450) (lf 499757) (lf 499757)) (lf 16040911015) (lf 100066161770526)) (node (node (lf 10847144912192706764806) (lf 1098994320172548156) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1026937276696404100) (lf 66528305913909) (lf 92369580261406)) (node (node (lf 33538124849165) (lf 765688905688498188) (lf 33538124849165) (lf 33538124849165)) (lf 64327135043605) (lf 3187075) (lf 8265096213702441074752))))) (node (node (node (node (node (lf 90119) (lf 139650862661696) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 8707628891700623392780) (lf 95119232770189) (lf 95119232770189)) (lf 134704470204565) (lf 3178761)) (node (node (lf 10403029131) (lf 950363984509779982) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 846770199171924010) (lf 99517816152213) (lf 99517816152213)) (lf 761933) (lf 3424585)) (node (node (lf 10330573028832560971784) (lf 1004407181648838694) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12886450356) (lf 846774590507466800) (lf 12886450356) (lf 12886450356)) (lf 13282196222757368004648) (lf 100066832859176)) (node (node (lf 126455112851590) (lf 1071979319612260414) (lf 126455112851590) (lf 126455112851590)) (lf 15503794375) (lf 136905641320629) (lf 7822284265248361283614))) (node (node (node (lf 1409392645) (lf 1004380791356112904) (lf 1409392645) (lf 1409392645)) (node (lf 3288686607) (lf 8707745985290935238668) (lf 3288686607) (lf 3288686607)) (lf 2023641) (lf 3440925)) (node (node (lf 918828891447050372) (lf 116008409301012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 8560036937906308562980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 876645) (lf 3359067)) (node (node (lf 156136825323532) (lf 1004407181917274154) (lf 156136825323532) (lf 156136825323532)) (node (lf 516127) (lf 7010609522600271380530) (lf 516127) (lf 516127)) (lf 9150634525732254580904) (lf 1638472)) (node (node (lf 57727649128485) (lf 1099008066416705644) (lf 57727649128485) (lf 57727649128485)) (lf 128106595131529) (lf 17114800375) (lf 7527091329569755938856))) (node (node (node (lf 1105927) (lf 1044951121154342920) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 8560136005003482988558) (lf 3288703017) (lf 3288703017)) (lf 8120967257) (lf 3211569)) (node (node (lf 5704458261) (lf 129757338665068) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136309) (lf 8707709969688055742500) (lf 66524279136309) (lf 66524279136309)) (lf 7047258149) (lf 3244397)) (node (node (lf 8191210140077751713934) (lf 129757338239024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139650796011678) (lf 1639370194860736556) (lf 9150341748868272947224)) (node (node (lf 127554691563656) (lf 846751500763332616) (lf 127554691563656) (lf 127554691563656)) (lf 130305886822541) (lf 136905708437736) (lf 7822230229749414133804))) (node (node (node (lf 9740205152082650513412) (lf 1071979316256817164) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 1098959680723943444) (lf 31339638579221) (lf 31339638579221)) (lf 12765696389844770111562) (lf 3391803)) (node (node (lf 10268893331) (lf 1044957720103157796) (lf 10268893331) (lf 10268893331)) (node (lf 94300641405253634983526424) (lf 9002857875967457067046) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 15369543845) (lf 3441023)) (node (node (lf 99517413531813) (lf 130849266360376) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 16040960233) (lf 9150449835259330035736)) (node (node (lf 24741897609229) (lf 87970325856268) (lf 24741897609229) (lf 24741897609229)) (lf 1679561) (lf 1148555360443678942) (lf 109963377180726)))) (node (node (node (node (lf 1106053) (lf 113263388508236) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 855760899175481356) (lf 130303739125901) (lf 130303739125901)) (lf 9002984002601856041108) (lf 3195149)) (node (node (lf 11476787339) (lf 1044957718626762766) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 104464342564912) (lf 134702859460773) (lf 134702859460773)) (lf 794719) (lf 3408207)) (node (node (lf 119307817394325) (lf 1062965521677123622) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 855787287454646320) (lf 1564735) (lf 1564735)) (lf 16712016103) (lf 1376296)) (node (node (lf 26940786663461) (lf 1062972120760156228) (lf 26940786663461) (lf 26940786663461)) (lf 40136939708425) (lf 136905641074869) (lf 112160789856286))) (node (node (node (lf 4630683653) (lf 950350789967396872) (lf 4630683653) (lf 4630683653)) (node (lf 7449485351) (lf 6936714440123032567822) (lf 7449485351) (lf 7449485351)) (lf 1728663) (lf 3408159)) (node (node (lf 86871016292486) (lf 1062965520469164052) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642841239) (lf 8707628904894762926116) (lf 105015642841239) (lf 105015642841239)) (lf 1594336947366314084) (lf 3408225)) (node (node (lf 1302559) (lf 1071972721200316458) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1044938474622779448) (lf 8523341879) (lf 8523341879)) (lf 16040960235) (lf 136353267253326)) (node (node (lf 31339370061833) (lf 6936606350433440595976) (lf 31339370061833) (lf 31339370061833)) (lf 8560262138234951729288) (lf 16577880247) (lf 105564391079976))) (node (node (node (lf 9597689991) (lf 1071979315988381704) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 87970862727188) (lf 1466419) (lf 1466419)) (lf 15101272277) (lf 3277107)) (node (node (lf 117108257235077) (lf 950352990869733412) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 6936741474914936373286) (lf 66524279136297) (lf 66524279136297)) (lf 7852564549) (lf 3482023)) (node (node (lf 123708011454617) (lf 950367285460631602) (lf 123708011454617) (lf 123708011454617)) (lf 4362592305) (lf 15906676909) (lf 7527046284777389129752)) (node (node (lf 129204227498123) (lf 8707709954294892953608) (lf 129204227498123) (lf 129204227498123)) (lf 12322848423038629232654) (lf 136905574121688) (lf 9150539918246993887276))) (node (node (node (lf 110512261111943) (lf 1004392886386851854) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325524332597) (lf 747687708834709540) (lf 64325524332597) (lf 64325524332597)) (lf 2056415) (lf 3375425)) (node (node (lf 10671546515) (lf 1098994318561935396) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371881738282) (lf 855777391849898026) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7047274535) (lf 86871619387416)) (node (node (lf 125906229502117) (lf 1004407183125233724) (lf 125906229502117) (lf 125906229502117)) (lf 117111747322053) (lf 15973843176) (lf 7822338305145354944536)) (node (node (lf 59926403964941) (lf 738667307924226060) (lf 59926403964941) (lf 59926403964941)) (lf 1728595) (lf 9408965512754617893054) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 1071933684510490636) (lf 130304812884109) (lf 130304812884109)) (lf 729111) (lf 3178773)) (node (node (lf 1155085) (lf 1071979316391034894) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 846774597218435122) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1843423) (lf 3391829)) (node (node (lf 972865490711134356) (lf 1098994318696153126) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592311) (lf 1071960072789655600) (lf 4362592311) (lf 4362592311)) (lf 16712016101) (lf 139650057355316)) (node (node (lf 31339370061863) (lf 1062977069569114216) (lf 31339370061863) (lf 31339370061863)) (lf 12101460469257547055112) (lf 1117027414004367540) (lf 136350046027806))) (node (node (node (lf 11074084997) (lf 122604673695752) (lf 11074084997) (lf 11074084997)) (node (lf 4228210727) (lf 6936741461720796839950) (lf 4228210727) (lf 4228210727)) (lf 2023623) (lf 3522847)) (node (node (lf 113260302033030) (lf 116009483894820) (lf 113260302033030) (lf 113260302033030)) (node (lf 855784546461073558) (lf 1044925280483147812) (lf 855784546461073558) (lf 855784546461073558)) (lf 1925351) (lf 3195235)) (node (node (lf 10551960982613777367054) (lf 122607492284464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 8707718990081450033212) (lf 140200686117047) (lf 140200686117047)) (lf 16040943819) (lf 1835104)) (node (node (lf 92919941079177) (lf 747672308692598792) (lf 92919941079177) (lf 92919941079177)) (lf 1053955576194228362) (lf 2039929) (lf 9150503887250951602216))) (node (node (node (lf 11208351879) (lf 1004393985764278284) (lf 11208351879) (lf 11208351879)) (node (lf 100067639189650) (lf 6936714443421567451156) (lf 100067639189650) (lf 100067639189650)) (lf 16711950553) (lf 3408183)) (node (node (lf 954846693886673028) (lf 116009483042852) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023605) (lf 801731996895559718) (lf 66524816023605) (lf 66524816023605)) (lf 16443580645) (lf 3252619)) (node (node (lf 123158188531870) (lf 1098994319501459506) (lf 123158188531870) (lf 123158188531870)) (lf 4362543153) (lf 8523735119) (lf 7600869289869380583448)) (node (node (lf 128654404575370) (lf 6936615359831718608908) (lf 128654404575370) (lf 128654404575370)) (lf 16040714383) (lf 17114816747) (lf 105565196386356))) (node (node (node (lf 900812293645844612) (lf 1004396184921784334) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538661720085) (lf 1044925284241702948) (lf 33538661720085) (lf 33538661720085)) (lf 2056395) (lf 3178821)) (node (node (lf 6715326495144419672198) (lf 122606686961702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 846770192461004842) (lf 4362575925) (lf 4362575925)) (lf 15638257863) (lf 136349643374616)) (node (node (lf 1026919682631049348) (lf 1062972120223285308) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1026937276964864197) (lf 16846315699) (lf 123155503644696)) (node (node (lf 33538393350157) (lf 6272640659568023879692) (lf 33538393350157) (lf 33538393350157)) (lf 1728659) (lf 8120967233) (lf 7822338327135587500096)))) (node (node (node (node (lf 872488965) (lf 139653010145376) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 8560136003903971360780) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 103367511432038938879508502) (lf 3424537)) (node (node (lf 94567463469188) (lf 950352989795991572) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499191) (lf 1071960076145508412) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3539285)) (node (node (lf 10671579283) (lf 116009885696042) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1099008059235991600) (lf 69823350956063) (lf 69823350956063)) (lf 16712016073) (lf 139650191573046)) (node (node (lf 57728185999399) (lf 1099005866588143720) (lf 57728185999399) (lf 57728185999399)) (lf 13490512009) (lf 8523817079) (lf 7822230227550390878248))) (node (node (node (lf 13221601413) (lf 950362884595482632) (lf 13221601413) (lf 13221601413)) (node (lf 7449436175) (lf 6936777490517815869454) (lf 7449436175) (lf 7449436175)) (lf 5973385289) (lf 3260709)) (node (node (lf 10403094675) (lf 14966587440) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 1044925280483213348) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876069) (lf 3260777)) (node (node (lf 105014032031887) (lf 122608163455024) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650863194294) (lf 8781713131959281877052) (lf 139650863194294) (lf 139650863194294)) (lf 9224444023324234301610) (lf 6641584554839210524696)) (node (node (lf 92919873962120) (lf 6936741458422261956616) (lf 92919873962120) (lf 92919873962120)) (lf 15906480325) (lf 8121032761) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 950362884863918092) (lf 1122313) (lf 1122313)) (node (lf 133053122240658) (lf 846758097833033748) (lf 133053122240658) (lf 133053122240658)) (lf 16711884953) (lf 3227961)) (node (node (lf 1237015) (lf 950363985986175012) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 7231970444888118886438) (lf 66524816023577) (lf 66524816023577)) (lf 15906676933) (lf 3416479)) (node (node (lf 10773348927599370633253) (lf 116011630624824) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 106115624304800) (lf 17114718415) (lf 98966247473176)) (node (node (lf 33538393350187) (lf 6936642381429482881036) (lf 33538393350187) (lf 33538393350187)) (lf 1695949) (lf 140204578889967) (lf 9150539922645040398388))) (node (node (node (lf 1138699) (lf 116008006647822) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 846768000148668454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321741) (lf 3293509)) (node (node (lf 10330428896601853558792) (lf 122606687027238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 8707709972986590625834) (lf 4362575925) (lf 4362575925)) (lf 16577781927) (lf 112160789856286)) (node (node (lf 100616656707719) (lf 1004410481794383934) (lf 100616656707719) (lf 100616656707719)) (lf 1026937276964839556) (lf 13724918087124272316468) (lf 9371702681051725103134)) (node (node (lf 59927477723173) (lf 765688906225369100) (lf 59927477723173) (lf 59927477723173)) (lf 102762974726248130400632900) (lf 3260675) (lf 116561118134336))))) (node (node (node (node (node (lf 155655) (lf 113263120072776) (lf 155655) (lf 155655)) (node (lf 130303739125925) (lf 8781415867995595816972) (lf 130303739125925) (lf 130303739125925)) (lf 9003002018649834406084) (lf 3227913)) (node (node (lf 11476770955) (lf 1004407180038225934) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 97867272699952) (lf 134702322573477) (lf 134702322573477)) (lf 15101305045) (lf 3375437)) (node (node (lf 88520954929301) (lf 950367284655325222) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886450348) (lf 103358120001584) (lf 12886450348) (lf 12886450348)) (lf 13282128667113555558440) (lf 105564391079976)) (node (node (lf 1035927981128999046) (lf 1044951125180874820) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15503843527) (lf 134706483601589) (lf 105563719991326))) (node (node (node (lf 2483134469) (lf 950340894362599432) (lf 2483134469) (lf 2483134469)) (node (lf 7449485355) (lf 9003074034455920082956) (lf 7449485355) (lf 7449485355)) (lf 1777815) (lf 3490077)) (node (node (lf 112161729912964) (lf 950362885400789012) (lf 112161729912964) (lf 112161729912964)) (node (lf 93696104730989123407855638) (lf 765702099828031524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3440987)) (node (node (lf 156136825651220) (lf 950367284923760682) (lf 156136825651220) (lf 156136825651220)) (node (lf 1040447) (lf 8781496953679609561138) (lf 1040447) (lf 1040447)) (lf 1925227) (lf 123158993305676)) (node (node (lf 31338833158153) (lf 1099009165123027054) (lf 31338833158153) (lf 31338833158153)) (lf 15638143177) (lf 16712130791) (lf 7822239234749645635624))) (node (node (node (lf 1006706695) (lf 1044957718224109576) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 8707709957593427836942) (lf 4362477613) (lf 4362477613)) (lf 6510288921) (lf 3244337)) (node (node (lf 46732801155093) (lf 130856044986478) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558569) (lf 8781496945983028166692) (lf 35737953558569) (lf 35737953558569)) (lf 7852630117) (lf 3309933)) (node (node (lf 106113677910169) (lf 130856849883184) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 1639370194458083372) (lf 92369177608216)) (node (node (lf 1400875) (lf 1044909887320424456) (lf 1400875) (lf 1400875)) (lf 8707854107422429315212) (lf 136905708437720) (lf 105564659515436))) (node (node (node (lf 79791760605869319544422404) (lf 950340894765252622) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864371) (lf 7010609506107596963860) (lf 64325255864371) (lf 64325255864371)) (lf 1810643) (lf 3440955)) (node (node (lf 10671562903) (lf 1062965521542905892) (lf 10671562903) (lf 10671562903)) (node (lf 94300641436780481642561560) (lf 8781713119864653971494) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 125905692598437) (lf 130856044576824) (lf 125905692598437) (lf 125905692598437)) (lf 11953940561512800755716) (lf 1958125) (lf 105563317338136)) (node (node (lf 59926403964965) (lf 882793497290637324) (lf 59926403964965) (lf 59926403964965)) (lf 1843405) (lf 1148555360443547838) (lf 9371846809433940754486)))) (node (node (node (node (lf 1138821) (lf 123158993305676) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 882782497342357516) (lf 103915460010125) (lf 103915460010125)) (lf 9003002017000365523092) (lf 3244301)) (node (node (lf 11476885643) (lf 1062965520066510862) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 127554087092272) (lf 134702859460757) (lf 134702859460757)) (lf 778319) (lf 3457359)) (node (node (lf 119307817394313) (lf 1062972118746890278) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592311) (lf 882808885621522480) (lf 4362592311) (lf 4362592311)) (lf 15638257833) (lf 1409068)) (node (node (lf 31338833174565) (lf 1071972722945146948) (lf 31338833174565) (lf 31338833174565)) (lf 48933166948361) (lf 134705544077493) (lf 113260301500446))) (node (node (node (lf 4630814725) (lf 950352988990685192) (lf 4630814725) (lf 4630814725)) (node (lf 4228259855) (lf 6936723447322287325198) (lf 4228259855) (lf 4228259855)) (lf 1827015) (lf 3440927)) (node (node (lf 927828394254614662) (lf 1062972117538930708) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322675) (lf 90163711967268) (lf 135802505322675) (lf 135802505322675)) (lf 1892581) (lf 3440993)) (node (node (lf 1288081172555022350) (lf 1071979318270083114) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 69823216672799) (lf 1071960072789655608) (lf 69823216672799) (lf 69823216672799)) (lf 15906726091) (lf 1687630)) (node (node (lf 57728186064937) (lf 6936615357632695353352) (lf 57728186064937) (lf 57728186064937)) (lf 5302231115) (lf 17114783975) (lf 9150485872852442087464))) (node (node (node (lf 10134560903) (lf 1098994316682887176) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 87970862792724) (lf 3691421747) (lf 3691421747)) (lf 14564368585) (lf 3326259)) (node (node (lf 117110136316053) (lf 1004396186398179364) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136281) (lf 91263223595046) (lf 66524279136281) (lf 66524279136281)) (lf 7852564517) (lf 3228021)) (node (node (lf 105563922088088) (lf 1044951123972915250) (lf 105563922088088) (lf 105563922088088)) (lf 35738222010417) (lf 15906480301) (lf 7822194189957278826520)) (node (node (lf 11544125578) (lf 8781496930589865377800) (lf 11544125578) (lf 11544125578)) (lf 12322920488879339945998) (lf 2056315) (lf 7822239241346715402292))) (node (node (node (lf 110512261243017) (lf 950350790370050062) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638464533) (lf 765702107344224292) (lf 31339638464533) (lf 31339638464533)) (lf 1728715) (lf 3408193)) (node (node (lf 12282159251) (lf 950352991003951142) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357364871218) (lf 1062942977795948586) (lf 1414197357364871218) (lf 1414197357364871218)) (lf 7449927719) (lf 94568200896536)) (node (node (lf 1026919682631073957) (lf 950367286131720252) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125908377215173) (lf 7852679219) (lf 113259898847256)) (node (node (lf 33538393350181) (lf 6936714439023520940044) (lf 33538393350181) (lf 33538393350181)) (lf 696403) (lf 8523817057) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 136353669906516) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 1098955282677366796) (lf 846771849111306380) (lf 846771849111306380)) (lf 680007) (lf 3277077)) (node (node (lf 5167751181) (lf 1098994317085540366) (lf 5167751181) (lf 5167751181)) (node (lf 1098981675319574676) (lf 103364830920760) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1827023) (lf 3424597)) (node (node (lf 972861642219094152) (lf 116009885630506) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211743) (lf 1098981670956531760) (lf 35738356211743) (lf 35738356211743)) (lf 15638241449) (lf 105565330604086)) (node (node (lf 26940786663433) (lf 1062977070374420584) (lf 26940786663433) (lf 26940786663433)) (lf 12101532535098123534344) (lf 9150688575524852891828) (lf 139648580960286))) (node (node (node (lf 13221568645) (lf 950357387037261832) (lf 13221568645) (lf 13221568645)) (node (lf 2886000655) (lf 7010528438015769264142) (lf 2886000655) (lf 2886000655)) (lf 2023575) (lf 3178789)) (node (node (lf 927828394254614662) (lf 116009618112550) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161190) (lf 1062939679261065252) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1990887) (lf 3178857)) (node (node (lf 105014166282395) (lf 14160429104) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200686117023) (lf 8707746011679214305340) (lf 140200686117023) (lf 140200686117023)) (lf 16040943787) (lf 2031736)) (node (node (lf 128104447402149) (lf 6936723444023752441864) (lf 128104447402149) (lf 128104447402149)) (lf 1679437) (lf 8121131113) (lf 112161460944936))) (node (node (node (lf 13355835527) (lf 950352989259120652) (lf 13355835527) (lf 13355835527)) (node (lf 133053122248883) (lf 9002749779680795328532) (lf 133053122248883) (lf 133053122248883)) (lf 15101272217) (lf 3424567)) (node (node (lf 954862087250813074) (lf 122606552809508) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119897) (lf 6936777503711955402790) (lf 66524279119897) (lf 66524279119897)) (lf 15638241477) (lf 3449251)) (node (node (lf 123158188531864) (lf 116011093688376) (lf 123158188531864) (lf 123158188531864)) (lf 11806208975238779568176) (lf 17114718443) (lf 7822230218754297856024)) (node (node (lf 15704875146) (lf 8707502790911056789516) (lf 15704875146) (lf 15704875146)) (lf 131405532684431) (lf 2089087) (lf 109963242962996))) (node (node (node (lf 7379454317793297612932) (lf 122605076348942) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64325524299813) (lf 1062939682751217700) (lf 64325524299813) (lf 64325524299813)) (lf 2056347) (lf 3195205)) (node (node (lf 1253401) (lf 950357389050527782) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 7010609518202224869418) (lf 532541) (lf 532541)) (lf 15638257831) (lf 1245208)) (node (node (lf 1368103) (lf 1071972722408276028) (lf 1368103) (lf 1368103)) (lf 954875284611965060) (lf 9224480056519836713138) (lf 136349643374616)) (node (node (lf 59927477755949) (lf 747674507178983436) (lf 59927477755949) (lf 59927477755949)) (lf 1744981) (lf 211114286383168) (lf 112163071557696)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 8707709956493916209164) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1777875) (lf 3490073)) (node (node (lf 112159649513604) (lf 116008409235476) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772796967) (lf 747687701318516772) (lf 31339772796967) (lf 31339772796967)) (lf 1585320401457348696) (lf 3359063)) (node (node (lf 86871821664394) (lf 122606955462698) (lf 86871821664394) (lf 86871821664394)) (node (lf 516151) (lf 846774590507515954) (lf 516151) (lf 516151)) (lf 16712016041) (lf 123158187999296)) (node (node (lf 57727112241161) (lf 1071986467847127148) (lf 57727112241161) (lf 57727112241161)) (lf 14564270277) (lf 8121147447) (lf 9150395800859894513704))) (node (node (node (lf 11074183301) (lf 1004406080123928584) (lf 11074183301) (lf 11074183301)) (node (lf 7449600039) (lf 846754799298215950) (lf 7449600039) (lf 7449600039)) (lf 8120901717) (lf 3309861)) (node (node (lf 12013707411) (lf 14966587448) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 1098968476816965668) (lf 35737953558581) (lf 35737953558581)) (lf 7315726437) (lf 3309929)) (node (node (lf 8191075032088930599054) (lf 122608297689136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287656606) (lf 9003074060844199149628) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1941613) (lf 7084306412609045069848)) (node (node (lf 127554691580068) (lf 74770549178376) (lf 127554691580068) (lf 127554691580068)) (lf 13758931085) (lf 136905775554793) (lf 136350717116456))) (node (node (node (lf 40134925950983) (lf 855760900584882188) (lf 40134925950983) (lf 40134925950983)) (node (lf 1482805) (lf 1062930883168043028) (lf 1482805) (lf 1482805)) (lf 761939) (lf 3277113)) (node (node (lf 2080579607) (lf 1004407181514620964) (lf 2080579607) (lf 2080579607)) (node (lf 66524279021593) (lf 8560136018197622521894) (lf 66524279021593) (lf 66524279021593)) (lf 15906676901) (lf 3359103)) (node (node (lf 10773348923201055662084) (lf 127557509644344) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12953567392) (lf 140203773485263) (lf 7822239225953552613400)) (node (node (lf 26941055131661) (lf 8707529812508821061644) (lf 26941055131661) (lf 26941055131661)) (lf 1695945) (lf 140204578889919) (lf 136351522422836))) (node (node (node (lf 1006739467) (lf 122605076414478) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 1044926383753330726) (lf 103915996995749) (lf 103915996995749)) (lf 794717) (lf 3342661)) (node (node (lf 10330573011789929414664) (lf 950362886608748582) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 8781496949281563050026) (lf 4362575917) (lf 4362575917)) (lf 15503777959) (lf 136350046027806)) (node (node (lf 127005875314855) (lf 1062965523287736382) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 112434528969722038816768052) (lf 6715425577628246376478)) (node (node (lf 59926403915789) (lf 6936741460621285212172) (lf 59926403915789) (lf 59926403915789)) (lf 102762089264516544363790356) (lf 3285391) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 155659) (lf 123158724870216) (lf 155659) (lf 155659)) (node (lf 103915460059277) (lf 76969572433932) (lf 103915460059277) (lf 103915460059277)) (lf 8117540287063797563540) (lf 3293449)) (node (node (lf 13624254603) (lf 1004410478573158414) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 10737877040) (lf 134702322573461) (lf 134702322573461)) (lf 15101305037) (lf 3457357)) (node (node (lf 88520954929289) (lf 1044951123167608870) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685050028) (lf 127550328602672) (lf 12685050028) (lf 12685050028)) (lf 13282196222757367775272) (lf 112161460944936)) (node (node (lf 126456052375686) (lf 1044957722250641476) (lf 126456052375686) (lf 126456052375686)) (lf 1035941177416278150) (lf 136905641205973) (lf 9371810767442782191646))) (node (node (node (lf 4630618117) (lf 950349690455752712) (lf 4630618117) (lf 4630618117)) (node (lf 4228259879) (lf 765699907113009166) (lf 4228259879) (lf 4228259879)) (lf 1728711) (lf 3522845)) (node (node (lf 1171471) (lf 950367283447365652) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 6936741473815424745508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 942183) (lf 3318163)) (node (node (lf 156136825651212) (lf 1044951123436044330) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341855) (lf 855787287454646328) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 136353133035596)) (node (node (lf 57728185999397) (lf 6272523563778688778248) (lf 57728185999397) (lf 57728185999397)) (lf 14564270217) (lf 16712130743) (lf 100066832859176))) (node (node (node (lf 2617319431) (lf 1062965519663857672) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 8781496933888400261134) (lf 4362477609) (lf 4362477609)) (lf 5973286937) (lf 3162419)) (node (node (lf 5704687637) (lf 950350791846445092) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558553) (lf 9002857874867945439268) (lf 35737953558553) (lf 35737953558553)) (lf 7315693637) (lf 3342701)) (node (node (lf 123705863954585) (lf 134155384815664) (lf 123705863954585) (lf 123705863954585)) (lf 35738356260921) (lf 15906726061) (lf 6641602569237720039448)) (node (node (lf 368683) (lf 7231970428395444469768) (lf 368683) (lf 368683)) (lf 1695823) (lf 1121531563521933528) (lf 7822338316140471222316))) (node (node (node (lf 9740205152083657170950) (lf 122606285078542) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538930286629) (lf 8707709960891962720276) (lf 33538930286629) (lf 33538930286629)) (lf 2056413) (lf 3506491)) (node (node (lf 10268893319) (lf 1071972720797663268) (lf 10268893319) (lf 10268893319)) (node (lf 4094058539) (lf 93462246850602) (lf 4094058539) (lf 4094058539)) (lf 1892455) (lf 3539327)) (node (node (lf 99517145063557) (lf 130856849883192) (lf 99517145063557) (lf 99517145063557)) (lf 11953940565910847266820) (lf 1958121) (lf 8265042148516679974936)) (node (node (lf 33538124898317) (lf 1062937482385784844) (lf 33538124898317) (lf 33538124898317)) (lf 1843401) (lf 1148555359906676926) (lf 112162400469046)))) (node (node (node (node (lf 1204357) (lf 136353133035596) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 1044912086343614476) (lf 130304812884133) (lf 130304812884133)) (lf 729159) (lf 3293453)) (node (node (lf 13624500363) (lf 1062972117136277518) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 129753110380592) (lf 134702322458773) (lf 134702322458773)) (lf 1040479) (lf 3539279)) (node (node (lf 720660063086346376) (lf 1071972720931880998) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 1044938474622779440) (lf 532543) (lf 532543)) (lf 136904835915977) (lf 123157382692916)) (node (node (lf 22542605918217) (lf 1071979320014913604) (lf 22542605918217) (lf 22542605918217)) (lf 57729259970569) (lf 1117027414004498644) (lf 116558836432926))) (node (node (node (lf 9463472261) (lf 1004396184519131144) (lf 9463472261) (lf 9463472261)) (node (lf 7449600049) (lf 8707610878401625505806) (lf 7449600049) (lf 7449600049)) (lf 2023647) (lf 3473695)) (node (node (lf 113259295359110) (lf 1071972719723921428) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642742935) (lf 846766893926055972) (lf 105015642742935) (lf 105015642742935)) (lf 1925349) (lf 3490145)) (node (node (lf 1288081174635470870) (lf 1098994318964588586) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341855) (lf 1098981670956531768) (lf 8523341855) (lf 8523341855)) (lf 15906726059) (lf 139651802185806)) (node (node (lf 57727649128457) (lf 6936714436824497684488) (lf 57727649128457) (lf 57727649128457)) (lf 15772262603) (lf 17114783927) (lf 109962437656616))) (node (node (node (lf 11208302727) (lf 1004380791624548364) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158069854226) (lf 846764700808478740) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 16711885013) (lf 3506485)) (node (node (lf 117110136283269) (lf 122606552743972) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 846767993437683750) (lf 35737953542185) (lf 35737953542185)) (lf 6778560549) (lf 3277173)) (node (node (lf 123156108132504) (lf 1062965522482430002) (lf 123156108132504) (lf 123156108132504)) (lf 4362575929) (lf 1067481769849749676) (lf 9150359763266782461976)) (node (node (lf 15704883371) (lf 720654015100207116) (lf 15704883371) (lf 15704883371)) (lf 12322920488879339913230) (lf 1040507) (lf 100067638165556))) (node (node (node (lf 756688309476966532) (lf 1004393985898496014) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 64325255864357) (lf 90170691289124) (lf 64325255864357) (lf 64325255864357)) (lf 2056403) (lf 3506497)) (node (node (lf 12282224791) (lf 1004396186532397094) (lf 12282224791) (lf 12282224791)) (node (lf 1414197357364871210) (lf 1071950177184907306) (lf 1414197357364871210) (lf 1414197357364871210)) (lf 16040927463) (lf 105563317338136)) (node (node (lf 1026915284316102788) (lf 1044951124644003900) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377247941) (lf 16443662515) (lf 9150539907251877609496)) (node (node (lf 26941055082509) (lf 7010501415318493364236) (lf 26941055082509) (lf 26941055082509)) (lf 1745107) (lf 8523817025) (lf 139650191573046)))) (node (node (node (node (lf 80273610948740) (lf 136354475212896) (lf 80273610948740) (lf 80273610948740)) (node (lf 1062952877763674276) (lf 882782497342423052) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 581655) (lf 3375385)) (node (node (lf 9887797121270128132100) (lf 950349691261059092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098977826827436180) (lf 104464342564920) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2089183) (lf 3473749)) (node (node (lf 972865490711134344) (lf 122606955397162) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592287) (lf 1062957271447273520) (lf 4362592287) (lf 4362592287)) (lf 136904835899593) (lf 109963377180726)) (node (node (lf 57727649128487) (lf 1071984268823871592) (lf 57727649128487) (lf 57727649128487)) (lf 12101532535098123517960) (lf 1103514964915290292) (lf 94569274638376))) (node (node (node (lf 10000375941) (lf 116007603994632) (lf 10000375941) (lf 10000375941)) (node (lf 7449436199) (lf 846754799298150414) (lf 7449436199) (lf 7449436199)) (lf 9076798002143725928598) (lf 3195173)) (node (node (lf 3422724115) (lf 116009886548010) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 1071946878650023972) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1990891) (lf 3211625)) (node (node (lf 105014166282391) (lf 14965735472) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551833759) (lf 8781532987974186729532) (lf 140200551833759) (lf 140200551833759)) (lf 16846250155) (lf 2080894)) (node (node (lf 128104447402121) (lf 8560036922513145774088) (lf 128104447402121) (lf 128104447402121)) (lf 59928551661581) (lf 8121131065) (lf 9150539916047970631720))) (node (node (node (lf 11208417415) (lf 1004396184787566604) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177462849682) (lf 6936723450620822208532) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16711885001) (lf 3506487)) (node (node (lf 954862087049461892) (lf 950362886474530852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953443865) (lf 846767993437749286) (lf 35737953443865) (lf 35737953443865)) (lf 15638241445) (lf 3187075)) (node (node (lf 1351717) (lf 122608163455032) (lf 1351717) (lf 1351717)) (lf 106115691421857) (lf 16040943823) (lf 8264952076524132401176)) (node (node (lf 1417261) (lf 6272559594774731063308) (lf 1417261) (lf 1417261)) (lf 8781650092016033906830) (lf 8523833455) (lf 9150503893848021368884))) (node (node (node (lf 900812294652502150) (lf 950357387439915022) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325524299797) (lf 801732003874881574) (lf 64325524299797) (lf 64325524299797)) (lf 9224371956932425629850) (lf 3227973)) (node (node (lf 31337759301641) (lf 91265035599910) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 7231970447087142141994) (lf 499765) (lf 499765)) (lf 16040911047) (lf 98966650126366)) (node (node (lf 3691323431) (lf 1071979319478042684) (lf 3691323431) (lf 3691323431)) (lf 1026932878649892996) (lf 2007157) (lf 139648178307096)) (node (node (lf 59926672416781) (lf 6936723446222775697420) (lf 59926672416781) (lf 59926672416781)) (lf 64327672045637) (lf 3162371) (lf 113262583201856)))) (node (node (node (node (lf 2483101701) (lf 116009886015530) (lf 2483101701) (lf 2483101701)) (node (lf 3288686631) (lf 8781496932788888633356) (lf 3288686631) (lf 3288686631)) (lf 1827033) (lf 3375389)) (node (node (lf 918828891447050372) (lf 122605479002132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508531) (lf 747687701855387684) (lf 65424767508531) (lf 65424767508531)) (lf 1013431976714764448) (lf 3424599)) (node (node (lf 4093812749) (lf 950362886877184042) (lf 4093812749) (lf 4093812749)) (node (lf 4228309023) (lf 855781789896474674) (lf 4228309023) (lf 4228309023)) (lf 15638012073) (lf 136352327729216)) (node (node (lf 31339370061861) (lf 1071986468652433516) (lf 31339370061861) (lf 31339370061861)) (lf 15638012101) (lf 8523800631) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 1004407179635572744) (lf 13221666949) (lf 13221666949)) (node (lf 7449403407) (lf 855761998687174670) (lf 7449403407) (lf 7449403407)) (lf 5973385241) (lf 3326245)) (node (node (lf 1220629) (lf 122608164274236) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 7010609514903689986084) (lf 31339772813353) (lf 31339772813353)) (lf 7852597349) (lf 3342697)) (node (node (lf 8191210140627843104918) (lf 127558314950704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139650863194270) (lf 1639370194860933164) (lf 7527028270378879615000)) (node (node (lf 1044928033423917192) (lf 846751500763267080) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832738445) (lf 136905641238745) (lf 139649252048936))) (node (node (node (lf 40134926082057) (lf 950363984375562252) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538930286643) (lf 7010564470111323176980) (lf 33538930286643) (lf 33538930286643)) (lf 761931) (lf 3326265)) (node (node (lf 3691192343) (lf 950367284521107492) (lf 3691192343) (lf 3691192343)) (node (lf 94298575369917379513745432) (lf 8707709970787567370278) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 16443547845) (lf 3383707)) (node (node (lf 10773348927599102173188) (lf 127558314950712) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12953551008) (lf 140203773452495) (lf 100065759117336)) (node (node (lf 59926672416811) (lf 738678309214519308) (lf 59926672416811) (lf 59926672416811)) (lf 1843407) (lf 140204578824383) (lf 139650057355316))) (node (node (node (lf 2885787659) (lf 950362884998135822) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995733) (lf 93469226172458) (lf 103915996995733) (lf 103915996995733)) (lf 6241820749) (lf 3375433)) (node (node (lf 10330573028832560988180) (lf 1004406082137194534) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 9002857878166480322602) (lf 4094074925) (lf 4094074925)) (lf 9076870068535266164902) (lf 1294366)) (node (node (lf 100066833784966) (lf 1062972120357503038) (lf 100066833784966) (lf 100066833784966)) (lf 5302198343) (lf 13724918087123332661300) (lf 98966650126366)) (node (node (lf 59927477723149) (lf 7010528436916257636364) (lf 59927477723149) (lf 59927477723149)) (lf 102762974726248130400632852) (lf 3293443) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p19034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c302465b8da6196a255c6d9095519d636c86748c6f1b6431b46a38db21b02343c6cb0d0d17ee36a85fa8d3f1b7c34f46618dbe1982334c6690d7d19f6334867c8c0f1a9c30346a18d921ba232ec6c90cb9185636486148bef1b5c2fb44ab8d6612aa231c6a508c51a7e351846288371a8420d45fb8d3e106a004c5fb0011315e070812f892204ba62ac44517e92ff622d8c36970300ac5c0457587e215d224fc493093d10361f7840c880f0fbc203440b87de102a1ebc49507ad17ae24b85ea8bc7125c2f145e7892e179a372c0e90dc9050624c8140827b126409e413f893204fa2f2c4970bc917a624b85e897ef16a45fb40eb893203aa5f2c5d30ba215645e18be50b85050e24c814287070e0c21b4baf81be1114245810117fa2eba629c4f10a45314613882791571313e2e285c9189b16045e14c4b8db618aa624c0ef056d2e0e2d185c88cef15045c18676988f03a408a4c458b4617142e485831785310e2bb85c498832fac07d4c3f828e044a61ec49101ba04ba61dc48101862fb261cc0bf02251a0e36a86828ce3017c16b8c1e8c4f19c43134c1f8902030c07d8be917d92f461628c1e8c931b4c324466397a2198a61bc5a70b9130d62e7832118052ea624c8337175119fe344867e87fb0fb41fe46af818212042bc86ae9867124c0a6849e979312045e44c3188b61712617c0c7179130b62d185c49857031c09242a78c5a195415345ff80121a9c2ff4c2989a212e2613c0dd01fd021e248832d010d30961f680bf07fd308e2488329010d1a6635886988d131b7c3444103805e026a07dc103082603ea195c32b183130262498147181130861f6843d018e15e424083fe983f091c1898354983b109421a85c49837091c5824c05887e30124d8cad1036226c260cc177054d305e061812488130fbc2044c1597d203fa609c2f70182049215ac0c7090215e45e442b3856610d415a4c1188a2044a607c493181130361e980b098170a94176c2ed0ca7194c36dc6db0cc5194636f86509813115424f469d8dbe1a7420d4c078b5216b425c468d8d961a32602c0c301fd2d0e2ce82c31685300e1268118881303342044c018b4e17125ffc4d702d91276220849c972b0fbc5ca46338ce218ca32ac6d50ca92ff6356861b8daa186a5fdc5a50b4212e2366c6d30d992f6624b8335027e11d42f2462997b218a25fcc5d30ba212e25fbc3f10ba215d25fac48b09392fce11d8b1297e30fbc2448408952f0fbc2044a8b952e0d34545440587de10125f7c0bd04a52fb617a812497d704945f4c6210c312d1606e8bb9025d01e65a280fe80ef01dc00580789787144c5e14be7866e0ada5f2c5830b1212e25f1c0c317930fb45e44be1849a2c8a5efc55517bb156425c4bdb88b6044a5ecc6df0d512f3e24c833101de04fa5e0c45b17811abe21f83ed179d19be35786b10cdd2f5e2d38bd588ae146c2e446dd8dbe1b725e9c491062204ba349c3970d031a4c36d8680978b116c5e246958daa1a525e8c6db0dc12f3e1ff80ff179b1a4c36d861897971a4c36d862a97930ffc5e3c6950daa188c0924bc5828a03940894bc38b46125c28584b90ba615542f14bc181d2044a5dfc3ef0b0e2d4c25c46318d6218c2310c6db0c412ef607485af056d2eee18a8bb9824a2ede31486df0c3d2ed62d18bb38b162ec622785c4975f111424e4bad805a05725d5c4fd09f610da5d4c5af0bc92e9e25f85b50a052e9626485408c3b1ac430e4ba389be100c2cc4ba188ae17120e9c52f010a082c0e94b7996f218da052c4f517150286050800d01492e7e22d8114973b0edc2a04b9b89be16425ccc0bd050e2daa32cc4c30b76056c17086370db219625cbc13906712e5624284089727115c29085c697230edc1b4467b8d4e19ea5c7c3f906cd2e36266827502b51b4622684368c0300fc20180d68a8f151c25c45cb8c021b422e1c5c30846172a35cc6d30d712e2e02981868c171b6430545f78bee00225c4c05303a212cc0c34b878a5e07425c2c53708ed2e0e36986c287870f0c1bd4b8189960fe41b44b7f807a0a240b94b7d8b72141a367c1d70a9e132c1fc83b50afa0da2323c6d70c8d19e602c84368ce716dc2bd45fd8cf217e636486ce8afb02dc2b686730cf217e42fe86470c2a1b3c127857d059a03225bdc05303052de636c86428d8f180436346418dae19021eac04109c605c202ac05507aa13dc1c34b77801600340c184b303a1192e2fe864a96eb0104271837696e70104271837896e3066c14e8b55000a093a5b7c6c50c1f1a9c3074b6d8da619da5b5c56f04b12da602084e302dd2d9e1fc874c8c731b0c369863896cb1324014816096c713a42814b618dbe18a2059c41b0c5a1b5434f40b1816200440594b5f81162d7629781d496b713e4295856096b3124c1f7844b086d2d5e2498453093d217e42f8861086d2d56275817896a714cc298847696a3116408a4b4f88b2045a284c6db0d25141e28484a10a0d048e24083fd02462d3634a86d50c452d2e31086db0d550ee61d683b89693033408a45738ae609624d8c9b1137a066c4e04b478a6a07525a2c6290dbe185a372c45b022d046e31886b10dc9046617b82ec821f0464212810e81d703ac08d8142862b124418a4b43849a0a9218ac315010f038409740838106021c23b4b41817a095a59fc0370139) (ReplayFast.packedGroup 6 0x2e3401484c309922122696c8ff069a23ea447c25d046234ac44784c90a4e056c31f86c70a7d34ae24a849901612e962938ba49a53250c6948d1c998b130c2748cc502b534a624a8499044a08ac118899591de21cc05ac053010202d2424c8491329347668e89429a4308ac118885312be213a68ec495093208c468e49a3892e126419f49439a1e125424c88591286085c48b8565128a08ec43a8081016a014c11b88f2928721644668d0f03ae082c12e89430992056c31f86c719e2262e292853e915b349c0de4849909222b44d1898b08060e8a466cd0f1a42233424a8499016221ac11188ce9a43343c6904d25846221aa690c8cf1a42257c4358d251a4f125424b8d109a43125424c8d21119208a44674d118a6a3442692c23111d1348e24a84970a6a13bc2b04d21816221aa68fc08b168d3476058884e9a37124c24c81529a3304540a84d17816221d268ac0f90e89344e24987ba993f10e464f4d1189f21582687c1630e15343614e87a69a1708a447740ad809602b2684c91704062162683c4f916f53416012815892bf125424c895e958f125424c8221045a24b4449895f8116014c05a42a38546257c49b81a311a9238e22d85c884d309a41368ac685470a8c49f81a7119d0a8e0cf81ad11c50a8615184190541340e22b845b00e9340604581d099ff007c0ae4cfb899233ec31c854099fb13a42618cc519f700940ae467d96ea0ddc01a81c2894b0e845ba44a1894212942a046098cfa1822152c2c1054933e622a814b0225335e0178cd687470e8c26a803506f1022605d8089002d33de207841719eb2fd4314812e99e7282455781fd162133c60e781d5010a0872677c03509aa0e8c1bb40a3840600e40514ced817a096a675c00d002a034a674c00b0026034a673c10900dd339626e816e98cf10e46334ce3828a04fa06cc43901b11afe17b86be996332c43154ce19696049a632c62118c9337e29a81ce99bb037c60ac44518292e2e21e82b482db13740b6412989060254094445f89f22e2a1e6c3cd08be2fd266dc5e70bd216b45fc4cd98076335e040809c99ab0f4c2b54cd3807a01042034ccf889203fa5a0c44b090a333c2b78b4119a133362028ccd152d33462c884df080d333e54b8405017a333601f80d0999700dc01d84069993301c2f44cc7810202ba662c5050cd218fa610c4df0971157e2af836484f7308406382f7049a09ea661c24d0ebd32f630386bc982b030423e8c151825315e017809c8c9f193c62b8c2298bb11cc2f34079818610fc03c42ed849a0c7c176864e893f317424f8423084a2f6262ec46908ce0cd462e83350bc9193e070864e98af18c432b464f863e2d0a03cc0e100f2315a13dc64f04f5078665e8cc303c22ba40fc89f8998707640f781ed13f907860f081e3141132f665e8aaf13d6079c5524cbd997a27a40f98aa6998307640f881ed15f532fe0f081e5162132f60ee81db13d932ee01e84f389c205ca1d2c0dd00f230f21ccc3a5073210da278c4f309e210da3b3c439087e10ec3b34a77843e29da65cc499092e0d0a65bc0df01fd32d61b183fc996715e438846998e6e17b4399464f8d32193a329c5790ee10a9606f824d0642167c61a8653054932960608ca4996318840934caf824a189433340d98c52327a06ac0d9001e03525f2c5a30bca2f942f44cad89ea061a655c00d00e132a62298c00979704bc5e583fe994f00e404d4b8981162e22652c2c101fd1946328861699472f7c2f14ca189c2163a64fc47917e932762778bf8993717942f48c2d0b92174c2e88c9989de134c25c4c9797f2178a64ac3230261324e26c8c918a5612e2290c5210b91323e1998bf90bc9157e33e863e8abb157c2ae84b8991b0e1c21b459988fe0ee42cc83fa99172d840984c89896a1642643c4df06e53216040809a990703a408b4c818ab6178a63fc3ad0d3d31f601d837498f7116c6398c79886a044a63bc4df06f131d61bf83c898e7116c638c51d0b9131be3148bf498db168c2f145198a3212e2271c4e306f52d460368b5098d710d408b4c6981ca045a633c3ff0a1231963558bf48db3112c36c4c63809e06f2243c48716ad318621983d698bf0cdc09f469386c611fc34983fc98bb10d409f4c5b8a3a170a5d6cbad07fd2f9e07785af17cd3166226858706da1012628c07100260342612c68d0c5d2f362bb8c2481f72f3407d45758b5609442ba4c2f8a4e12f428285410d461ada343c03100e11a0600a80d0872f0e5c34083fa813f00bc04f801100e1197e1bf83ca8957140c25586b68b9700d41ba412d81ba04b22ccc6870d2d15ee26f837685c315ec17085cb0cbd164e2cc84b10b252f8e0ae8b7996f209225dfc5af0bc92ebe26a8376975b2f3407e4b918082138c0b943c9875a0f225a4c283036a0ae25a2c47d18a91ba621985c88dbf169c0c346d9890a127a36bc2c9175d1b560188035080d1b4e07886cf80a210da365c2650d9d1b262c08bbe8d83116c62246bf890230ba359c491168919662408be28afb09942be449d834e1962091c3ed02450cae2cf832a84ef09dc628448b89161272358c4cf17591a9e2638b908d4b11445a44131892204c21e5c48d07950ffe1f683fe87f70fb41fd412d892204b2099c4910265176624785d8879f12341e743c9891a0f221e6c48d0799189635886248c0b)) (q (ReplayFast.packedGroup 6 0x1b42352c0e900da1a92445c299052215bc2c74349875a197a1a3ca8b068e0d24543488788961214202488586020d7a440c5a311c521f628e81c090eb33c410b485989022162433c5af10cd21ce5868a4104462bda435c47919c2327a433c0e9086d218e0728bda90c30bdc092485f968a2d2c60940d981b204ba42cc0c71795215e07782ba90a70ccc5de485182c6070a290c4570a41212e22d8c2c90931214203440388060de228cc5110a31196621f86588a6313bc29884b88f8b114c2d18c9a878700ec26d83c28547346c05682a30f8a22ec45f884903b607d445c81d31185212645d88bf03e6214241cc1cd039e003441c40b5816a1efa422c53b097120fe027806e907b00e46724839895e05ba417c085039920a626b803902dd208e0dd87968ef713d40c042a385460d1468d44e7851a1712218c4d7037210be019816e830b06dc0c2441f8c7a181c03042a391760d4c45e4079859201e211cc2a9052d061627a804f030902b6056849709320a8c180833f0ef610bc2188241047209f415b42a38546208c0568189083e08e411782270442139c47d891111de06b4691890889cf08bc4198ac6883f32e4151c823015a0a8c27381890462088c20f8d2709f224740c181ab009e20ba20fc18912ce20e40d5882885470a8c218842f05720a14217841f0b8a125c24986998d321cd241cc999035a259a411c8231346208c49e877b892e1264187877a906713e40c048239276208c4a280ad048234ac43a823b1a12208c4a28937015a090424a842f092e107c08f889f051e251c2e285b7103a154c4084823904602b40c48d2709f2245c0c0835905520b9c4994829840e212a411cd2b015a21d449b88f3033624fc11f8235128a348c48b478780a605fa273c4950932345c0c48d2b09ce222c27a8183009e21f40d5882289cf06b443e43778a4e150211cc189127a25640c981ab035a08e44814319806201ca151c0ad04830a8c1bb8319048224da1bbc2a30312233c46a8193035623241038828863306240c5819f034223ec1038838848306340d28189054623cc1038832847b013c0c14239830205fc27a804f108908ce027817e840f013c0dfc4f5030502b6056870a816b1ef42f687ba815b06fc05a80ad0126075c12e8163043a08541038239047a341431b8643068a092449d82330926126408f88bb113e04240a7423d919e3494474423992be022c44081ba846715a40e1422d808a018208dc11b0bb106fe0df80b5015a024c10e82151a3622ec24b8499067e2d7c460822d10cd081e2b188ac8397162c3fd41bf82c61eac05a82f512ae0d4c49d40b59a5602d40e5886b060206fa0e5c30102c60a2c68987ab083e10bc2f985c50f7906fe4678497093208b419f88dc816b072c0df80ad02ae0c040498219016a081c11940b580b6124c2188499083e245c05a83191a3222ea0e5c1bf04ba075c0568d050c6a190418081cb092a125c24c833f127a0c7411c89450a6a158469384e710de23ca11cc241047a21d44af88f2839709740eb80ad1a0a18dc3218301092e126419f8249061e072c4c18b471a4e022c48182291109072e118822b110a257c48141bf815a055c1808093037e14f411c821906ee072c03d807d092e126419f8881168e2214117889286ef0ddc4d1883f045e2d1c4254377892e12640458823067e08b441f41cb815a024c0ab81bf0a7a0c04012825d03ae341431e860f043208e424b849906ee0cfc04b83b5076e1e1c116897b0742126424b8301067e08b44bd8cef03951e1e045888719de0e840e5437784ba341431e860f004a025c1db83b506ee0e241d483a1130e33f45a3898e86ef125424983e88397125424b800d03960ddc25685610ad51dee19183250f0d10b602784f9030506fe0df82398602124c24c8238863309fc17489328473054c45d41bf815a055c1808093040e08cc10c81bf133e125c24c833f1a4e25fc113890c837f125c24c822f037d08ce24b8499041208cc496822f067e248a119c495092e126419f8b5b1246089c4774207815a081c110809302ae071410c8225092a125c4c1821f16b6240a103c301134506fe19f897e816b268c49e40ad837e21640df80ad0602125424c8207122e268c49e8239046621d405a88f2837f02b418081bf0632125424b8499067e10b4110822d044e2652216c4950932248c111821f110a02d44814319885a10bc24b84310932107c42b8221067e217a0dfc207037e348443141bf892e1264693833f10a6089c43040ad83ae250c44780ad04ba233400f81590c6a190431b86431a1e20f402d8495092e126442485351a4e158469184e7037e09241a283190ef60d0414d8d2d10df011c0bc484f8be6206a3bdc35112d50c6624b849906320c5c3bd484983ae250c44780ad04ba233400f81590c6e190c68e8976815b223c4a18d0f015a20f610b8d2b092a125c41e8b5b109221cc10f886e9093088c685483d925a088c4494821809e082e0db83a900e502b64478943107a082c4318821092a125c24c8b5b10a608a4427808b015920f64478943119a343c0eb825d043a021442486370c8620f45c68d1d84920d344b34b8d810a2d1a440c495093202b241ec495093225dc41e8d2711fe08a405688809093056c42484c912e5223e0eb88cd12863474694820b111d2126358815902b6) (ReplayFast.packedGroup 6 0x3740638d2b074a09ac42c42758b762ce2139c27504ee09ca59cc5b716710e5e1b183969857238c269884a8bd7104c2f5861e923b1204615449988b6168c0728499028e303c232846708d210dc636805502790ca62d382b682830afc1944113866a051407288bb02260502347c2f9123904ce3478633026512de10d8289043102260a38455011212da02cc0590305358e5e185d118d90226044813e81ff037c16680fe9ac310ac20e81149abf1b542bd4d5d890a1b544c14d5b89a2170a6acc5a30bd1355e27a8b7a908b0fc4236846f108917f626585fc9aab13541bc4d53873e0dca2fec3f9171e17f42bf4d5181d211641c14d4f802200340394ce599ca1dd26a6c011001a01ba6a5c0b7019135262b6824e84f3133413c802902bd351e261815e8c130a743044d45831a057a6a1c475028532de1638cb6992f156c6038c9697df012c6634a91949a2fbc5484d418296303a07dc0fb0a7134fe106882887630ec41eb4d3d8026005405740bb81760472406c483101934ee221847d18ca22f2679c1c3037a2f660278186951b2a3467946098c82191c43784a7049d0d96260838f000218241b2411397b2108c044c1170226012c01880889a7300cc69bc4d702e134d604581cc9a670fcc1f780d69a6317b43ef4d2f828a34ba2b7c56f04a934be198835c93330a3c4cc4cd1808a006c03149ed8116075220bc00d015d07ee0fd89ec872b104c20b8394881311442044bf188a212246688bf099370ccc2d7844f1935240e008818283a309f410081d104b200544814abb80fa025a03ac04f036601d2556caad1576065c54f4cf394de29c40d68a7283f707ec67981ed03de2872679c1fb142207e467941fb83f607f40f88a0893db34bc4f689eb03fe33ca4f6c1f513d934be55a89f103e62b0a546ca8d0346067c54c4a8d951a069c5434d2d9756323229bc537039d34ae06086b29a530fbc1f885968597167416583289a4b16bc0ea85370bc512de072814702810746007800d0402074425b82589a470e3c1b24a5184a6095400984b5030d09d65308a6304ea2942690c0c705fe276a68ec5a318e5328606183a491ab328414a453189a614c2346c0f1056d18be06186b28a2f0af41aa450f8a2e143c5fc440f802207521e6c62f079a1a3420783ce8a7310ec46a408f8a72023a365c0270d950e5e21d8396991f16bc6474bad887e2eb2630cc610bd10ebe1d7853a8dd315bc2cb442188421ba2671c0a919c520263f885f11011346e16882c10fc1346640085f1103927b60fb89ec84af0fcc1f8825686570b241954d178a32070a689c44f17e11b5e02f86d69a1f144c2e14d0b82120702650cca105212bfe59e8aff03be2c52684c6d300e533f63f485790f9d33ee1f983f104b50dc61b8840699cf02a43964ce58bda1dda33ac6750d6d338e2f185e50aa20c2c1e6813099c316bc19985e8879b18bc5b0868d0d520f325fbcbf717bd31ae2118c6a998b02fc1fe43ff81860ffa357c0dd05aa1aba65fc2f918bd103654b840d089a2dd22d6c5ad0bc932ee00f84c902bd32d601e80d6994b016c1ca4403807e100a547c1fd151d2d260e08b49037515ee203857b152d322e0f688ce97a703041d245eb96c22f4a2aec55d0bd5306617e8c5e87270dfc1c9432981c20ca460c4c8989b6136420242a781c20ca46118177054d31f601b80d29897312c1774c798096005a63ac0dd01c21d7a633c7310e460d8c3944c63877a31f262fc483012a049a5b7c09716de1502612c58d06de10321c8c37f072102ae02980aa87f70d8c1fd8c749797332c04e4bbf991619aa1d9c47716a60eca5cdc40717362a5a20ac6270d1d0b6616c82d30f3d0fee20a83fa8b630d8c1fdc43d08fe0fea1c1c5b107052ebe0748b50972b10a42f14b8d88962e5234fc44b1996260a34bc5af0bc51056346869687930eb4344869f082a0f225adc4af0a96075410c4abd895a3222139cb2f04e62af257bc1bb014a070a563c0811517012c05544e387420e7c0e180418082138a50ac37506e62dd401a84d50385268e2b285e28bf717ec231499f85aa0b343e74999807a05c24cac0810155263e05e825880d724cc03581c2930f2dd4443417f82fe060402b8baa9307112c5ca857b1091023e04781d492ff058c10e497b873e2eba4bbc4dd02e125ae2118425056d259e1998bbe92bf12bc25b858e92b30aa412d40ed85660aec0768258928f137c01d837a928b16bc2f449438ade248a368c52f039d12562708170870312541c086d082f705ec00b49339266070a49fc3231879194e329875a927b0ccc1ac493790a2058c499cc6300e124b60278072924713842c8491d838e0bba48bcc2507952446286851517f124363e985790ff524260b181ba92070744257817291f728541fc89d891e712bc259852291df108c63c48e988520fc412c82b880d32c3458a83f914b5019e025802f00e50006033800100d1237614c82910ade096a46ac47f1969233e0d18cc4919b07f467d48c981be3292349c43b0d25230e0188ce691830c041ac447988f2319a134c27104d122fe0ec8cbe917b11f4092440389be100a45dc0e519c5028e04280a29173114c61648ad81de317a353c0270d4d21262258848893f052424f489f851e32ea449cb5907ce0152447c14b0db116b62d685a917f22f7c2f346d187de))) (q (q (ReplayFast.packedGroup 6 0x27a40f589f903d228220f5c1ff03d62ba24f4ca1115da079c58841d983b207bc0fb81dd155507664f489f103b2280a4f4c1df03e227a257fc593121a2bfc0f981f5144929560f781f711c9294e5ba86930809200e26c8d2884d316cc40182690bda1ffa528c269100109ce52885c884d3200c2f885ef102d099e139826704d2294c1378a6884d7134c2ca426784e609a4133826b14a92a9e19c8697067d0576358815d1669157e1db855e94a3169c2d18340941b0aa452840bd817a034a47dc8fb141927864f08aa695cb02041e98053015d17f601585fc84ef120413b436580420d922afc02d0abd2b6600d822c81ff112407f46638642198a569c0e919810ff621f83fc95a3112c6ae48bf8b5e22fa566c5a3185523a61f988e8958710fc5614ab789962e3a03ac03300e9203623e880c907b084441e4ab396f612cc68043c9891a0f22035c00b00d5138e2718a1491d310ac474469f890a1a7a33cccb9030e015c33c4aad8b4a13d447144b5895a12d42d28511154731842cb4a9f88fa33d24efc0e11b1927160178c849383071c1218a7e85c313142db82e083f707ec4dec21d0e1926de0178085013526ce07c80648abf133c2af86b082bb13240ae49b183e207dc4ef437189120dc20cec19d136626c40d681ab136d26ce0ce89b3159a06bc56c419d938206740ca8197138906764e089bd033a2c1a4e0c193033606644e04a9d953a2adc556819303362aca54eca9d15a6067c0d38ad0953b2a7c54e81ad15452ade0c581911b4929261e283e8945f29245728231145d29261158229149128a654e8ab7047e28a26d3c29d0f9d1f363ae87cd01aa030417d8a609ae7116c0a28c6888c30bdc126831f01c20b0469583a508c235ca0bbc1770f7533fe054831702610ffe202828f080d0cb621f84810c56142467f83fe82370cb42cf811b010d350e21a8c729a730c2c0974cb7818632da60bc47d182d2d2e19a835c95630cd445d445988b21b3a424c849113e221a554c337175203bc6a14a7d96962d124ffc4190bb127be4ff8ab1155207744f7411788b6169c5e0811714fa300268cc6210d56327a60cc621183133fe2bb88b899632fac613440b8b16102a4bfc30112fd102e228840a988306e469c4aeb82960d7a235c46f08d610da505c47d06ba0d7c18582f1196230f231cc527099214fc31c8cfe93ff27fc0f781e315d527fe50581d913fd2c662978d0090bf0c04386484f80be310240cc47d10bd200e4018d191031200e427880296132c1c2db8b18951716ec58445478a96151a33fc35906be04e4545443b967e085220bc0d70016105a1e5c04b1a9e02ba1c9c43b06fe0d8c1d683930cfe0f2a656c1bb195a070a6d2c18d160d368e12581189b43169c638440b819a102a6cfc0cd169d31c62298c709b3b162c5c64d9b8b1625ee4bd85c29b33169c6384d97866e25121bac3750b96043a6cac481182d0d3e650834f0c5d364e09c80b09a5b19e46964c1b859e306a6c8c5a318da159c2e4497b971a221c01f83e512f532be17b8caf1869363e06384789b1b22f45db812e8cc7167c2e78c350cc617626c5c1b7040d29f60748b99057129ae53e81a714d5045e074823d022d36262d2850b0b9103f65f480fc8657037c1954d8786620d6266ec2c119b931460188c509b0b0c9c695427b8af20b0c13d4d838c721ac26c0c0c308f10366070831f01b1313e2d1844f189d35fe2218c6f88fa31bc6114d7d858e037c61d8be91809129e01084a6991f0ccc4a28559191d318622785c895a72b640d18acc82ef0a6c0bb82bf049a31845694d7b88262fd264ec5a31ab232742f24d638b46358c4714235959e28dc11a8ae89af310dc02a814298c3125c4198c6102fd0dd601f8374994310fc6504d778c62308a312c2f7056911fe61a82f70cce189448e439788fe0e5a3e1c0c10f852efe5df83548c5f120431747c381861f0a5f0c30d17c135d65f48cb6829b053436c466f86aa19bc64f4d738822302a22ec44706fe117265ec045071e018c65e85069ae309946a44d6f877a25ea6b6c5bb0a0d35a6007825886d315f46b48368971f00ac5c74609816e18226b5c011013535a61da80a09acf0fe4013857d0d4d359604a86f08ed70edc1fc876a9a4702543944a6d812a1c9a4f0ca6d13c207644ef4a6d83de077453646758cea141a684c1d7014113ce14584f299b32da420546b38902030c18882f50d6533062d782ba99670dfc1e74c6188de31b2478c93512620a74478424585fa09141aa43fd81860ff262ec3250d1d2b0e24083fe819f033c5614bb398ba31825a7c58b1a252ce6008809c958725ec2e142d78b8630c428082d693330c942a985cf0bb11ba61de8cd881130394044469389c22662253c4c11a4505e60038003053a093c25381788b8b169c22d8bfd0b8a134c374406d80da2d3a16bc8ef18d602fc02d869281f70b5c061805f01f5219e3bf87930af21e3a2aecbf90ab91b3e24b886681cf039c3674aa7954e29ba552c1eb15492a9e53f81e313c5243639a8cb30e612326486880087370e6c02883868d3b169c63946178b4e2eca22ec0df1192030417d86170c321a74310845d0249106e313841a8dcb1b940748bdb0062169c22a849316ae31cc1f384651a1122fe29b8cdf0bc5216642c8cc1117e2ba242ccaaf1586077c5534277887e) (ReplayFast.packedGroup 6 0x130c0ad863b0cba00bc583889b00520e2403880f504dd00a648a819f00ca001448f81ed0986056c31e867b003223b41f88c8b156e24ac49784f91925001e4938915033e001448f81ed02ae0fbc02d81c30f2e00fc10a838f07862492002c8b7122a0014003802903ae07c405083c1125100a60fc889b00520064476802f009e067c03281590c7e19a401b80c90416249a064c19f1ad900de0fc889b005201940cf81590c76197400c88ed009e00bc1c4807300e206dc07a8278800f001448a815707de20b401b8007124e070c01f806387120e3c6318924807f007c032819f02b218f4303801911da233c031892b1a0e21c201bc1f1007e24a2003c82d003e067c032801911da056431e867b0c0e001c031887107e6014c0408017006e226c27a803f125213243748ae5124a21141b384d307f224ba031c04500c5001e416801f00ca067c0ac863d0c0e006447680071136287407a803f125218e44958ae50459001e416815f0856107405f80f9022a00ec0038924807f084c1e080a0800f0fbc39886ed06c60c0437883e502a9001648a819f02be019400c88ed07de215401281ef02b218d431e86470c1e181c0698175105a06141c48005124a13546aa8373007e0ed444d809701f2000c0304005804a01940ac863d0c0e19ec307863b0c2a18d4323815f000e03e40308003000a025c1b180c8800f0bc440f83eb11360a3413f892f1232001c35385691251001e1c5838d07ee0d8c04b8003000e01846a4812501ee0a7c20d418599a20004031887101f2001444d828d04fe24bc48c8d49053602920bac4f5122a21540f7815707e206dc3cb85470431034e42a802500ca24540cf81ef02b218ec32e892701a609ba01ac03507de31dc2e58379125e0ed426d85b91252128428140d3924e24540cf815f02ae0fbc1f984270852107407a8175105a070c07c889b051a034c49785c7007e16e449283ab071e1eb20bac17507de1cc20bac1f90186226a0afc065003223b41f78429083a05d444d8257105a057c48a819f030a249c136892f0b8e16e406187da84db05d444d802902be24540cf806502ae00644768257105a06144938d470c7a19ec261826d01ea013c1f783f3100624a40f88287005e005c49987c307120264061894706ce2492143c803031d06161f781b701861e6a0afc257105a05d444d802900ca006447683f107de24540cf8287036e0e8c0c2879b124a0a6c26783f902be24bc31d84d30cba0b8c2ca428782ea24540cf889b005201944938d470c76197448a8279924e09be2dd835305c909b648a819f00ca1c02135c9270852107449785c70b721e7212bc1751136019400c88ed07e20fbc215841d00b6069407c81150e761d5412b892f04f20fe431e89250c0e09ac27a84d5122a00ec25c826d10aa07bc00087470712152450a426d922a055c49481f104321d1a01dc03b1add09ae4978429083a249c2e385b90eb1095e032841d02ea10ac02d8115113603e40d2873b005200644768157100624a465d863d0c0e095c42a826b045b08b4438426b80b611bc2368ae50a760fc41f781c31a2e09aa12bc8031252055c04981fd031f0864386417587de0fcc0bc80d7007e063c4018175125d063e492806510aa055c236846512520f140fe83b704321f020bac06507de035407a83f301ae00c441681a5007e2494267817910aa00940af863b0cba063c31e86070c1e05d4184418f868a16dc172417587de075c03080010006025c1b1873080cb0974136826f04c2226c497891900ca249c0d3817910aa0fcc3008287124a05d44164179806e34ca0bac80312520194493838f03fa157a032c4d31a5100660ba801904ba23a412b4019831a0fbc00c863d0c0e019426784c9099a130c4928929125e249c1e183a310aa20b4012804700c601841c480f90806226a032c065053a24641f8829b07e6096a032c06510aa006431a864112420634411882d10de13b4495818f02f221c20c7c18f1819208e48a822910e22b1c0c7c139116d05e6114891480cb063449080190c6a1904323863d00ca2494016818f104605e24d9c11f11350a1e1f783f300620a1c06b482387de0fcc08f889b006217fe0698109116d05e648f8179116d0b8e2d982e282f30d5c0fc889b02f2208c2fc892e82f305d4214842b057224640bc80b70bfe01245cb887090470fc41f9828104b117e61f7850587f21cc20fcc3ef07e600c4555418f80320194492802d0c7a181c31d85f9031a05d41f7882d008e063c030889b01ea07e406a828d04fe24bc48c856d0ce507e60498157123e07e410a882280cb18f4303806510aa141431f8669031a0fbc4d9882d07460e844938c7709d62e9c49749b3804a06341f783f3008e063c030889b01ea034a282c035007e20b444d8047031d019631f86690c7a181c0c683ef0076141449383a31aaa20b41c4801f008e01944d980f5143a226a282c3ef007613ac2828503071216e463b892e803300640c683ef099e132449289290786215468281ef122900666a28019003e00a4416889b18c32c1c45b4c2b874620b212bc25d04c2095c48c49219242089c48a4b8f805e0fcc0408c78960f0fbc1f98aab8212034a50ec3ef07e631f24f8c8a501f220ea4f4c82b01f2226220fc89d01f220c20c7c18f003e09b407c841f1a8907ae0ed8a1c83d3)) (q (ReplayFast.packedGroup 6 0xfc02380bf07f204543a6821f13d1011e0da8005008e0a2445782371131011e0028225000a22bc4ba8283008d00fe4b2823711f100de0158005005a00dc01f8283044a22ba01fc02b005a001401b81dd007e08944ba804785ce254201fc289041e228c41281ab0f2d00de0ee83f9006e083c3864037817e047c20e842b022a0fbc4aa883b13e206ac3a0402b8ad200ac2188093043500ae0dc843106c2024c23683ef08ca0a2413e820f06020f14014802b1292253c45088f512620edc1fc81930f6100ae214842b00520ae4049846506c211b41e281b900560fe4451889d11560edc44c8193053a1e8a015c09308ca0d8423683c50372009c1f7802b0f621fcc00e8247113900ae0dc83ef085210ac1db894112c200a415c890b03260a743d240298372081a00ec4cb07de1ec45c087f30afa091c49a400587de00144658037003a00a42188c4107460834107828b051209f44928855125224bc48d889b1232132c6b34029800a232c01b8047125e00a4492802b007e0192015c005119600dc023892f124e246c2dc8915035a107421485c700562154014892508da119426e8929078a07dc1db87b302ca1f22032c005119600dc00e8047125e249c48d85b9083a10a42e3802b10aa00a4492803308da11940b9820f12520f1403283b7123209943eb404787e20fbc214841d09c20a2c2e485948057249c014892509820014465801d006600dc10684f3125e011c144827d1236226c48c83f900560da2023c005119600740198037041a13cc4978029124a249c1f78429083a05e444d891b0b8e0fe413885b90fb500fe1f782890a0a226a014c005119600741f780f6803b246c4168037000a232c215841d008e226c08a80f9003a249c01f809f10aa00e410680a5005213cc3a88271125d027e00288cb07de027c069c04107c62dca04fc915105a00fc00e8927000a232c01b8047113603e420e842b022a06ac213892507560d941c783b70ea224a41388803125d00fe00e8927105a00144658037008e226c07c841d0856045448a81ab07de10a4145892f0b8e16e43b7874307f2058c492874f00822dcc0528855077607dc494401d905a00144658037008e226c07c841d0856045448a81ab07de007442a803f036a1d0404f828b125e0fe449280c9873e2dca04fc855006e0014465846d08ca2ffc1ea820f124a0f1449483b70e7d011e1f783f3007a0a2406b403f91da011c00d8915035603e40308603007e019448c82630c1101961f883f304b100fe48a81ab006e0014465825d04fa182448c401d800a232c26b882d122a06ac01b8039041a34fc0b98b7f036a097413e889b11da246400e80f90c12011c3018060806f245400288cb123e00dc12e803f013e0a3c141892f1232246c2b6834d01a608440b1816b125201940af882d019206ac49384f5108a20cc14d82e082bf00fc00288cb013e00e4630409f813e247c48a891b069a1c820adc3b5008103264168915000a232c28081af005202943d7409f91360014465803701920a1449783451236027c0ad85f91249056e00288cb006e0a14497803f04ba247c48a83f107de0fcc02083c3076a24a40fa84c50a8a1b0c32d825b05360b7c0d681ab1856249a04fc91b000a232c1f780f9105a027c49280f787422dca04fc03f01f220b407a892f000a232c01c8037123e24541f783f9013e24a40fa870d02c601bc3dc804f032623b204fc005119600fc07c882d01ea00dc12e8211078210c404f8927071216e42fe40c981920014465803702c6034e48f82f90e19032644d891b006e24541f883ef085210ac20e88d50b9201946c5882d022a06ac68a40659232246c48a8429085623b415c81931a1900fe00288cb007e00cc1f783f30bfe019201fc915123e21540f98037000a232c01f806382c61c3201fc855105a245448f81f3006e00144658429083a018c10d891b03560194147892f007e249c2e385b90e11019648f89b310a900fe48a8563007e24ac11588ec807f0fc401f4063922a1e5c0d5891a807f13d42a3403787e20fcc12c8037007e018c42a403f9232247c00288cb085210ac01c806512360ae412f80c9036a34da01bc3f107e6096448c891f006e0fc41f982591232018c42a891b00ca20b400288cb007224540d580d31a6e00fa069c065000a232c06481b51b4e23b2064c82d000a232c49380290faa02961f78427083a0eac1de804080cb245448f8005119600e46208b8f10e200dc48d8065036608a44764065922a249c0d68005119612541354063923e001446589b307de0fcc65a403f924e016c00288cb084e10741ea892507560e3c3cc403784be246a016c4ef007d00a61f7806280330fe41db87c6800f09a452840059236055c00c88ed00ca001448f891503da067c00384f5005218ec32e803710e208c4495802d007f0fc42688c90806f13d448f8915069a02945bd829b036e0b7c41680f501f2226c50e8036806b00bc4104029922a067c002891f03da01940ac815b005213244944007922a001448f81ed02ae001c016c2170e19001e00388b680530fbc0168025124a0f0c42a4007800e20b448a819f00ca001448f81ed124e130c0ad863f0cd21b1c01483a1006900a6003882d122a001448f81ed124e055c4928029006f08543864029803223b40278915033e0194002891f03da) (q (ReplayFast.packedGroup 6 0x12e200bc4f5002e06ac0d7895c81230fe44c2401789ea005c42181ad106d005e000800500660fcc0278017011613d40488889035a21ea048c4f5003a02441188996812300740d6823112c9019603284f5115206b4451406584ba00040028065008620940d588a280cb06241f883ef004a225c0f781a3034222a44128d5709ea0e8c43288a700fa133c0b0863d0c1e025c06b803f8a5e30a200ec03f003a228a01fc001000a347c08f803e80bb07cc386403f803a00fc114887a807f00fc0eb805d004a0074000800504ba0fbc4aa820911a621ec47c896100fa13e45b28b470c7a00443078183012e0ed41db84e312b501760008005003a228c02e811f12a901761008cde803b0004002801d007b075c66f401d803a0004002803d04021c3201ec01d0002001429a83f1007a13e425c816b19bd00f600080051a3e03dc01e811f045221fa01ec22910c9007600080050a6a00f414c801d007e024c10e806509f2075c12e83f31a3e237414d805d012208a407bc8fd023e2262048c87f11120d3424e403d807a06240c981ab033e231c2168826807b0004002803f060201041f88535007a06f427780f6807b00fc000800504120c0401e8297008214d41f884f9012212e40ad84e508de0fbc21485e50ac20f6c271415b8a6a0fc427c80f78a2a12e203dc011168d01061a987aa807b0004002803f1a3e0c0410481d7004a14d412e8281003a01040de8a9d007a01764348229118d00f6214842b0572001468f803d0c7a183c03d807d012e017407b822911e903de1da83ef053a242c1db8905168e137c006837a80f710a421582b910ee21b414e805d86a61e82020c001000a14d4140803f0412075c012825d07e213e425c8b470976137c008807b0306061c0c4829b00ba010206bc8ab076e229a02ec0050a6a0fc425c84bb00110106012889711ca234446f80b7076e025c30686110c921b1c12784a90a8100fe0008cdf000900761f88c988003024c000805d038a010401f40018002007402e407f837a2a743cb401d84fa07740e2801c8083159410d4025804a008c44b402d835a234a004c35317c5000600488a100ba00040ee81c5012615940164001838a01fc0ee8001003b024c2b2818e80030fbc214841d051625244a98001129600741fc85c7129a06b42dc87b702c61f2a000c02307de01045b983b50712025c30686b90c0a035c41a81ab01f2000206bc38907de0e8c4a681ad16f902964b483f912b5017602e8225043e243a048c3f107e62562023c4e9008d0176004822107e20fcc112895112b22602004c2e7001100b610d870c80130ba4004815704960a440168225085210ac111805d056e056a02ec2e90012055c1258291052e07740168225038a024c02e80911189017611182e90012055c1258291052e07740168225038a024c02e8891012313e40c7806587e2324a02ec00902ae092c148835708de04e45538139181900b6125842908560ae410f822301ad0026004802d043e231a016c009049600b411288e6805b07740e28093005a0194027818f0a7a14ac02e40658386341c1118868805b00b40c7400980ca089400480f6808706cc11e400985d2077403f81c5012611c423683f30446029414d815f051605a404888651122225401180b709f235c4325800902ce05ea004c183008600220b4c24b085210ac15b846f02d223141ab8139154d05a60ee80631a0d057e4ba887f1a0e058c0d98d6113e21bb2052c15b014a25d422f887e82b7220c22f8980814b056c22f80a51189056e4488063106503de174824b085210ac15c821f044623f406bc90110da22d4052c357172d019603288d303ba09741f883ef044a072411188a312aa259443d80b7051613e4683845f12d205a40da816303660a6c25c895d1ac220dc6a4852b097e19344b080370d8e15040ad895a813f11bc5ca4065843e23e202ec3f109f2060c25c8169052e13644724047835a16e4281403d804a067c0ac402b91fa244c14588c6803b135c002802b003a00f40da8163008e2dfc141809f1271011e49a83ef085210ac20e811500ca227420f827d07f223c415c875c807b0074015800500fe135c02381d702de00f420e842b022a132c013825d07de20c449a8065113a03e413e83f90e8224c405b857d1a962adc309805d0bed011e00e802b000a135c02380a502de00f420e842b022a0fbc49a889d083e2d9a052c20f12720194141809f85ce24c2032c939023e2272023c02b003a024c232836108da0f141f7842b083a011c08a889d126a250420f876a808f00ac00e8047012612da023c4d7085610740b7803d022a006444e8037812611941b0846d078a0fbc1fc874d0f8e03e41db89608033024c232836108da0f141f788470032209200ec02b06c2024c26b800508da0fbc23281dd006e0f140238065108e0edc00e816f0f8e00f41fc8824803b211c1db809308ca0d8423683c5004e086c25b827d0602209400e883480cb024c00281dd09960fbc215841d00ca086c25b827d0602045404f81ab014a22ac1fc80f90e8102960ee802700fe0edc2948b6e813f024c232836108da0f140138961114625241db801d87f20072032c09308ca0d8423683c507de05bc3cb803d0356228c00c8960808f00140b1803f83ba1c3201bc00503ba00ac1f7842b083a00b401b81b502c6) (ReplayFast.packedGroup 6 0xb6187801d066e11d407781430b5e00ac1798345060617442e98467005a00dc2b9898f14ca030406387730ee2112c5ac8407152e34f41c28c20806f2f9c00e402d828e1cca00ec2f3005600b42ef87190ba209541a28303049a0074592402d85e60d1418185d104aa2f8438c402b8ba211d4456825505e60d1418185d300562a4c126802d027a04fc2ef8a9b13da2a0c1128a88805b036c072875f05a23052015c5d108ea22b412a82f3068a0c0c2338a93049a1fac5ab87ed05a61fb460786d90ebe1f3467e8658804b08fc11b8a3b13da2bc200ec30d049a2c8c09c8a3b046208ec28b82eb0cc219aa00bcd770ccd001622d8c008007093458e4001800600ac049802d137a00b400e8001000a005c1a8897516be011a00bc25d002e00ac0018025007e2de40ac402d805600040028037005a007412e801700060094015803f02b218fc36383f1008213242b585150a1a262c25c4041805a097400b8003004a00ac01f81590c7e19a400e899d0e1a0c040208993098613a428185bb12c10106001801d133a08bc4be899d08de10a42f183f107de08ac19d890b0472134c28e858e805b0074015803f04ba005c001802502b218fc3638001000a1e5c104856b0c6e190c016899d0456242c6ab8231111900b6264802d0a8a0fbc1da83b700822632016c4c907de149c01688cd076a01044ad83530491010626a8d52807f00ac00e8001000a00fc3868041041215aa020c02b00061c3400e88e700020014049821d04622d7c434403f800600ac01f801d00ba225c00b8001000a22cc47388e50a4e11bc21485e30e1a0c0402088eb098a14fc362822f11b6018c28e850d000e056c1ef8d9310d1018e3d5835311a5010618083f107de134c2c788d30a3a010202ec093137900fe001801d0002001401f84f5118e08ac473402b800600040028a550047075c3684003803a0004002802b0006058c01181f300ca25d458c8047846221fa011c0630007007400b80030056011c000800500461e5c102856a8047109c21481d703e601945b488a512de137407b896d004605bc27f8033156620ec65e887e808f00ac001801d00020014213842900ba011c0eb807d00c9011e00b805d0f2e05ac2d9802b00060fc41f7858f008e22a445885b91145011e2d983ef07e2163c08f804680cb07cc0fb897080bb058c015800300ca01744aa40658e1a07cc2dd896e808f25bc4aa85b912f100ae0018001000a0804145802b008e1b44032899280fb137407b816f16ee13fa023c41d00060a2c21485c7002e1ef4015828b07e2000400281d10402000c00b801d04ba01f44c988ab133a253c4d08961016e15b425f80470d6a1af432086470c0e35245b8829b12162e240d9888d108e03e456c407d8002001410086d080cb26842dc896080570fbc06981f70a7a000c14583f1000200140e8820105e2005c00e809308da11941e2806500560edc4c68985129626444ad852709d212f42b685b9095500ae3cb841d0852171c0ab83ef0f8e1f24052807d134a266c4c884e9185e0e3c42681b3045600aa03ec5b901210196049846508da0f1420e84290b8e22a406b88b1114616e43e44003802e007400080050126097423683f10856119420e856901920f14001820103a20a2c2188115012e07dc3cb81b500ca22bc41288a701ae149c03e816080cb10a421582b902be21044a5895b00ca24120afc3ef076e1f1c3a583f9014a03e44264097883a10ac08a80c907de22ac4238989129e26844b0802307f203e46a587410c2606d4304890a8007024c232856908da03241e28017000606e404b897112da0edc3da4097800615a4064815f0372024c232856908da03241e280170e0d000e2b480c9002e00740018097023e209204bc5690192025c0afc11f01ad025e0f985690192007408f88af115601f445384c7005901f600d86c50c1e08ac04b889900fa06d427a8b7b10c9000e4b8883b114a25d44b681f70036131c1db802d0d861b145b686050c1e1a9c04b800301860182032c0f9053a1d2201bc2090e19005e00b8193003a08ac4b24017802e0624000800507e2226401b815700ca075c0f981f716d223f4015890b120a074429784dd11ea1b2c47c4065806e005c1f7806516e6032448383a1035e20aa032c01700ca242c01b8157113200744878905098e0edc01686c316da2e0408f802a80cb00dc0008005040a1c3201bc017118e067c47c402d8a4e2e7200bc189003a0004002825d07de01940118017005a355c27a803f14aa00dc0cf81a1106e0e8c4b08b6502be18f4448898d0c1e01f41db809682bf0fbc1d1825d09922d94293863f0d8e15041db895a806f13d401f8a550312355c1f788e710d2056c36288e50a4e057c46f83a3006d057e0af8161898e150201fc3f1007d056e03e802307e2183c33d815b11be057c5c0809711d6295426c852f0971057e1db856911c9056e307807d07e20fbc26a84b90a5e295404b83b51aa500b600b815b005a23820adc19f0346257201bc8270356234a00cc8d7033e255200bc0170086056c0008005002e03dc0c4815f006e20ec423884d040207dc5b48019108100de0ad815f0002001400b80f700ca0624215841d035625541008b6912d204544b0895b03ee00da0afc28b107606ac4aa415b823e0192064c3ef019103de1f8852f09ba))))) (q (q (q (ReplayFast.packedGroup 6 0x173423784971b2e09543f0824d164a017418585dd023200943328ad50caa0324150845b0586200202ec711003a01540208d970fc209342e8825505ee0c0c6ac880105862c72020c041003a1c4402a803f0e4217442e985cd08ce33846a0825500ba1fac440845b0a3205da020c03f00aa1c4400e85d100c61e14020833304aa173418583330f02300c3328655049a358c3c982c305422c841158b0080831c44031803f00aa174c2338d590f2601043c0827b0f1e1144664807d991215ac032c4d509a61012020cd590f26110c17b85d108ce16bc07482b7131e010415a878e80c700fc02a871100c633840328d5908fa01f430f862116c21aac5fa8413088604bc04bc31f0fd901f66ac85d10b9a119c03e40658ba21734233830b066601946b1807d85ee22f448e80bf0082205417687e880cb11f430f862116c21aac6bd812e80c700fc02a8711003a174423382f71ac6200422182b50ff6010405f8d3a807f0154388801d00c6019401f847d00fa1e1417b8cdd1a56025c3f040d199ba1e0201fc03f00fb0154032871100c6338406081690dfd00fe032871100c6015400e87ff0f0a119c03e803f100101f606084610fc2112416a80970749019603180550e220074032830305ee365c2e882550fc2346c001406580c6127c388805510320cd46ac881702b6204c17b80c10ba611cc2338ce10bd233243f58423191203fc30c862118260484406809306de0f12031c0550e2200743b280630e72127c3b9847d00ca1d7c03e86ab093e1dcc19a8d590eea02e62218bf480fb018c39c83351ab21dd413d8771093e1dcc23e82f70ba2119c3108125017e2e6c21185e880cb00743b2805519c1018e2e68ce10ebe005e18f8017180501562a880b902b2018c3b980550e72156c3b680a906460f34098405581720564031877300aa1dd4221871105ee177c2a885d108ce01942b9898f01d6029c15a8771173611343b480d30d521a2465983d30ed9019603180b90bb6177c3888c490ebe330c03180b900aa1dd438885df0586036a02ac5db092e015423a8467089e2ec42e484ef0d91015603180b90e2201540ac877300ca330c3af85d104aa177c06a8771018e0c7452f406585ee176c2ef85d10ba6326c076877109f2031c25c8439179215dc68740638ba211d4233849700c6212c4408acd09de1b242cb40638e220564031805480bb1e4440b805d0fd5018e39985df08ea22ec03187310872055a031c5db0bbe17442e684670082019437f87350e32017617b82ec80ab056405c85db0bbe1544388801d0ba211d42378467092e1ffc3b282f708fa01743c280e50286029c02a880108860ad43fd84510082034421b80bf0fee0df40928415079d01562ed85d10ba611bc233849708b610dc27b80550972143c62c85c10ff615dc6c7405d8e22007417b80b90eca05643ff83030bbe1744095816700ba01f4031405d8ba2177c17b816708ce200422182b50ff6017402041598172176c2ef8711003a1744233816106061d9417b8c09181e1e140b3807d00ca01043fd80c702b1059e12a87e1049a0c7c591416188ce02e46a086f481b70c7458f40b9827e02e439940d188ea11bc1c08d78817303d42ed8711003a1744233849702c2112c0b3809102e612b464480d101b60f641b780b881b703042ed81750906304c311861b01b6204422482d50fee309c24f878c81b70f4423580db02be1cd20bac3df101503462338161089603d40b385d1012205cc64484ad0bb6154438885cd092e0f1c0ba8ba302f21ca405cc44b08e611bc23383e1078a332c0688013017232320bcc4830792187c6094175895a11bc2338ccd080a004c05c836d191905ce23385db0ba216445fc8ccd09ee02e4235416782ce05820b4c4610e31059e45c85870ba22f7a0b0c7110bbe1f140ab843f0e6105662c9815882bf0b54667415b887e18920acc303119229a20abc2f70e6a0ad4398413f90321c4208fc14f06b903de3ad80d781ba111454f40d388fa122a00ec01d0e2103265d58678816f075401b40a597ba332204bc30b128902462258b9a80fb1f140a9406581d2263c15b40638ba22f0402ec98f177901062288b9a807f114c619401d807e177c00e403f861e0d1418182f300820d4c585401d868a0c0c179801d00820d4c01f85d10ba6177402e89ed16262ba411b8acf141a2c0c132826304c22c5452d8aaf113e248c0b281b51545017619c83030ba2174c5898a37047608fc5748acf039e0aa40be8b03097209840b28aae8083174c582805d165a177c1a58b26807f00741798345060600fc60d8778807f0c442e98041048e00fc59385df165a0176112823115e627b451e403f8ba20b4401f874508b62f0c5c140418ba2010416782d1007e1d142d1845b0b9230c42988d6280830c442e68b27177e0d542ef866b165a198411d82ee805b2b3c015c23f162500761a2802b005a126c00e8154806f08540f0870c803b174c00e833708ea03bc0a189ed0b5e0bcc1a283030ba2119c02e82bb056e05f42b9898f002a003c5d784b9008200dc5cf8043008d00de01b845117e215ea01bc59304ce059401b870c80bb16bc2e8846f092e0aec15b8053030615cc4c784ad1756003c0b8845b157a099a023c21710b21c32020c4dd09b2099a01fc2cf05b21ef201bc1d70136078426e8aff03d1) (ReplayFast.packedGroup 6 0xe1c0058011130602ec1d94003807e16cc1a2814d01c607b41818b410dea1c64001871084cf112c24280a500c5096e5c88848828735d45f640e381de16bc19b8ba91b2e11d4449814281930dfc0548cff075a245a01fc03f0e6902262a58088807f032401f82910926114c133873107de05e41f383df12f6096c2d380e917fa09ac15c8d8901c62daa12dc17904b61bfc18d826f0e321c44385859f057a0a9a137c3df08a60d1428e82730162339c51f83531471096e37f83df02f2114c058834504de0d0412d871b0e261cbc15e80a9147d09be00e8d9084cf0d140a687308433086c145821882f3162c0bc40cb81960dc20bccc1d04dd02260b58218807f0a4401f834504ce051c372833b011100fe1488287007e0a5c1f2861707be1cdc37a87290e221cb42e7855302f10a5e1ef873705ea0a5a15ac66118690a5e1f2872909060f9c39186f50e320a5c163858b171a316c05f884f0e1500fe24284530b462ed401f801d185a16046514297891e1bd438c87110e5a1c8c2cf845c85230ad4148426f8b1609ba148c287189e1cda143c0c90e6109be6cf80cd08162e7c67785c284c3120414b40c981921cd2109c48d18fd081e1db872682a70a4414940fb87be1f62064c0fb0192054c1f283e70dfe081c074800517fa15dc28082f504c202fc5cf805b0e520e5c3914207840e03241438153068a1bfc1f283e707ea0cf410982c10b86321c13742c187ea144c1b9826f8e320c6c1628c671661084e06480fb050e054c37f870b08b636241f2851d18e216842e787190582046c386855104dd054e07d80c902a6084c1a282f5059d084e0648213050d0b0618a862b18321ca20a9c287040e032407d82c1068a054c1a28341068d0b0610984810be20d143f5831517762d8405f866b05822f443dd42cf800a15dc13080bf02a62f02160cd4302a62f6a12bc5a50b42151a109c5f10f21032607d83f5058203240728147181211a409e83df07ce03fc0888c7b079503260728147181211a409e86e507ce116c0648d8918d2012c18c8c5b051a084c12a825685830a1c15ac5f10e650a1e103873684b70c4c38d40fb84b61bd422980fb0b4e310c14340fb87ce0a1c2bb83e518b60bd407d428795861a6c3138c3a81f70a1c3f3871701f61c0a143c0c309022fac143425b840e0ad42f88207056a0bd412d87730b4e030c21f8bc90aee2e84403867118b61eea15ac2b5068a1ddc40d87ef05ea169c32c8bd50aee202462d86710f7d0ad614d82b504b717c412d42b59afa1dda14fc011030d0a465e6829080b310dc5d58058852f2f1c29c4287887e32da103c2070e6909fe256851519e502be02580ae84f316bc19b885682b305642f1426d946e2fcc574402d805a28da103c2070d82007463685a30ace238a071c01301c63232109c2131529081e10382018402096600e8c6d08a6159c5c1421386a62a22103c20704da0fd406a815b06160d140958151069e096400e8c6d0ab6168c5ea876704f2031c10942798eae338c3a9426d840e056c1368337068a054439c83f501aa030c52683531495081e10382f504f20a3c2bb86590de909e61a2812b04f1081e103827f051e15dc17a8286851f170c285851317862fe42ba42878cb21ce213fc34504f30ce45f24207840e09b617a826c840f0cdc103426f8a8e15aa136c26d0aee096c6c086f484db168c5ea85c318b6144c64e830b04b609b43af8745048e0b14337426d9afa1e9c33887e284b7096c3b9426b873234b2134ccf1008d099e22d85a3092e039424c8c0908ca10dc1cc842083db0d1417d81ec84cb11a409e4261890204942f58bc884bf35f438c425b9afa1faa12cc2fb0eb5095e17e870c84ab14740b18cf2849f002c59c424b85ee361211cc01d12cd08b630f866118b9018e03185ac844314dc636411797fa147422d8d89022d085619b80631751084e1818a4e84230c74347420f866a0d62105c335029d08265fd8bd4840f2f940ad415f968619440af420188a631120f7c1f903dd07f615782b11a5907e65ba83fe83df334c52984950819044622a814701ca04420f6c2f50fa507ae57e8231146507a64ec89a901f2281a0f2c0211979078e1158aca83a3074438641e181ba2b0c348835916c234e20eec44917a50766314813083a307a40e881d903ba07aa0ecc1d115f607cc50141d183ea07dc0ef89fc839308a456541c5818211820d1cd8b057106864178191832226c453a81ef13cd06465378a8f13c5036e0ec80da831f0c9c31740db81b6063c0fe8aa4831f27ac0f289f8830b13c4291417d81d20ca20bdcc4b184505de1998ad282eb0b743f6417382e629ac53c417382e62a640c68a7282e706440cd8a7082c30acc27c816082d31a4c62085c282cf1de419787be82c306040c185af0d19055e0ab879e82b7168c00e85e482b311cc2ef83d682af1de43dd87a705ee33740708017063e1d142e78d8d0f7e031c3dc812191023134425411984aa15bc2b88c3081ff34f420b40eb81c22a7a06dc1d9156a2bb40f18a10817b035405e82928193051c43140c580960f4c057c08b015d02962c68a9680c717442e980a480bb0c7c3174055801a1a02020c923130d00fe22780650b0e1702001c2c10005009616a80c50af2298a00ec475007e01045588711003a0bdc181803f0082039402a85d10ba6)) (q (ReplayFast.packedGroup 6 0x19c057856b0a6a04f462d857709c22fec2e48c73089e06b6001871d0dde360439841998b761c7a0cbc22913a502be033851d02790206057819b032e075c10180810213061466a8bee810300e40cc818501021ba404e83b50356089c10f810883572c445748b0f161a12f42948264832f02bc0cd8039013632140cb419f8382019a0cdc1bd00cd02be03385150a3a02bc064c0390192080c0cd8081013a001c48885670bc60ebc603419b80ce00e40648203030906664df821f13750326064809b032f02140c240af808e02140c6802f18ae026c2b380af032629141148b108327019c28e80071222075c28a8189015e178c6038525042e09ac514418d8376019a0c5c38f0cea129a0c2c1c9046900b610b802c827724ec49c8198821307245418af501cf33546c9406780ce1c2a00fc1d7076a0d7c1ac81fb00760efc1ed801f1b262b1409d8b3680cf062c0338109136a00cc47f88fd159e2b7c56b81ad15ba135c2188c4103ae09740c285b30a3601dc07381790b7a2fec1d18ae30a4a131429f86c30d9a19cc2bf856d05720a0c56a41858316019c08489b515ae2b3c0d68add031a23f447f84d7006601341af83a900ee04340c2418d848e2b3a084c06703562b3a033c18b011e019c0c6819b032e064c019835f12aa255c5958c410a3601dc0738179021216f439883a314c22cbc1fc8b28833724e449d818d00660d7c582819b161e310428d807701ce05e408485bd0e620e8c0344067811e062c0c68067033e064c0e880bb045228f2047c0030e41019e137818b031a023c0cb8193165620a428d820300ce0722047c08f1052146c1018067046909be0c5818d04de065c0c98b2b0066135c2188c41075202b403b807318a601444aa8107152909be0c6819f811e24e449d803309ae0ea403b807318a601440ccc107151106360c68195052d06364df81991609062e0c58acf1542067c56b418b831609bc557418b831a062c58241a989f60a7c0e641a78b92115c03b41a5834a2b044d781b1157106960d481a5034e27220d4cb2b0352270a16ec5370bc50b6e29b85e685b310cc1d842d380ce0f745f742d1889607ba167c7210e6a17bc39b42c797f61482047cb0f03362c12046c5590aaa2fe464781d5011e337c00a808d02c6094c23b8bf70912164a143c2850b760a1a083c10d020e10da162c5811761082e68e820a8583361c5fe814e84d3011c29a8268857b19fc0e041cf83ae073a148c4b50b85088e29a890303a904f609e872083930724519821f1459072611181c8843b08740e142478e42091c1484273806620fa055c3b704c22c32045c7930bda1e52037c08b01550136026806f020e0d7a0a1c14702850006000885a842f085c1398ae085732b8c56d83f914ad0a9e4d589cb076e271a10dca1f045627da0e8c21b03a1039e039807708b6039a14bc193138506ae0d58ad685230a443de413d827a1cd20d7c1af139206ac59541af835e06b44e142918be61eea144c9bb044626b2143ca3d04462bca0f5c1eb044a088c523428595f2088c521426f83262ae2135c4c9076a0ef42a08d83161902be02383db015d08be01a822915c1085e115826682bb00d411889ac827709ac523401f808e07ec042801f11b2235c1158231045e2a84515813b157d007e0eb804703f6021400f815d0c7e1b1c1158231045e09bc5d2897112e62b7c599813b815604ec10b42738452291a0f8caa1159e07c456f426f9482291c52284cf06ed099e1188a2c801300245578ac5046228aa004c1d704ce007c59a8b29161a13240044267808e075c358863d0c0e007c0428267008a01841358b0501f22cfc52d426b899e007c1188be306a62cb2133c1d7148e18e452242658cee129a130c39f16e905662ad8158828703940a1425f8f120d8c3c74217842e21d40478b84848b0a2c144840c848311540728c3e843b00bc499421983ae0c1a02cc24100b104b65dc812c801f0fbc00741a381d2169c64185c503462ff20fcc2cd0ef907b605f80c31a261cc20a6c14906b504f62f9873281c7059413f400381c6000c39940c9938a020465381ba807f030c1304003807e17bc00183df07ca1cb439480c902230f9c391400383da000c0a6803f087a120437f83df07ca03940a3872d18121ca41f38469075a1c8c633813d014e197c1c9868b00b61424662811083db07b40a686b30de907b639b814d007e1bd437f82f505b6097c60f8c3b061e016c310866d048a0d54386824717520854385891102ca070a0b5c54b02d621d20a6c0030e61050e1328c08826f31445684135850a250a099c48107f9032e22880ca81c717cc01f40bb811619fa052c5b310cd000e00186d881071214225821d042e02145e5400f81062f2a001c03f0bde1cdc242844b068a0f941f38003001e051c0668d5f04ce311c19c400f868a0534071803f07be112c1f2800307ce121424983ef0dea1c64394872d0e460b6c22480df0b3a120c24683ad06fe050c05f8b8d014a099c2c28137027204d45ef800f0b9a17742fd8d2d12c621e411f88f6801f112c1f283e7090a15ec0078b8d0b0a1a7c052814d01c607e424983ef194611dc603808f0a5a237410c830480070f9c1ef83e5003a000c0a380bb0dfe1c64394872d0e460c5c67380e102660d2205dc3e707be112c1f2848509260fbc36786970ab2) (q (ReplayFast.packedGroup 6 0x13e427e802b003e001c010809f1a4a353422c8d4e803f00a40288015003d00ae0148051002a08f427c823319c21a6400fc23d09f6013c0df8049034d005600f813d005a0024033805100520d7c1ac81b7005a06cc0278009006e14bc0158497013e24f419a8cf304fe009c0ea84fd09f615340068015020e268c037803480571a6400fc051005200240d981b7009e00ac01b801f0dbe006a015c04f036e0124297802b00ae0752037c0f3074e11aa030c4ad00c101460168029001201bc38580210a5e01440d2840f037d01be004806f00520024016807b027a1a64670802100e2009c10281c280f700b4004851d0042070c10286d080e313d40da8187006e00445ae402b8056082200dcc73003501be016806783a60082030c4b30a9d00a6014802d8aca0022014c02900122d7c0164051840a13740284057802232aa028c16f001a2e1a023c8e30a4201c2022c03300cd00e60b1801c805300a401c821f15c100ee4ed8a1907f2288201cc22503c500d61f48071176601446038158805713646ad402983922b3a013c1a905b900860f5826c803f13d427d8aad0037148410e401980a604e44ca4013835e2c3c58281b1137d0026015800909f2023c00c801306be0d6401481d11a4e14d466f816500360f6c68884b904160fc4046401b8032004c015808f00120d6401481d119be059400f84f9003619f4271839d07ba0fbc6888c8f0bc219e200dc02b011e002400c801306b200a40e88cdf03ae06cc00f835f01ce062400180990492190c305801b135626b44e382a7004e2aea00dc0030026062400c802b0366007c047835900120d7c073802903a2337c0eb80990492191430284f900f6006c1af8d870582053c07a8061008a028c4e9401b8042006c50c4029811e0d7c014801f058224f434c4029803208d400f808f0056004c1ac800906be039c0d9818909f2061c017824f03ae0ed41de8873010206ac14282870315004e015800909f2004c11181d08027007c015800909f2060c12783bf07b600bc0098011030200640218039011e0d7c49e8d870582158408e84af02e202b405a8b53035e24e200fc019005606d4004808f06be0d644198d8b06660cc415882af029e1a645cf8693186100661348009805615ac004802909ae06d4047808509ae06d427a835f037e1dec02b8d87029e006429180050d262e7a00cc51b0d310026023808f005600641af8359001204e4037400983f6011c4178189001207ec2b581d7003d00262b5818903f600ec00480a0803315ac0158d5703f6023c0df877b00ae00bc12781d707c6026c1af85a71b0e053c22d8019003f00d400f82268033016400c89388137011c4798cf0813326fc51b8b05161a2c3c2dd81e480f701ec0c34009801200d2042c4f517f21a5c3bd4035806a26fc0ae89cc81030a244df40738066013c1398d5100e5019e68185c880932ff45568186805f002c6b5402b805e16cc0158adf159e000c0338189010a07ec4fb81f700922b7412484bd0101021604280490136066a042c19f009300bc28e8066805f00ac56f8acf0006019c0c4802f03f627dc0fb804915ba12f456b85bb0492020632286430d721a8c283850307120264250404995be2b3c4fb81f703f6000c0c482490c861a8c02483b701320e7c56d402f805e019c0408085037a026e11a8108810b00ac56780670372011c05d8a2d0ace099c117408180ce070403381bb00562b3c11a8acb0ace0894570402f8056000c0338081005e07ec0dc8add03322b5a017c02b15be2b3c0018067005e2b740cd823515ae2b2c2dd81df0e1a058c53d87d102aa342c52b827104c62b8c09a8ad4805f00ac0338081037207c43868047010a00bc56f809d0ace064a040c067038200ac56f8acf0006019c0c4808103f627dc0fb851f0492190c351804901330ed41db8b7515b502060338515019206ea024c54309461512015c08100ce00ac04c81fb03a2012401981b90b8613841af82c106b2082c2b58535058e0d0c0a2807b00e10126033887d005700ac04c81d100ce15ac053802b01360f6c04c856b0102019c055835f06b2012434c84970ab20cd42f082290736053c43f8106809307440c48b11160a2c3c51b84eb0b7612f402485030d6a19045aa829b053a2c0c5a3801519be25fc12940ab8056067a04dc09903a200ac2b580670136029e06281c0813700ac04c81fb00ce0704252809b032e08a4051ca43148a28f452085bb040d026e0c48b11160a2c3c5048b0d09d616ec25e83b714da140c35b86a30a8900ae040835906be00ac6c983db013200ac04081fb00ce0d7c1ac8139014e147c1858b75014608ac2b3821b16762cdc1db809a814707ec5888a090156026e39387250df6110c23e81d917e900ae0338081013207ec26b81d1013600ac34c8497042e08a443f808c805707ec26b81d1127624e451b8699011a00aa04dc09900ce07ec28f850d09ae159c1f486991222325c16c8c8081330634033809b037a026410189b681330204033818d013606f4051824701320af40c24247938a061204dc02f0102019c0c481b9008e021405d8c570136075c2b38217044f2c445578b130a4e09aa0c6c067038206341138235810a080c65342278ace0724115821f843e2bf20e4cae9046e2c4a057c441153d028e0518cd70309020604081fb03a2) (ReplayFast.packedGroup 6 0x1cc400482f10f7600543c840338066006418080570e8a2f941ab89c0806700642d18bd5176a1cc41788033002a00e2015c33517c9005606e801500be00aa01cc05d0f4d00ce17887810ef2037c1648032805300e400482f100aa00a43fe8761051e185c2bb86590ff100a602a804f00720bc4182805b100200fc30b802880b700243b1873d051e311401f828b0b7e05445464029968a1aa43558b610c42305c49f802880ab002402a87fe80af337c11040558eca011402782f100a21f8406f8bb500661fea027c055009e006402b83330b5e170c2e4828112d5015e027851d00310156027830100321c3428e8c5b0b0616241458bdf19e62f94110856b09660d5c2a783c113c1014e0e180c300b62eb2027c0450eca2ed462d857705e2013a022c0391001010645e8c1718be02fc3fd8b4f0fe900e60018038807f09e46cb8aa9042a2b9468f8088807316cc0128720806730145f48c16804f0334019402586021c3400c8301004a009c08986ff02260bc401c830b06ae1c6461180e10c56363436d80bf11de071c10885cd1902178c0588ce719be289a01cc0390e32308c18f862b0c42317c39483db038e339c0588a34804f0c04178833310a6259c45f828104fa044c23384090e6200fc01386fe807f024c4354027864627ba00cc3010e1a00643ba8019004e120c00487730886319465f4019804e120c0048733003232fa013c3010e1a1bd43948041004a1cd4180803f06660cd438c86ff038e0b345058a81150e07dc3688cdf1a6a009c517403f85e200fa020c2f106ae009401fc44508fa018c5fa86ab0c42049460b80bf0e6200ce2448c24804b002439940198c421aac62a40158ed201743f1400980321cd40048053111e1cc402282f117161c42007c6f704f61be2004c0190012011400e805312ce00cc1f28493001e01140298731002a0064004801d12ce127c17886fd007e1bca00cc04504b2002200ac009008a0074029896700660f9424982f10b660054007c6d9089612140074015803a259c24f87310b66035401280190d5e0052012c5b30b26035405286eb0b66030c01281f914c5003e1f3800f026e0d5c03184ad096201940488041038601540c08b5b00fd014e18180458066217c047403f812e18ba019c0330431009607a83f5004900ce02980330e62011404a81d700120f9417883e7007e015c37a814b014200241ef849f0162339c4e740578e6200fc24f809503ae1ce40a583750142097c4f2403f89060f7c0618057007e04b40548804806700cc0294057893e1bfa029c1d7060900ce00481d707ca1b642258485048a02841ab8032809b0584670403999be0b6a019c0330bce0b6c03e85d30a9e036a019c56519be036a004c73705e2011401980090db21cc4088803f0072114c37a87110346031c026871880130024047814b0072011424182f10dea3614388403987ca011404783010066366c39883ed07ce1c8c1b183df09061cb43868d230b9e00e2004c0090dfd01161f2872880131cdc047803302921b643988b5708d22f3c1f38009008a1c643888723018e013629c82b50d2101160268009011e052436c83e5008a1bc2026c033011e05240048b5708d22f3c38c82a50e210026019808f02921b6439883e705e20f94180804d00121c8c37a82d7051a2f12004c2f107ca00cc04783e70602013400486f0809b052436c87310e52319c02640518e0a0b2438a404f8cb21fea025c2c900be0cac32881008013050c120800900960a3462d8318806700cc39a404d809a1c3201cc2130d0a0ee2019c737059e0f94178859b0e52120c01987310db2223c1f383df02920d5c37a87230e5a1bfc22483ad06fe037401c871101820b5465840398e52120c24783010e1a02842e78327012a21742fd403387ca1ca4241848f059e0fb41fa803307ce1c8c01c890d0b621a541ef872d075a0fec2eb846280730f941fa83e718ce1c8c21e872905e20c0438680a1012a013c37a83df06ea00e43964033859e052c01986f4804b03542c98024809f0d8c026c0c302662d3409440498eea1e4c40e880f0fba120c6c240458286039467c83df01fd00e650b85b70b3100d624880e10b3a02cc61140198b261d6c3298019018e298a00ac77f133e0052019c73105e2052439b818f0dfd00b62e782ee805710fc6ca80c301f900a600187828033267c3ad82c30ebd005606e848101862fac602401384a20ada004c14708aa31a2000c029002a002400c8013000200ac169802c80572dec27d8053037e1e1c6838033008a25dc1518007013e01ca000cb7b0f0e014c1af88c3005613ec27e84ad107a00cc217827312ee24b4026810d027602b40008382802700a400a801900a606fc009870a803f11ec36b401980520054004801903662d7c01b8bef07b6335a00cc01f005200540298009006a00e45af8037132a331c003855b1b2e061c2568cdb00322a0c5448225153500e601a8029002a014c02480391329012601a8015005a002201ccd8715ed00d600f813d001200a400a84dd003e014c1af83591b260f6c34c893d030e12cc27d854f0072268a016cb5f006d007e28e8c5b0aee00a400a8053009200b400f81ac805b1474014801500a60d7c02483590272053a015c35901760d7c00c8036803f170c227858b186e0a440c3401580a200a400a823d0466)))) (q (q (ReplayFast.packedGroup 6 0x1b6c0358c3501ed00b6007801b093601ea00fc00f000a113c013801b09361e2c3ca87810b9e0c842cf801f02f204640228d8900b61dfc2a382f7186a093433186650aa21a0c32a856b0a02146c28e87890ef20afc60582a1160206541ca401f80361e04002873900ce162c62d85c30ef2146c00f8788801f0014227849b0c2e0114031800f005a1f7c17b800117ae017a016c063001e0c9c2e78bd7022e001430b847d09361c8c388844105ee2fd400086a906ae19846d1817c801f001430b8bd7005a003c3ef402d88fa0c9c01680dd049602bc3ea402d88fa173c193875b00e20bdc209841917ea1aa45b086610dba04c4016823b0bb1018e00280450c2e113c00d849b0efe2f5c17b800110321ce402fc11706ae017c6b4817c80b30c9c54f402b892e0ccc2d786cf02ee311c36984fd0aba0e1a013c005003600ac01386ff0e22016400e896702421c64327873480b300ac002849b004e1c4417b800100361bfc065845107de1a6439b85cf008a005c38c80e917fa169c6cc81170e1634dc1ab805901d9017e07485a71802366408b835702fa03b45cc892d0229009e002802b0036126c6cf80270d32323c37f8735006b35fc38c402b88fa01b403786f50e22092c0e2873704721c62007c8190eed0016007802b000a1cc421c8035003a259c02f8625003a259c21c8c6f0f9d017e3ee87ed018e0bdc18e89de806b011c17b807e801f00ac00287310036019400e8967001e006c3c9402b80de01b4002873108720fb423e849b00fa125c03180110e1a017c39a804f0e32308c01a862b0c5a0df4284865505961c2c0b1802b005233ec085810519da16a421b407d800a01ce24d869880cb006c045400580ca01cc0368731000a1c4417b891d0c3e2d846118718800b1cc421c80050aee1afc388406580e601b4398806502b60c2c00e896700fa031c17b8c751b1901f618580f680cb1cc40368073093601f400082f70eb601943ef407d85e201f403fcd19123901f63ad818f0fbd01ce036873100de1b0400d849b00e601ee008870d06862302039c43908fa126c5eb80e9000a2ff42bb850100221c3446087230616327c67b84790d5a02fc3418ca5173d01c6057876880df006c24d814f00c501b600d86fe80d71d7c60987ce80cf006c3bf80d10e71019619380d680ab362412a401b8036023a012c0cd0b16102c6cf8b75007d006e00d81451696126c00d814500c6019407280550b6634c4012824d058609ec398845118722a4202ac06b103a01ac00d81450936019c17b835d0616018c032847d08b62f146b981191b1202fc5ec88610c3e188433086ab01a6015412682eb14ee2a1202acd73178a051424d87e500aa146c0b48a8d0f5101ae033806500360514072847d00d60094657847f017e3044398406b8936006c0a2806300ce019423e845b178a35cc6c480bf17b2218465786210d56015406981690f4e1f8c28d817280cf006c0a2849b0e22018e003888500c50156072814500da2f141af80550a3a31cc62d803319e6168420184e104ae083425c85970ad614cc200855714910196697801b803604fc37a405b8e1a00460288010804b00943f7404b85fe0002023cd310fb9006e047801500b6001c025820f09361a64006c163000e147412a885100d612cc2d280470036003405b406380221c32025c04b00b6230419a873680bf001c257816a80bb152c43a404b80be0cc437a870b088a1c6402e80df0b3e195402586e30e4626641ee872c80bf230402d405d8e160cac38c405b8e1a001c24d801080af1a1c65640558a220a42029c48505a101460038218809f001c49e404d80120d7a022c5a1058901060038294807f001c14c4039800e0a4a019c007060d00be00383028057001c0a94029800e222a00ac0071b0d004617c8000800f00243998007002a1cda003c5f1005e004400a800900561e1419f800702f200a43fd80d90fc100ae00a803306021c3400882f100560c942e781c70dfe05ec38c402f805e0054019c0090d3100be017870d06021c82017c01103ae0c140a28038802317c400840258bda1fb2008c011004a1d9423e8445002a002400387650fc2037c017851d18b615dc2c5828b00a61fea017c7e101be1eac028832b0096195c3f8861d0a3630140e585c2804b00bc37a83010e1a0bc423e802514fa049c09281ed1a450046008802f8bda1cd2008c0110e1a0c043b2802f0c2e1fea017c2f114fa305a008c2f1002200bc3b2878500820cbc01f402f8066185c39880110b4e00541788045061600bc15b828118b6090c0b340458b9e071c0228739045a305a022c5cf005a199c36d86310dc23254097823113fd00ce0228357038e075c53f80330516316c41c40458022002408f402f884a03c460e8d991b120a040c182b28023075c2d380ef060a0cc419482bb050209f462d85c3037e004401781cd0ad2036a01fcbb7187900ae01581168073075c01c803f0a3a146c2188d4f0206075c4f08b870321004e2d58012807f238c2e1828d11dd00e622d8c6b09ce043a019c1d714fe1b440d0402b86ae00a6002828102f900962bb858b0cb21cc200ac003005200540124029808a005636080148033297458b83f91635005602780290032005414783330502013200ac029003200ac180804f00121c340198773006600642d18bd5176a) (ReplayFast.packedGroup 5 0x76034803b03ee299c59a83f91679005e6ce858b019d0056006803280272c242da8a8a801b005c00e800d1b42003400e8017002a004a006c027003a005c0068012804f00ac00ec013015a005c00f80270072230400e83ef0896121401683e707be1b540fe8908803b001c00e816300620f94014895f0069009e01c801f002e004c0b180e307ce009c2258485005a002c36a8cac8073004c01c801e802b1a7400a40398296221200ac885002a053a015c013002e116c02a4013802e007c0048013009a05241ac802b1b420d0a015c01f0056004e00f8009007200fc00980430eb61f743bf835904720c2c3ef8c3d0b3618cc373899901f5010e00f803f00261bfc01c87350dea0b5419181dc807f00e400f803f0e2101060a4804c807f00fc004835906be0c2c0a487390f021e4c06080df02bd00fe37a81c50e3100e6012801e806b33ac0ea843a806300fc01c80bd055a0aac1548031169100b60b1800907ca0f9c0418569126d00ae00b85a318e1009e0148ce900ad00960048aea802f1c2c012801f0012052c0a4802706b20c2c00b87310dea1bfc00481e1194215dc2db8ca90e69005e004835909260fbc225848507ca0f9c1ef81ef03fa005c54e4027803e00241ac802502920d0c00f800906b20c2c01281490296009c01587310dfe30f46508079065a05d2015c00909260fbc22583e707ca05fc03b8053002e0672013c025003e052c37a4025809a007e0078732803b12bc0b2805c8027002400940178ad2020a009c3310299004606684510b1600940088b51086a2e4a008c03f00820a0c66c400f80361bfc0078035002d003e0088239001e01ca008c49b0026004438688c10616005c22180eb0e31004e00e8005001e126c0098698803b003c013847d003a007c11c802b01721dd43ee8cdd0fd900ae23e86a90d562d843108c2300d5007e00d804719ca0bdc06e8c1505aa012200ec02b18ea00742218007003d00ae00e85ed0886001c027877701ba007e1ac830b153d00760078775088a037400e87ed063e2a7a00ec00f0eea0374222804f00b2207200bc00f0e69004e0668451188e03a41f784970b5e0ccc0bb86d300262eac0c180430d4a00fc2c6802a801f00140078bb5003a259c00b812100cd005e002800f024211f40078005176a00744b3815b061631d4097862b0c4201ac5b086a90c5a19542d1801b0936035c5fa80710eb61044290814102ad003e002849b001e007c016817900b61cdc002844f1b12011419385cf00be005c38c405f8f9e151c070811b015e15443ea851b0ad500b600f800f005a017c3ef8777038a1fba02fcc7508fa0c9c097862b0c42)) (q (ReplayFast.packedGroup 4 0x2e0098734800f175434c4005800a009439940018002348c0064001801a008c000852b004d000600a800105f20032000c019003a0034003818900420d1450f80010936004c2b483e700162dd450c84c116c61aec35085f4801728040148a1a800f008c0068021005600c40038039003a0064006800b030600bc016823713ea076c4fb402d805a284a017ca0513f208ac4f9402d83b6287a011c4dd0043007400c802f006d0076011800c803334240064013809a16cc00c800906b20f940068d0902960f9c1ef85690aca364c0118037002600b40108d09006600f46b280750039004e021801303e600ca01ecd09006607cc0f38ac9146208fc57740338066281c0ed89fa806701142dd802983b6283a00cc00907ca003468481d1003200f42b5401982960f940068d09001207ec13080330e62074401f895f003233ac01440458b762802021c275165616d4597403f839e003201dc72b01521bf2017c015005d00460eb8010801b0034386403983ae018201ac1d704b500ce0eb88488063075c0b6402d83ae227a015c1d702dd00a60eb81cc804f075c2a7401d804e00740f981db134d009e01481f303ce009a014c1e903b627ec07c89d6804f2b9c07c8a58803b26a40f389b88033007400c81f303ea288c51283f913b9006600c81ff11f5) (q (ReplayFast.packedGroup 3 0x342424f83df01620804009803b07ca0004006800914da00344ea89d303ea2742001c0030e421754002800700161a62002c0050de9001e00f8041003e001c38886ff001e185c2c58719110e170c0438361002e0dac280862d07b21c8c341872d088e0e42007c3e50e62030c21f800d1a46048c1f38c66800f001c007800700121bfc0a4835e801f1bfc00d8732800f001c0078487003d003e0038005001a003c40682ff1b09003e12e80090db21cc406a8d091a463482003c0050256053c00683e500023424004825d001a0d640fd830b006a09dc3984005801e001c002800d0022223c38780510095001e002888f000d) (ReplayFast.packedGroup 0 0x23c00f800100061cda000c3e5001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19034 : (runProg 6 (evenMask 217) (s19034,get4 s19034 0) p19034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h62 h64 h72 h78 h87 h88 h92 h93 h104 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u14 := (R (R (R (R (R Z4766 u8 8) u62 62) u72 72) u78 78) u126 126)
  have u29 := (R (R (R (R (R Z4857 u8 8) u62 62) u72 72) u93 93) u126 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5786 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,Z6966,Z1126,Z1126⟩,Z2200,Z3328⟩,⟨⟨(R u65 Z221 65),Z6136,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1340,(R (R Z7322 u16 16) u92 92),Z1340,Z1340⟩,(R u45 (R u14 Z2336 14) 45),Z3653⟩,⟨⟨(R Z590 u16 16),Z6370,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1556,(R (R Z7633 u88 88) u92 92),Z1556,Z1556⟩,Z2628,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z6618,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u107 Z1815 107),Z2975,(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5956,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1150 23),Z7007,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u107 Z2228 107),Z3452⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6190,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1381,Z7402,Z1381,Z1381⟩,(R u49 Z2490 49),Z3724⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6418,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1585 29),(R Z7694 u92 92),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2674,(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1001,Z6694,Z1001,Z1001⟩,(R u104 Z1876 104),(R u107 Z3028 107),Z5353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6002,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1168 23),Z7138,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u43 Z2247 43),Z3498⟩,⟨⟨(R u14 Z471 14),(R Z6264 u16 16),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1416,Z7456,Z1416,Z1416⟩,(R u49 Z2525 49),Z3811⟩,⟨⟨Z775,(R Z6478 u88 88),Z775,Z775⟩,(R Z1623 u87 87),(R Z2757 u56 56),Z4946⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z6824 u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u104 Z1985 104),(R Z3099 u128 128),Z5435⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6072,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1309,(R Z7248 u92 92),Z1309,Z1309⟩,(R u45 Z2300 45),Z3589⟩,⟨⟨(R u43 Z531 43),Z6330,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1435,Z7536,Z1435,Z1435⟩,(R u113 Z2557 113),Z3882⟩,⟨⟨(R Z908 u17 17),(R Z6554 u92 92),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1731,(R Z2839 u87 87),Z5016⟩,⟨⟨Z1100,(R Z6919 u16 16),Z1100,Z1100⟩,(R u104 Z2086 104),Z3255,(R (R Z5670 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5816 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1130,(R Z6973 u88 88),Z1130,Z1130⟩,Z2204,Z3359⟩,⟨⟨(R u65 Z231 65),Z6150,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1350,(R (R Z7334 u16 16) u88 88),Z1350,Z1350⟩,(R u109 Z2360 109),Z3680⟩,⟨⟨Z602,Z6384,Z602,Z602⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z7650 u88 88) u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R Z2654 u56 56),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z989,Z6638,Z989,Z989⟩,Z1837,Z2987,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5972,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1154 23),(R Z7070 u88 88),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2233 107),Z3460⟩,⟨⟨(R u23 Z320 23),Z6214,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1397,Z7415,Z1397,Z1397⟩,(R u49 Z2499 49),Z3758⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z6434,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u23 Z1589 23),(R Z7734 u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2688 49),(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1005,(R Z6719 u88 88),Z1005,Z1005⟩,(R u104 Z1882 104),(R u107 Z3037 107),Z5362⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6016,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7167,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u43 Z2252 43),Z3557⟩,⟨⟨Z483,Z6296,Z483,Z483⟩,⟨Z1421,(R Z7489 u88 88),Z1421,Z1421⟩,(R u49 Z2529 49),Z3823⟩,⟨⟨Z813,(R Z6494 u92 92),Z813,Z813⟩,Z1627,Z2770,Z4954⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z6851,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,(R Z2017 u40 40),(R (R Z3103 u92 92) u128 128),Z5485⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6110,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1319,Z7263,Z1319,Z1319⟩,(R u109 Z2317 109),Z3613⟩,⟨⟨(R u107 Z548 107),Z6340,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1477 29),(R Z7569 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2576 49),Z3890⟩,⟨⟨Z924,(R Z6562 u92 92),Z924,Z924⟩,(R Z1756 u33 33),(R u120 (R u104 Z2878 104) 120),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨Z1104,Z6933,Z1104,Z1104⟩,(R u104 (R Z2097 u72 72) 104),(R Z3262 u128 128),(R (R Z5696 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5850 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z6978 u88 88),Z1140,Z1140⟩,(R u43 Z2213 43),Z3380⟩,⟨⟨Z244,Z6158,Z244,Z244⟩,⟨(R Z1354 u92 92),(R (R Z7343 u16 16) u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3707⟩,⟨⟨Z613,Z6392,Z613,Z613⟩,⟨(R u29 Z1575 29),(R Z7656 u88 88),(R u29 Z1575 29),(R u29 Z1575 29)⟩,Z2663,(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z993,Z6646,Z993,Z993⟩,(R Z1858 u40 40),(R Z2994 u126 126),(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5982 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1158 23),(R Z7095 u88 88),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u107 Z2237 107),Z3465⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6226,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1404,(R Z7426 u88 88),Z1404,Z1404⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z6450 u88 88),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1604,(R Z7741 u92 92),Z1604,Z1604⟩,(R u113 Z2718 113),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1009,(R Z6794 u88 88),Z1009,Z1009⟩,(R u109 Z1930 109),(R u107 Z3045 107),Z5391⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6040 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1284,(R Z7192 u92 92),Z1284,Z1284⟩,(R u107 Z2272 107),Z3572⟩,⟨⟨(R Z506 u78 78),Z6306,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,(R Z7507 u88 88),Z1425,Z1425⟩,(R u113 Z2549 113),Z3849⟩,⟨⟨(R Z826 u78 78),Z6522,(R Z826 u78 78),(R Z826 u78 78)⟩,(R u64 Z1640 64),Z2787,Z4982⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z6889 u88 88),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u104 Z2028 104),(R u109 Z3143 109),Z5614⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6118,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1323,(R (R Z7297 u16 16) u92 92),Z1323,Z1323⟩,(R u109 Z2324 109),Z3620⟩,⟨⟨(R u107 Z558 107),(R Z6354 u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,Z7579,Z1519,Z1519⟩,(R u113 Z2603 113),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R Z933 u81 81),Z6586,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1775,(R u113 Z2934 113),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z1108,Z6942,Z1108,Z1108⟩,(R u109 (R u107 Z2140 107) 109),(R u64 Z3274 64),(R (R Z5759 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5867,Z35,Z35⟩,⟨(R Z1144 u88 88),Z7002,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2224 43),Z3433⟩,⟨⟨Z283,Z6178,Z283,Z283⟩,⟨(R Z1359 u92 92),(R (R Z7357 u16 16) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3713⟩,⟨⟨(R Z617 u92 92),Z6406,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u23 Z1581 23),(R Z7680 u88 88),(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2669,(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z997,Z6680,Z997,Z997⟩,(R u104 Z1869 104),(R Z2998 u126 126),Z5343⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5992 u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1162 23),(R Z7110 u88 88),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u43 Z2243 43),Z3491⟩,⟨⟨(R u65 Z434 65),(R Z6244 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),(R Z7444 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3795⟩,⟨⟨Z758,(R Z6458 u88 88),Z758,Z758⟩,⟨(R (R Z1619 u87 87) u93 93),Z7789,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u113 Z2726 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z1031,(R Z6806 u88 88),Z1031,Z1031⟩,(R Z1965 u40 40),Z3067,(R (R Z5406 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6056 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z7215 u88 88),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u107 Z2277 107),Z3582⟩,⟨⟨(R Z511 u78 78),Z6316,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1431,(R Z7526 u92 92),Z1431,Z1431⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R Z904 u17 17),(R Z6540 u92 92),(R Z904 u17 17),(R Z904 u17 17)⟩,(R (R (R Z1673 u88 88) u92 92) u128 128),(R u120 Z2818 120),Z4988⟩,⟨⟨Z1096,(R Z6905 u88 88),Z1096,Z1096⟩,(R u104 Z2077 104),Z3237,(R (R Z5636 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6129 u92 92),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1327,(R (R Z7310 u16 16) u92 92),Z1327,Z1327⟩,(R u45 Z2330 45),Z3637⟩,⟨⟨Z579,(R Z6362 u92 92),Z579,Z579⟩,⟨(R u29 (R u14 Z1527 14) 29),Z7600,(R u29 (R u14 Z1527 14) 29),(R u29 (R u14 Z1527 14) 29)⟩,(R u113 Z2614 113),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R Z960 u17 17),Z6594,(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1781 u97 97),Z2962,(R (R Z5206 u62 62) u126 126)⟩,⟨⟨Z1112,(R Z6959 u88 88),Z1112,Z1112⟩,Z2175,Z3318,Z5774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5788 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,Z6967,Z1127,Z1127⟩,Z2201,Z3351⟩,⟨⟨(R u65 Z225 65),Z6138,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R Z7323 u16 16),Z1341,Z1341⟩,(R u45 (R u14 Z2338 14) 45),Z3654⟩,⟨⟨(R Z591 u16 16),Z6372,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z7634 u88 88),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,(R Z2650 u56 56),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6620,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u107 Z1818 107),Z2976,Z5271⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1151 23),Z7018,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u107 Z2229 107),Z3454⟩,⟨⟨(R Z298 u78 78),(R Z6194 u92 92),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1382,Z7406,Z1382,Z1382⟩,(R u49 Z2491 49),Z3733⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6420,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z7697,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,Z2678,(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1002,Z6696,Z1002,Z1002⟩,Z1879,(R u107 Z3031 107),Z5355⟩⟩,⟨⟨⟨Z88,Z6010,Z88,Z88⟩,⟨(R u23 Z1202 23),Z7140,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u43 Z2248 43),Z3546⟩,⟨⟨(R u14 Z472 14),(R Z6280 u16 16),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1417,Z7457,Z1417,Z1417⟩,(R u49 Z2526 49),Z3813⟩,⟨⟨Z776,(R Z6480 u88 88),Z776,Z776⟩,(R (R Z1624 u87 87) u93 93),(R (R Z2758 u56 56) u62 62),Z4949⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z6839 u92 92),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z1988,(R (R Z3100 u92 92) u128 128),Z5437⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6092,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1310,(R Z7255 u92 92),Z1310,Z1310⟩,(R u45 (R Z2312 u13 13) 45),Z3591⟩,⟨⟨(R u107 Z542 107),Z6332,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1437,Z7537,Z1437,Z1437⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨Z920,(R Z6557 u92 92),Z920,Z920⟩,Z1742,(R u120 Z2867 120),Z5018⟩,⟨⟨Z1101,(R (R Z6920 u16 16) u88 88),Z1101,Z1101⟩,(R u120 (R u104 Z2087 104) 120),(R Z3258 u128 128),(R (R Z5678 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5821 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R Z6974 u88 88),Z1131,Z1131⟩,Z2205,Z3373⟩,⟨⟨(R u65 Z232 65),Z6152,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,(R (R Z7335 u16 16) u88 88),Z1351,Z1351⟩,(R u45 (R u43 Z2383 43) 45),Z3682⟩,⟨⟨Z604,Z6386,Z604,Z604⟩,⟨Z1572,(R Z7652 u88 88),Z1572,Z1572⟩,(R u120 Z2659 120),(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z990,Z6640,Z990,Z990⟩,Z1841,Z2988,(R (R Z5290 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1155 23),Z7073,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2234 107),Z3462⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6218,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1398,Z7419,Z1398,Z1398⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3759⟩,⟨⟨Z724,Z6438,Z724,Z724⟩,⟨(R u23 Z1590 23),(R Z7736 u92 92),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2708 113),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1006,Z6722,Z1006,Z1006⟩,Z1887,(R u107 Z3041 107),(R (R Z5380 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z7176 u16 16) u88 88),Z1254,Z1254⟩,(R u107 Z2269 107),Z3559⟩,⟨⟨Z500,Z6298,Z500,Z500⟩,⟨Z1422,Z7492,Z1422,Z1422⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨Z822,Z6506,Z822,Z822⟩,(R u64 Z1634 64),(R u120 Z2773 120),Z4958⟩,⟨⟨Z1078,Z6852,Z1078,Z1078⟩,(R Z2018 u40 40),(R (R Z3104 u92 92) u128 128),Z5496⟩⟩,⟨⟨⟨Z177,Z6112,Z177,Z177⟩,⟨Z1320,(R Z7293 u16 16),Z1320,Z1320⟩,(R u109 Z2320 109),Z3614⟩,⟨⟨(R u107 Z551 107),Z6342,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 (R Z1487 u13 13) 29),(R Z7570 u88 88),(R u29 (R Z1487 u13 13) 29),(R u29 (R Z1487 u13 13) 29)⟩,(R u49 Z2579 49),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z927,Z6572,Z927,Z927⟩,Z1768,(R (R u120 (R Z2888 u88 88) 120) u128 128),Z5030⟩,⟨⟨Z1105,(R Z6934 u88 88),Z1105,Z1105⟩,Z2102,Z3263,(R (R Z5700 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5855 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z6979 u88 88),Z1141,Z1141⟩,(R u43 Z2214 43),Z3412⟩,⟨⟨Z247,Z6160,Z247,Z247⟩,⟨(R Z1355 u92 92),(R Z7344 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3708⟩,⟨⟨(R Z614 u92 92),Z6394,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u23 Z1577 23),(R Z7657 u88 88),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u120 Z2665 120),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z994,Z6674,Z994,Z994⟩,(R Z1859 u40 40),(R Z2995 u126 126),(R (R Z5310 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5984 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1159 23),Z7098,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u107 Z2238 107),Z3467⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z6234 u16 16),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1407 u92 92),(R Z7429 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2511 113),Z3767⟩,⟨⟨(R Z749 u16 16),(R Z6452 u88 88),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,Z7772,Z1605,Z1605⟩,(R u113 Z2719 113),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1018,(R Z6796 u92 92),Z1018,Z1018⟩,(R Z1939 u97 97),Z3052,Z5394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1301 u81 81) u93 93),Z7193,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u107 Z2274 107),Z3574⟩,⟨⟨(R Z507 u78 78),(R Z6310 u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1426,(R Z7512 u92 92),Z1426,Z1426⟩,(R u113 Z2550 113),Z3854⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z6526,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u64 Z1643 64),(R u23 Z2807 23),Z4984⟩,⟨⟨(R (R Z1093 u81 81) u93 93),Z6892,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u104 Z2032 104),(R u109 Z3145 109),(R (R Z5615 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6120,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1324,(R Z7302 u16 16),Z1324,Z1324⟩,(R u109 Z2325 109),Z3632⟩,⟨⟨Z559,(R Z6356 u88 88),Z559,Z559⟩,⟨(R u29 Z1520 29),(R Z7588 u92 92),(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u113 Z2604 113),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R Z934 u81 81),Z6588,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1778 u97 97),(R u113 Z2937 113),(R (R Z5049 u62 62) u126 126)⟩,⟨⟨Z1109,Z6946,Z1109,Z1109⟩,(R u109 (R u107 Z2141 107) 109),(R u64 Z3283 64),Z5762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5868 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),Z7004,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2225 43),Z3434⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6182,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1360,(R Z7367 u16 16),Z1360,Z1360⟩,Z2435,Z3715⟩,⟨⟨(R u109 Z657 109),(R Z6410 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z7683 u88 88),Z1582,Z1582⟩,(R u120 Z2671 120),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z998,Z6682,Z998,Z998⟩,(R u104 Z1870 104),(R u43 Z3005 43),Z5346⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5994,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1164 23),Z7119,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u43 Z2244 43),Z3493⟩,⟨⟨(R u65 Z437 65),(R (R Z6248 u16 16) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),(R Z7448 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2522,Z3797⟩,⟨⟨Z764,(R Z6460 u88 88),Z764,Z764⟩,⟨(R (R Z1620 u87 87) u93 93),Z7791,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2731,Z4939⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6809,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u104 Z1981 104),(R u64 Z3070 64),(R (R Z5410 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z6066,Z141,Z141⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7229 u88 88),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u107 Z2278 107),Z3583⟩,⟨⟨Z512,Z6318,Z512,Z512⟩,⟨Z1432,Z7532,Z1432,Z1432⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨(R Z905 u17 17),(R Z6542 u92 92),(R Z905 u17 17),(R Z905 u17 17)⟩,(R (R Z1675 u88 88) u128 128),(R u120 Z2821 120),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨Z1097,Z6908,Z1097,Z1097⟩,(R u120 (R u104 Z2078 104) 120),Z3248,Z5640⟩⟩,⟨⟨⟨Z194,(R Z6130 u92 92),Z194,Z194⟩,⟨Z1330,(R Z7311 u16 16),Z1330,Z1330⟩,(R u45 Z2331 45),Z3639⟩,⟨⟨(R Z586 u16 16),(R Z6364 u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u14 Z1531 14),Z7601,(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u113 Z2616 113),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z970,Z6604,Z970,Z970⟩,(R Z1782 u97 97),(R Z2968 u62 62),Z5207⟩,⟨⟨Z1113,(R Z6961 u92 92),Z1113,Z1113⟩,Z2176,Z3323,(R (R Z5777 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5800 u62 62) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,Z6968,Z1128,Z1128⟩,Z2202,Z3353⟩,⟨⟨(R u65 Z226 65),Z6140,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z7332 u16 16) u88 88),Z1342,Z1342⟩,(R u109 Z2356 109),Z3671⟩,⟨⟨Z592,Z6374,Z592,Z592⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R Z7643 u88 88) u92 92),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,(R Z2651 u56 56),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R Z986 u81 81),Z6634,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u107 Z1827 107),Z2982,(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5962,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1152 23),Z7032,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u107 Z2230 107),Z3456⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z6198,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1383,(R Z7411 u88 88),Z1383,Z1383⟩,(R u49 Z2495 49),Z3737⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6422,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z7702,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,Z2681,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨Z1003,Z6702,Z1003,Z1003⟩,(R u104 Z1880 104),(R u107 Z3033 107),Z5357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1203 23),Z7141,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u43 Z2249 43),Z3547⟩,⟨⟨Z475,(R Z6282 u16 16),Z475,Z475⟩,⟨Z1418,Z7458,Z1418,Z1418⟩,(R u49 Z2527 49),Z3816⟩,⟨⟨Z809,(R Z6484 u88 88),Z809,Z809⟩,Z1625,(R (R Z2760 u56 56) u62 62),(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z1042,(R Z6843 u92 92),Z1042,Z1042⟩,Z1994,(R (R Z3101 u92 92) u128 128),(R (R Z5471 u62 62) u126 126)⟩⟩,⟨⟨⟨Z165,Z6102,Z165,Z165⟩,⟨Z1311,Z7257,Z1311,Z1311⟩,(R u109 Z2314 109),Z3593⟩,⟨⟨(R u107 Z545 107),Z6334,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1439,Z7561,Z1439,Z1439⟩,Z2574,Z3885⟩,⟨⟨Z922,(R Z6558 u92 92),Z922,Z922⟩,(R Z1754 u33 33),(R u120 (R u104 Z2869 104) 120),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨Z1102,(R Z6925 u16 16),Z1102,Z1102⟩,(R u120 (R u104 Z2089 104) 120),(R Z3260 u128 128),Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5830 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R Z6975 u88 88),Z1138,Z1138⟩,Z2206,Z3375⟩,⟨⟨(R u65 Z237 65),Z6154,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1352,(R (R Z7338 u16 16) u88 88),Z1352,Z1352⟩,(R u45 (R u43 Z2393 43) 45),Z3684⟩,⟨⟨Z609,Z6388,Z609,Z609⟩,⟨(R u29 Z1573 29),(R Z7653 u88 88),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u120 Z2661 120),(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z991,Z6642,Z991,Z991⟩,Z1852,Z2992,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5978,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1156 23),Z7086,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u107 Z2235 107),Z3463⟩,⟨⟨(R Z348 u72 72),Z6220,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1399,(R (R Z7424 u88 88) u92 92),Z1399,Z1399⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6440,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1591,(R Z7738 u92 92),Z1591,Z1591⟩,(R u113 Z2713 113),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1007,Z6739,Z1007,Z1007⟩,(R u45 Z1892 45),(R u107 Z3042 107),Z5387⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6022,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z7178 u16 16) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u107 Z2270 107),Z3561⟩,⟨⟨Z501,Z6300,Z501,Z501⟩,⟨Z1423,(R (R Z7502 u88 88) u92 92),Z1423,Z1423⟩,(R u49 Z2531 49),Z3845⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z6514,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,Z1636,(R u120 Z2776 120),Z4960⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z6853,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,(R Z2020 u40 40),Z3105,Z5592⟩⟩,⟨⟨⟨Z187,Z6114,Z187,Z187⟩,⟨Z1321,(R Z7294 u16 16),Z1321,Z1321⟩,(R u109 Z2322 109),Z3615⟩,⟨⟨(R u107 Z554 107),Z6350,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 (R Z1489 u13 13) 29),(R Z7574 u88 88),(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,(R u49 Z2588 49),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R Z931 u81 81),Z6574,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1771,(R u49 Z2902 49),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z1106,Z6937,Z1106,Z1106⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3270 64),(R (R Z5705 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5860 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R Z6980 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u43 Z2216 43),Z3417⟩,⟨⟨(R u14 Z267 14),Z6162,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1356 u92 92),(R (R Z7353 u16 16) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3710⟩,⟨⟨(R Z615 u92 92),(R Z6402 u88 88),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1578,(R Z7658 u88 88),Z1578,Z1578⟩,(R u120 Z2667 120),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z995,Z6676,Z995,Z995⟩,(R Z1862 u40 40),Z2996,(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5986,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1160 23),Z7099,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2240 107),Z3488⟩,⟨⟨(R Z352 u87 87),(R Z6238 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1408 u92 92),(R Z7430 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2512 113),Z3793⟩,⟨⟨Z753,(R (R Z6454 u88 88) u92 92),Z753,Z753⟩,⟨Z1608,Z7778,Z1608,Z1608⟩,(R u113 Z2720 113),(R (R (R (R Z4901 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1019,Z6797,Z1019,Z1019⟩,Z1943,(R u64 Z3063 64),(R (R Z5395 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6050,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z7200,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u107 Z2275 107),Z3575⟩,⟨⟨(R Z508 u78 78),(R Z6312 u92 92),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1429,Z7513,Z1429,Z1429⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z6534 u92 92),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R Z1646 u16 16),(R u120 Z2815 120),Z4985⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z6897,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,Z2041,Z3211,(R (R Z5623 u62 62) u126 126)⟩⟩,⟨⟨⟨Z191,(R Z6124 u88 88),Z191,Z191⟩,⟨Z1325,(R Z7303 u16 16),Z1325,Z1325⟩,(R u109 Z2327 109),Z3633⟩,⟨⟨Z565,Z6358,Z565,Z565⟩,⟨(R u29 (R u14 Z1522 14) 29),Z7597,(R u29 (R u14 Z1522 14) 29),(R u29 (R u14 Z1522 14) 29)⟩,(R u113 Z2605 113),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z936,Z6590,Z936,Z936⟩,(R Z1779 u97 97),Z2942,(R (R Z5054 u62 62) u126 126)⟩,⟨⟨Z1110,(R Z6947 u88 88),Z1110,Z1110⟩,Z2155,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (R Z5766 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5872 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),Z7005,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u107 Z2226 107),Z3437⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6186 u88 88),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1362,(R Z7399 u88 88),Z1362,Z1362⟩,(R (R Z2457 u16 16) u40 40),Z3716⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z6412 u92 92),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z7688 u92 92),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u120 Z2672 120),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z999,Z6690,Z999,Z999⟩,(R u104 Z1874 104),(R u43 Z3009 43),Z5349⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1166 23),(R Z7128 u92 92),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u43 Z2245 43),Z3495⟩,⟨⟨(R u65 Z440 65),(R (R Z6256 u16 16) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z7451 u92 92),Z1414,Z1414⟩,(R u49 Z2523 49),Z3799⟩,⟨⟨Z772,(R Z6464 u88 88),Z772,Z772⟩,⟨(R Z1621 u93 93),Z7792,(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2734,Z4942⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z6819 u88 88) u92 92),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u104 Z1982 104),Z3080,(R (R Z5415 u62 62) u126 126)⟩⟩,⟨⟨⟨Z151,Z6069,Z151,Z151⟩,⟨Z1307,(R Z7234 u88 88),Z1307,Z1307⟩,(R u45 Z2298 45),Z3585⟩,⟨⟨(R u43 Z519 43),Z6320,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1433,Z7534,Z1433,Z1433⟩,(R u113 Z2555 113),Z3880⟩,⟨⟨(R Z906 u17 17),(R Z6550 u92 92),(R Z906 u17 17),(R Z906 u17 17)⟩,(R (R (R Z1676 u88 88) u92 92) u128 128),Z2827,Z4996⟩,⟨⟨Z1098,Z6913,Z1098,Z1098⟩,(R u120 (R u104 Z2081 104) 120),Z3250,(R (R Z5650 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6132 u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1338,(R Z7315 u16 16),Z1338,Z1338⟩,(R u45 (R u14 Z2333 14) 45),Z3641⟩,⟨⟨(R Z587 u16 16),Z6366,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u14 Z1533 14),Z7602,(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u113 Z2617 113),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z971,Z6614,Z971,Z971⟩,Z1784,Z2970,Z5235⟩,⟨⟨Z1114,Z6962,Z1114,Z1114⟩,Z2177,Z3324,Z5780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5809 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R (R Z6972 u88 88) u92 92),Z1129,Z1129⟩,Z2203,Z3357⟩,⟨⟨(R u65 Z227 65),Z6144,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1343,Z1343⟩,(R u109 Z2357 109),Z3675⟩,⟨⟨Z596,Z6382,Z596,Z596⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z7647 u88 88) u92 92),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,(R Z2653 u56 56),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6636,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R Z1833 u97 97),Z2986,Z5276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5970,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1153 23),(R Z7055 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u107 Z2232 107),Z3458⟩,⟨⟨Z300,Z6206,Z300,Z300⟩,⟨Z1385,Z7414,Z1385,Z1385⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6430,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1588 29),(R Z7733 u92 92),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2682 49),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z1004,Z6718,Z1004,Z1004⟩,(R u104 Z1881 104),(R u107 Z3035 107),(R (R Z5361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6014,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1206 23),Z7142,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u43 Z2251 43),Z3553⟩,⟨⟨(R u14 Z478 14),Z6294,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1419,Z7459,Z1419,Z1419⟩,(R u49 Z2528 49),Z3817⟩,⟨⟨Z810,(R Z6488 u88 88),Z810,Z810⟩,Z1626,(R u120 Z2764 120),Z4953⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z6849,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z1996,(R Z3102 u92 92),Z5482⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6108 u16 16),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1318,Z7261,Z1318,Z1318⟩,(R u109 Z2316 109),Z3595⟩,⟨⟨(R u107 Z547 107),Z6338,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1471 29),(R (R Z7568 u88 88) u92 92),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2575,Z3886⟩,⟨⟨Z923,(R Z6560 u92 92),Z923,Z923⟩,(R Z1755 u33 33),(R u120 (R u104 Z2872 104) 120),Z5024⟩,⟨⟨Z1103,(R Z6928 u16 16),Z1103,Z1103⟩,(R u120 (R u104 Z2092 104) 120),(R Z3261 u128 128),(R (R Z5685 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5835 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R Z6977 u88 88),Z1139,Z1139⟩,(R u43 Z2212 43),Z3378⟩,⟨⟨(R u65 Z239 65),Z6156,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z7339 u16 16) u88 88),Z1353,Z1353⟩,(R u45 (R u43 Z2394 43) 45),Z3688⟩,⟨⟨(R Z612 u92 92),Z6390,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z7655 u88 88),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,Z2662,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨Z992,Z6644,Z992,Z992⟩,Z1853,(R Z2993 u126 126),(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1157 23),Z7091,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u107 Z2236 107),Z3464⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6222,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1403,(R Z7425 u88 88),Z1403,Z1403⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6442,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u23 Z1592 23),(R Z7739 u92 92),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2714 113),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1008,Z6784,Z1008,Z1008⟩,(R u109 Z1924 109),(R u107 Z3044 107),(R (R Z5388 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1278 u17 17),(R Z7179 u16 16),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u107 Z2271 107),Z3569⟩,⟨⟨Z505,(R Z6304 u88 88),Z505,Z505⟩,⟨Z1424,(R Z7503 u88 88),Z1424,Z1424⟩,(R u49 Z2532 49),Z3847⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z6518,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u64 Z1638 64),(R Z2785 u126 126),Z4963⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z6885 u16 16),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,(R Z2021 u40 40),(R u45 (R u29 Z3121 29) 45),(R (R Z5596 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6116,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1322,(R (R Z7295 u16 16) u88 88),Z1322,Z1322⟩,(R u109 Z2323 109),Z3618⟩,⟨⟨(R u107 Z557 107),Z6352,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 (R Z1490 u13 13) 29),(R Z7575 u88 88),(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,(R u113 Z2602 113),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨(R Z932 u81 81),Z6582,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1774,(R u113 Z2928 113),Z5044⟩,⟨⟨Z1107,Z6938,Z1107,Z1107⟩,(R u109 (R u107 Z2129 107) 109),(R u64 Z3271 64),(R (R Z5707 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5866 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1143 u88 88),(R Z6994 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2223 43),Z3432⟩,⟨⟨(R Z270 u8 8),Z6174,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1357 u92 92),(R (R Z7354 u16 16) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3712⟩,⟨⟨(R Z616 u92 92),(R Z6404 u88 88),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u23 Z1580 23),(R Z7669 u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2668,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z996,Z6678,Z996,Z996⟩,(R Z1863 u40 40),(R Z2997 u126 126),(R (R Z5325 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5990 u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1161 23),(R Z7109 u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2241 107),Z3489⟩,⟨⟨(R u1 Z414 1),(R Z6242 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),(R Z7431 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2515 113),Z3794⟩,⟨⟨Z756,(R (R Z6456 u88 88) u92 92),Z756,Z756⟩,⟨Z1617,Z7779,Z1617,Z1617⟩,(R u113 Z2725 113),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨Z1025,Z6801,Z1025,Z1025⟩,Z1962,(R u64 Z3065 64),Z5405⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6052,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u81 81),Z7206,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u107 Z2276 107),Z3578⟩,⟨⟨(R Z510 u78 78),Z6314,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1430,(R Z7522 u92 92),Z1430,Z1430⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨Z883,(R Z6536 u92 92),Z883,Z883⟩,Z1654,(R u120 Z2816 120),Z4986⟩,⟨⟨Z1095,Z6904,Z1095,Z1095⟩,Z2048,(R u64 Z3213 64),Z5629⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6126,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1326,(R Z7309 u16 16),Z1326,Z1326⟩,(R u109 Z2328 109),Z3635⟩,⟨⟨Z573,(R Z6361 u92 92),Z573,Z573⟩,⟨(R u29 (R u14 Z1525 14) 29),Z7598,(R u29 (R u14 Z1525 14) 29),(R u29 (R u14 Z1525 14) 29)⟩,(R u113 Z2613 113),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u23 Z941 23),Z6592,(R u23 Z941 23),(R u23 Z941 23)⟩,(R Z1780 u97 97),Z2946,(R (R Z5056 u62 62) u126 126)⟩,⟨⟨Z1111,Z6950,Z1111,Z1111⟩,Z2172,Z3317,(R (R Z5772 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5903,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1149 23),Z7006,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u107 Z2227 107),Z3451⟩,⟨⟨(R Z296 u72 72),(R Z6188 u88 88),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1364,(R Z7401 u92 92),Z1364,Z1364⟩,(R Z2484 u128 128),Z3719⟩,⟨⟨(R u14 Z688 14),Z6414,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1584 29),(R Z7689 u92 92),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u120 Z2673 120),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z1000,Z6692,Z1000,Z1000⟩,(R u104 Z1875 104),(R u43 Z3018 43),(R (R Z5350 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1167 23),(R Z7129 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u43 Z2246 43),Z3496⟩,⟨⟨Z459,(R Z6260 u16 16),Z459,Z459⟩,⟨Z1415,Z7453,Z1415,Z1415⟩,(R u49 Z2524 49),Z3800⟩,⟨⟨Z773,(R Z6476 u88 88),Z773,Z773⟩,(R (R Z1622 u87 87) u93 93),(R (R Z2756 u56 56) u62 62),Z4944⟩,⟨⟨(R Z1038 u88 88),(R Z6820 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u104 Z1984 104),Z3092,(R (R Z5417 u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,Z6070,Z161,Z161⟩,⟨Z1308,Z7240,Z1308,Z1308⟩,(R u45 Z2299 45),Z3587⟩,⟨⟨(R u43 Z522 43),Z6322,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1434,Z7535,Z1434,Z1434⟩,(R u113 Z2556 113),Z3881⟩,⟨⟨(R Z907 u17 17),(R Z6552 u92 92),(R Z907 u17 17),(R Z907 u17 17)⟩,(R (R (R Z1677 u88 88) u92 92) u128 128),Z2830,(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z1099,(R Z6917 u16 16),Z1099,Z1099⟩,(R u120 (R u104 Z2083 104) 120),Z3252,(R (R Z5652 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6134,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1339,(R (R Z7320 u16 16) u88 88),Z1339,Z1339⟩,(R u45 Z2334 45),Z3652⟩,⟨⟨(R Z588 u16 16),Z6368,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u14 Z1536 14),Z7603,(R u14 Z1536 14),(R u14 Z1536 14)⟩,Z2626,(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126)⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z6616,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u43 Z1789 43),(R Z2972 u62 62),(R (R Z5245 u62 62) u126 126)⟩,⟨⟨Z1115,Z6963,Z1115,Z1115⟩,Z2178,Z3325,(R (R Z5781 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19034 ok19034)
