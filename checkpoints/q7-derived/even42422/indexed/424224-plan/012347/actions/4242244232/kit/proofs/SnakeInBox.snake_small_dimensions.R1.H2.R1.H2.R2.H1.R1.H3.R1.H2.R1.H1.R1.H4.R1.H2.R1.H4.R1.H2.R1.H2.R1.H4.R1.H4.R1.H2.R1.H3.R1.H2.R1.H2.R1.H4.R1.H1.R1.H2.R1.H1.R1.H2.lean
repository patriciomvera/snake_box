import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28040 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13424765463576) (lf 3589) (lf 3589)) (node (lf 31050256007) (lf 8737565265909790) (lf 31050256007) (lf 31050256007)) (node (lf 15694935983236) (lf 14596199980108) (lf 15694935983236) (lf 15694935983236)) (node (lf 62772907) (lf 12943194355762) (lf 62772907) (lf 62772907))) (node (node (lf 22722974343) (lf 14182433463354) (lf 22722974343) (lf 22722974343)) (node (lf 8199096845) (lf 12529510149160) (lf 8199096845) (lf 8199096845)) (node (lf 107089) (lf 7328538151626760) (lf 107089) (lf 107089)) (node (lf 126647) (lf 12942094393386) (lf 126647) (lf 126647))) (node (node (lf 6040083) (lf 12527360043032) (lf 6040083) (lf 6040083)) (node (lf 5516420680164066322) (lf 7473266202549292) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 56994505) (lf 8314800625960972) (lf 56994505) (lf 56994505)) (lf 217375)) (node (node (lf 15482395) (lf 17065547159580) (lf 15482395) (lf 15482395)) (node (lf 13081982624938) (lf 17070915889204) (lf 13081982624938) (lf 13081982624938)) (node (lf 124611) (lf 16239310198804) (lf 124611) (lf 124611)) (lf 215375))) (node (node (node (lf 75403) (lf 28505319452) (lf 75403) (lf 75403)) (node (lf 14105727497) (lf 17063668115486) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872708) (lf 14521858017292) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 122603) (lf 7330053738222628) (lf 122603) (lf 122603))) (node (node (lf 40705675) (lf 14595423774792) (lf 40705675) (lf 40705675)) (node (lf 16241060825228) (lf 7895890450753576) (lf 16241060825228) (lf 16241060825228)) (node (lf 115409) (lf 7329775102217224) (lf 115409) (lf 115409)) (node (lf 64084188) (lf 8177090820087850) (lf 64084188) (lf 64084188))) (node (node (lf 4974933053048890372) (lf 7894101596861464) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8201194005) (lf 7049679613228078) (lf 8201194005) (lf 8201194005)) (node (lf 38427) (lf 12938067861516) (lf 38427) (lf 38427)) (lf 203051)) (node (node (lf 10069198377858070) (lf 33317480476) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5694805928496355356) (lf 14592978753590) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 61196965) (lf 12251944214548) (lf 61196965) (lf 61196965)) (lf 212315))) (node (node (node (lf 39129733) (lf 13423696960556) (lf 39129733) (lf 39129733)) (node (lf 5370334616419582986) (lf 7472852006637598) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 54367883) (lf 28369305660) (lf 54367883) (lf 54367883)) (node (lf 62511336) (lf 7331290688813092) (lf 62511336) (lf 62511336))) (node (node (lf 73231) (lf 11840162641944) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 14179318130732) (lf 14910510631) (lf 14910510631)) (node (lf 8600134121530516) (lf 7331286930716680) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 201607) (lf 15970863194160) (lf 201607) (lf 201607))) (node (node (lf 8138247) (lf 7895888303269912) (lf 8138247) (lf 8138247)) (node (lf 50163367) (lf 15416541878318) (lf 50163367) (lf 50163367)) (node (lf 24418845) (lf 8598062311177228) (lf 24418845) (lf 24418845)) (lf 214327)) (node (node (lf 30107057304) (lf 30089969692) (lf 30107057304) (lf 30107057304)) (node (lf 8471207455) (lf 7895068232945722) (lf 8471207455) (lf 8471207455)) (node (lf 62770887) (lf 7331838297147412) (lf 62770887) (lf 62770887)) (lf 201065))) (node (node (node (lf 43851399) (lf 16803875) (lf 43851399) (lf 43851399)) (node (lf 6588487205) (lf 11842318522408) (lf 6588487205) (lf 6588487205)) (node (lf 6020685853485732934) (lf 16246161070122) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 13096848487663700) (lf 12941557522470) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 37558921) (lf 6063277284020248) (lf 37558921) (lf 37558921)) (node (lf 16380782791822) (lf 7894104281216044) (lf 16380782791822) (lf 16380782791822)) (node (lf 126663) (lf 5991532539160588) (lf 126663) (lf 126663)) (node (lf 208141) (lf 8177093236006972) (lf 208141) (lf 208141))) (node (node (lf 19253271211016) (lf 22562230300) (lf 19253271211016) (lf 19253271211016)) (node (lf 8471737907) (lf 26862452788) (lf 8471737907) (lf 8471737907)) (node (lf 58981) (lf 12938336296974) (lf 58981) (lf 58981)) (lf 198981)) (node (node (lf 23129574020) (lf 17072526508060) (lf 23129574020) (lf 23129574020)) (node (lf 17071677) (lf 27669338176) (lf 17071677) (lf 17071677)) (node (lf 61197001) (lf 22858981418) (lf 61197001) (lf 61197001)) (lf 207221)))) (node (node (node (node (lf 9735) (lf 26212341784) (lf 9735) (lf 9735)) (node (lf 15829951401606) (lf 11978412153886) (lf 15829951401606) (lf 15829951401606)) (node (lf 20746823) (lf 17072526508108) (lf 20746823) (lf 20746823)) (node (lf 14657821229) (lf 16243071440956) (lf 14657821229) (lf 14657821229))) (node (node (lf 52769417) (lf 15419384053818) (lf 52769417) (lf 52769417)) (node (lf 25412589221) (lf 7260785042027560) (lf 25412589221) (lf 25412589221)) (node (lf 13040392777) (lf 12940772145160) (lf 13040392777) (lf 13040392777)) (node (lf 13237654830239832) (lf 16240641859626) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 40708755) (lf 20421044248) (lf 40708755) (lf 40708755)) (node (lf 32664020627) (lf 8740315924047916) (lf 32664020627) (lf 32664020627)) (node (lf 65389273) (lf 6696456936770572) (lf 65389273) (lf 65389273)) (lf 199973)) (node (node (lf 49100435) (lf 23373831196) (lf 49100435) (lf 49100435)) (node (lf 13081846043802) (lf 12806270252086) (lf 13081846043802) (lf 13081846043802)) (node (lf 30724709) (lf 11289871009812) (lf 30724709) (lf 30724709)) (lf 206161))) (node (node (node (lf 68101) (lf 26213902366) (lf 68101) (lf 68101)) (node (lf 44387977) (lf 7893827524258846) (lf 44387977) (lf 44387977)) (node (lf 31327621829) (lf 14525079255052) (lf 31327621829) (lf 31327621829)) (node (lf 62770863) (lf 12941289087012) (lf 62770863) (lf 62770863))) (node (node (lf 53302923) (lf 28505319500) (lf 53302923) (lf 53302923)) (node (lf 6589011495) (lf 6556273498151980) (lf 6589011495) (lf 6589011495)) (node (lf 108227) (lf 6907837511914504) (lf 108227) (lf 108227)) (node (lf 32811104444) (lf 14317562913840) (lf 32811104444) (lf 32811104444))) (node (node (lf 20440228996) (lf 14176633782296) (lf 20440228996) (lf 20440228996)) (node (lf 10844766129644564) (lf 8738529486074926) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 113355) (lf 15961736372236) (lf 113355) (lf 113355)) (lf 203057)) (node (node (lf 25677872795) (lf 14180660309020) (lf 25677872795) (lf 25677872795)) (node (lf 11122667827517468) (lf 7895480012938294) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 64342725) (lf 14313536380948) (lf 64342725) (lf 64342725)) (lf 213345))) (node (node (node (lf 43326085) (lf 26217578540) (lf 43326085) (lf 43326085)) (node (lf 25144679083) (lf 17063668127774) (lf 25144679083) (lf 25144679083)) (node (lf 14651005509) (lf 28362956836) (lf 14651005509) (lf 14651005509)) (node (lf 61984976) (lf 8598065532402724) (lf 61984976) (lf 61984976))) (node (node (lf 10615537167) (lf 20417886232) (lf 10615537167) (lf 10615537167)) (node (lf 25681548967) (lf 12530047020076) (lf 25681548967) (lf 25681548967)) (node (lf 61017) (lf 7331424369671176) (lf 61017) (lf 61017)) (node (lf 207763) (lf 6697973865543730) (lf 207763) (lf 207763))) (node (node (lf 41759383) (lf 11840967949340) (lf 41759383) (lf 41759383)) (node (lf 8668436843023510) (lf 7895891256059950) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 49759) (lf 8317824282959884) (lf 49759) (lf 49759)) (lf 215355)) (node (node (lf 26147) (lf 14595394670620) (lf 26147) (lf 26147)) (node (lf 25684700847) (lf 17067426224186) (lf 25684700847) (lf 25684700847)) (node (lf 8671741968485542) (lf 11704364717092) (lf 8671741968485542) (lf 8671741968485542)) (lf 199021))) (node (node (node (lf 6977933276680327) (lf 28505319476) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8199099941) (lf 8737566608087080) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853350202382) (lf 28371355696) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65399525) (lf 7330603762476070) (lf 65399525) (lf 65399525))) (node (node (lf 54861449) (lf 6556133374842904) (lf 54861449) (lf 54861449)) (node (lf 10700453750265896) (lf 14179318136876) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 111193) (lf 6906326220285964) (lf 111193) (lf 111193)) (node (lf 211225) (lf 8317006360119358) (lf 211225) (lf 211225))) (node (node (lf 40185481) (lf 14178781253660) (lf 40185481) (lf 40185481)) (node (lf 5658706694147429402) (lf 30089969716) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 58987) (lf 7331287736023054) (lf 58987) (lf 58987)) (lf 209221)) (node (node (lf 30646815364) (lf 7892865451577374) (lf 30646815364) (lf 30646815364)) (node (lf 35395) (lf 14596199980096) (lf 35395) (lf 35395)) (node (lf 65393353) (lf 15965777612842) (lf 65393353) (lf 65393353)) (lf 215971)))) (node (node (node (node (lf 4650039322884967428) (lf 17068642594840) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5513169417) (lf 12528165349406) (lf 5513169417) (lf 5513169417)) (node (lf 60657287) (lf 8741145926484052) (lf 60657287) (lf 60657287)) (node (lf 121579) (lf 6274247689784356) (lf 121579) (lf 121579))) (node (node (lf 71179) (lf 27700010048) (lf 71179) (lf 71179)) (node (lf 31859235499) (lf 22568534056) (lf 31859235499) (lf 31859235499)) (node (lf 54894281) (lf 11288260397064) (lf 54894281) (lf 54894281)) (node (lf 65399513) (lf 8315766725174314) (lf 65399513) (lf 65399513))) (node (node (lf 7400970914441363) (lf 6556820569615384) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32529540754) (lf 14591904999470) (lf 32529540754) (lf 32529540754)) (node (lf 65385113) (lf 6274519346467852) (lf 65385113) (lf 65385113)) (lf 208165)) (node (node (lf 9996488740972556) (lf 17065815596060) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8740173341) (lf 24447582262) (lf 8740173341) (lf 8740173341)) (node (lf 28625477) (lf 8174064210298900) (lf 28625477) (lf 28625477)) (lf 214357))) (node (node (node (lf 18092549) (lf 14182426123294) (lf 18092549) (lf 18092549)) (node (lf 61166245) (lf 7894102402167838) (lf 61166245) (lf 61166245)) (node (lf 7614145052117128) (lf 14522663851022) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772943) (lf 16239836553252) (lf 62772943) (lf 62772943))) (node (node (lf 10342373893) (lf 15420862808142) (lf 10342373893) (lf 10342373893)) (node (lf 8468586023) (lf 7259960945171500) (lf 8468586023) (lf 8468586023)) (node (lf 15725791765) (lf 12937530990600) (lf 15725791765) (lf 15725791765)) (node (lf 122046) (lf 14318905096240) (lf 122046) (lf 122046))) (node (node (lf 28493292676) (lf 7472851201331224) (lf 28493292676) (lf 28493292676)) (node (lf 10911423350197270) (lf 14591905005614) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 104091) (lf 8315762698642444) (lf 104091) (lf 104091)) (lf 199987)) (node (node (lf 13078217176214) (lf 13768878748700) (lf 13078217176214) (lf 13078217176214)) (node (lf 8740697655) (lf 8741141899952182) (lf 8740697655) (lf 8740697655)) (node (lf 31248999) (lf 6697282644239380) (lf 31248999) (lf 31248999)) (lf 220075))) (node (node (node (lf 51726981) (lf 15419380383788) (lf 51726981) (lf 51726981)) (node (lf 25144678027) (lf 8740314044999710) (lf 25144678027) (lf 25144678027)) (node (lf 14649952781) (lf 14525086070822) (lf 14649952781) (lf 14649952781)) (node (lf 64875251) (lf 8317827504185380) (lf 64875251) (lf 64875251))) (node (node (lf 45948551) (lf 15413589063704) (lf 45948551) (lf 45948551)) (node (lf 32128196267) (lf 7471616935095340) (lf 32128196267) (lf 32128196267)) (node (lf 6165082517612825622) (lf 8177086256685064) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 200969) (lf 8317004749506610) (lf 200969) (lf 200969))) (node (node (lf 41758343) (lf 13765120637980) (lf 41758343) (lf 41758343)) (node (lf 65360537) (lf 24447577140) (lf 65360537) (lf 65360537)) (node (lf 12391577405141072) (lf 10189554067470) (lf 12391577405141072) (lf 12391577405141072)) (lf 197951)) (node (node (lf 5263726381306497570) (lf 28476217372) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50165423) (lf 7895892866672698) (lf 50165423) (lf 50165423)) (node (lf 12674634408839208) (lf 14315704852516) (lf 12674634408839208) (lf 12674634408839208)) (lf 209261))) (node (node (node (lf 9291426234108932) (lf 26220199990) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14645746219) (lf 7259960408300584) (lf 14645746219) (lf 14645746219)) (node (lf 27836386959) (lf 5990982246471688) (lf 27836386959) (lf 27836386959)) (node (lf 126583) (lf 7331290957248550) (lf 126583) (lf 126583))) (node (node (lf 54870669) (lf 7259820821862424) (lf 54870669) (lf 54870669)) (node (lf 20899323729960) (lf 13767000756268) (lf 20899323729960) (lf 20899323729960)) (node (lf 23374361) (lf 11703822603276) (lf 23374361) (lf 23374361)) (node (lf 220441) (lf 8601235755161704) (lf 220441) (lf 220441))) (node (node (lf 56963733) (lf 23099103260) (lf 56963733) (lf 56963733)) (node (lf 25685227187) (lf 17069305270324) (lf 25685227187) (lf 25685227187)) (node (lf 120549) (lf 11291507836948) (lf 120549) (lf 120549)) (lf 216393)) (node (node (lf 13838868007) (lf 6415396690745374) (lf 13838868007) (lf 13838868007)) (node (lf 100933) (lf 17070915889216) (lf 100933) (lf 100933)) (node (lf 8741766846058664) (lf 25274906672) (lf 8741766846058664) (lf 8741766846058664)) (lf 211867)))) (node (node (node (node (lf 99973) (lf 26220194844) (lf 99973) (lf 99973)) (node (lf 14103629321) (lf 21226350622) (lf 14103629321) (lf 14103629321)) (node (lf 14114132549) (lf 28355616776) (lf 14114132549) (lf 14114132549)) (node (lf 121517) (lf 8596416264948772) (lf 121517) (lf 121517))) (node (node (lf 37558923) (lf 30115938368) (lf 37558923) (lf 37558923)) (node (lf 31855037069) (lf 17065010298920) (lf 31855037069) (lf 31855037069)) (node (lf 107215) (lf 8174062599686152) (lf 107215) (lf 107215)) (node (lf 64346845) (lf 8316453919946794) (lf 64346845) (lf 64346845))) (node (node (lf 11416121877) (lf 7049676660438040) (lf 11416121877) (lf 11416121877)) (node (lf 15719492147) (lf 12530315455534) (lf 15719492147) (lf 15719492147)) (node (lf 47643) (lf 8174475453420556) (lf 47643) (lf 47643)) (lf 207143)) (node (node (lf 5119330265992800268) (lf 19949596) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740170285) (lf 17066889347126) (lf 8740170285) (lf 8740170285)) (node (lf 26511909) (lf 8174201649253396) (lf 26511909) (lf 26511909)) (lf 210263))) (node (node (node (lf 9710085) (lf 13423427475496) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 14177439088670) (lf 87595) (lf 87595)) (node (lf 8177645701662856) (lf 22053692964) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773969) (lf 8175028430464036) (lf 62773969) (lf 62773969))) (node (node (lf 9434640312965636) (lf 17070935568468) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 14914708015) (lf 12804923353132) (lf 14914708015) (lf 14914708015)) (node (lf 29718055573) (lf 16236078456840) (lf 29718055573) (lf 29718055573)) (node (lf 51571114048) (lf 16243326221360) (lf 51571114048) (lf 51571114048))) (node (node (lf 6565383) (lf 15413589088280) (lf 6565383) (lf 6565383)) (node (lf 50163379) (lf 7261747920015406) (lf 50163379) (lf 50163379)) (node (lf 25475661) (lf 8316449893414924) (lf 25475661) (lf 25475661)) (lf 219445)) (node (node (lf 42286745) (lf 26862452764) (lf 42286745) (lf 42286745)) (node (lf 8740695583) (lf 14593515618362) (lf 8740695583) (lf 8740695583)) (node (lf 62771943) (lf 8175713477752852) (lf 62771943) (lf 62771943)) (lf 202083))) (node (node (node (lf 10228231) (lf 13770113454126) (lf 10228231) (lf 10228231)) (node (lf 16103756617354) (lf 6415398032922664) (lf 16103756617354) (lf 16103756617354)) (node (lf 5984586550283113484) (lf 14525355555882) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 125557) (lf 8601226628356132) (lf 125557) (lf 125557))) (node (node (lf 23529856651) (lf 6555171302161432) (lf 23529856651) (lf 23529856651)) (node (lf 32123997839) (lf 7049679344792620) (lf 32123997839) (lf 32123997839)) (node (lf 111255) (lf 8601222870259720) (lf 111255) (lf 111255)) (node (lf 198925) (lf 8386962519522364) (lf 198925) (lf 198925))) (node (node (lf 19244814706696) (lf 15414394371100) (lf 19244814706696) (lf 19244814706696)) (node (lf 33333792920) (lf 24981304372) (lf 33333792920) (lf 33333792920)) (node (lf 30256767136) (lf 16376747580430) (lf 30256767136) (lf 30256767136)) (lf 215361)) (node (node (lf 23264053893) (lf 15420836846620) (lf 23264053893) (lf 23264053893)) (node (lf 50163359) (lf 14183076237376) (lf 50163359) (lf 50163359)) (node (lf 65393383) (lf 22322110502) (lf 65393383) (lf 65393383)) (lf 218023))) (node (node (node (lf 9293627408781830) (lf 17068650459190) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 14642600485) (lf 22565382184) (lf 14642600485) (lf 14642600485)) (node (lf 14321487285390) (lf 7327988395808776) (lf 14321487285390) (lf 14321487285390)) (node (lf 65400551) (lf 8316590822030374) (lf 65400551) (lf 65400551))) (node (node (lf 27959303308) (lf 11977603701784) (lf 27959303308) (lf 27959303308)) (node (lf 7932765715) (lf 8739491290320940) (lf 7932765715) (lf 7932765715)) (node (lf 31765065) (lf 5992632050796556) (lf 31765065) (lf 31765065)) (lf 220445)) (node (node (lf 7610840062175368) (lf 13766999693340) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25416259227) (lf 14596199980084) (lf 25416259227) (lf 25416259227)) (node (lf 124647) (lf 12253580518420) (lf 124647) (lf 124647)) (lf 215373)) (node (node (lf 5299825683971458054) (lf 11840976345118) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5840189336398889988) (lf 8739907365280840) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29152811) (lf 31180509232) (lf 29152811) (lf 29152811)) (lf 13422886408216))))) (node (node (node (node (node (lf 5637) (lf 13425302336536) (lf 5637) (lf 5637)) (node (lf 12530342776454) (lf 11978409008158) (lf 12530342776454) (lf 12530342776454)) (node (lf 8036632260609156) (lf 17070110579788) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61707947) (lf 16241729263666) (lf 61707947) (lf 61707947))) (node (node (lf 40178309) (lf 14594750326842) (lf 40178309) (lf 40178309)) (node (lf 14645746213) (lf 12804388058152) (lf 14645746213) (lf 14645746213)) (node (lf 10892384841) (lf 8313700577454088) (lf 10892384841) (lf 10892384841)) (node (lf 64868023) (lf 13491852304426) (lf 64868023) (lf 64868023))) (node (node (lf 7088659) (lf 12802238998552) (lf 7088659) (lf 7088659)) (node (lf 5516420955041973266) (lf 7895478670761004) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 65385173) (lf 5992769489751052) (lf 65385173) (lf 65385173)) (lf 218399)) (node (node (lf 41760403) (lf 23367539740) (lf 41760403) (lf 41760403)) (node (lf 13081982624922) (lf 17072526508084) (lf 13081982624922) (lf 13081982624922)) (node (lf 16661580728514) (lf 16789066016788) (lf 16661580728514) (lf 16661580728514)) (lf 216399))) (node (node (node (lf 99979) (lf 30115938332) (lf 99979) (lf 99979)) (node (lf 44388005) (lf 6556821374921758) (lf 44388005) (lf 44388005)) (node (lf 5911824443228325896) (lf 14522126453772) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772943) (lf 8315216164049956) (lf 62772943) (lf 62772943))) (node (node (lf 44899979) (lf 15420057501768) (lf 44899979) (lf 44899979)) (node (lf 16243074880652) (lf 8741140020903976) (lf 16243074880652) (lf 16243074880652)) (node (lf 108115) (lf 8174200038640648) (lf 108115) (lf 108115)) (node (lf 64084156) (lf 8319477576945706) (lf 64084156) (lf 64084156))) (node (node (lf 4974933053049678340) (lf 8738526533284888) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15719492133) (lf 12805196510254) (lf 15719492133) (lf 15719492133)) (node (lf 63003) (lf 13075507339276) (lf 63003) (lf 63003)) (lf 208171)) (node (node (lf 10069198377858062) (lf 24444431388) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 11122667829094444) (lf 15417615620150) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 64346853) (lf 12939141603348) (lf 64346853) (lf 64346853)) (lf 221531))) (node (node (node (lf 43324037) (lf 26217572396) (lf 43324037) (lf 43324037)) (node (lf 5372024291182269986) (lf 7895064474849310) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 61707915) (lf 26348660292) (lf 61707915) (lf 61707915)) (node (lf 32005804240) (lf 8175715625236516) (lf 32005804240) (lf 32005804240))) (node (node (lf 6316367371) (lf 11977602119704) (lf 6316367371) (lf 6316367371)) (node (lf 14914706987) (lf 14591636564012) (lf 14914706987) (lf 14914706987)) (node (lf 8599858840176788) (lf 8175711867140104) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 201987) (lf 16245742149680) (lf 201987) (lf 201987))) (node (node (lf 14433815) (lf 8740313239693336) (lf 14433815) (lf 14433815)) (node (lf 50163351) (lf 17065815611438) (lf 50163351) (lf 50163351)) (node (lf 59095765) (lf 7331837223405580) (lf 59095765) (lf 59095765)) (lf 219447)) (node (node (lf 18979) (lf 33317486620) (lf 18979) (lf 18979)) (node (lf 8470158879) (lf 8739493169369146) (lf 8470158879) (lf 8470158879)) (node (lf 62770855) (lf 8317000722974740) (lf 62770855) (lf 62770855)) (lf 202089))) (node (node (node (lf 52240007) (lf 17596468) (lf 52240007) (lf 52240007)) (node (lf 8200149547) (lf 7259822969346088) (lf 8200149547) (lf 8200149547)) (node (lf 6020121941324106766) (lf 16383600024618) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 13096641922902068) (lf 14315952300070) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 42278541) (lf 6133920906631192) (lf 42278541) (lf 42278541)) (node (lf 8737021485) (lf 8738529217639468) (lf 8737021485) (lf 8737021485)) (node (lf 102039) (lf 10189285632012) (lf 102039) (lf 102039)) (node (lf 198933) (lf 8317830725410876) (lf 198933) (lf 198933))) (node (node (lf 19253271209992) (lf 12804386476060) (lf 19253271209992) (lf 19253271209992)) (node (lf 8471737899) (lf 19955764) (lf 8471737899) (lf 8471737899)) (node (lf 51779) (lf 13488094208014) (lf 51779) (lf 51779)) (lf 200005)) (node (node (lf 30646816933) (lf 6063278089326622) (lf 30646816933) (lf 30646816933)) (node (lf 17071665) (lf 28476217408) (lf 17071665) (lf 17071665)) (node (lf 61196969) (lf 12254925841450) (lf 61196969) (lf 61196969)) (lf 203659)))) (node (node (node (node (lf 34311) (lf 14182424550424) (lf 34311) (lf 34311)) (node (lf 15829952974470) (lf 7471065300229150) (lf 15829952974470) (lf 15829952974470)) (node (lf 54366919) (lf 7895895551027278) (lf 54366919) (lf 54366919)) (node (lf 25028547102764) (lf 15970877886544) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 52777609) (lf 17068651507770) (lf 52777609) (lf 52777609)) (node (lf 23264578189) (lf 7894103744345128) (lf 23264578189) (lf 23264578189)) (node (lf 23100636305480) (lf 14315161690120) (lf 23100636305480) (lf 23100636305480)) (node (lf 65400565) (lf 16378081337386) (lf 65400565) (lf 65400565))) (node (node (lf 47000211) (lf 14176633776152) (lf 47000211) (lf 47000211)) (node (lf 25012299410) (lf 8741140557774892) (lf 25012299410) (lf 25012299410)) (node (lf 59093657) (lf 8314938064915468) (lf 59093657) (lf 59093657)) (lf 202021)) (node (node (lf 49100427) (lf 14179586563100) (lf 49100427) (lf 49100427)) (node (lf 96829) (lf 7894105623393334) (lf 96829) (lf 96829)) (node (lf 27576901) (lf 6625951826855956) (lf 27576901) (lf 27576901)) (lf 209233))) (node (node (node (lf 3412485) (lf 26213908510) (lf 3412485) (lf 3412485)) (node (lf 61166247) (lf 8738252460682270) (lf 61166247) (lf 61166247)) (node (lf 31329718981) (lf 14525347691532) (lf 31329718981) (lf 31329718981)) (node (lf 122575) (lf 13078728564772) (lf 122575) (lf 122575))) (node (node (lf 7118946179815563) (lf 30115938380) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8468586027) (lf 11980291202092) (lf 8468586027) (lf 8468586027)) (node (lf 124627) (lf 7330049980126216) (lf 124627) (lf 124627)) (node (lf 64872127) (lf 16241715602480) (lf 64872127) (lf 64872127))) (node (node (lf 14588969297028) (lf 14588952215576) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766129637396) (lf 13767268139054) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 113307) (lf 16236615327756) (lf 113307) (lf 113307)) (lf 204081)) (node (node (lf 25677872783) (lf 15417615608860) (lf 25677872783) (lf 25677872783)) (node (lf 49641133) (lf 8739904949361718) (lf 49641133) (lf 49641133)) (node (lf 64342693) (lf 15962810114068) (lf 64342693) (lf 64342693)) (lf 215393))) (node (node (node (lf 51714693) (lf 23105394723) (lf 51714693) (lf 51714693)) (node (lf 23533541003) (lf 7473264323501086) (lf 23533541003) (lf 23533541003)) (node (lf 10891856397) (lf 14525085546532) (lf 10891856397) (lf 10891856397)) (node (lf 124531) (lf 7331840444631076) (lf 124531) (lf 124531))) (node (node (lf 41754251) (lf 13764315330584) (lf 41754251) (lf 41754251)) (node (lf 23533014671) (lf 7049404466883628) (lf 23533014671) (lf 23533014671)) (node (lf 45591) (lf 8316586795498504) (lf 45591) (lf 45591)) (node (lf 209815) (lf 6909217538604082) (lf 209815) (lf 209815))) (node (node (lf 40185479) (lf 11978407427100) (lf 40185479) (lf 40185479)) (node (lf 48059033) (lf 8740316192483374) (lf 48059033) (lf 48059033)) (node (lf 48719) (lf 8319473550413836) (lf 48719) (lf 48719)) (lf 198973)) (node (node (lf 84517) (lf 15420031537180) (lf 84517) (lf 84517)) (node (lf 25684700831) (lf 7473268081597498) (lf 25684700831) (lf 25684700831)) (node (lf 119401) (lf 22053675044) (lf 119401) (lf 119401)) (lf 200045))) (node (node (node (lf 70153) (lf 30115938356) (lf 70153) (lf 70153)) (node (lf 6051088909) (lf 11979751185448) (lf 6051088909) (lf 6051088909)) (node (lf 28105873095) (lf 31193878576) (lf 28105873095) (lf 28105873095)) (node (lf 65399509) (lf 8175028698899494) (lf 65399509) (lf 65399509))) (node (node (lf 54870671) (lf 11840167893016) (lf 54870671) (lf 54870671)) (node (lf 20897309677608) (lf 14591636570156) (lf 20897309677608) (lf 20897309677608)) (node (lf 25473621) (lf 8172963624921100) (lf 25473621) (lf 25473621)) (node (lf 213273) (lf 8319480261300286) (lf 213273) (lf 213273))) (node (node (lf 21649238665) (lf 15415736553500) (lf 21649238665) (lf 21649238665)) (node (lf 5660817894048293930) (lf 33317486644) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 54851) (lf 8175712672446478) (lf 54851) (lf 54851)) (lf 211273)) (node (node (lf 85543) (lf 8737290388000798) (lf 85543) (lf 85543)) (node (lf 101059) (lf 15420836846656) (lf 101059) (lf 101059)) (node (lf 65393321) (lf 16240655521834) (lf 65393321) (lf 65393321)) (lf 199555)))) (node (node (node (node (lf 69253) (lf 26213891100) (lf 69253) (lf 69253)) (node (lf 14103629349) (lf 12803044304926) (lf 14103629349) (lf 14103629349)) (node (lf 8106588688450694) (lf 28364553770) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248621) (lf 6626091413294116) (lf 62248621) (lf 62248621))) (node (node (lf 3938827) (lf 28476211235) (lf 3938827) (lf 3938827)) (node (lf 31855040141) (lf 14178781265960) (lf 31855040141) (lf 31855040141)) (node (lf 54894281) (lf 6625950216243208) (lf 54894281) (lf 54894281)) (node (lf 65393369) (lf 6909079025907754) (lf 65393369) (lf 65393369))) (node (node (lf 76309) (lf 12527362665496) (lf 76309) (lf 76309)) (node (lf 16655125669522) (lf 15416541866030) (lf 16655125669522) (lf 16655125669522)) (node (lf 47699) (lf 6626363069977612) (lf 47699) (lf 47699)) (lf 197927)) (node (node (lf 9998687764228108) (lf 24979728412) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8202775085) (lf 14180660314166) (lf 8202775085) (lf 8202775085)) (node (lf 28625445) (lf 8314801699702804) (lf 28625445) (lf 28625445)) (lf 217429))) (node (node (node (lf 5511685) (lf 14594742986782) (lf 5511685) (lf 5511685)) (node (lf 31317117577) (lf 8738527338591262) (lf 31317117577) (lf 31317117577)) (node (lf 8177095005538440) (lf 28361959444) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772911) (lf 16789594464292) (lf 62772911) (lf 62772911))) (node (node (lf 10346576397) (lf 17070110579747) (lf 10346576397) (lf 10346576397)) (node (lf 6589009423) (lf 7471067179277356) (lf 6589009423) (lf 6589009423)) (node (lf 6128983214411523140) (lf 13487288901640) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64609470) (lf 15968178829360) (lf 64609470) (lf 64609470))) (node (node (lf 28494080644) (lf 7895063669542936) (lf 28494080644) (lf 28494080644)) (node (lf 10915272581735462) (lf 15416541872174) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 29583053978) (lf 6909074999375884) (lf 29583053978) (lf 29583053978)) (lf 202035)) (node (node (lf 13078217176206) (lf 14593515615260) (lf 13078217176206) (lf 13078217176206)) (node (lf 8740697647) (lf 13768878751802) (lf 8740697647) (lf 8740697647)) (node (lf 27577927) (lf 7330601346556948) (lf 27577927) (lf 27577927)) (lf 221537))) (node (node (node (lf 6907426824589445) (lf 17068647837740) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31590276779) (lf 8741138678726686) (lf 31590276779) (lf 31590276779)) (node (lf 5984586550283113540) (lf 28364529706) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 64349875) (lf 8599302482993188) (lf 64349875) (lf 64349875))) (node (node (lf 45956751) (lf 17062862796824) (lf 45956751) (lf 45956751)) (node (lf 32123999887) (lf 7893829403307052) (lf 32123999887) (lf 32123999887)) (node (lf 111315) (lf 8317823746088968) (lf 111315) (lf 111315)) (node (lf 201993) (lf 8599304362041394) (lf 201993) (lf 201993))) (node (node (lf 48053911) (lf 21226339356) (lf 48053911) (lf 48053911)) (node (lf 47796376) (lf 14180660309044) (lf 47796376) (lf 47796376)) (node (lf 30256771280) (lf 11428945218574) (lf 30256771280) (lf 30256771280)) (lf 209815)) (node (node (lf 5263725831013024772) (lf 30089975836) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50165407) (lf 8740317803096122) (lf 50165407) (lf 50165407)) (node (lf 12673603213496360) (lf 16239850215460) (lf 12673603213496360) (lf 12673603213496360)) (lf 197999))) (node (node (node (lf 9293625257364484) (lf 14182432414774) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14641550861) (lf 7471066642406440) (lf 14641550861) (lf 14641550861)) (node (lf 32132404879) (lf 9638992943112) (lf 32132404879) (lf 32132404879)) (node (lf 31780407) (lf 8175715893671974) (lf 31780407) (lf 31780407))) (node (node (lf 54870665) (lf 7470927055968280) (lf 54870665) (lf 54870665)) (node (lf 91699) (lf 7261747651579948) (lf 91699) (lf 91699)) (node (lf 25473609) (lf 21511561228) (lf 25473609) (lf 25473609)) (lf 211229)) (node (node (lf 42283657) (lf 12530044393500) (lf 42283657) (lf 42283657)) (node (lf 25685227179) (lf 28476217396) (lf 25685227179) (lf 25685227179)) (node (lf 124645) (lf 11428946791444) (lf 124645) (lf 124645)) (lf 221513)) (node (node (lf 5298136284355380230) (lf 6556134180149278) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11428729413) (lf 17072526508096) (lf 11428729413) (lf 11428729413)) (node (lf 120427) (lf 25543343152) (lf 120427) (lf 120427)) (lf 205185)))) (node (node (node (node (lf 71303) (lf 26221245468) (lf 71303) (lf 71303)) (node (lf 6587435529) (lf 14177439082526) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 14311926571016) (lf 10890807817) (lf 10890807817)) (node (lf 62245549) (lf 11704335356964) (lf 62245549) (lf 62245549))) (node (node (lf 40704651) (lf 33337176128) (lf 40704651) (lf 40704651)) (node (lf 31859235469) (lf 7472853348814888) (lf 31859235469) (lf 31859235469)) (node (lf 59089609) (lf 8314800089090056) (lf 59089609) (lf 59089609)) (node (lf 64346813) (lf 7331841249937450) (lf 64346813) (lf 64346813))) (node (node (lf 11422413333) (lf 12802243720216) (lf 11422413333) (lf 11422413333)) (node (lf 7126927893) (lf 7893829671742510) (lf 7126927893) (lf 7126927893)) (node (lf 42571) (lf 8315212942824460) (lf 42571) (lf 42571)) (lf 208167)) (node (node (lf 9998691925764108) (lf 27669325852) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8740170269) (lf 7472855227863094) (lf 8740170269) (lf 8740170269)) (node (lf 62247653) (lf 8314939138657300) (lf 62247653) (lf 62247653)) (lf 214359))) (node (node (node (lf 18098693) (lf 26216529960) (lf 18098693) (lf 18098693)) (node (lf 7931189803) (lf 14589757521950) (lf 7931189803) (lf 7931189803)) (node (lf 104011) (lf 28363014180) (lf 104011) (lf 104011)) (node (lf 62771921) (lf 8315765919867940) (lf 62771921) (lf 62771921))) (node (node (lf 45423243) (lf 17072546181216) (lf 45423243) (lf 45423243)) (node (lf 14911036943) (lf 23102253100) (lf 14911036943) (lf 14911036943)) (node (lf 32939281045) (lf 7330599735944200) (lf 32939281045) (lf 32939281045)) (node (lf 197891) (lf 14319978842160) (lf 197891) (lf 197891))) (node (node (lf 14430743) (lf 17062862821400) (lf 14430743) (lf 14430743)) (node (lf 48064167) (lf 7472854154121262) (lf 48064167) (lf 48064167)) (node (lf 25475613) (lf 6909212438330380) (lf 25475613) (lf 25475613)) (lf 220469)) (node (node (lf 30241275545) (lf 19955740) (lf 30241275545) (lf 30241275545)) (node (lf 8740691487) (lf 15418152484922) (lf 8740691487) (lf 8740691487)) (node (lf 64869095) (lf 8316450967156756) (lf 64869095) (lf 64869095)) (lf 207203))) (node (node (node (lf 10231303) (lf 26218108974) (lf 10231303) (lf 10231303)) (node (lf 16105367230090) (lf 6556135522326568) (lf 16105367230090) (lf 16105367230090)) (node (lf 5984586550283110412) (lf 14526160865322) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16271074869) (lf 11704603792422) (lf 16271074869) (lf 16271074869))) (node (node (lf 23529856647) (lf 7469964983286808) (lf 23529856647) (lf 23529856647)) (node (lf 32128196239) (lf 12804928074796) (lf 32128196239) (lf 32128196239)) (node (lf 108231) (lf 11015017211916) (lf 108231) (lf 108231)) (node (lf 199949) (lf 7331843665856572) (lf 199949) (lf 199949))) (node (node (lf 9857674860046344) (lf 17063668104220) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33333792920) (lf 14593515615284) (lf 33333792920) (lf 33333792920)) (node (lf 30255718560) (lf 6625951021549582) (lf 30255718560) (lf 30255718560)) (lf 219457)) (node (node (lf 30781297317) (lf 17070110579740) (lf 30781297317) (lf 30781297317)) (node (lf 50159263) (lf 14595394670656) (lf 50159263) (lf 50159263)) (node (lf 61197993) (lf 12941583743014) (lf 61197993) (lf 61197993)) (lf 199029))) (node (node (node (lf 9293627408781828) (lf 26221248570) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 8200149517) (lf 22568527912) (lf 8200149517) (lf 8200149517)) (node (lf 16383207117966) (lf 8313150821636104) (lf 16383207117966) (lf 16383207117966)) (node (lf 65400503) (lf 8600952018882598) (lf 65400503) (lf 65400503))) (node (node (lf 27959303304) (lf 11977606847512) (lf 27959303304) (lf 27959303304)) (node (lf 15450532403) (lf 14179318143020) (lf 15450532403) (lf 15450532403)) (node (lf 23368217) (lf 11288797267980) (lf 23368217) (lf 23368217)) (lf 210207)) (node (node (lf 79387) (lf 23105394716) (lf 79387) (lf 79387)) (node (lf 25684698795) (lf 15420836846644) (lf 25684698795) (lf 25684698795)) (node (lf 118467) (lf 12940775290900) (lf 118467) (lf 118467)) (lf 216397)) (node (node (lf 24607806119) (lf 7259821627168798) (lf 24607806119) (lf 24607806119)) (node (lf 5840189336935760900) (lf 7895894745720904) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62773995) (lf 31717382192) (lf 62773995) (lf 62773995)) (lf 13423423281176))))) (node (node (node (node (node (lf 9733) (lf 26212335640) (lf 9733) (lf 9733)) (node (lf 15829952975015) (lf 6415534129699870) (lf 15829952975015) (lf 15829952975015)) (node (lf 15696546595972) (lf 15421642156108) (lf 15696546595972) (lf 15696546595972)) (node (lf 16386972554410) (lf 16791485081650) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 44372613) (lf 15418152481827) (lf 44372613) (lf 44372613)) (node (lf 14641547789) (lf 7049678807921704) (lf 14641547789) (lf 14641547789)) (node (lf 13040393805) (lf 11703821554696) (lf 13040393805) (lf 13040393805)) (node (lf 127609) (lf 14316489170986) (lf 127609) (lf 127609))) (node (node (lf 13380115) (lf 20417898520) (lf 13380115) (lf 13380115)) (node (lf 5516420955310408722) (lf 8739903607184428) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 56994457) (lf 11426236222476) (lf 56994457) (lf 56994457)) (lf 220447)) (node (node (lf 41760395) (lf 23370685468) (lf 41760395) (lf 41760395)) (node (lf 13081982620826) (lf 12806267106358) (lf 13081982620826) (lf 13081982620826)) (node (lf 117349) (lf 5851895635134484) (lf 117349) (lf 117349)) (lf 221519))) (node (node (node (lf 99987) (lf 33337176092) (lf 99987) (lf 99987)) (node (lf 22726658697) (lf 12528167971870) (lf 22726658697) (lf 22726658697)) (node (lf 5912387943877872648) (lf 14522663326732) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772911) (lf 8596691142857764) (lf 62772911) (lf 62772911))) (node (node (lf 53288587) (lf 17069324955720) (lf 53288587) (lf 53288587)) (node (lf 16243074877580) (lf 11980288056364) (lf 16243074877580) (lf 16243074877580)) (node (lf 43603) (lf 11700577260552) (lf 43603) (lf 43603)) (node (lf 64075964) (lf 8601227433662506) (lf 64075964) (lf 64075964))) (node (node (lf 28628560531) (lf 13764315349016) (lf 28628560531) (lf 28628560531)) (node (lf 15719492117) (lf 7260785847333934) (lf 15719492117) (lf 15719492117)) (node (lf 6237280849675981850) (lf 13487825772556) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198961)) (node (node (lf 10069198377856014) (lf 13768341875740) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11122667829090332) (lf 17066889353270) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 62245573) (lf 13076581081108) (lf 62245573) (lf 62245573)) (lf 207763))) (node (node (node (lf 51712645) (lf 13424770706476) (lf 51712645) (lf 51712645)) (node (lf 5372023466279846922) (lf 8739489411272734) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 16108059722890) (lf 31180509267) (lf 16108059722890) (lf 16108059722890)) (node (lf 62511312) (lf 8316453114640420) (lf 62511312) (lf 62511312))) (node (node (lf 10611334667) (lf 20414740504) (lf 10611334667) (lf 10611334667)) (node (lf 14910510607) (lf 15416273430572) (lf 14910510607) (lf 14910510607)) (node (lf 8600133718083732) (lf 8316449356544008) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 203659) (lf 16248963387440) (lf 203659) (lf 203659))) (node (node (lf 14429703) (lf 8741137873420312) (lf 14429703) (lf 14429703)) (node (lf 64847543) (lf 7473266470984750) (lf 64847543) (lf 64847543)) (node (lf 115421) (lf 8316999649232908) (lf 115421) (lf 115421)) (lf 210235)) (node (node (lf 20003) (lf 26863505436) (lf 20003) (lf 20003)) (node (lf 11193036841708590) (lf 14593515624506) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 64868007) (lf 8599300335509524) (lf 64868007) (lf 64868007)) (lf 207209))) (node (node (node (lf 43855495) (lf 51150900) (lf 43855495) (lf 43855495)) (node (lf 6588487181) (lf 7470929203451944) (lf 6588487181) (lf 6588487181)) (node (lf 6020685853485732878) (lf 16795916888106) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65399539) (lf 15965226033190) (lf 65399539) (lf 65399539))) (node (node (lf 54861453) (lf 11840164747288) (lf 54861453) (lf 54861453)) (node (lf 8737021481) (lf 13766999703596) (lf 8737021481) (lf 8737021481)) (node (lf 126615) (lf 6273007517968396) (lf 126615) (lf 126615)) (node (lf 202005) (lf 8319479992864828) (lf 202005) (lf 202005))) (node (node (lf 40185493) (lf 22565376028) (lf 40185493) (lf 40185493)) (node (lf 8202774059) (lf 27669332020) (lf 8202774059) (lf 8202774059)) (node (lf 54887) (lf 16786641674254) (lf 54887) (lf 54887)) (lf 202053)) (node (node (lf 15691170269828) (lf 11566092144670) (lf 15691170269828) (lf 15691170269828)) (node (lf 17070641) (lf 30089975872) (lf 17070641) (lf 17070641)) (node (lf 33481411241) (lf 12942120613930) (lf 33481411241) (lf 33481411241)) (lf 213369)))) (node (node (node (node (lf 9739) (lf 14594741413912) (lf 9739) (lf 9739)) (node (lf 86569) (lf 7893277768440862) (lf 86569) (lf 86569)) (node (lf 60658375) (lf 8740320487450702) (lf 60658375) (lf 60658375)) (node (lf 12814616116631596) (lf 16799269709932) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27022144137) (lf 26894700608) (lf 27022144137) (lf 27022144137)) (node (lf 31855040165) (lf 8738528680768552) (lf 31855040165) (lf 31855040165)) (node (lf 23102650358856) (lf 5851894024521736) (lf 23102650358856) (lf 23102650358856)) (node (lf 33484559065) (lf 16790399770666) (lf 33484559065) (lf 33484559065))) (node (node (lf 47001235) (lf 15413589075992) (lf 47001235) (lf 47001235)) (node (lf 32529542323) (lf 12805191788590) (lf 32529542323) (lf 32529542323)) (node (lf 65385161) (lf 8596413043723276) (lf 65385161) (lf 65385161)) (lf 204069)) (node (node (lf 12803069781130) (lf 14591904996380) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740173365) (lf 8738530559816758) (lf 8740173365) (lf 8740173365)) (node (lf 27576869) (lf 6696320571557908) (lf 27576869) (lf 27576869)) (lf 211285))) (node (node (node (lf 5509637) (lf 13770109259806) (lf 5509637) (lf 5509637)) (node (lf 31317118601) (lf 12803045880862) (lf 31317118601) (lf 31317118601)) (node (lf 31325522569) (lf 14526153000972) (lf 31325522569) (lf 31325522569)) (node (lf 122543) (lf 14315683864612) (lf 122543) (lf 122543))) (node (node (lf 72205) (lf 33337176140) (lf 72205) (lf 72205)) (node (lf 6589011471) (lf 7048854711065644) (lf 6589011471) (lf 6589011471)) (node (lf 108179) (lf 8174474916549640) (lf 108179) (lf 108179)) (node (lf 126190) (lf 16791473513520) (lf 126190) (lf 126190))) (node (node (lf 28494080658) (lf 15413589082136) (lf 28494080658) (lf 28494080658)) (node (lf 93751) (lf 23373840430) (lf 93751) (lf 93751)) (node (lf 108235) (lf 16786373238796) (lf 108235) (lf 108235)) (lf 207153)) (node (node (lf 25677346447) (lf 17066889341980) (lf 25677346447) (lf 25677346447)) (node (lf 49640620) (lf 7895892329801782) (lf 49640620) (lf 49640620)) (node (lf 60132005) (lf 16237689069588) (lf 60132005) (lf 60132005)) (lf 217441))) (node (node (node (lf 43330181) (lf 23105406508) (lf 43330181) (lf 43330181)) (node (lf 31587130027) (lf 8739901728136222) (lf 31587130027) (lf 31587130027)) (node (lf 14651005453) (lf 16246159497252) (lf 14651005453) (lf 14651005453)) (node (lf 32303731) (lf 8176265381054500) (lf 32303731) (lf 32303731))) (node (node (lf 45948555) (lf 20421031960) (lf 45948555) (lf 45948555)) (node (lf 32123999911) (lf 12530050165804) (lf 32123999911) (lf 32123999911)) (node (lf 36375) (lf 7331836686534664) (lf 36375) (lf 36375)) (node (lf 222127) (lf 8316592432643122) (lf 222127) (lf 222127))) (node (node (lf 48050839) (lf 21220047900) (lf 48050839) (lf 48050839)) (node (lf 65367721) (lf 8741140826210350) (lf 65367721) (lf 65367721)) (node (lf 48671) (lf 8600948529221644) (lf 48671) (lf 48671)) (lf 199997)) (node (node (lf 13569905189) (lf 17069305270300) (lf 13569905189) (lf 13569905189)) (node (lf 50165431) (lf 7895480549809210) (lf 50165431) (lf 50165431)) (node (lf 16267921993) (lf 12254120535076) (lf 16267921993) (lf 16267921993)) (lf 203117))) (node (node (node (lf 9804452357) (lf 33337176116) (lf 9804452357) (lf 9804452357)) (node (lf 14641550885) (lf 11979754331176) (lf 14641550885) (lf 14641550885)) (node (lf 32132931275) (lf 5216926054750216) (lf 32132931275) (lf 32132931275)) (node (lf 64342741) (lf 8315766188303398) (lf 64342741) (lf 64342741))) (node (node (lf 42277513) (lf 7048714587756568) (lf 42277513) (lf 42277513)) (node (lf 20899323730988) (lf 15416273436716) (lf 20899323730988) (lf 20899323730988)) (node (lf 23374409) (lf 8313701114325004) (lf 23374409) (lf 23374409)) (node (lf 214297) (lf 8601230118017086) (lf 214297) (lf 214297))) (node (node (lf 42283669) (lf 17065010286620) (lf 42283669) (lf 42283669)) (node (lf 5660817894048293914) (lf 14595394670644) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 6381115388755739682) (lf 8316450161850382) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 213321)) (node (node (lf 7394316839) (lf 6133921711937566) (lf 7394316839) (lf 7394316839)) (node (lf 102083) (lf 17070110579776) (lf 102083) (lf 102083)) (node (lf 61182633) (lf 16790411339818) (lf 61182633) (lf 61182633)) (lf 201607)))) (node (node (node (node (lf 71301) (lf 26217568284) (lf 71301) (lf 71301)) (node (lf 6587436553) (lf 21223204894) (lf 6587436553) (lf 6587436553)) (node (lf 102985) (lf 14518635730952) (lf 102985) (lf 102985)) (node (lf 121573) (lf 7329778860313636) (lf 121573) (lf 121573))) (node (node (lf 11278859) (lf 28476212800) (lf 11278859) (lf 11278859)) (node (lf 25412586125) (lf 14591099699240) (lf 25412586125) (lf 25412586125)) (node (lf 59089615) (lf 6907425195051016) (lf 59089615) (lf 59089615)) (node (lf 17144231350488) (lf 7331291494119466) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 11416119827) (lf 7893826718952472) (lf 11416119827) (lf 11416119827)) (node (lf 8201201189) (lf 17065815599150) (lf 8201201189) (lf 8201201189)) (node (lf 47691) (lf 6696731814679564) (lf 47691) (lf 47691)) (lf 200999)) (node (node (lf 9998691925767188) (lf 16803868) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8202775069) (lf 14592978747446) (lf 8202775069) (lf 8202775069)) (node (lf 30722629) (lf 11427309964308) (lf 30722629) (lf 30722629)) (lf 218453))) (node (node (node (lf 9705989) (lf 15419376713758) (lf 9705989) (lf 9705989)) (node (lf 61166217) (lf 13765120655390) (lf 61166217) (lf 61166217)) (node (lf 8177644761352328) (lf 14522665423892) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62758575) (lf 6697284791723044) (lf 62758575) (lf 62758575))) (node (node (lf 9434640309031940) (lf 17070130262094) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14911036967) (lf 7893279647489068) (lf 14911036967) (lf 14911036967)) (node (lf 6128138514200037396) (lf 14311925768200) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64609470) (lf 16243057784880) (lf 64609470) (lf 64609470))) (node (node (lf 77335) (lf 8739488605966360) (lf 77335) (lf 77335)) (node (lf 10915272581735446) (lf 17065815605294) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 113245) (lf 7331287467587596) (lf 113245) (lf 113245)) (lf 212277)) (node (node (lf 13078217174158) (lf 15418152481820) (lf 13078217174158) (lf 13078217174158)) (node (lf 8740697631) (lf 24984453178) (lf 8740697631) (lf 8740697631)) (node (lf 27577895) (lf 6909076073117716) (lf 27577895) (lf 27577895)) (lf 197987))) (node (node (node (lf 69127) (lf 23371474990) (lf 69127) (lf 69127)) (node (lf 12805221734026) (lf 6133923054114856) (lf 12805221734026) (lf 12805221734026)) (node (lf 5984022775292528652) (lf 14523744937002) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 64874163) (lf 8319476771639332) (lf 64874163) (lf 64874163))) (node (node (lf 54345359) (lf 6062590089247768) (lf 54345359) (lf 54345359)) (node (lf 25681546895) (lf 8738254339730476) (lf 25681546895) (lf 25681546895)) (node (lf 111303) (lf 8388192490790920) (lf 111303) (lf 111303)) (node (lf 206089) (lf 8319478650687538) (lf 206089) (lf 206089))) (node (node (lf 6414433838244998) (lf 14177439071260) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65105064) (lf 15417615608884) (lf 65105064) (lf 65105064)) (node (lf 15491466895520) (lf 21512085518) (lf 15491466895520) (lf 15491466895520)) (lf 211265)) (node (node (lf 5263726380768838660) (lf 33317492764) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25683648159) (lf 8741142436823098) (lf 25683648159) (lf 25683648159)) (node (lf 12674634408824872) (lf 16789606033444) (lf 12674634408824872) (lf 12674634408824872)) (lf 201071))) (node (node (node (lf 9293627404848132) (lf 14594749278262) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8200149541) (lf 7893279110618152) (lf 8200149541) (lf 8200149541)) (node (lf 32132402831) (lf 6624300948789256) (lf 32132402831) (lf 32132402831)) (node (lf 65400563) (lf 8316453383075878) (lf 65400563) (lf 65400563))) (node (node (lf 21512132744) (lf 7893139524179992) (lf 21512132744) (lf 21512132744)) (node (lf 7933291059) (lf 7472853885685804) (lf 7933291059) (lf 7933291059)) (node (lf 31769177) (lf 12940773193740) (lf 31769177) (lf 31769177)) (lf 212253)) (node (node (lf 56967833) (lf 12804923349020) (lf 56967833) (lf 56967833)) (node (lf 25685227163) (lf 30089975860) (lf 25685227163) (lf 25685227163)) (node (lf 117443) (lf 11703824700436) (lf 117443) (lf 117443)) (lf 211277)) (node (node (lf 5299825684777029154) (lf 11840973199390) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 11428727301) (lf 14595394672712) (lf 11428727301) (lf 11428727301)) (node (lf 29153899) (lf 26348652592) (lf 29153899) (lf 29153899)) (lf 26212317208)))) (node (node (node (node (lf 75399) (lf 51150876) (lf 75399) (lf 75399)) (node (lf 14105727525) (lf 14589757515806) (lf 14105727525) (lf 14105727525)) (node (lf 14112033289) (lf 14527762571272) (lf 14112033289) (lf 14112033289)) (node (lf 122479) (lf 6274522567693348) (lf 122479) (lf 122479))) (node (node (lf 44898955) (lf 26894702664) (lf 44898955) (lf 44898955)) (node (lf 12942525941900) (lf 14591099705384) (lf 12942525941900) (lf 12942525941900)) (node (lf 59089609) (lf 11425699351560) (lf 59089609) (lf 59089609)) (node (lf 64338621) (lf 8176266186360874) (lf 64338621) (lf 64338621))) (node (node (lf 11416119813) (lf 7260782894543896) (lf 11416119813) (lf 11416119813)) (node (lf 15717393957) (lf 8738254608165934) (lf 15717393957) (lf 15717393957)) (node (lf 42523) (lf 8596687921632268) (lf 42523) (lf 42523)) (lf 197931)) (node (node (lf 81439) (lf 28476205084) (lf 81439) (lf 81439)) (node (lf 8740166173) (lf 7895067696074806) (lf 8740166173) (lf 8740166173)) (node (lf 64344805) (lf 11702187873300) (lf 64344805) (lf 64344805)) (lf 221527))) (node (node (node (lf 18106885) (lf 15419379335208) (lf 18106885) (lf 18106885)) (node (lf 14373640747) (lf 15414394388510) (lf 14373640747) (lf 14373640747)) (node (lf 20748875) (lf 28364587050) (lf 20748875) (lf 20748875)) (node (lf 62247633) (lf 6697971986495524) (lf 62247633) (lf 62247633))) (node (node (lf 45423237) (lf 10878086297624) (lf 45423237) (lf 45423237)) (node (lf 8468059687) (lf 13766999697452) (lf 8468059687) (lf 8468059687)) (node (lf 8600134121530564) (lf 8315762161771528) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 199555) (lf 15969252575280) (lf 199555) (lf 199555))) (node (node (lf 8138259) (lf 7473263518194712) (lf 8138259) (lf 8138259)) (node (lf 48064151) (lf 7895066622332974) (lf 48064151) (lf 48064151)) (node (lf 24422989) (lf 8175849842965516) (lf 24422989) (lf 24422989)) (lf 210231)) (node (node (lf 59064991) (lf 27669331996) (lf 59064991) (lf 59064991)) (node (lf 8471211567) (lf 17067426218042) (lf 8471211567) (lf 8471211567)) (node (lf 61198023) (lf 8316588406111252) (lf 61198023) (lf 61198023)) (lf 209251))) (node (node (node (lf 37556871) (lf 15419380908078) (lf 37556871) (lf 37556871)) (node (lf 16105367754378) (lf 11842315376680) (lf 16105367754378) (lf 16105367754378)) (node (lf 106063) (lf 14527771484202) (lf 106063) (lf 106063)) (node (lf 16271067701) (lf 6626366559638566) (lf 16271067701) (lf 16271067701))) (node (node (lf 27829026447) (lf 7892177451498520) (lf 27829026447) (lf 27829026447)) (node (lf 16378768215182) (lf 7260785578898476) (lf 16378768215182) (lf 16378768215182)) (node (lf 126675) (lf 5780426305054732) (lf 126675) (lf 126675)) (node (lf 203021) (lf 8176268602279996) (lf 203021) (lf 203021))) (node (node (lf 19253271211028) (lf 11842310131740) (lf 19253271211028) (lf 19253271211028)) (node (lf 65097880) (lf 15418152481844) (lf 65097880) (lf 65097880)) (node (lf 52837) (lf 6626088460504078) (lf 52837) (lf 52837)) (lf 220481)) (node (node (lf 30780246661) (lf 15421642156060) (lf 30780246661) (lf 30780246661)) (node (lf 13150432353438) (lf 15420031537216) (lf 13150432353438) (lf 13150432353438)) (node (lf 33481412265) (lf 14315973287974) (lf 33481412265) (lf 33481412265)) (lf 202101))) (node (node (node (lf 40178311) (lf 13770116599866) (lf 40178311) (lf 40178311)) (node (lf 14645748269) (lf 14591099693096) (lf 14645748269) (lf 14645748269)) (node (lf 16383207115918) (lf 6624438387743752) (lf 16383207115918) (lf 16383207115918)) (node (lf 126707) (lf 8601226896791590) (lf 126707) (lf 126707))) (node (node (lf 27959302280) (lf 7471064494922776) (lf 27959302280) (lf 27959302280)) (node (lf 5514450355327091730) (lf 14591636576300) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31765017) (lf 6274107029604364) (lf 31765017) (lf 31765017)) (lf 213279)) (node (node (lf 8141339) (lf 14591636559900) (lf 8141339) (lf 8141339)) (node (lf 25684694683) (lf 17070110579764) (lf 25684694683) (lf 25684694683)) (node (lf 124651) (lf 13490531108884) (lf 124651) (lf 124651)) (lf 210255)) (node (node (lf 23532490375) (lf 7470927861274654) (lf 23532490375) (lf 23532490375)) (node (lf 15696547384002) (lf 8740319682144328) (lf 15696547384002) (lf 15696547384002)) (node (lf 62248619) (lf 31985818672) (lf 62248619) (lf 62248619)) (lf 13423691717656))))) (node (node (node (node (node (lf 5639) (lf 13770107686936) (lf 5639) (lf 5639)) (node (lf 15828877659782) (lf 6556271619103774) (lf 15828877659782) (lf 15828877659782)) (node (lf 101959) (lf 17070915889228) (lf 101959) (lf 101959)) (node (lf 121453) (lf 15968193531964) (lf 121453) (lf 121453))) (node (node (lf 44380809) (lf 15418152486458) (lf 44380809) (lf 44380809)) (node (lf 14645746189) (lf 12804391203880) (lf 14645746189) (lf 14645746189)) (node (lf 13040393801) (lf 21510512648) (lf 13040393801) (lf 13040393801)) (node (lf 31779433) (lf 15965762904106) (lf 31779433) (lf 31779433))) (node (node (lf 39660179) (lf 13764315342872) (lf 39660179) (lf 39660179)) (node (lf 32662972051) (lf 7895890987624492) (lf 32662972051) (lf 32662972051)) (node (lf 59093705) (lf 6626088192068620) (lf 59093705) (lf 59093705)) (lf 198949)) (node (node (lf 49102491) (lf 13767268129820) (lf 49102491) (lf 49102491)) (node (lf 12944407090330) (lf 7049680686969910) (lf 12944407090330) (lf 12944407090330)) (node (lf 28627557) (lf 5992633124538388) (lf 28627557) (lf 28627557)) (lf 203089))) (node (node (node (lf 13351210519684) (lf 13423424854046) (lf 13351210519684) (lf 13351210519684)) (node (lf 31317118629) (lf 7471615056047134) (lf 31317118629) (lf 31317118629)) (node (lf 31325523653) (lf 28356665356) (lf 31325523653) (lf 31325523653)) (node (lf 122599) (lf 12254091698212) (lf 122599) (lf 122599))) (node (node (lf 44906123) (lf 27700010060) (lf 44906123) (lf 44906123)) (node (lf 89647) (lf 6415536008748076) (lf 89647) (lf 89647)) (node (lf 109267) (lf 6626362533106696) (lf 109267) (lf 109267)) (node (lf 61978812) (lf 12943168136240) (lf 61978812) (lf 61978812))) (node (node (lf 28628560517) (lf 20421050392) (lf 28628560517) (lf 28628560517)) (node (lf 15717386773) (lf 7894104549651502) (lf 15717386773) (lf 15717386773)) (node (lf 113363) (lf 14312462639116) (lf 113363) (lf 113363)) (lf 201009)) (node (node (lf 5155429569463331854) (lf 24447577116) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11122461266434076) (lf 7473267544726582) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 62245541) (lf 13488899514388) (lf 62245541) (lf 62245541)) (lf 211297))) (node (node (node (lf 39131781) (lf 13425307579436) (lf 39131781) (lf 39131781)) (node (lf 5372024290913567754) (lf 14589757528094) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10354461197) (lf 14522669618212) (lf 10354461197) (lf 10354461197)) (node (lf 62509264) (lf 8386821859342372) (lf 62509264) (lf 62509264))) (node (node (lf 10611334663) (lf 12802238986264) (lf 10611334663) (lf 10611334663)) (node (lf 14910508559) (lf 17065547163692) (lf 14910508559) (lf 14910508559)) (node (lf 45639) (lf 8386818101245960) (lf 45639) (lf 45639)) (node (lf 206083) (lf 16799258171440) (lf 206083) (lf 206083))) (node (node (lf 40185491) (lf 11566088993820) (lf 40185491) (lf 40185491)) (node (lf 25683650215) (lf 8739903875619886) (lf 25683650215) (lf 25683650215)) (node (lf 113365) (lf 8177086793555980) (lf 113365) (lf 113365)) (lf 212283)) (node (node (lf 22051) (lf 14183076237340) (lf 22051) (lf 22051)) (node (lf 11193036841704478) (lf 15418152491066) (lf 11193036841704478) (lf 11193036841704478)) (node (lf 60657319) (lf 8319474624155668) (lf 60657319) (lf 60657319)) (lf 209257))) (node (node (node (lf 52252295) (lf 27700010036) (lf 52252295) (lf 52252295)) (node (lf 14642600491) (lf 7893141671663656) (lf 14642600491) (lf 14642600491)) (node (lf 6020685853485730830) (lf 28369254448) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64349909) (lf 16240104988710) (lf 64349909) (lf 64349909))) (node (node (lf 42278537) (lf 6415395885439000) (lf 42278537) (lf 42278537)) (node (lf 10700453750265896) (lf 23105404972) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 16934037458070) (lf 6695219986180108) (lf 16934037458070) (lf 16934037458070)) (node (lf 206101) (lf 8390123615475772) (lf 206101) (lf 206101))) (node (node (lf 42283671) (lf 22568521756) (lf 42283671) (lf 42283671)) (node (lf 8471209515) (lf 28476211252) (lf 8471209515) (lf 8471209515)) (node (lf 58983) (lf 6909075267811342) (lf 58983) (lf 58983)) (lf 206149)) (node (node (lf 30645766788) (lf 11566095290398) (lf 30645766788) (lf 30645766788)) (node (lf 21998972991536) (lf 33317492800) (lf 21998972991536) (lf 21998972991536)) (node (lf 31332864681) (lf 13491876431914) (lf 31332864681) (lf 31332864681)) (lf 214393)))) (node (node (node (node (lf 34315) (lf 15419375140888) (lf 34315) (lf 34315)) (node (lf 6587436581) (lf 8737702704864286) (lf 6587436581) (lf 6587436581)) (node (lf 52792967) (lf 8741145121177678) (lf 52792967) (lf 52792967)) (node (lf 25028545517612) (lf 11429457447972) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 7048439726935172) (lf 51157056) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 25412589197) (lf 13766462832680) (lf 25412589197) (lf 25412589197)) (node (lf 23102650357832) (lf 5992631513925640) (lf 23102650357832) (lf 23102650357832)) (node (lf 65399529) (lf 6697285597029418) (lf 65399529) (lf 65399529))) (node (node (lf 47003283) (lf 17062862809112) (lf 47003283) (lf 47003283)) (node (lf 32528492178) (lf 23370688558) (lf 32528492178) (lf 32528492178)) (node (lf 56988313) (lf 11701114131468) (lf 56988313) (lf 56988313)) (lf 207141)) (node (node (lf 8194894349) (lf 15416541862940) (lf 8194894349) (lf 8194894349)) (node (lf 8740173357) (lf 13768341880886) (lf 8740173357) (lf 8740173357)) (node (lf 30726757) (lf 7329639273875476) (lf 30726757) (lf 30726757)) (lf 212309))) (node (node (node (lf 9703941) (lf 26213914654) (lf 9703941) (lf 9703941)) (node (lf 44386953) (lf 7471889933956126) (lf 44386953) (lf 44386953)) (node (lf 8177645701663940) (lf 15971275296780) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62758575) (lf 15964957597732) (lf 62758575) (lf 62758575))) (node (node (lf 10342373899) (lf 14596229081166) (lf 10342373899) (lf 10342373899)) (node (lf 14911036971) (lf 11980294347820) (lf 14911036971) (lf 14911036971)) (node (lf 109141) (lf 8315212405953544) (lf 109141) (lf 109141)) (node (lf 126142) (lf 13494268229680) (lf 126142) (lf 126142))) (node (node (lf 14588969297028) (lf 17062862815256) (lf 14588969297028) (lf 14588969297028)) (node (lf 8470160935) (lf 14179586572334) (lf 8470160935) (lf 8470160935)) (node (lf 108187) (lf 8175025209238540) (lf 108187) (lf 108187)) (lf 197939)) (node (node (lf 11016497343630) (lf 24981304348) (lf 11016497343630) (lf 11016497343630)) (node (lf 97855) (lf 8740317266225206) (lf 97855) (lf 97855)) (node (lf 29151847) (lf 16787446980628) (lf 29151847) (lf 29151847)) (lf 218465))) (node (node (node (lf 51718789) (lf 14594746656812) (lf 51718789) (lf 51718789)) (node (lf 25144153739) (lf 7895889108576286) (lf 25144153739) (lf 25144153739)) (node (lf 12502469133) (lf 14522670142502) (lf 12502469133) (lf 12502469133)) (node (lf 30729779) (lf 8177090014781476) (lf 30729779) (lf 30729779))) (node (node (lf 41754247) (lf 14176633763864) (lf 41754247) (lf 41754247)) (node (lf 25681548943) (lf 7260510700989484) (lf 25681548943) (lf 25681548943)) (node (lf 60951) (lf 8176261622958088) (lf 60951) (lf 60951)) (node (lf 198921) (lf 8598067411450930) (lf 198921) (lf 198921))) (node (node (lf 41758355) (lf 21223193628) (lf 41758355) (lf 41758355)) (node (lf 65367705) (lf 24444431412) (lf 65367705) (lf 65367705)) (node (lf 115297) (lf 8601223407130636) (lf 115297) (lf 115297)) (lf 203069)) (node (node (lf 5262036981152760836) (lf 27669338140) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25684696735) (lf 8739905486232634) (lf 25684696735) (lf 25684696735)) (node (lf 16267907625) (lf 12941315307556) (lf 16267907625) (lf 16267907625)) (lf 207213))) (node (node (node (lf 9808654857) (lf 13425310200886) (lf 9808654857) (lf 9808654857)) (node (lf 8199099917) (lf 11979757476904) (lf 8199099917) (lf 8199099917)) (node (lf 32132931271) (lf 11013942417416) (lf 32132931271) (lf 32132931271)) (node (lf 17075377129684) (lf 6909078489036838) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 54860425) (lf 11840171038744) (lf 54860425) (lf 54860425)) (node (lf 20899323730984) (lf 17065547169836) (lf 20899323730984) (lf 20899323730984)) (node (lf 31765077) (lf 11291505739788) (lf 31765077) (lf 31765077)) (node (lf 217369) (lf 8601230923323460) (lf 217369) (lf 217369))) (node (node (lf 40184457) (lf 11980286482460) (lf 40184457) (lf 40184457)) (node (lf 5660817894048289818) (lf 15420031537204) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118501) (lf 8386818906552334) (lf 118501) (lf 118501)) (lf 214345)) (node (node (lf 7394315783) (lf 11840970053662) (lf 7394315783) (lf 7394315783)) (node (lf 104131) (lf 15421642156096) (lf 104131) (lf 104131)) (node (lf 33481396905) (lf 23932724272) (lf 33481396905) (lf 33481396905)) (lf 213919)))) (node (node (node (node (lf 75397) (lf 51144732) (lf 75397) (lf 75397)) (node (lf 14105727527) (lf 13765120649246) (lf 14105727527) (lf 14105727527)) (node (lf 14112034373) (lf 14522662278152) (lf 14112034373) (lf 14112034373)) (node (lf 62245549) (lf 8174203796737060) (lf 62245549) (lf 62245549))) (node (node (lf 11279883) (lf 28505319488) (lf 11279883) (lf 11279883)) (node (lf 31859235493) (lf 15415736565800) (lf 31859235493) (lf 31859235493)) (node (lf 59089615) (lf 7329637663262728) (lf 59089615) (lf 59089615)) (node (lf 32298555) (lf 8175716430542890) (lf 32298555) (lf 32298555))) (node (node (lf 7121154581) (lf 12802240574488) (lf 7121154581) (lf 7121154581)) (node (lf 8201201173) (lf 6556823522405422) (lf 8201201173) (lf 8201201173)) (node (lf 63069) (lf 6907838048785420) (lf 63069) (lf 63069)) (lf 202023)) (node (node (lf 9998691925767180) (lf 26862446620) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8202770973) (lf 15417615614006) (lf 8202770973) (lf 8202770973)) (node (lf 30722597) (lf 7329776712829972) (lf 30722597) (lf 30722597)) (lf 221525))) (node (node (node (lf 18094597) (lf 17068644167710) (lf 18094597) (lf 18094597)) (node (lf 15965644998792) (lf 21226356766) (lf 15965644998792) (lf 15965644998792)) (node (lf 8177645701663880) (lf 28358762516) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773993) (lf 7330603494040612) (lf 62773993) (lf 62773993))) (node (node (lf 4830535840238408708) (lf 15421668114516) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8468585999) (lf 8737704583912492) (lf 8468585999) (lf 8468585999)) (node (lf 6128983214411523092) (lf 15961199501320) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31769153) (lf 16380497262640) (lf 31769153) (lf 31769153))) (node (node (lf 8139287) (lf 14588952221720) (lf 8139287) (lf 8139287)) (node (lf 10915272581729302) (lf 13767269191726) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25475669) (lf 8175712404011020) (lf 25475669) (lf 25475669)) (lf 214325)) (node (node (lf 13078081645710) (lf 17067426214940) (lf 13078081645710) (lf 13078081645710)) (node (lf 8740695599) (lf 14181197185082) (lf 8740695599) (lf 8740695599)) (node (lf 29150759) (lf 7331288541329428) (lf 29150759) (lf 29150759)) (lf 200035))) (node (node (node (lf 3936775) (lf 26218102830) (lf 3936775) (lf 3936775)) (node (lf 16105367754923) (lf 11842312230952) (lf 16105367754923) (lf 16105367754923)) (node (lf 5984585725245949964) (lf 14525087119402) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16937804211378) (lf 8600951750447140) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 54353551) (lf 10878092065816) (lf 54353551) (lf 54353551)) (node (lf 32128196263) (lf 12804924929068) (lf 32128196263) (lf 32128196263)) (node (lf 126681) (lf 8599298724896776) (lf 126681) (lf 126681)) (node (lf 208137) (lf 8316593774820412) (lf 208137) (lf 208137))) (node (node (lf 78361) (lf 14589757504540) (lf 78361) (lf 78361)) (node (lf 65105048) (lf 17066889342004) (lf 65105048) (lf 65105048)) (node (lf 30256771232) (lf 14315163262990) (lf 30256771232) (lf 30256771232)) (lf 213313)) (node (node (lf 5263726381305709572) (lf 14596199980060) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 50163375) (lf 26863505472) (lf 50163375) (lf 50163375)) (node (lf 12674634408300584) (lf 11704633152550) (lf 12674634408300584) (lf 12674634408300584)) (lf 205711))) (node (node (node (lf 4758337233296296964) (lf 15419383005238) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6588484109) (lf 12804386482216) (lf 6588484109) (lf 6588484109)) (node (lf 16383207118022) (lf 6694669693491208) (lf 16383207118022) (lf 16383207118022)) (node (lf 127735) (lf 8386822127777830) (lf 127735) (lf 127735))) (node (node (lf 27954583688) (lf 8737564460603416) (lf 27954583688) (lf 27954583688)) (node (lf 15449483827) (lf 7895066353897516) (lf 15449483827) (lf 15449483827)) (node (lf 25473561) (lf 16239308101644) (lf 25473561) (lf 25473561)) (lf 215325)) (node (node (lf 56963721) (lf 23102248988) (lf 56963721) (lf 56963721)) (node (lf 25416263339) (lf 33317492788) (lf 25416263339) (lf 25416263339)) (node (lf 120551) (lf 21513658388) (lf 120551) (lf 120551)) (lf 212301)) (node (node (lf 5299825134215644166) (lf 7048715393062942) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840188786643076100) (lf 17069305272392) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28628523) (lf 27959271472) (lf 28628523) (lf 28628523)) (lf 13421544225816)))) (node (node (node (node (lf 99975) (lf 27700010012) (lf 99975) (lf 99975)) (node (lf 14103628297) (lf 15414394382366) (lf 14103628297) (lf 14103628297)) (node (lf 14114132489) (lf 14311929716744) (lf 14114132489) (lf 14114132489)) (node (lf 25166254492718) (lf 6626366291203108) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 53287563) (lf 14183106911304) (lf 53287563) (lf 53287563)) (node (lf 16243074880676) (lf 8739903070313512) (lf 16243074880676) (lf 16243074880676)) (node (lf 107209) (lf 6626087655197704) (lf 107209) (lf 107209)) (node (lf 62241469) (lf 8317003675764778) (lf 62241469) (lf 62241469))) (node (node (lf 11422415381) (lf 7471889128649752) (lf 11422415381) (lf 11422415381)) (node (lf 15717393941) (lf 12805193364526) (lf 15717393941) (lf 15717393941)) (node (lf 63051) (lf 12250870472716) (lf 63051) (lf 63051)) (lf 199979)) (node (node (lf 10069194215795726) (lf 30089963548) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8201198109) (lf 8739492632498230) (lf 8201198109) (lf 8201198109)) (node (lf 61196997) (lf 8315214016566292) (lf 61196997) (lf 61196997)) (lf 210267))) (node (node (node (lf 37032581) (lf 17068646789160) (lf 37032581) (lf 37032581)) (node (lf 14376787499) (lf 17063668121630) (lf 14376787499) (lf 14376787499)) (node (lf 61710027) (lf 28366684210) (lf 61710027) (lf 61710027)) (node (lf 32005804240) (lf 6909078220601380) (lf 32005804240) (lf 32005804240))) (node (node (lf 23122482308) (lf 11565283686424) (lf 23122482308) (lf 23122482308)) (node (lf 6319525391) (lf 23105398828) (lf 6319525391) (lf 6319525391)) (node (lf 7755433910044820) (lf 6909074462504968) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 199939) (lf 16244131530800) (lf 199939) (lf 199939))) (node (node (lf 14429715) (lf 8739900922829848) (lf 14429715) (lf 14429715)) (node (lf 64843443) (lf 14591905011758) (lf 64843443) (lf 64843443)) (node (lf 24422941) (lf 8316587332369420) (lf 24422941) (lf 24422941)) (lf 213303)) (node (node (lf 59064985) (lf 28476211228) (lf 59064985) (lf 59064985)) (node (lf 8471211551) (lf 7472855764734010) (lf 8471211551) (lf 8471211551)) (node (lf 61197991) (lf 8598063384919060) (lf 61197991) (lf 61197991)) (lf 199017))) (node (node (node (lf 43848327) (lf 17068648362030) (lf 43848327) (lf 43848327)) (node (lf 88621) (lf 7048716735240232) (lf 88621) (lf 88621)) (node (lf 14919441935) (lf 15971283161130) (lf 14919441935) (lf 14919441935)) (node (lf 16271059509) (lf 8315216432485414) (lf 16271059509) (lf 16271059509))) (node (node (lf 7259959083209862) (lf 8736602387921944) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16380782793870) (lf 7471891813004332) (lf 16380782793870) (lf 16380782793870)) (node (lf 108183) (lf 5850795049756684) (lf 108183) (lf 108183)) (node (lf 206093) (lf 8317006091683900) (lf 206093) (lf 206093))) (node (node (lf 9857674860046344) (lf 11979749609500) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 95803) (lf 17067426214964) (lf 95803) (lf 95803)) (node (lf 54885) (lf 6626363338413070) (lf 54885) (lf 54885)) (lf 222127)) (node (node (lf 30781295237) (lf 17070915889180) (lf 30781295237) (lf 30781295237)) (node (lf 8740698673) (lf 17069305270336) (lf 8740698673) (lf 8740698673)) (node (lf 65393381) (lf 16377557605414) (lf 65393381) (lf 65393381)) (lf 205173))) (node (node (node (lf 44372615) (lf 26221254714) (lf 44372615) (lf 44372615)) (node (lf 14642600461) (lf 15415736559656) (lf 14642600461) (lf 14642600461)) (node (lf 16383071587470) (lf 7328125834763272) (lf 16383071587470) (lf 16383071587470)) (node (lf 126695) (lf 12254897004586) (lf 126695) (lf 126695))) (node (node (lf 75283) (lf 8737701899557912) (lf 75283) (lf 75283)) (node (lf 5516420955310679586) (lf 15416273442860) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 59093717) (lf 6625950753114124) (lf 59093717) (lf 59093717)) (lf 215327)) (node (node (lf 15481371) (lf 15416273426460) (lf 15481371) (lf 15481371)) (node (lf 25145726619) (lf 15421642156084) (lf 25145726619) (lf 25145726619)) (node (lf 120515) (lf 14315164835860) (lf 120515) (lf 120515)) (lf 213327)) (node (node (lf 31052357287) (lf 7893140329486366) (lf 31052357287) (lf 31052357287)) (node (lf 14595424355460) (lf 8741144315871304) (lf 14595424355460) (lf 14595424355460)) (node (lf 62772939) (lf 32791128112) (lf 62772939) (lf 62772939)) (lf 26212329496))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd895e08f816e04a9956144998218b997679d8d1e324449f7d0849e7d1c51a1825f3f3898d7a3e48c15182c462324449f7d0860a11899a211199422da9f3e127997610699563a69ef617b8e3e3608e2a0fb80167d199a62c38f797d1c41a7cf9f426559ef638e8d7a182996a14b99823a58e4a7bf87361735f43182849e65d9f4202480a20ee809a640862e18f99827d199ad7a7de9e2289f4b34d99a57d1cd367aad99a63c99a62289ea97d0c60a11899a211199422da9f3e1279976106996a0f48ae22c28b4e2d68b56669999a66b87d232786326608f7a655909a04e84b61b99992175865e7cbce520fa9f173628e2d426d09a07b4f7b7cb8bee3918ada3658f79182d96a12f860a7c59955182c4be11899a211199422da9f3e1279976106996a7d0860a66a9f460f48ae22c28b4e2d68b5612d99a666699ae13e8bea1f48c9e6608ada1b98f6e6648d821978e2a0fa5f47127997665a809202698f264084fe13d863e6699982304cd3666b460b7d084be11199427cf849e65d841a30084b216985a263f999202d865e0f98e2638a8d7a3608ec23df8d7e3988f6e18283d20148092028809a63c999a64081261f4820a008460b11899a211199422da849e65d841a2c28b4e2d68b56669999a66b87d23278ba22b6860a32f8c1200287f57d0c4be65a802a04e83d263c8b4e13f99a57cfc8ea1119e617cecc1a7cdc8a2330de5a66648eb153996a1118462650856a15999aa63f8c02051874b12c851a32440c71f680c623a8b82209449f1d29902026849e0f48ae63309de97ccc4ce13e9ea37a89955330c2163305f2f2fb84857bec672664449f1d29902106849e65584461188e9a6509e62668865a7bd8b6a77a8e3a3298d7a66b8f7e2c48ba234299160b686ad7bdc4be7bd99691a3d95665a9e62155868e6644e9b65584be1069efa65a449f1d29902085809a1278cc2185449f144998212f8216026841a65a86f612799921ef8e9a2c0804e02a8446118994266885622da9f2b0fb9f271749f1f3898fd63924e9b085809a77a8cc31a582511d2c41a65a8cc26559f1e12f8512145998263c831e19299ae11199427c986f666485621ef85d23938d823a687497c9cca6660996a186867266487be4d75f1f7c78ae22b98b5666b864a66086ee188804212d5f1f0f4802a00b9f1e7c8c6222be84b57c7c3d27c6809263c996a1bd86ee66499820c787be4bb5f1b02498f200a996a13d84fe66099a67c1c6ee7b54cc365a9f063309f1713284ce63c99a67c4c0927bccb4e0f44cc37bc865a7c1846266884721119e62106996a3308b4e6698bee1219eef38e8fb735e8e4a1754cc37c399ae2c4996a0f4802e02480a218798f26668c967bb896238e8d7a3ed8d0e3305f0f2d58ca60f4802e1875f0711c841a12f84461189e626689f066698bee2c384867c2ce3a35e8f927885f0712f996a14b853266098f27bb9f0338e8d7a39287ca1745eff1f287497bcc472106996a7bc84be7bec446118994279899a22da83ea38a8d8238f9ef77bb848663c8bee14c99a57bcc472106996a11184626509e626688b6a0fa8e2a3608e3e7bb98f202483d22d399a62fb84ce1215eef04a84ca1205eeb38a9ee73f68e3d7b8c20a17e47430c7812a13787421209ed23a55edf1f580a22d688017b6c7d60288b5a2015ed72fe84b5373cd923735ed33f58e397b3c3ea17f9ecb38a8fda3985ec700d84b17b0de8a1234dbb36e9ebf3f18ec97aecca61885eb70288b5a0f25eb33e69eaf3f18e157aad57e18d992e0f483c665a846211190966685ea7301815212d5ea31bb99817a6cb56329862200b83d1426c1462e583d22b88b4e12c85a632150977a699422e5842e55f8b6a1539096426802e0148092028809a63c81ee66699022c59e9e65585a63235e9f04a8db235e8e2638e83ea120865a17a86be185997536ccdb23b0816e08f87f57a6d9425579e627a5c56615a98fe66a9e930519e8f30084b17a2cc1a38e8fd63e45e872a189fe2aa5e830e380b615f83ed79fcfe237d5e7b2d28d4179dcca63375e7364b9982190990179bc0b22da83ed79ac15229942bf26682bd799cfb23b85e63650996a1549955797ca0e24e8aa9215c42e1079931213c85621389cd21cc30a013481b206881e105486721c89aa2195e5b1f589762d48809795cbfe2995e533d48baf3f78f1d2eacbae2ae8ba9793cf223f48ded792ca760c98aa2791cdea3f78f51790c7361f348ab21e88a978fc81623e5e3b3408d6a169870978dcc0212e5e332a689fa09b834a0b09e2f37d8fe237446db0bf872a1b65e2b3018a65789c6f205384b5788cbee3055e1f16c8415786de1a4da871e4bf5e1b1c8873a5704c372a682fa77f4c273098c362c15e170c38361784c762783c5ea19a5e0b27089ae046c11a21a5e0717a871a1945e034368b0577fc77277d5dfb0bc810e1aa5df70a1834104fc13604f8a6577ccae277bc09a0f445870e385861b1848577ac2161875de70e183a5) (ReplayFast.packedGroup 6 0x66b84fe13384fa63c9956660813a12c84b615386be7cc86e665d99920e48c9e11199422da865e7b3424312f996a090998213d8c99090c4be09080520f4424312f996a09099a613f8c99090c4be0908c9b63c889f02483d11d3cd3e04f448f25789627aa99990efc7d22ca89621fd424312f9dee6408c1212f996a13299562fe83d265a84ca65584be05b802a0289f1a12d999a65d86be1f48b2a2588392327820a1818e5e35e8dc63b0824205987f5080c20212f83c6080996a2d399a613f84fa63c8f6e66042030ef998212399ae7ae802e014809263c80a2666809a0809901081cfd639742032588b2a0c7816e65a983e60d82021d4874e1ef86be6648206373820a65d824719c8615081cc96327997619c861d080c9622ca87d23a78d8a3728eca3ee824209187f21fd8cc6080820627d889e2238c9a2928f460b08d9b3668de1373ccc60908dce3f05f372d383cd7c2cbea2d78c162b68f923f58f697aec3ce2d39eb97b0c5ae6645ebb12383be3515eab1f588097a7c0ce2735e8b3eb8fbd425cc16174868f36c8f950efc48e66b816e7d0999a2ca868e2d399a63db98f2228957e14499560ef849d3dbc09214a83c1127cbee0e3812a228849d1a3c48e66b9f426668b2a1f483c60f3851214a852e014809a65583be63c99a6640838e04a8bee228896212287f638e8fd63b0448f2d5848e1a3998214483c536fc0c21034db33f68e4d364c54e65a856a15999aa63f88eb0519e351a3c48e17d85162d5851a0f398f2669816e028809a6669902228831e4cc45f72d583c5123cb560f18b5612385f615180920f345f7655848e6698bee0ef838e14a9f4263c999a04a88a22c8849f7a28489123d9562d5852e660848e1af86ca65d9eba00b83cd0efd95665a9e6215683be03098fd123c53263c852e66099560e38b5605b996a0f3802602699020ef87ca1d043bf655996a1539e62157840e2e199a905bcd9212386be17d88ea12f83be0f3802e12799ae05b9eba146852e65d99561b29981127c5f60ef83ce026990202498f2014802e23a84be7d0999a1f48d9212386be2ca863e19299766608616144852e1a399566698dbe04a88a21229ed236c43bf23a84be17d8d921238b4e12799560ef98f214a99821b29f3665d43bf23a84be17d8b4e12799566698b5666b8dbe0ef8b0a2b79f4266687d2364806e04a88a23068f923e68d7a3628e3a3b2848a1fd854e798895e258840e640803a09848eb17d996a0f183c22d380926699ec242545f723a841a364848e1af996a111846265099a22da85f62d583d200b805202480a20269eba63c999a64099761f48b1618b99823db995679884ca7a74f6f364848e1af8b560f4802e7ae9976026990202498f2028802a65a84b62fe99a613f9ea917dc46266888ea364848e66b85f665d9f0a6609f3619299567d3990117dc4626688b1211199422da88ea1068d9212385f617a863e640809a0f48b4e2d699a666687d27d399567988bee0fa8ada38a8fda3db5f4f77c809a364848e1af84b67cbc13a4265f0b23a8d9212386be1d648eb364848e12f88ea6559f2e65d84461189e626689f36660852a14b98f2669812a2fb8b0e7c284897cdc6be1b1999219c861a1858ca608599ae19299017cbc8ea65584be364848e17a86ca660852a14b98f2669812a2fb9eeb655841a11184626509e626688b6a0fa9eea12248eb0ec84be1068d92123851a1448516669998263c9f2e65d862e23a863217a990266b84461189f3665099a22da83ea2c38e363078d973658fa17cbcd92123871a10686be65a9f4e085990219299ae3298446118861a65099a219686727cb5f4f364848e1c6841a1af996a185865a111846219c99426689f2f6648b6a1589f2e1745eff3f58e25364c38a65084460e39956364849e2d3851a0f14d930e499760e3995612f9f1a0f0449f05b909636499ad123d96a127848e12f83c60f08b4e02499a67b0c4fe63c448f127996a1238b4e0f183ce14b8532146802e026998263c9956640864a18b831e66b9976329861e1a39ef638e8d7a3a59efd123c49e7d0999a1f499a605b99ae2c78dbe4258d926559ec20f38052024809a63c990204a88a236c9ed21235ec3127816e66b9096364995636f99a62c79f426668ae67b098f214a998218c864a65d99027889dea3e4868e35e8e3a7bd5ec304a88a27b05f430288b5a0f3509705b99ae669996a7ad83c60f0999a2b78b42009809202699a263c990222881ee18f9096321997619d9e1d36fc16e66b99a62f98bea2fb99aa6558d920f0802a02484b216981ed364d9a665a8512145998263c86321929976640809a08583ce2b98b422d69dea18899a2666867619c84922289942364999105bd9a665a8b560f183ce00b80320148092028809a63c999a64088a205b8be62fa8bee66a9956144998218b99763299eba1878b061bd849219d8b7266499426688d9310b8562537416f6698b2222887d22d58c1a3e68f9e3628d923b28dbe)) (q (ReplayFast.packedGroup 6 0x12f84ee13a84c263c9982655813a1bb85a612a448f650996a004992e12386161878ca666b8d8a004992e2cb86be0e1875265586f61bb999266087be19187460e8475338e8e2612184822b2800e0fb448f38e996a00b8216640875234f861a2b98c9632999ae004992e01c83861938b2e0ea8e1a3eb8fbe1238cc536dc01264b84be13084b66554d3f004992e34f8d8b13a84c27a84d3f1af801264b990201c838612199561bd86ee664998279c87be0e78be73848fda39385d11d4c01264b8216640807238e8e26650996a0e18abe2b283ea0fb800e02d98fe1d486be2b599561bd86ee664998279c84ea1ef83aa1d1ce163f18e9e1d14ad70e184c212047532af8be6004992e085990201c804265a83861868caa32999ae19383aa3858fc63a78ad66698d3e11b94d653b87526558bf266a85b6664876253c4ad72f98bee2b58d8312e995534fc01264b864e2f98d3e12e99562fc8c6e66a4d3f004992e01c83862af83aa3858fc63a78be61d499562fc99aa16d8d5d1d4c59e12d852666484be14898f2660831e1ef87512b5cbee2fa995616999a91d0c01264b83861968676650841e0fa431300e8615090c67a086861d080c976098416f666801264b863618e990266b80670279e59004c2021118011007c48a0078ad9006cfc63e140170c58312013401365a8202106824200499566509e6211899a22da80163ed8d91005c012798824205b996a005954a36d99921f19575005c0126558bf266a8bee6698ad6006994208084626688b6a798838e106852e14c998263c812a34f801666485b663f80b67a08e2a3988d8207f821635f8065005c2020ec801a65084626688b6a005801279899560e3841a05b996a1b187be7bd8e9a1d08e3e1969902360821677a8e2a2c083ee02a804d34fd9820049e6205b996a1f2961d006d976080841a0049e620068d3e38e401b650820211899a22da80127989956090841a05b8d8a00686be1b2875a6604db700499562fb8bf266999aa2d38db5006c38e12184822b4800e00683ee7b28605362c012655838e7bd8d8a1b2812a660852a63c4db70f485b602481ed364c38e3898e3a0fb800e12241233f68db5019c0220199901005c1223649976005804200a80127989942655838e080841a11899a20f48b6a2b983ea196861d048c016048802a0049e62655838e0908dc5364c016048802a0049e62655838e0908d92371ce2a3608e3e1228bee7bc99a5364c1223738d920049e6265099560e38242080841a0fa9e8219798fe66485b666a8bf21228e3e3608faa30f401765082023718012798812200599763628e3e3608faa38a8d9265099560e3820210683ea7a0865e63f999216d99aa2fc8c3d362c012655838e0909ef612286ca2fb998214b99a5050ce427c59e81005cdce372998208083b63648122011804200a80127989942655838e090841a60e8e620fa83ee7a0865a00598fe185861e05281421af870a3258ca6299848216d99ae39099aa3628bf23dc8ada2ca999a2a38809398c012655838e38a8d8238f8e61373d9423718201372c20204880420049e62655838e090852e6698bee1228e3e3608e2a372865a7ba4dcb14b99a6080801279899426558242106861618786be3258ca666b8b1e371838e0fb80163de4d9304880420049e6265099560e38242080816e36490aa11899a22da8dca373998214b99a62fb8b0e1229eea390865a362861e3dc8c962b64dcf3728d92010801279899560e38dce398def61af86c67be8615373c2020049e62090841a7c09969372cd920049e62655816e65d8dca66086ca58683161c34dcb080846214b8c91371cb6a11899a1364c0127988d9135dcd760084d93090816e55245fb15c85d1004c242080841a65a84461189942668838a2da80121af8d9217e8c0237185126608dca12e85a2169999263f87be02d9f29372cdc6145814607b4dc717e8c0200486be080846266884b600a9f2d35ecd7e00845fb080846200486be17e8c862d38bfa0f4874b00a84b517ec51a37140130808462323801265d820211899a211199422da838a090841a05b996a1d298fe02d85660fb8e2635e8e9617e85a26648dca55c86ee66087be1d145fb17e8dcb14581ed1d2cc02080846205185a61d24dc7080846232145fb090816e65a9e96552401308084466508012197999211885fa371809204e83d22b88b4e12c85a23214dc763c99a2090816e426957202686e664099820c792e117edf460804013371820211899a211199422da838a090841a05b85fe7b885fa2b08ad2327990200499ae02683f22d583d2389851a1458d7a66998f23e49f39371c202106844665084626688b6a3988d8238a8c9a3978d7a3e48f7e090996a371856615a98fe66a814630084b2146851666998f22c38ba620a8c1e2289ede6664dc7080841a3978d3f35e8e4a09085d665a4c9b0e2854e0fa83ee19780b6664859e63f4243080841a05b996a12f82422b88b422d38b5666899a6) (ReplayFast.packedGroup 6 0x19786c266086ce65586be153838606080b617083e63008e2638a8fd63f68e0e35f816e0e785f20e698f201a81260e98ac6008439b04e851e12d416f004992e13b8db604e98f1019cac22ae838638b8e660fa839a17f4007004992e00199563068065001c006004992e164996a1079941019c006004992e0e180663f18e4265a841e65085ae16a87f5019c0663998e16001841a004992e0e1996a107843a65099a216b85aa66a98fe1d38e463a98fa234f801e65d801264b838660e816e66b863a32783ae002807201a860664098f21b2998214d85d105bc68205b40673998006106801e65d801264b83862b08b2e2c6839a66b99a201999020828602196816f34786a9019c01264b8b2e66b8b320199999001c01e65d801264b8386001994216485ae16a996a65599aa63f84c21d38e423f18e1605b400f0079976004992e0e7863a66b8636640838616d4007153801e65d801264b83860e8995616099a62c98bee136856e18d863a64099ae1d485ea2f98fc6390848a001800e0e9848e0f94be70e18e1638b83a600083e51d4c01264b84da2c983861d48fd638385b70e9805201e8cc1160c5b6160998116dc3a2655801e65d801264b862a134856d160c01e65d801264b8c9a2f9856f0e89956004992e0e7856e38398fe3f585b616099a9326c3a2655801264b8c1b13099692f9c63a30443a30079976004992e168996a66a8b6e3268e263f58e0e0e884ee13a84f263c998266986e625d43a30079976004992e05bc3860e7863a18a99ae6608d366698b260e9807a05b439f004992e0e1839e0e8805201e80722cb999a6409e5a66b49772fe813a14984b525ccdb2384481f0538a65202cb863009ec610545832fc85811fdd9aa63f874f2fc858a04b848915bc0b615f83861d383ee2ae8aca0e8856e1b1474f0e18e2638a8fd63f68e0e38f83a22af86c51d0c9ae35646c704b857e12245831608b6e36446b32b28c19189c7d222887f5174c08e1d3817d161c13e05f456f7b48e0d148cf4a3b3448f7bf8e0d120d4f253b87224b043130238251090c4be1d6421f207804d080c7d225887f1007d96a004992e007841e650841a19d843a6688b7e10480ca033803a60e861e2b98caa2738d261ac8a1e2f8401f65a801264b8386123867608786be148854e1749956130831215b82021049982115824266884822c08c961848ca666b85863838fd638e8f6a2b5801e04b99aa16c98fd161c01264b838660e83a20e9864e014807a01a9902013999a63c813e25c8261120c01264b84c2153838677a858664099aa01c85b20e998fe383812e3f58e3a120456f004992e2bc8b862df99aa6688b1a16143131af983a009803a03380ca030856e63f8caa32989ce0c499ad174d96a123821e148854e004992e16486ee25d9991148c6be19d801264b852215b840610584562e199a266a8b1a16199561bb86f6660999213a85722024587004992e0e184c21578bf21218e423f18e160e9807277a990115bc67600e861d148c6be19d983a2bc8afa1848caa329841666b802600d80ce03280c227398fe0c4995612c86ee1bd84be660999215b88090c4c01264b8b2e0e1855a130812e1208e423f18e160e8864e64082e2094421f123867608785222bc8312105452319d8619087c48e19d85220c4821d148c48e19d8af2186421f65a848e19d8626004992e0e1841211599a22c6852265584c218686163258ca6087821a08599ae6408072193839e3838e123f58fda38e8f6a393801e66a85ae16c99920db98fe04b8ad6174876a1d89421007cbf22d7801d080c01264b84c219d82023838fd638e86c604b98fe78785aa66a99922fc8585148d96a123874219d8626004992e1668592664852225dd98213a8809148c61a2be84b61488c85202c2021ef8be51d0c67601086151b1c01264b84ea0e1848a2b58bf21b19ec266a4627153874200d80421058af218947431538742105803a030862663f8afa1568d811d0c54e2bb8b8612e99aa1579955123d96a650848e1538566798856a15898fe66a99920518c021bd84b9123d94265a801264b838660e848e3f58e0e08099821d082420e98052000800601e807201a999a64098f21f5821609482620b882ca25c880a2b98caa04f89ce013881e200480b085801264b838677a862219686be1bb83e66558e2a7b98481090c01264b8b2e09099ad1d0c01264b84be13b84c213c98f265599a604e9f05090c01264b8b267d24203004992e0e1871613a874266b82426698b260e883a679c805201e82160809999090cca6090801264b838660e8b46202839e0e99e722cc8b1a77a999a668867e1f5809e25d884e201480b2d1801264b805201e807266699021f5897620247430e18b2e19183a1123d94265a87421234d3f66999aa1d1cbea305474338e8e26004992e0e1865a1d086720f98aba2b28b6e664800200380b666a98fe1d183a61228e126558fda30085a60518e4e12e86ee66087be1744747004992e))) (q (q (ReplayFast.packedGroup 6 0x35b940233b8d5a313840a6ec54c736094bf35b940152bd04e35b940233b8a223568d7e52b4e5f1e98d8239785821ad54bb3168d61397cd0260f8e5d160c7a61604983335898152dcc022fe8c8952cc1a60db4fa72788fa552bcd4652acc6e34a45830dc85814f1c0c210152bb0ae91c308b95753ebc92278f4f0778b83412afd2ba52e94ae3eb99924f194b252d876a2a28d023568d5e1eb94aa30e82fa2a68abe1c594ae3ee8c5652f94c620481920d18df63808fe23ec8de63c18faa23489fe2858a2a53291c2666c2320ca59933eb8e3b3408e392afd2ba66691c23eb8d0252b999235789fe1ec94ca2af93c5666d4ae28599933eb8d0252b8a8a2a98d5a31c8d4d650c09607b58ff38982b960fc79a0c3983a1c29e3a7a4583b0a998370c3836d586c2fe1ca822e0ca54ef092804d535ccce2c154d308f8a7e32f8789533ca7e08c826e2b154c308f896d52ccb8e3eb4abf09b82fa2af94d227e8a7e08c82ba2b18e673758cb23f78dea399832952bd4ba2af94d235b94cd42acbae3f2509b04180fa0134e8f3f78e8d41cc94a1f989653f9cfe239e4fc32858aad319cc663ef4f333f88f322684fbf33e8cfe2c14fbb24d8a0e2a94ebb3af8eb93edcfb23c14faf3eb8abe53494ba35b94ce28586b53ebcabe53494ba35b94ce3eaca8a3a54fa708c82b93e8cce67834f972508ab11b6c5ea1b64f871e99e153dfc95629948fb24c88f93decc223504f732d083c5260ca8e2604e0b3af8e093d1cdfe19a8edb3f48e813b3c2ba3b2cf563a8cfd23764e9f2a28e9b2848e972508aa5399c71636d4e6331588ed2afcabe52e4cc32a483022a88f4e3f8826e1e08cc134fcd3e37d4caf2558cad397c7a635a4e5706a88f138fc94e2604dcb0a18ad536cceb61818345364c0d60b0497b25389792afce5641c8d9233b8dca34a92ba38f93c636c8abe5328d5e2538d5a2dc8cee3108c5a2ef8b061ee867232b4e573648cee3728d2a4ae8e3e4f18d5e0be8a9a1e687a235694b252a8c3a77f8e023ec8f062f48c5652f94c62048192234887a5304db31c58db12afcabe29f82fa173832a52c8dea1a78fde4708dd6390c26e27882b938fd2ba38f91c21a7837252b873639094ca08f8b8a52c94ae52d875a17a9af67008e470858615390d2ba3648cee3728e3e47094ae1cd869e52c83720a48d2a41c894e35789ce1e98d5a2de94b61d685ea70086162f48c5600e882538fccee0ab8d5e1ec86a538ec7b23574e2f0bf87220ca4dcb2748a222818a122868dc9389c5fe37545c30be826e1708341385de2e0ae4dcf09b8ad5372d4ce53294be4708a9229b894a4ae94c208c89121f9896a794856d371c7b6359cc5a3594db72a28d4936ccd5a31b8d451b3cbbe1b34d7f33b8d7d364ccee41c8d7f3328cd235f4d8b08c878b2528789360ccee3574d7f3568d733108c4e2c14d3f3f88f4d330cdf60d0430b0c281960d74ac7278894a2b14c9b3d78c3f3d88eb5306c94a278826e08d82ba3748dd63f88fde37d8f1e0d08a3225b4c132fe84b12f9c7960a99e150ffc3fe1a44b8f1e680092e2c7a61604ad72a6876a0c083412b4cf1e3f78ed92b3cfd23c84ac725b82ba2b0cf1e3f78dd52afc23e52b47f73c78fde37e478f28485f11e2c96e1d4cf223f48dee0ca474f2dc8d591b3ccee2ec8b063108d591b2ccca3348b05181cf6238145ff3f78de917cca8a2ab45d337d8fe23aa45cf0be8c36170c32a16dcdf63f88de5160c292785456f27b8aa10e9c07a0e9453727e82c1121c13a0fac59a7a3416f03a8e263f58d9d003cb8e2e289cd002cd0235740070079976004992e0e1996a003800a12f84c213c84ee13a995666998f2660813a019990201c8636082800605b83aa3838fd639786063278c1105bd96a004992e00284f266984ea6608b2e304400765a801264b800a13c99a610e99a231b80063584067023817d002d96a00199921f1800e65a8006664854e0079976004992e0e1800a63f806665085b216599aa6558bf21218e3e3f68e4e1764067197841e1738e523f180662f9400b65a8006664854e0079976004992e0e1800a650865e10780b61739f1e0f9400b0038006664854e0079976004992e0028636640816e3928e563f58fae3a88fe61e2878e196833a64582da1ab83823428a9e35c400b003996a153801e65d801264b800a66a859a655812e2b58e3e3f68e4e05b400b0e185da3948e4a3f18fd63858e663e983ea0eb800a1818ad22b38c3d0facaba2af8c3d05bd96a15385d9003c006664801e65d86ce655800e165816e07b43a31768e4e3f68f96305439f3848fda39385d50e6ce163f18f9a305416f001999200799761b399561af8976003859a322400f001999200799761b399561b099821af996a153801264b8386650865e107816e63f85a666a8b6e0fa8e263f58e0e0e698f225d99a62c984f2003439b004992e107801e65d838613b806a0e783a618e8b267d299ad05bd96a004992e650841e00799760019992) (ReplayFast.packedGroup 6 0x3cf9401223c72238e8eb62238eae3f78dea586958d582cabe15b8aae0b1960a2128faa57b95c24ff91ea27d80de09b82c278b8ad5582caae3e553e347a956a569876633999a139eca8a3c14aaf15b82c62af8aae39e93e237295c278682fe3d8cdca57093fe1da90a23c88f614f8ca9235b90a6571940252b82fe1c88f3f1da90a63cf8c5a3d8cd5a33e8cfe24f8c8e3228bc23d7cc222c14f3f3cf956e37dcdf61728fe23aa87cd39ec2c615b8abe3f08e3a3ad8f5e5709e1a58595a655a876233983da5328eaa3f88e7a19985ea5624f5f0b1856e2ab8eb638e8abe29d8d6e57195aa55b87225328eae3f78dea38b82263a0c2920dc81120bc4dcb2a28fb92abcaae2af82c615b884a5709e1a0bf8ee24ff876a3c88d5a3388d025698dca0a18dfe3f48e8278495893c8ca9a3168c5655a96061728db30648db13bec90657f4eb71ed94b9212c84a35b95f1212cd6e21282fe1c893e23408a9256a87623ad940277d8df63f88f4e23e8f213add60a35887b63be8eb63d88f5e3b58f21582cc5a3158efa3268f214f8ca923578d5a1d78c5a3158f223d38f5e3f88f6237d8eb63be8e3a35b8f3f500956e58281920d14f232798a762a48d6e2a8890e5824efb35b888f55b94ca56a484b35b95c515bc84a15b8e9e576456f2af82c62129e624758a762a495ae0bf8cee3568c3a31595d23c88a0628695d6572890e204856e2238f4e28f8fe23be88c13c8ccee3568c5a36089ee56b8f227b387b9223c23225289ee29d8a9215b9e4a3d38f523f88fde3cf8f1e292896a22395cd3c8ccf627b8a7655d961a08b8dea37b8fde3f48dd63c882b24f880de34a8bd25725e6321290920b191cf2888cee35f8d5a34a8c6e1d68d45376c3720a481a607d835e03e81060c18871212cabe0b195de4738dda576884a4fa8f9738e86b53c1c37a3e54ddb47589fa56b82fe4249ece4fa9e623768dd25728fe252b8df63c195d17b3ca7638e959209d92ba3758fde37a99935869575473cee257782c64739e1657651cf56b82fe29d89ea47354af31588162488d5a23b887e3ef8bc232351cf4fa8a9a23e95d23c18df63f88f4e52b8aa13c1ca9a79c95923408d5e1d787ae0d1819255548fb3158d5a35889c234087ba06b88f9395c8162498e553b8ce3a1aa4ed731581aa35689c223e4e9b52f8ed5264c94a25a42c74738a8a3a68abe2649ece0b191ce2a28fba3a589ae27489fe3c19f023b89992472957a7ba8d5a0378c5678c819256059930be8a9a7908eaa3ab8fe23f78df63c78342664826e4794f071729eea3c19f031d78d5d7bec26e08b8a7e7bdccbe2b14f073c18ee17bade8e5524f070be9eea2e38f057bac2fa2a69dfe0a18ce637d8dfe3f88fd23748f1a3a0999219b91e610a85353b8d58e1cd8ee1413c2322b14ee32a691ee584822e29f85c1377c5fe3ab4db336c87cd212d1d609b82fa2a689fa7988dd23778fe23ec8df63b883421d791d627e904e2a2884a26b8d5d212d1d62a9890224e892e57295d20378812212478f0df878d7b3d1ce785ca162abca8a2ab599329f9e15260ca0626051cf2e399921a94f072a6959647380de09b8f060b059930b1899278f9ece5628a2266487367ba869e5695eeb1738a8257f478b29f87897b3de3e0b189922af869e7b35ee308f87897b3ca227b39eea4219ee17bad08635f5ecf29d82fa2a687367b39eea77f85ce37d822608f8fe22608eaa7a394ca5595eeb4229ee333b8d823569ed334a99ae31b86e23515ecf29d8cd61cd9ece173823e427d09e35f5ecf4228d7d7b2c23e0ca5ec72a69df61d78d814f8ccd64f8894a57549930b1909278f82fa2a68abe3608b8e1d787a256495560a19df60f68df637f8fe23f48dd23a0866e198899217992ba4759ec328899ad7aecdfe3b6866d363c0223d28d8d7a8c26e0ae5e97044893e07d5e9305681ed7a3c7a252e5e832e3959279cca9a78e9df6555875e52e5e6309b92b9796c11228782f20a686a9376c9ea29d82fa2a6826e4ae8dd23768fe23f48df63d5834215b875e24395d23158d6178fcb8e1aa5e3b2a6878677d5e17252823e32f896d783c8163984e5f287811207e81f604c817e025808e21889c60bc42c73978a8a3a68e5e0b194022a29c0246a9e0e2af4f2b3d88f29783c9fa2a28fba25093ee2a980de27f93fa2528a7e08c82b23758fde3c7896e32f93dd700ca162abc37e2ab42c70b194c70de878d52fcfe23be42c73f086b90acc2c626582b1413ca8a2e78fba5724fc32a283763f04e5f53193fe52f8d82397879a1a94e5f53193fe52f8d8239786e253193fe52f8a2241399af33b8d7e66acd2a32b86cd52fd4be4fa59a71e98d81668c2760f694ca19b8fe63aa5993089823e5838983253898160fc94a277823e32f8a7e25b54cb172876e1f354c71e9800a1e98d821aa4cf333c8bb234a54c32738d2a2f4882552bc90a57353e332c8cd653095d5397ce5e4fa93fe52b83822e393ea53193e24fa8abe1e893da17283da)) (q (ReplayFast.packedGroup 6 0x47591c24bb4f1f3c795d9664c29e08852bb7ab9de50afc2be25092b965dca8208c99a156bcd8e3cd42bf66492ee65d82be5779e0e0de93ea475826e27e82c23758bae15b8a7e08c899256b811657287e6573599357691d64bb8ac23d58ea265d91c20ac59774bb92ba0de93ea7838fa7475826e0358a7e08c8fa656bc2fa3748dd679f85fe65d52bb78c95d62a3894e47592ee5768ac23d485fe3d394be29d83824ae899a09d9592798999256b5e630c39556299818206a887623195d14aed1d64bb95da2b08f563a882be57789fa4ae5e4b2cf880178cd1d64bb95da2b08f522eb82be5779e1b60f9575783d5d677fca8627f8aa577dd60a29c95cd64bc0a23f7cb5a0f44fd33158d593f1cf623564f7721e88c12b0ca7658242bf4bb91d60af8f763c795da0de893a4fa95ca27d82fa15b869a2b095923749e7e7b14f1f4bb8f764758a7627b960a3d58ea22b0c56e475869a3c742bf47582be57689ee2b042bf3f182bd2b0d1d615b8fde2b04ecf02788012b0d2ee0af91d62b0960a3b38f7747091d52b0ca0629d8f7657642bf4bb91d657589e229f823277d82be573992e2a895da0de893a4fa95ca09b88471f982b62b089910afddf64bb91d6575823229f89e215b95ce3f4811657287e62648f263cb9e6636682be2115df74bb91d6575823229f89e203595ce3f4992e2a895da0de893a4fa95ca09b99a31f989923cb8d9a3e9592f47595d615b8f563a8869a64b4fd34bb91d608c8a7e278856e3f489923c68f2e2eb9e7e37c8f522a895da0de93ea0be826e65dc33e0c981827a44fd31f887e63f495c964bd5923f8c2763e94fdf09d869a5644fdb29f960a3d58fd73a88fa53f4cbde2194fcf2cf87f93f1ca063dd456f15b92ed3ecc082022897d3e3c8162184f772a18aa53dac8a62308eeb52f8ee923eced623e4f4b29f9ee1170ca9a1704d8b29f8d893d0ca927924cc327b8cc1306ca9a306449f139849d248c92278343a72cc83a51b1c38a1b146272c88625215c42a2154ebf10c9e6d0d1ca9a0d143e70e283e5180c39218043ef0e283ed122c38e12247ef1f487ed1fcc7d21fc43af0e183ad231ca96231496f252896d259c94a259434f2a6834d0cfca9a0cf434b2a68349234ca9623448cf2a588cd230ca9623048cb2a588c90eac3860ea4e773af8e75008cfc60084da73f18da535ecfda35e4ec73f68ec5384cfda3844ef73ec8ef5361cfd23614f3b3f48fcd39bcfd239b4a4b3f78a493bbcfde3bb4e6b3f78e693a2cfe23a24ea73a98f8d3c5cea63c54ed33a98ed13c4cf4a3c44dab3d28da92b6cfd62b64d773f58d752b6cf6a2b64f373dd8ad9292cf4229249a33ce89a1361cf3626840233618021620cb6a0fcc38a0fc583b0a183432a68341582c9ee2a8ca922a855b71bd84ae2be84aa010862156cca9a77f4e832878e810efc0760ef55672d59e751fec7d61fe48071f58805088c95a088498b253898925fc94e25f49872538985222c7de22247ff1f587fd200c7d620048271f68825004c01264b401f0079975555c79660e53e333e8cad474c28e0bc4f1f3c782b9473c816249886d42aca1a423cbd234a4f970c2804d1d3ccfe1d34f633368cce35c4f5f08d9ef53cfcc223ef4f232dd8be1371ccee3714f1f09d95913b9cf1e3f78dd60ac4e072b4884137ad0aa3444197065819e0134de33e193e9359c37224f81124fa886e0be9df678e89c21d78d665554aaf2a6826e0d0484b29f823238b42c72af82c615b8e06274884a2888a062868a1237a89ae3568c563168d821d78a7637882fe1c88f2238e8ee656c80de2ab956658093fa2438cc13c8c84a3818edf28886a53a6cfd23b7496b252823238b9e4e25a4deb57b95c25838dea47a4e072af856e2128d821d78cee35682c63d78e063a682fe1c88f3e38e8faa3c893fd3d7c56e2a7884a33b8d820b18e063a687223cf8e3a0e0875a620868619c89ce1f699ad3cfc2c6212856e38186a53a6cd8242399ae19c86a5381ccee3568c5a3608e061c8875a3a68f3e1a787b93cfc29227383726204e9b1f691cd381d08e4734c3f30a8f5d223ce0630f87cd212c56e0b18abe22389ae3578d5a1d78c5a2128a0e2878a023a695c278696160bf93e238e8f613a6ca7635b91ee571961255b872208c85ca38b8ddf37787cd212cabe0b1856e22389ae3568c563168d5e1d789d22128e9a3cf89fe37882fe1c88f963b995b20378aae474961156cd5ea57993ee29f82322a585c1474caae4fe9566580819278c4ee747191e246a85ca36cca9636c4de331591d256c95be56e80de08c881256d82b224187e637888463af8ee53cfcc5a3cf9e1a58582fe4f88f2238e93fd3a6c9ae3568c5630e89d22858a0a57b961658396062e78a9620495fe241887a1f988c23a6884137ccebe37c4f3f5718d6e5704deb0378aaf29f82320ac8e2638b488f15b82c62af8aae5828dca22395c278696160bf8f6238e8eb64f8488f2a48a7635b90a647b95c60bf872222394ae) (ReplayFast.packedGroup 6 0x985c3b7489cfe13c9c3980fc13e800817d534c9de5344deb32f8de980ecb4e0f15e1f023826139fce7e3a386d10cdcb8678743230c88a320cd60372a38c2a3368d4180cc25225f602f232a02b28a8aa1809ccda2d28979808ca36361601f02680a225f5fff3d89ffe322601b3578d623108fbd22cc8b23d4601325ea01238f60171868caa35760130278251801c93e801600f0038415802cd4e7ff8d49801cbda21b54b752d84b16efc5666ef6003023809625f41970d881957ffcf3e3f15ffb772883a76f419706582a10d9ca8e25f42a30d8836a0d982a221c419b06681a20135ff704280fe0135f6f0249f6d319cd5e3198d617fcd92e11b5fef2b986197facba63a98e213bcc7e62048a6e3bc5fa30c383652becafa33759930459fa10d8c3060a783612a4ca921fb4e870c19991181c77e0a19fae0c08e86181834d0c9c9d629d8dfa79f85fe2eb8f4e0c989922258aa139cccbe60f823e1ca85ea39c5fe713b850a6d65fe32e99fdf03a9fdb36a8f894aec5e22c992ba3945fd708b8a7663fd8fe5865fd321e88c97f3cc3235347037eb9fb27b1449312487016e8c2a26e84f1f2508f1d7f2c23227882fa3855fc706983697f0cc5a3204ef322a8e063bc9fbf3a68d0e2104deb2778dea25b504f29f82764135fbb30c8d457ebc2867eb5fb72228a657ecc6063a15f4f0649f4e0d35faf1df8fa17eac77e385c28638598397e9c96e39cce721945fa32f6893e2195f9f30c85497e4df927e89f9e74085026875fa313084ee13a9a257e7c4d21359a417e4df9271499f61379c357e4df9267c84f670f5f9b13084f213a9d317e5c4d21369d697e4c4ca13199fd7e3c20e0aa5f8b0269f872d583d17dec9ea7de5f8330c853d7dfc26e3858aad7dec9de27e92812decb7a2dd89cd7ddd28627b98217dccb5633748b33bb88b17d5cb3a7d55f6f2d385320f45f6b09d82b97d9c7e62644f2b00a84b1149c5263044e733ca8e717b9dee63935f6308b82b97d7c5fe0cb426734f9e75096c26600b82597d6cf5a233485f2868bd22174ef72768ef57d5cb363515f5306e88fd7d3ddf62335f4b08d82b97d1c13a12c5f3b1f78a657ccc1920cf5e833298705579cc565795e7729b8aa179cc3021e08345577cbf62c155db36e87ed2a4ced238842bf0af8a9228585f20af837e2a455d379d88a9564ce3e25e8d420939f294facce63444e573568d5e30e875e39588cd4bbc2fa0d0509320989cd381ca7a22a8e062594e573c28e0a0d14de37ba833d2e2de7e0d14a930af90925768a925648a8e4bb82c657382263958f6235689ca3cf8d4e1d68de22e28de64fa9e7e0be9e81395c2be2a4909256492ee0b195ce0938a8e2828d4225e8f3e7ca8d5a31c8e55573ca8e2828e3e3d88d5a2728f3e0bc846a32055930af82da57690920af8a924bb82c61a895de27a8a762a38a0a25f8e3e2d48f623568d623cf8fbe3408d4e564875a1b987a630293ea21f82fa57395d279c890a7b35f2f3d38aa17cacc2a2005f1b270886d378d2ee29d87161d695d63785f1720588ed575c2fa0ca4f3f30a8f3d572c9ae27282f155dc0961ff4a932a495ca57695d629b89d657389121f98aa23d48bae26492ee08f957506dc8123dd41b306c81b60135e1f0309e1d7b3cd3e2a85e1b33b8d592f2cbca2c14a9357695d629b89d64bb82c62a49ece5778e562408aa23d48bae7864a934bb82c65768a925754d672d69ea92a4d2ee7b395de2f682be2878a921a59576564983e3c69e7e3594f5b3ed8f597c0df0225b5f072649f032eb9ef73d48aa17bac99a2315ee32428f757b3c6a20af5ec71df830260e5e5f2a29e5d7a4c0962005e771f8822625f5e6f1e98d5d799c03a0945e0f3578d5a1d78c3a0d288ca77dcfb63804ac708d8ac5475c87e31188ed3e9c0420944ad32b48965239cfbe356484779588e622242c309d82c115bc81223142bf0af890215b88463c74e570458bda07e81f6219809604c817d211d5ce15b82be24091d60de93ea4bb826e2a08a8a37295ca2a989f627f95d608c8fa621148832848aa515bc2be240856e57695ce244890a57295d20458bda4738866280888207e80967aa8b4a32448830af95da5738912572890215b81162f6886624295d20e08e5606a888207b9c17025817d6e0c26e0be833d3bdc7e626488a6381cef63c94b9b29e8e050afc2be2508b99381c7e63818991470c9fe17c42bf0af91d65769df63d394be470826a266827609b95924fa87b2340836a06081aa5749b8235a51c347091d65769df63d58ea227b82b96e8c29e0135b8330e88cd055c15601359a32d48801645c7e66e04b9b0af8b9a3c7ca8a2ac4b9b5768b9a78391d666882b12e6de0e3c795de0af856e106991611a845e0459c166e89bee5728b9a01c9e6377989721785e3321e88c5783c2be57691c278393ea03591d627b92ee2b08f4e3d594be3a882ba07e81f6266815a06081aa3d095d229088c5783d1d627b826e0ae99a33a88f5677d51c3)))) (q (q (q (ReplayFast.packedGroup 6 0x20880d1888c50a6fd621f32f8c1958bc77258b59a325f99a238f621b02683c148fd23e48d62170378535884c2861dc8349883c1ea07e818224088c5882cc321d662070be822e7df4b6f10a8b6d64ed93a7aa62031a08d5d87fc73a87961fb474804d7aec2861e19e3a0f69eb9868c9c226b8bda86861f724281927f461f30a1834d87bc90a5b261eb179865102ec0ba01361e72a081660cb61e31eb8d5d58bc77658b61df04f888986cd39224193ad3c9c7e63c9a1d924ae1b2315892a29488ee2708d59876c90606d4b8b2e28ea9237c8de27361d724f8c911e2c9de32f82fa08f87361e25e332429e31873cc568724f273c9a1cd874c7e6873c9de29e8965872cd021e68d691fecb4a1fe61c740c87ba35761c324a9dfd86fcc0622261bb76d88a269a61b726e8d59087c7da08748af30388ad3ddcc3a3dd61b3315892a1d08aa586bcd023565e8724b9e85292c87a29261ab0e280b205b617385c9031869c7761dc9635385c26e385983a18b8f45868c11621b4f273ed8f2523dcc5623d564f1dd876a593619f024a181359c0a2359619b31c8d5948fc7e648f619764e87f928ac09a0f3440b0269ef1101c40610280ca00348b705484b922bc8ae28a88b5792c85279261932d480967aa618f27789f25fd618b2fe84ad861c90207e61832d583cd23dc93223d617f31781ae23d617b2d6889d2abc7822ab61773158d5a85ccf3e3534afb2b88af93eccfb20bc5e2f77d88c514dc76a09b8aae78b853585bc7ae002616b7189f96744616712d8ae20f461631f68952273615b856890a4e3615f05d817a01351d3282824a474615b24189124ec615726b89ca3409df926fc9a626f82f1712dc4a85584f21309d49855dd8e1369d19854e15213f84ca74f615375f84e6741614f0a3822184fc29603459bb67699ba13c99c5651c112651a13d410c86e2188b3e7aa50333168d59292c94a29e8a492b4d04201340f740c804d03ccad2210400303c800203d614b1e79fa1851cd0233e861d2aac2a61ea836926ac92e2aa89aa26c88f2298835d7d9ca7a7d95f1f10b9f1d39fc5ea39f5f6309d9f612e6c9da2e6607b27e93e97c0ca6e7c05f971309f957dddf7a7dd42c327e82c1575ca76575605f2e1a05d0e9c13a81e43870e183a5189c06e189480b16688097c1c9d629b9f052f2c9fe2f248832a28881211c90e20488c1052ca6605288453dac87a3da61430c3835d732c87a8235c2f25487da2888cee27359472bd8aea6468be12a1c9fe2a18979646c93e84948576469cca2159c2e10d994584fc7d61f68a1e21a613b25487da3488d1627361371be8a6584ccdf20cc411b28787d61f68bda046611b340a11984bc902217a12b84a890a244913d84ad14e243913922cca72242887a22c9e75849c7d61f681122878861848c932847c7de1f68e61732d91a65b9c5e1089cc9217c7d61f6885d813ca6e8139e75846c29a27361171ca82fe0ca561b2b09e46586611308d822e41042670998341842c736842610f1f5a089842c23e29f85cd841daf218e9ae1840d11e1f9912d83fcc3a2e58c812f2ca8625f46d71e88d5d1b4c6d629186d12eecbba2f24d8b2788d8983eca1617c60970518c0282560f7025a0f32d29ea983bcc523128b053afc02600a81bd149c13a1494abb02d8ab90e2c38a3af6063024a06183ac13a12a60e72d0a0e302483c9837c682836cb7e1024aaf0c08aad831c10e0e04ef327c8ef1116c45a83160d703a8daa387455f132855d834c8a257860cf0b68381100caf6100804d832cb7e104449f2c8849d180cc9e0828601831cb7e02f8411122cbee12260c32e1840982fc0be10360bb2df840d82dc15a7e760b302b80e982bc48e8274b6f02c8b6d82acb8610360a702c83f1828cb5e2e9609f02d858e2dbcb6e0fb609b3d39e772759e75267cba63a98e35199cb8636f4663199899e1985feb051859612c5ee70179de52fccb5e2fc455f04a855d2fccb1a7fa806a779455f2fc855e1759ee61225f1f02d9f1d825c5a612c5f1f2da8abb15985d67c783ed1accaba1ac60933b48dad823c81224388c5822ca062a38cd625e485b2168b3e02288057c2cb0e7c24d3f263899a2a88d3e0d04107282810609382f1821da42714850a75a608312b84ba04e854981fc08a2cf885a200607b145809205f5c1f43b901e411904e45b593b2d28b523514ef32448ef1646d93a10e842e110991964edc1e10f842664e5c1f707992181dccde35160733009f4581bc2763f65fcb1e19fc981ac04600c817d819c31a29960632d383c97c0c9d67c0605f1668409099c9d6099605b1ca8f49195ccbe1955f5f29d9f5e37e605756385ea57160537b3833d79eca8e3369e7a25e604f791832d7bdc5fe7bd5cb34378d71195d83e08f8f2e39d8655712dc4a72c84ce719604b30084ad707c43270760474d0936e17a93597ebd7065ea85ea5d84e7f0c09fae1df8e7d7f5c27627b9fd570edc3a8119d561309c75811c4ce1369c4d810c042) (ReplayFast.packedGroup 6 0x80e38a6f38b228dda36a6e48c0e12fa366081845e118990a8d19bd28de8faa080a37d081dbda2c8882a0f08f6e0f1802600b809a02199e22b78ae62d09aea64288a26f480763b09efe081a3866f694f610c9bae104865a19d86026f142033e09aea02487f101dc076080638b8da9b923f7c0a212f8fdd1fccec61fc638718f9bc6187865a19d9bae0fcc0b22da84320fc63778da9b9230384be8d18faa02483c212fa36a6e48c0e8d18faa0249f866f68b1e8dd990a8e29dee2d08b5a6f49bce8e187f3018883a1fc895e0988042019638b8da9b928dd990a6baa37a7b79bcd8dec4be8da9b92303a3463ea80927e19bda2c7a37a8e1c5223e2a37d8e0cb42227637f10684461189bae6f48b6a20e8ba58dec05a12fa36a6e48c0e8d18faa0249f866f68b1e080883a1189bd18dde36a6e4a373117a36f12f80860f0636b13c84da6f0636712f8b56227a3638d18fa98d7c8a2258926d8d6e2762ea63478d184fe1399bc18d1dbd61329bf53ead9e667b84ce67849ff27f8fa98aac76a0c0a2a92aae34653041a70698aa9170ca7e08c876a1c885c166accee66a63571cea35317187cd8d3c232264634b2a38982335a08a350809e7ca63473c694be876597709b99752eecd2a2ee86a525bca7e25b63432a38a658cfde7e4bb61430a4837285049170df89158ceca4e2734aa72a28aa58cdc4fe66263231f385d237362ab08d9f7d2ffde562ee488b2ff8889852c1a68524fd73f58ded892cb5628a61df2c5a2a974dc30e1e98709655dd3620e9955808cc328924d6b1ed8d697e5c91279d562f3808fb637f8a9a204819280888d155acfbe40c481f7a98bfa20784b5554c7721da9719553d42e1f99439552c95618854470a4835d502d54a50394461d99409503c7621db940d552c76a58b54138778a654f6c4e670d51c758f94121df9631375c29a0a487b9236de56236888928ed56a28e9e164714a3b55a92de0af8f1e0de93da375954a08b87361738a3a5534dd72a0955d28ec7368ae876a2e39551289c2767d8822e1cd8dd23758f3217f8a3a28983297c5cb8e8128d59556d562556956a5579c3f87689e629ca321311cc467e69f967404c477149c8a1339c3d0b4cc467c540fb03e81120b490917b2ca7e7b26333115a0c98cbc2ea0b389cd546d5165468d6e541632b02082618c9cce67ae5f4f2049f4d8c8cf5a2a8631f30e8d598acca9a3c08f0a3618e0a8ac631b1ec8d818c5c8822a28cee8668d7e35063131db87ce174a309892c75635358ff08b98fd82bc88e60e4ee708d8ee56fec2a652c46c71c8a249050c1421b15bbf1658b7e36f4ab722488361fb49172858ab522fc8be2455bab18d863e6ea5ab382b83a96a9daa66fe9bbe6ac5aa76a985761639bb16a9daaa15a9aa58c3dbe21079bb56c5db1601c807a6da5b176c5807671f630b06482860d2630731588e58c0c3060d74ee73b994c126ac92e26a5e2f06487760d18d3e78b42970a58372067835d052c14a35662ff2d49e9184ce1323cb62fb08483198bdca6e29c8a764e860530be89ea29da0517bdc9ea29d9ef657562f31e9830e3578d62272a0960db60932c5883a000a0921fb62ef7cd85460f062eb05184a98b9c95a25382613ecca0a0938fb18b8cca618654d72a3a0365358d418b7c05603a60872c5838a1fb8ec638a4df360f823e3cb8df20c859ff82199fd797c37a79762db24082658b5cc5678662d300d840d8b3c0868b2cb420f362c7228812605a40b702d85660fb60878b1a08613a84ee69c60878b19a56140a0858b1c50614284f269059ff8b199fe67d850e82159ff13e99fd8b1dc6268084f672262c31e486ad8afe0ee32062bb08b85c1271ca8e35049ab06a89aa0de8a5229588f2271835d8adcb362f862b328e834d03bc0ee08d87f17c8c02e00a86ee1449f218abc0562c388a28aac83a1fb451b1469ef1816c2fe81662a730184b18a8c2327df626708c85c1868c3021da834580bc34a0d1899689948cf380a02e3ed898e23349ab0de89a9863c93e8685f6727aa18d530c9da7d948b730188b533cccf253055932a3959165dc9e265d629f1dc877658e55f327995f18a6c19223262971519f3614e59ff13f99fd8a4ccee34a8bd61a96287064a2858a3cf5a23158d36348a658a2c26e0d262871dd83498a0c9b21a4627f1e097097cec9527ce627b2ba8b023374de32558cdd291c3fa84f4a3f52f9e7e2918a3e37862773b18f8189cc7a2319626f29c8cc189accbe874602b3809e7e3ed8f4e80a88c5232cd5a3578c3a1d7a02e0d18a322908aa23d688c93dfcf7e2c1626728c8aa1898d4be3d3960980bce0279f8fb63d3a02d398c932398625f0788c91896c7860be9839895c7560af4e3f2a38e3e35282261c595d5894d6ca1ca976d893e0363d88d734f88d71892c72e0af43ff1e483fd25bc23225b624708c96cd890d7721df972988fe036806623b30ea1ad88dc9125956233085a22f026826188ac7e645544931e887561246227)) (q (ReplayFast.packedGroup 6 0x25e87d62c153fb2a389792c4cb1220e80754fdc5121bba1654fcc45e86053ef35193e730c82c50f3dfee0f353df649842a70953032f58c914bfc02a0f452fb359846d4bdc48e7b952f308d9ea14bac77647952e73cc8f1a87452df8079f854a4ca7e66640f327687e6241881203c43430be95d616d834147bc9d68164e933a48ace53051eb78a8711389cca677a42b738982b5478c286242826546aca760be9ece78e502b7ef8f013becfd62124ee73c28e0a8684df7018a1dd302cc423024abf00f804a0aaa1611e8c7868c246877309ac215f9d01181c3022e242c737d86061a182c60af8a221a79e1a3608cee2af9032642902a8c58cee40c8fd2786902a4bf92e64b78d7e0f685ca4bd8d2a42aa15a31d9cc51a1cdf6360875e7868cee1818abe3a7868634782be0b18fd22f4903231b87a235189c617287164bf92fa3be8c991a1c60637d8e9e7868d8233b8abe4a491ee4c08b8e38e86860af87a23f492ea34a89d22818ee647a91e246a8efa8a64ee74f98efa4bca29a4fb93fa4f793f20378ee54f9d58a57093fe8aa960d4c0c6061a952f34fd956257da26e56e4efb3be95e624495f54bade1a3138c423348cca84e8b054a4cdf67868cee2868d2a24f8c42313885e1b251ef1eb86a51ffc09e1ff51e70be89e28a851df7ca8d41476c02600d817d460c9ee7d850a70b882ca273509f3a48eda198431b011804a0c69f39421caf22f84e7708f8e7537dcdf618186a93fde03a17d8d4539dca7e37a4df737d86062af82be0b18d6e4bf8a8a3728b8e38e92f24ba92928859c024604b8b2e287cd37dc6060b1930128ecdf60d1460728e86060024a6f29fa26528eca3a7858a6e1ab4e3f278a2a92d4cfe2389884928ec60610682be38f8d5e34095a652e8a3a1db90a288f960e3cfa01a360961633e8d625628cbe2d492fe08f8736842983e4ff8f2e0c3a2f239da1ea1c44b53585960e5628cbe2c295a680595c281285ea7479d9a7679e227dc8b523e69c6a7659eae0e14e3f1818d5e3408d820af8d6e56a94ba55b876e1ab958e38fa016571a0561c6875a7644e3f360958e429a23e5848d5e34095aa4c0a10a16094012b1c2fa7df46071818a6e2b19e161ab4ac71818a6e1a586721a28e3e2b191ca3fd8dca3f48d5a47691e230ea24e4798cbe3c991dd2b1c9fe27e875e42195861e687b256f93fa0c08ac67df50870af90861e687b255c93de17092e1421c9fa1d78cbe887879a1ec93e6816929138fc2be56391ee27f9612278879a1ec95c68aa9401181c2be29b875e181869619c879a38ea1ae38f90a6563961647b95c650089ee8aaa24e5844e3f35b958a47a90a24ffa24e887960d181ca6e0af86061ab908635b8e3e56a4c9b1f38c9a79d4e3f56390a60af930229d909e5008c368428dfa79f961217f8f4e2828e3e7ff890224f95f22a8509f0af958e1cd90a61d787a6571a05642782fe584955f7b28de617f8fe63a28eae556c6621b485521f3508729b82be562961642895a642187a6570909e5838cbe4bf983e08f8f2e39d9e05427c75a422ca8e802508758595a633990a20af875e4ff82864bf8c368428dfe5838f3a3b6866a179a24e3568f3e86389c632095ee32c8b9627c93e929bc6a21a68a6e3fd91ca7868cee35f91de30e8c568a490aa4788a0647691e62aa823e4604a6f1a686a23a78a6d2b1c23608b92f929bd0868b58ac6581959e7868cee09d8bd629b90aa34a95f65798a06244960208d87e67c14ac77868c3a2b150832428ac12b1ccee2b1908a35fa29242a959a281959656882362aa4ac709d908229bccb2556909e29b8ac5427ccd6427555b4288d7d420ccee8a490aa4208efb556890e3be555b57b890a578508328189d242095ee55695e9420ca06274827642095fe57e955b08d9e763b29f69420e1da3c094be3a88f4e0ae908253dca722a850874219e1a33b8c3a53d958a35f8c5642a957e560957a29c890a898a1d953dd0868c546071818e9e1818e7e1e850830898236260960d39fcc5a78647a34208a3a7868cee35f8c3a315955e42a95622429559181c60628e956e35b82bd181d4f66f382be35b87ae1ed87a256290a256993fe5708c5a40c871a1818f3e39f8182320847211585b96f3d58e0af87ae1ed87a256a940257190320a18ce22b59fb27845bc72408c89637c9ae3a554f778587ae1ab4fab1b886191fccb3e7a442031fc820213984ce8da84be6e59bea85e99e51fcc20213984ce8da84be1fc9b96679a3826fc47f31fc820213984ce8da84be3ea883a6e594f63db83c202198dd6ebca0a25e4fab1fc820213984ce8da8faa6e58f6e679460310c8601642c6828304fab080a36a3ea80621339b9653dc45e6434fab08084ce8da8faa2da94f53eac202133a36a3ea94f76e584466ec4fab1068b2208084e61338faa6438ba63e08ec61fb889267981de6fb4fab02c9fde2c88ba51fcc20213384e26f846032da883a2c884132678389081c4be0f042030809bca13e9bc1) (ReplayFast.packedGroup 6 0xd480da44580f645d890a4128ac23d58ea23d394be0e0826a43c9182436426b55581827f48c3a87240f7412915a03d890609a40f727f894203d826b372914903dd0221f580320129172095823264540df74a9d0a13a9c41036c0f603780da35b8ac609a82a6372991a40742a70a982ae0d98abe372916d0d9cefa09d8dca43b42a72878a0e2808d6e2b190ee4078b5245b426b2898d6e2b18dca340901e09a8a0245b85c238e906909ac9fa0bf87d685882a609a906a3be876a7df916e08983652b1cdca4114a2725487da287a11925fc3720a48a2503dc0de03680f6412897e45c991a40885c241b8efa09d8e3a43c497f25f8dca45d497f2808ac61f5904a29d8afe2c08af62ba8a8e25f897a780822632c8e2e37b8e6e78182c243c4ac72808abf1f580320128a8e80c4a373f28e6a7814a271ed9fc5037c0de1af8e7a0c648c31f989690b0c9521f68a0a84640df03680f61af83522bf80462bd803e03782c235b91463ad8e3a41184ba42e841643b8ce620489f235b8a961f591562a088c23bf85fe38b82264358e72289916e40788c72828365230c90621e881287688c223142c31af8afe0118af600f91764528e3a279890e3ad904a42f84ba1058a762a88f4e52f915a73288c287640df03680f60d480de0d480da35b914641a8812455887a24182c206490ba85b90ee1c090d50b0d06a0d48ee623140df45d906e45289e60c0890e456887a29c906278b8f4e42f9e7e85b95b243c40db03680f644d8a3644c80de4159e1640282c21ad40df0de907644d87d600c8af62ba803e7859e5e470900a4468be2047a1022e780de6674a3703d80da0d491363b8905628d911a20489ea44790623d39e7e52f9ec67b8a23a4384a373b89056651900a4478a722428cc21ada16e42b40db03d91360d487d6036900a785913227a9992446890e4478a727cb911e1f5999244688121af9e7e52f9ee27328c3a86b90e228d8eb67b1905528dcafe0118af600f90ae12e8416230c58e15d858a72d40db03d835203688c244c913628d8e7a4154a372508d0e0b09dfe438903a413912d230d11e29c87d6664911a2438abd036c7d6664911a03d83520368e3a2308eb642b48c3438877a44d8276339881240e911e21e890639e91322b08f4e3f994be19b9ee216388c5036c0f60d490561f59992446913627e80da43882c244c890e340a16e8a690ad0b0c9fa2509dfe40e912e08ca16e42b87822b140db415826e0c0881227e82ae2a587d6339877e7b19f7e0368dfe0898f6636191322528bca44b40db1df8ce609b881227e841a2a59ec61c08dfe3808f3a3a88eda3618fb681e82c219b8a36621988a2ca80da20d846223088c66ac98713d9ca9e0e04ad38a690b52afd0ca5869039284c85e45042bb204890e80a40f70ae8e9e03d87d644c900a40ea12e217a08a2849119285cf4e4184a1344b82328409f051e3c90e46a43777b392ed0aece9e0d480f60ae87d6822837652f911e099a1d90ddd132243a09a44b42bb6469119099cc3a78640f71f580f60ae83760c08266284878e400a08a285901a09a8ffe2b5871a37e85fe7b28fe91e3c78e0994a130ae82661e3865a2848cee2af42670ae826603d8ad240742bb09980f60ae94c6407437709980f641a878e3fb42670dd82662b4c7da2548a228468cee1afa1c5099c0f60dd8fee0c0876a0d487d684ba08a40689d60998cee36082868a690021eb8ff90ddc0f60d487d60ae8fea822a12e38e9e1a3718722406900230e8ffa79d8f4e3d994be3ae9012532a1da3fc999240342bb0a49c2d03dd03e53182ba09a899609d80f62b490ee55f8376286916e4518a7e88a89692b4d03e0ae827603d826a2b4884a17f8f5284b9e752b4ccee8588a0638e90e90aec2ba2b482ba40f94c640589ee29d98fe84390d10aec9e2257903e5318efa411a12e79d8f563a882ba844902d40fc6be40f90820c6ca8a0c6508342090161709045420cdce79f8f4e4208ad284b8ac1420c3021da826e84b8265418c90a53d503f0d487d682290661af90260c6884a2a285fe41a905e3d49081217c93e21750171f5a08a45b4ad31f58032012804600fa08a2b440f700c804a011803e8c680f52acc7d600c804a0948bc9285ccf656143772818cf6858435340f91220dd90161f5835245889ee35b8a7645aa08a84b915e58282323d48f5617f8ea238b9f6a4408b8e4394353372913e45389421f78a8a2548a660dd90162a98ab277f89ae4578d5e65d83524184377565916228590ce0dd85f1433c7da25495964588a1684690e640f91221f59062566915e2f2822643387361738a82453559b44887da25495964588a1684690e6567903d565d1221f5903e565916a56690e670ba08a0a4915e567d0ce8429061566d59645a8a2225487da846559735b9121563c30e7ce5587284a161560c4668b3557f33d82a70a9a16155ec902849a12955ccbea2c98c167ac9ee555bcbfa7fa55632958d4d500ca765864f7b2a38f7a))) (q (q (ReplayFast.packedGroup 6 0x62e805e10d8b2e387852201a839625389b626998c21508ab662d8b3e0259042201445b60b85aa11698be31d982e16a845a62f856a63145ab60b805e10d8b2e3878daa01a839682c98622d8854217e8c7216a4b632d8982d16ad8be60b85aa6314b6310d805e2cb8e1e36aa0b207298612d7cb6a2e945fb01a84be0e5984a1508c722fc98c5116c06a0e58cc6116854116ac05e10d8b2e3848e4e3839efe01a84be09c85fa62798b216a8e6515ac05e10d8b2e3848e4e3839efe01a84be09c989e1158b7e175854e15d8dbe618427315a8b6d000c4360178b1a20fa0b22e98baa24680ea000891e2d78b662d889fa21e82723618f02234445b253882a20e84592cbc06a12f9de62cb8b1a63283aa62f4cc72539021169c94e256a329116c7fa62d43ef20e8f650eac9562538b3a3478cdd01ad8a60fb806a6328d3616998c101ad8a60b184ee13c984a630806a106843a107843662f989e60b8b7e116a0be02e90261a085bd01ac3aa01a4c9f25898690eac64e404986901ac06a2cb83ee0ea8e1a7a2894e83d98b6255901261a896233196ce32798aa3b887c662c43ef62b84ea0b1425702d83ee0959861409c9562548b36577406b253807a01a98b683d9849408c82a20e957662d501b15082c5404c08e8b942d70769879095c35615387b904cc25661e40bb01f8952256813202e4257253895a0b58255403c9a629948bf22488bd401c4c669c5003400900668784e2690500714384e674050036959d121379d693ffcffe13b84fe1329c453ffcffe68084c268d4fff13384f267c4ffb13b84fe6264ff327690713fbc9c235588ed309ccfe33e8c253fae1ae1ee4f0f34087b91d2c3861d29dbd22fcab620d9ebe3c388bd3ead40a4714f67018a085291c062824466701e86650d4c5120d440f329e80f1040c1022914f5b278a34d3cccd027c54ab72c88ab53bdc772503448b13384893b9df224fd4ee319c8fa925bc9e225b42d321f82d101dcb2a01d4e67115a0dd35ac0864fc453314ca061054c15286f4cf3054a2a52f2e11e00f4b9f848803d2d4c59636f8aee7fa4b3300f8cf12bfc9fa7df4ad328295912acca9e8564a9329e8ef52a1c11680143ff34183fd289ca8a7f34a030b9846d23ac4160329e9d0ddca760dd485f0a4810606547970a18341152d9fe15282c517ec7c617e46672cc8a920e145b316c86651d2cb26779448b156812e12246fb13c84fe67745a713c82c50d4c3c60f08ae21d2411f2c99ee5046c5a623a40f731a8d69036d0ea35b975e35f9e1a33b974230e8c5642a974e2429c3e5cd404b06487760d14047277894a2a588124b9403f011903a00f8046036804a03d835244c911e27a887a24290623d394be04681927a390ad046deea8144047046803f2508aa626b8a8a700804a0368dca289833a00c804600f9e8e35781be1ba86fa7f382c681a81ee7e4845e047431b24f8be1046c0da01280f62e39e8e35b904643b90ba86982fa33995b27ae8dfa79f907a2eb8eaa8d590a21d58c327f38d462a3915632c916e707a1d20469145036c04a0ce80da1e5831a444479703690f635b80f5012cad2036804a28091122a1903640187de2548a8a2ac8e3a4418a664378a7e08c82f63f88e66413404b2808ad2217901e2a180f634280322c0804a2ba90462af916e095823244c8afe1e590d63378cbe6df87c66d74aff2af916e7078cbe435485f2178a852bdc9ca79b4ad32a185822a18a020368fc24444a032808a852b1cce609d8f312afca8e5634a0303d80da0d487d61f68d6e43d830e56387a679b8d624478a8e26b89ca30e890a3e1836e0738a0207588612a1c0f62a1906a35b90552a1c0f634287d63c78a8689e8bca0b68ab12a1ca260bd90262a287d62a18d4a41987165349051289c7de2548a8a29942670be834503dc2663a780f5285c2c60d9ca8a80842670d9826603d80da444906a44c8a261e690ee4058a164114a2736080f5285e10a4354a130809bf5217ca8a563436709980f6036836653191110d9d9a603d426703d836628499a60368352099885e43e4267242826670f4a1303699a643f436703d9e1a217a12a0d48c3a0d9905e70f90590d9c85e284913a279a12a03683520d98cee2b44a13217a12a0d487d68228a1652f8f4e4189e762798a11285cc3a217a1da87d8c5a42c4a03446912e8768f5a79d43db279a1da52f8a150d9d0fe0a9ccee1b5426b8cb838103dc0f60369e8e44540f703d915a03691160d482a645d991a452890609a858241b426b0df8352036911642f826a011803e0ce81be2509aad0a9d04a036911603d858241b82fa0d480da445915a03d90be160906e29c957a21e9e2e44d426b0608192850906d03dc352456887a03691162bd803e40880f645d890a4128ac23d39e7e52f826a0a990be0d9906e2f990f210583da06087a67e843db1f5a08e452893e6649bba0f6907d0d9c26e0be9f310a9d15a242904a2b08f563a8a14a41b90da27b822e7a8426b408915a) (ReplayFast.packedGroup 5 0x2c4953657a8ec21119efe5ed989e171838901dd8a660b8442000988e01a809214a8cc63db90120f49f8664b844661a8b0a63298b66278b122da807389d8ba501ac95a2558a5e01a80721c3406b62b98a6255895a18898aa01a98b21ef86c201d815660b800262380920b598be0958cc65d940772568002623894e88b984a62b8956256862262a806a62c86c261a831e18b932501ac956256862262a98ae6298002623806a196812661284f61a0989e01d8086026982e61a842a0c7862e4b883b24b040776128002623a2ee0b5845e62f982e0158075049c15660b80026239f6e630809219698a60b5868262f989e1108b0e33180b22da899e620406b255895a18898aa62b8002623894e049984a024825e18b863201a986a04c98c9097c1266128156000988e02498ae62982d61f2825d0b5c4628b2425f60b800262398be33196c2095c94e26d89a63598869055c0026239f6e000988e2938d6a3544127000988e056812660b8086117a2ed049c15a255895a18898aa62b8002623812662781561118256026a2968864257000988e11198a662b84f6056986a0c792e24b0a296110802683298bd055c002623844601a412701598ae255895a18898aa000988e253812618b863201a986a632809a04cc25e1a89f71049d8a610a8002623894e0498d6662f8b6a629842a02c98b620e80ea367987a7bf8255049c002623894e2d080ba11883aa28a98b653e8c9e63240bb000988e2538d6501dd8a610a80b2000988e253988238c8daa03a882a20e9eda62d407318786721c2406b000988e18b863261aa24a6324003000813261a400361e800201c98ca01a8396076807502dcb6a02d407714e8d3615040730008072073987901cc06a12f807204998be2c6864e0eb8e1e148800202e98b601d883262e81e661e40bb000806a2978a5a254895a02280ba62780be857815502ec12662f8b6a10980020228e223a98e0e7bf806a0e5894e62980b661880ba201882a05a40bb2d280ba150416b2c684262d74133000808204c412700082d6253885a62d987a0e5806a00085a661a984a01e84be07981ce62e854214e98622258d3604998ca05a8dba0ef42d70b58003629982e017806a12f84362cb8e0e3888e127bf8ea6393845a62e80026318272175989e153857262c8e6662f8b1a20fa0a1000d82e11698ba01784362cb8e123938e223a98e1e3c48daa01a84be609894615a98be20f80022ea8d6e178456b2dc902660b845a)) (q (ReplayFast.packedGroup 3 0x95c8a22914157000988e01a982e629894e2d083aa11882d66328f6e3dc9f4228a8026612852e62d986a63088a2258953a5b9842a18f989e62a86768cc4133000988e01a894e04c8b420ea84620b598ca3db8f727d08a2a014984a12f852e62d986a63088a2258a35e0ef96e63b4822e370817104cc002623806a60b98a662f844201d984a04984be14b98c22c380ba62d883a8ab88a21488f9e3e286b22e9412762f8076000988e01a982e26d89a664b98b621a883a04c8d3610298ca049986904cd8b661298a663084fe834412760b8002623992e62d883a62984422538962) (ReplayFast.packedGroup 1 0x6b000988e01d806a1178f6d01dc06a6298002623894e60b81320ab815662f8126110807614b984a630825635998b5)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,14317174956040),(2,97463),(3,15903245291158),(4,14311925762056),(5,13356717902980),(6,203625),(7,14311925769224),(8,7154040715702963204),(15,105667),(17,1118157802722487996950),(18,10068167992557082),(25,23124581002),(26,28364577322),(28,11442150190387240),(29,28364574762),(45,10351427526348303),(46,28371670058),(49,32130567823),(54,7471606868771382),(55,3753621256268700202),(59,401731358463195667910101306372),(60,4088545417140809),(61,33071914655),(62,4439649310559777417),(64,6978554304994439),(65,14658763566213),(70,32126883471),(71,10281332988987913),(72,201485),(79,29583022731),(80,1913118077396995599),(82,16934574306447),(84,54105771),(90,24753123380773),(91,10384342939601924),(101,13357121879684),(102,13355104935556),(105,24607801503),(108,6837815472627332),(109,11759150178277961),(128,22859012653),(129,22591899693),(135,13839362495620),(136,12252775786643),(144,49640493),(145,25684436626),(150,55652501),(153,19662099986958),(154,8670776934351518),(156,20218437193225),(165,21381067399),(168,6838846402403460),(169,65369775),(172,37587527688),(173,10033596720490504),(174,10104592410645006),(175,45121580),(176,28639587993),(177,88108),(180,31595798217),(181,61164164),(194,21516594315),(196,20440229005),(198,8741766846063272),(200,19524392069132),(201,5173551107811849236),(205,32125832847),(207,19657937923086),(208,1749582213826227220),(209,19662099985422),(210,19662099983374),(211,10066995192540174),(212,13012990513317),(216,25543392915),(217,59078317),(221,1750498386051349014),(225,20075359784997),(226,20217631100425),(230,20149464254508),(231,20141395433512),(232,1967305861525429292),(233,44911245),(234,64344787),(243,6556824222386820),(246,7572182309449),(249,10347922430381574),(250,16447085301386),(251,3699591022661129),(252,20217633197577),(255,8140465103265430),(256,8139638313653380),(257,7614279934628007),(260,970295055908914351625),(288,12804387268648),(289,16447085301389),(290,20493046666767),(291,151333),(292,25145466541),(295,7499696068109),(326,31854512772),(329,31855302285),(332,31853726349),(333,4261783715721736),(338,31724750988),(343,7634449879053),(347,11757088458445326),(352,49102489),(353,15146515765892),(361,55388809),(364,32122162831),(365,147229),(368,2995146320525849),(371,1659615777616837140),(372,164639),(380,59093152),(381,32928518309),(383,213789),(384,3842321375841801),(385,1173121465285885454),(386,31729996453),(393,22279762250253),(405,4263158245247005),(408,21311373730854),(409,2678969353654309),(417,3392699689545523247),(419,187185),(428,25028546304044),(433,23101470237),(434,17144094510274),(435,33483772610),(436,11052161512006698),(437,64583343),(438,5660817893913029149),(446,5781250957926957),(448,8322989976095),(464,122073),(465,25028816324652),(466,1381111266239533025348100),(467,119527),(468,12004201134830612),(482,4263158916333085),(483,896255139233058799133),(485,1749582217047980564),(488,19664387989023),(507,11406618723912196),(508,31325260429),(509,174879),(510,31865278661),(511,28506688149),(512,30654171780),(514,16448427742887),(518,13839371951271),(519,8353842704505003),(521,15833181032070),(529,11759152459977801),(530,9998211568384537),(531,8671395410446998),(533,15965241806889),(535,7507628376800921),(537,15970888681608),(540,6836715424124036),(544,65389264),(546,32132142730),(547,19731230259248),(551,30646815373),(554,5984022775561750540),(555,11697508807116812),(556,3806589404092940),(557,27295046827),(559,2003438906652758532),(560,435270907101345798175257),(561,28639834772),(562,4434960975497281038),(563,10105486972067342),(564,11759150042745870),(566,4313196264820651146),(567,4439965969909390998),(569,32005277890),(570,4439649310553496743),(573,54367374),(574,106170),(581,59089049),(584,54367433),(586,115407),(601,11970670340647492),(602,850138489812765391385),(603,23380213643801),(604,156453),(605,31858448013),(606,16797136956100),(607,45956761),(608,65383060),(609,16796599290004),(610,16797136160916),(612,11969020535539732),(616,7786378383466204182),(618,59088543),(623,14521324611720),(625,64084181),(639,115413),(640,8174410239394457),(644,16240655491117),(645,59078188),(649,59078829),(650,30645766805),(653,6795514099936291348),(654,600638189400800113678),(655,14539608926469646),(658,7516303142908893722),(667,2994940296313369),(673,29043821737),(676,1948551218563944980),(680,24202299093072),(681,59093200),(682,3876132708717076),(683,19661701529113),(684,7261737586039324),(685,11407237869474308),(686,3592179123506703),(687,28639590047),(688,24202295917081),(689,3811435706829984263705),(691,215893),(692,32805064857),(693,19662509981206),(694,7011619336587609122),(701,49102487),(702,33350342356),(703,4261573797884436),(708,11407790846519817),(716,2301059779068608195718),(724,11842745355919),(734,16042699105430),(738,1173121463805031438),(739,95927),(742,1876493624525753364),(743,195),(747,213845),(750,1178142607799571691695256),(754,106691),(761,25146769567),(767,1178105623921809498395290),(770,31737091242),(772,16309915047562),(774,4087236653235737),(777,33214006445),(781,19662508932637),(783,32542936258),(785,8316453934626861),(793,30652595375),(806,1750392833345878064),(811,33081648818),(816,1750639123141246489),(828,27291900075),(847,1750639124755791386),(857,55675557),(858,64309897),(860,16799690228914),(861,7009925527627107332),(862,7081983121665035268),(863,65399490),(864,127678),(866,4087236378506265),(867,7298155903778819076),(868,19259864396310),(869,208749),(870,221977),(873,203529),(874,207625),(876,729819512375336517146),(877,64078524),(881,65363615),(882,115401),(883,19662509981209),(885,13150430245527),(886,14319735357081),(887,19593791305776),(888,17075373451475),(890,2183901134749723156),(892,4263158245243404),(893,22279223282185),(897,1071499419523797518348),(898,221983),(900,201509),(901,558052020760602333688857),(905,32931145365),(907,9998692604721684),(910,93855),(911,2995146326294041),(912,19252870132244),(913,25012299413),(917,4434362221341717518),(919,14320674095257),(920,54367430),(921,31322889383),(922,213813),(923,215861),(924,4263158111562269),(925,4265431901956637),(926,115359),(927,127663),(928,27019522708),(929,23932512403),(930,211771),(931,213819),(932,21658063901204),(933,59095256),(934,215881),(935,127713),(936,215833),(937,208745),(941,89759),(942,222017),(943,14179607584389),(945,201541),(946,181017),(947,30654171797),(949,106143),(950,215863),(951,33477192872),(952,32530856627),(953,13012050987658),(954,171853),(955,213837),(956,2183160955518882316),(957,6556271620947511),(958,2995146319999510),(961,59095199),(963,16999395187870),(965,208721),(967,115360),(968,8742729321386152),(969,2183831177381321289),(970,16103756617349),(972,24607545515),(973,7281835314229838882),(974,215929),(975,64871106),(976,1750498381620848652),(977,10106032023692310),(978,2092772301066222106),(982,11969020128410137),(983,4263642637021718),(984,32946105026),(986,1016519721563463126084),(987,25411275405),(988,31317905573),(989,11768014990776902),(990,8601647833002197),(991,4223477354420864154),(993,25140739734),(995,7614145858209928),(997,3500433756941520004),(1000,5588725115503012374),(1001,20440225412),(1002,6556823548624430),(1003,31998186126),(1004,7755220623109253),(1005,217935),(1006,59095241),(1007,33213237442),(1008,59063961),(1009,33081895618),(1011,31328407749),(1012,126159),(1013,19596466991638),(1014,3418735993172502),(1015,51726893),(1016,19252876425753),(1017,211767),(1018,16380919897246),(1019,17001682408639),(1020,11970670339856969),(1021,25278107813),(1022,8318033647131149),(1023,8315216172442157),(1024,8316453928329261),(1025,2180107440857894114828),(1027,29584888986),(1028,55388813),(1029,17141265645652),(1030,16240656586796),(1034,3092013497195602152516),(1036,126127),(1040,3898583485611839620),(1043,7982882241049),(1048,24202298039885),(1057,8742454443479208),(1058,55936188),(1059,17144231342281),(1060,2273100447006618365062),(1061,1007260601101019797544),(1062,13352152142985),(1063,21654971114534),(1065,16933228982933),(1120,9858297369999897),(1130,1750498385116020253),(1136,59091616),(1139,15971963998856),(1140,14658763564680),(1141,31595798214),(1142,45161095),(1143,16797132753540),(1144,896201096313349881370),(1145,5849485163033),(1146,4241138668228404378),(1147,4088064375548445),(1167,3825607232395179032),(1188,9998210889430041),(1198,1965824610517666308),(1207,8635318493599909),(1210,2995144709913113),(1211,19662099986966),(1212,9857682921242137),(1213,10386267629963785),(1214,8177369338956936),(1215,30646815371),(1216,33482186921),(1265,12530342776463),(1270,3068225480511735821),(1271,1736990112672209195556),(1272,64087730),(1273,121388),(1274,13237654558650423),(1275,64059436),(1278,32805857988),(1280,3418389583510041),(1282,6556823548625471),(1284,8248289593472141),(1297,11016497345166),(1322,8777846453295832),(1323,54366914),(1324,13080230442134),(1325,14317050222218),(1326,97455),(1327,211791),(1328,23376050819604),(1329,65389215),(1331,7982875949593),(1332,4263158245243418),(1333,16249263860418),(1339,3843903184819522692),(1350,8741142449386536),(1362,28368791186),(1363,3826100226458150942),(1364,4474127646628019743),(1365,25146769038),(1366,775198208047436630677283887),(1367,105382357036996273589806971418),(1368,61962395),(1369,17075369240229),(1370,31466816687),(1371,16309646347919),(1372,3912961640909321),(1376,61164169),(1387,276136600307031751799606276),(1388,19662508932634),(1389,13149490731179),(1394,16995225774216),(1395,7507625558225556),(1396,803767660939014407516858892),(1397,9999035523676692),(1398,9471478259026436),(1410,24202299088921),(1419,1356409523169436475604502),(1427,4041781529423412767),(1549,13081841052814),(1550,19662106279450),(1551,23380884744733),(1568,10351428197436934),(1588,7754469540923440),(1591,64864988),(1606,52790937),(1611,51730597),(1614,28505897092),(1616,14320129347717),(1621,1921998196476869644842),(1629,2995972833294873),(1636,52791465),(1640,7755433907398788),(1641,65369759),(1642,17143955555506),(1643,33476936882),(1646,4257178474545162252),(1663,16243072505901),(1705,16377557621807),(1733,6909078241572869),(1760,19657938711054),(1768,13352958760068),(1770,8596278272615957),(1771,16797136160921),(1775,16034633436815),(1777,62511185),(1790,13081308380826),(1792,59095193),(1797,26486053514),(1806,8315766739854381),(1810,8601227446249517),(1836,4367909197276804150),(1869,25282040991),(1913,10280714513697284),(1915,30646815381),(1916,31586339477),(1917,171807),(1918,4475183183182507156),(1919,59091664),(1921,5552520602782034452),(1922,8706509853774489),(1923,4434362221878586382),(1924,5588619768545176086),(1925,115353),(1926,127726),(1927,28493292685),(1928,25028545501227),(1929,16105769883291),(1930,16178660071066),(1931,458919543002286356446746),(1932,11758256690334734),(1933,16448965138058),(1935,65107624),(1936,11263474169831453),(1937,181021),(1938,31327619716),(1939,174877),(1940,181077),(1941,16455553885338),(1942,8739559483454100),(1944,1803695023932328452),(1945,20440223364),(1946,15146515510411),(1947,64583327),(1948,19661701529102),(1949,47270111824),(1950,60141781),(1951,211743),(1952,8636895545357978),(1953,30254931616),(1955,95919),(1956,30654171789),(1957,27019784846),(1958,16861283309733),(1961,27295045803),(1962,30657317508),(1963,203557),(1965,26486067365),(1967,203589),(1968,33471161497),(1969,38401764895),(1970,9998210895723034),(1972,2301059780649958342331),(1973,16311525660298),(1975,52529829),(1976,11759152459979334),(1977,10280714513697289),(1979,20553712293928),(1980,31854774916),(1981,2183160609359280660),(1982,4263157299952153),(1983,199463),(1984,7984500744212),(1985,6677218756628),(1986,2057554399915956258),(1987,16860746438821),(1988,31854774925),(1990,8706511870202504),(1991,7222133280271),(1993,10383794401466408),(1997,31853726340),(1999,20286903207980),(2000,51728549),(2001,16103756617357),(2002,9857682921239062),(2003,520199608588817691063318),(2004,8388132652801695),(2005,61196988),(2006,12427653247962126),(2007,10104588639417356),(2008,9857678894709273),(2009,15421669438041),(2011,62212749),(2012,17075377121445),(2013,8741145934869076),(2014,15421656855129),(2015,3100489518952980),(2016,25278370980),(2017,32928516740),(2018,32928516757),(2019,6414433838246534),(2020,12942121703469),(2021,24202297252425),(2022,8316453904472613),(2023,25278367884),(2025,1071571583011992658964),(2026,1587346730526454292),(2027,4475464935981236275),(2029,8248289593472138),(2030,64059565),(2032,61984943),(2034,2994457515145753),(2035,57768109),(2036,11759150178277902),(2037,3416945937627673),(2038,185097),(2040,970295055908100901892),(2041,8313688345028621),(2044,8176335191362696),(2045,13354299626633),(2046,2180902050222632630281),(2047,32939286722),(2048,15147331820165),(2051,3898511326529268870),(2052,8600134121500818),(2054,59868350),(2055,15147331832453),(2056,57767597),(2057,16317309628629),(2059,6351137682297994766),(2061,117461),(2062,31854776485),(2063,7755433910032525),(2064,28493289092),(2065,8738530559813148),(2067,1750392832666121228),(2070,4087445900257821),(2071,16448427479207),(2073,3970570296564982922),(2075,3418735999990297),(2076,16447354001037),(2077,8742386126661820),(2079,61180553),(2080,4259644135578359460),(2082,65383108),(2083,11758256689549838),(2085,32123213455),(2087,20218434833935),(2088,12674015933009960),(2089,10351222039006729),(2090,16447352950406),(2091,1173121464749014554),(2092,9293627406422532),(2093,25278367757),(2094,16035036089990),(2095,15828877659785),(2097,15415887871113),(2098,16036109831814),(2099,30107057301),(2101,10313974195424260),(2102,16036111405223),(2104,15691170269837),(2105,16034767653517),(2106,12805221734029),(2107,16662251275439),(2108,31865277060),(2109,31865277069),(2110,59064473),(2111,61922921),(2113,3212344186721561108),(2114,2995145789423133),(2117,9998691797842452),(2124,6146150981033273356),(2125,7755020111804075),(2127,6977933679333511),(2129,64841362),(2131,12252776573075),(2132,8317003665267213),(2133,17075624030868),(2135,13354836499078),(2138,4258024414541537325),(2139,93871),(2140,29578852527),(2141,29582263484),(2143,27971654831),(2144,32927468164),(2145,21511606353),(2146,16311526185131),(2147,64852649),(2148,32939018893),(2149,28506688188),(2150,64608977),(2151,32927468173),(2153,4041640791935057439),(2154,1894048284760871428),(2155,122039),(2156,3826314219851389468),(2157,122067),(2158,1921998830070982023740),(2160,59091663),(2161,33066413214),(2162,62486199),(2163,54359735),(2165,61984969),(2166,22967089928777),(2168,64581295),(2169,9997661137811994),(2171,7254657331396660),(2172,10066998415078414),(2173,6020686059509407263),(2174,1968078677193078672516),(2175,9997661808900634),(2176,64581287),(2177,3100492473055769),(2178,62225082),(2179,6022448240702297158),(2180,19662508932622),(2182,23129574037),(2183,4263158513679897),(2184,8314513383508493),(2185,8139017555611783),(2188,28501166741),(2189,3609008459320950830),(2191,55936190),(2192,3825609295454567967),(2193,7463491916280341),(2194,32927468181),(2195,32133973170),(2196,7260772958763549),(2197,25416204332),(2198,19661164658205),(2199,31736283789),(2202,11971012995617333),(2204,30652593839),(2207,3357086085000224287),(2208,8670293209736358),(2209,10068167992557078),(2210,19662099984910),(2211,12425591528131598),(2212,17143955549336),(2215,4473986359383850527),(2219,11407241090701833),(2220,3091958432413905595406),(2221,8742042127143080),(2222,1659510224232135193),(2223,8530867040388271),(2224,17068114927256),(2225,4831698644652268036),(2226,31316855428),(2228,15828877659787),(2229,127695),(2230,3768428022059512854),(2231,9293627405898246),(2232,32932195507),(2234,12805221734031),(2236,25143891615),(2237,55624285),(2238,12803069782666),(2239,32935873165),(2240,11016496293518),(2241,31466823362),(2243,6626090876424741),(2244,1425428596998037023),(2245,65389250),(2246,65367711),(2247,126063),(2248,1173121465285885465),(2249,4261094912966170),(2251,16933228987033),(2253,2180107296821870860808),(2254,16934710119574),(2255,28389473532438),(2256,28643529882),(2258,65383112),(2260,11263474171665965),(2261,11263474168257053),(2262,22349963628584),(2264,16240655538221),(2267,22591902253),(2268,43323949),(2272,31317904013)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28040,get4 s28040 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28040 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b8d5e1d78afe1028cc5433ce3a1ab4a4714d97e259890ce51d911649582fa27e8b8e5ca87862919f7d445d25651d82fa27e96625dc8aae79f8f4e44597de1749062446c8fa5f4511751d892a37290be5f497b63408192441c812395890617450cf39e97de43390ff2e386ad433d77238e90ce5ca43e30f895ad14dc536437de8e85b8eb642fca8a42f4a4714896cd14dceb60e091067a3a16e14d928660894a2251887717490de29145377a3a16e0368b9e3168d6e4a0949e5e88c3614da1c623e8dfa38080d63cf85d260585fe3ed8c8a2a0887643f893e05697f6204a20d441d2565f794761749e8e85b88fa89097d22428a45440c19e03450ff0bf87220cb50fb1ce82c543ce1da17440db036975943ad77e0f6979521dc87621e981624ca17d439c9067d350e30be82fe51750df45c891224297fa52b98191b6ce8a1b650d338e9439433d0ce7f5970235b96cd433d28635b9255036c0da5ca4be70dc8be523fc8fe00f50cb09b87764bb50bb5139f6250e4f878bc9d352ccd3021a945d3174948e42e97c5174c5d26028b323e1980d2ccd7c6174980a8c697422cc93a13e1cd6e5f14af72bd8f85174ce7a52385d25f14b3319690ba52391522a790ca60390ce5e296e67f5926e0a48a2233b99ae35fa2d60e6861600e8b31433d0ba669948d42ec5d260290ba35b980d42ed0ba49b915233b90ce360a2d67b09032600867259f87a25d050cf174980a33b9152786a2d6267903230e98025fa967e064890e23350bb174980a4548d6e603899e5fa85d26028d6e6038cee09b9e1a8b5903230e980259f819224388ce8a145d31748e9e60345d31749e1649b45d342e85d27a3967d174c5d2432cd6e60245d342e85d22e39741174c7760d982c64e88c36174a35542ec33a35b980a2a290ba42fd8de87150bb454800a2e3875e5e283028c5980e4e8840a5b950b71bc815229950b330c91c942bcc3247650ab024a2c9428d582152453b8919209148c53a1489191426c6ca351508f599963e47d930a595965a244940140ecbce787503735c88e5138ca0a253a03d037c0de13884d240d44e340e9c810bbc4e27e082c503ec2ee03e50871939d59420d9fa71384fe71d507f2b9908541ec3da244927a5e594024eb50736a7863e698506f024905f7bc9f86351505b0789b9d415c0b22da9fe1414d9621349949387c7de387504b7439a521379d65411dd5e69284de74148b353988b2537503f13284f674b503b03784c6716503774a84c2758502f6e79bca1309be123bc7da1f788ee00f4c470b184e3311902e13884c613e9c45138dc621389c3540bcc467e6850685a4ed33b482c523cc7da1f7803e24c88f1409caf22ec8cdd361c13a361502304e84b523cc8ee8258c5e33c88f1401cc3a52083da5254ff329e8ff1400d23e48c4fff544951654383da5424e1f1f68e1e00f4fab317803e83b4fa75e9936e25b9245292ca962924f9f24483753e5d81a5fe98220f6980d3d9d6fa5bb97060f696e13c4c1ee0468c893b4d0023b48f1213290053c4ced274c84f668d4ed313e84fe1339a252f3c0422f34bab2ea9b11397c56672e4e33253a341387c93223c4e1b24f8e5d370c03a009826136fc23e29fa13260f42a32e58e7506cc1b20a84dbb28284d9346c2023548d1a6fd4d8701f817d354c2026f54d1b1309ba51becd1a1be9ba613b99ed346db9688899e5331d6224c1823247c44d73ff84d512ac4aa8ba8caf053835d136ca8e64b84d9262ca8e2624c9f7469a3a13f9d492fccbf213284e66d64bf367184ce676497b12b84aa2b892fd136d2de25e44d713584da14293d9136d9f61369a1d2f3c02e05f4bab1d084ce6c94b7b2de8be12dbde464184b6700aa041020c0820944b6308d8b2d2d7cb562274b2f1f989127c14b1b1369b591d0db3e6ce84f26c345f31d085f1291c26e27b8375267cd7e21644d73ff9c6274484d6695495325487361c6936d254d3421c896bd251d5525158762519431712c8cf212b831629948eb2f39e0921bd40a3ea886e1de8786516486f89f9449019c13e019485b2868cee42348071cd823e7b287fb79394c11fbcb2201b87ed1efc0b22da84327f8443f2c6843e779470f3328cad1c2c05686a46c308f8325188d66650696265a49636842931d17ecd1a8ce448b133855a7bb848916adf767de89d62789289169cde6265a33d15cc026799456b0bf94d114ec23e08b925514bc02a3e942970a58f95148c2364df45138098c822cf8b3a25e445b32c9fa5112c00e23a42f342682f1109cb82209440b08b8afd0f4c53a7e482c50efc53e31182c50ebd96210c9d650e6c95a552425f15d85d5095cbea0e640b710b80b5055c5120b1413300d9e35049c15a406408b25389b6269a0f21fe808a21b40bb2e185ae1054077112a0bd01ac1020134003000988e01d9582000988e01d80866298956253895a62f80ba62d806a6128d6a63285a6117986a7cd896263088a254e96e610b863e62798aa19d861d) (ReplayFast.packedGroup 6 0x2b5873608f888e275840a2498a7e7a38b8e0b4945658e82fa575a29e37985fe79f8f52099804a2a8974a06097562448c563eb973d0b4c40a249888e2b5823e7a38b9e1cd81ba842941e1db94922cb948a287893e0448c9a242949a3f491ce0b48bc23ef4c9b3269f0617287e266493d52efc7567ee4ad7223840a2498a7e51082fa2b5962a2ef88fa5be88c25bb4bbf249840a51082fa2e396ae56c9e7e3d3888e2b5962a4368a7e5bb88c27e596fa52b96e12b5c92610294420be888e7a396be1daa16e23e96ae5be91e25bb488f102892606e8a7e5c194a608f873684282fa5d89eca3798dee79f8ace2ef97aa2b5899685b969a012981e22398112efc40a5c18926529a10a2e39761249cbbe2758e3a249823e06e840a29f897e16081b223e8cae362971a5d58c465d24d8b1cd823e2e6979e5e4890a2cb9f0632697861f885ca664951932bd6525a1968e311cb6e8454b9b17a8b992efc92638e840a5d881ba25f85825a681b25ea9fae2e6c2fe1cd955d2bfe1163798fe63a28f5929bcbda8754927102970606e83721608ed65af96fa24982263a0a1563568c3a3d94927275840a29f8e2e17f8f5241896ed223d4c2264888e5ff48c321e890a78b488f1f88a1e04489263e3485b3158fad201cc361dc888d170d63a30d941d16dc4aa6f245ab20489062e641b306c971a1db965106ec40a16a921e16d92460bf81ba2a28fba49a880649d45ab278885a06e840a29f8b8e2bf8dca00285aa1d78a6e519948a230949116ac1ba216a16e102895e1c5872236d946632c85aa1fd8fa516dcb8e21645ab17090ca59441bb102885a340a16e06e928a48791fe08f873638e8fd246f927e0be95d616d804906ec85a340895e096840a16a82322bf83822e78b8e86b8d5e25481ba310875e6bd91e61d69442519940281686721ae890232c912e40d4aff38e885b10286ad0d8cf5241841bb5ea85c252941b31d9876258e40f71ed80f60d8803e06c40f71ed80f606e89ca0da481b1e98d6114fde6e1e989ca60d440b1029e1a315803e3138a2233b853e1b38819212de360468cad1b3c69e00f8a2233b8bd234786ce66a89560a3861514fc40a7868c5600f86a22888cee14f881b35f8d2914fde1a3608c5600f8bbe3478c6e66a86e21bd853e0f18c4514fc53e42a85450a3c03a0a390911e3c53e8678545169c4d6406440b3a78409127c81a4be440b257825a360875e102833a0e091e61e3849e2e3869a1a08672212823e1699af66b99af218e875a6b88c320d49b01212de1a315803e3168cee48689d6267921a47c9216483819224388c91e3de1a315803e1c5873a1cd90b235f8d45127c33a33ba1c60e0895e096849e08f8fd66bd449f360875e4799e1a315803e316921a275899e48691f248092161e3920d102cd82257825a1028b8e1ec83821a6868219c90e22129ae66bc849e6bd484b1c88736509449f7868c5600f8c5a1d68c326c0884a0d49ae218e8d7e6c143530d48f6e7d09aea66d9afa6bb8552127484b50193ca1729aed102d0d21028afe1a99e1a315803e35f8bd67868cee8a4885a2748c5630e895e0968a7e2128d8a08f90e61d68c3232489027c18aa24008f5217fa115362d21648383da484484b486924249992720bf8805102de1a315803e3138c42102871642e440b1a99e1a1028cb23348cca362904e0bf9cb1102c2322788bd67868c5630e895e0968cee29f885a439875a30c8c92240910621294022a88fda3d482762eb8409212c232445884a3be8de609d94be5d1973a8769751445d7825e68aaa5e3510708c89e229f91062a88fda3d3899a09d94be5a99ee25a851075bd96de2aa96e9439cc5a3159b72351a19630ca19a6da82c66d19b6e20c85c659e9672242966d434c95e0968cee79b838243490e308f823246b50d37868c5600f8c4e3108fd66bd90bb1ce82c630c90993f5de1a36086e61b887560b182026c08d36315803e31393e230f42bb06482ba012440b1029711169c2fa1694f4b82083bd169deca1698f493d6c66215486d1395ca5e0d74ddf1c887365ae4aff1c887364814a4709b82fa08c8a7e3f5832921dc87a0648e562669e0d1ebcdde84545371eb8d81102ca7e488970e1f98f5908bc53629190ce08b92865a594a21dd887608b90ce4a18a4614d969652887764329e7e3aa840a8d58366584440b14d8a4608b928643394a25a58776102887721d9821102c22e14d8a464a190ce52896964328e023ed892a6068dca42fa1ae5fe8c3a43c422f4338a4614d822e46d91fa0be8d6e4a0892a2a28dca49e8e96498819226b910508bd0ce291853608b8d6e5a4949e0be877610296fd08bc9fa29190ce14d8afe08b8b8e44883660b1a3563aa8eb279f8ea243290b908bcafe24a90e24458a8a37290be86b8c3a1748a824478eaa379a3560b19fce1c5832a08b90d25bc96da09b90e544bcc2e2f18c91448c76e1dd944d447de7e52f90ca525a1da52051171d987765174aff50582fa2a28e96)) (q (ReplayFast.packedGroup 6 0x1a4ad30259e492b1cd6e01a47b334287b12afcc4e3108c5600f8b051b2de1a3108c4e8b5803e1b2496b015816d236ca52236487f33ba1551f7cbca7ff476727e8ac5144c9e225a43233ed856d06cc2863d18c35061ccfa871406b01a87b20618a8a06c9c0208b41b327f806b1f781b21ec832206197a621f975e1d9806a5a58a7617482fe14494a20dc88fa5c0840a0898e82855a31e3e541b31d98abe0a48372041830a28287b201a832221f8b6e391824a3b5803e06581b2594a24e0138d5a0678f3e6a98e6632041b321f806a0c887b22af87662828b6e3b5803e391822629d8e2e37b8e6e06c87b21d9963a58aa24e78186aa3568cb28638ad106cc7b21d98abe21f8a0a2db822629d8e2e17f8f523ab8de652f806a0c881b20dc82920418ed600f81962a38b028d582c630c8d4229b8fc63558c8a32089021158aa26a9898e27981825fb9e325fc4b031ec86a92afc06a21f83221ee8b9e88f487f1ec81862f0887e38e94a121fc7b20c881862f097a60bf806a5a585d229d851323088fa606406b85b887e2af83221ec8a8e1d98a0a2e78c5a87185122708cfe33ea1723cf8fbe3de9ffe1d69fc224f849a3c885c230299a2221824a01a4abf25f876521fc3221d987b2061917217480da25f94a230d9e7e316a1c623e8f4e3cf981a322906224f89e65fe47df1ec818660891761f78b9a0c887b245d8186608887e1eea23d21fc76606187b26088a0a45d83220a4837221781060c2908a2db875a223824a0b78c32893804e3568c8206789c2399a13d1f7e16e1ec83225ea876625f94a65d8828630d8dfe3b697061c1de12338a1c50c8cb8e0c842bb27982b9170e00280785410cbc7a62afa23d0c8c7661c1858229d832e1ec8b9e7a383220bea29e1f78a8e80da0220b1a1fe3799e7e30d85c209988c2060975623d887e8c147df1eca29e0cb8a8e80882c65d2873a1ec8c3679f8eaa8d496850c8de8e2e78a761d9832e282894e1ec9442515941e1cd876e2a3a23e422a03680886ea1b882c6299a24e8d58d5a3ab8fbe3bb887e524949a059832224295d11c1c7660cb8a0a1ec91765d885821f794a60be8c361dca0ae3809e7e7a38fb63aa969a8d585ca58595462ba981e1c198112bacc5624c8d5a3098c891c1c19221e856e5ff893e2f68a86323880e1c1456f21e856d1c1cc3a234432f1ec81866088a7617487660cb975e2f994a20bea1ca85b8c565a588c2606432f1ec81865c087366088a76174876616094a20be8c3637e85fe7a3a1fe0cb9696584815a2308c328088bbe1d59f9e6069562294956624c8fd23fb87050bcc2920dc830a0bc47ab2ba8b021ea476706187b208b87662f0cb9e2e6cd023568c4e3108b8e4228aff88294d5290ca4223448ff1d582c51f7c7b245d871642247671ec86ad1c8c7da1f788fd102c5ea1d987222bf84092dbc2920dc9df92b3ccd6477a0891ecce9e1ec4a2f47a8b05264c77282b49270df9e851f5ddf687647b323b81861ec8ace1a78b6e28b8ace1748a762e38d828b587d61d7803e249a2ba2644b6f2e68a2f2b3949e0bea2d685b8a2e60596923c28e0a0124acf2db8ace2888cee3609e1a8b5a1c63108c4e00f86ca7b44b9b1749066786a2d626790052b3cb9a0be85d229d8cee3609e1a8b590321d78c3a3108c4e00f86ca249899e8a487368ae92622b389d20ae92792e6c5d2513943a46d89ee4608ea23d5a2d641894952dbd49e5d68c363808fb628b4ad72a085d128bd016786a2d62678c3a60590f25fd48ef3358a0633b9e1a52a89c5223c6e2391484f00f893223b47e32818d2915bc90615b46db1d7a2b9102c7621f3840a3aa8a2e1b647d71c887e10c8c1660c847b353181863718d8278699a61ec87d617480da2e7a2d6213888e2499fd62648d7e2888c4e33b86ce34a4acf5a283da59d49938b59e1a30e907a2679261249e2d67868c3a5bc899e0f696d9223e2d67868c3a26790e9213e2d67868c3a360875e37796fe5e89692605899e17a97f68768efe3c08f0a3a38eda3ae95591f8c7365ad47d733b894e2818a8e33589828229e7a34a87d63b3884e0a487e11fecbb232347e338e8cee79b8e463568a062538d2a80493e21a983062ff427b29f8279127c10e2a199922f6849d0c8c32217f8eae8d547af0a086ad066c2fa0bf946501ac19a01a432b08c83291eacfaa1f79f5200f479f1fe83211d4c9b22728d29102c7221eb43433478d450cad1e61f082fa29f832a37b8ea239042d355394310a0c7aa6fe427b1d494c106ec30e1e794b1061c1ba785840a24981ba0ab8a7e22389d62b5823e1cd82d223e8b6e2e68bc20be95d63798dee17f9e7e2b38f522648aa232b87d21f889021dd804a0d082665d59166601828209e818686b8b2e1fa889235e97f2368811221999920398c6e54f85ca65c4bc308f89d629f8bc12e6e10a3bd941e2e694652dbc40a249888e2b587360b488fa08f89d629fa16e2f0a10a57597562db97492f0d4665268c4652442d3) (ReplayFast.packedGroup 6 0x2fa8b221f190951cdc54e017874a3848e4e1759d6a55c9d6d1acc6b27149c8e6ad85764af46b312f805e39987462c29ee61cd8e223848d9639386b21d047472df893e0d08be11d0dd6a1d19d6d1cec4be1159c2673a957273b47376b795726b646b30979db21f19e6101cc07237d468f1598aba175868e1ac46df0188b1682c9fda8284667224866505cc06e22595da05c46232d29e91173d3124e781924a945c327892f116dc1166648bda7fc456b4c49316241930d04cc13202e45432a28d4d138c8b629944932ea87421308b190f5c2026c043670809c110caca0a64b92de6eb41b33358259052cea27d8406b53497dd012c1b2340a1e206c8d020ca806a01282ae05287b235b8b8e3578dde1d7836658990d650f92ea2e6822d0d9c32a06c804a01a89fa0ab814a1eca20641a94622e682fe534822d0cace3a06c431b0a7830652c41b301282ae296404b2b18049034cc3a0f6404b0c680d2012a16e1ce87360528dde052806a5aa958a1248ce61dc85e606c404b0ca831a03482fa1ce873605290d65628c322ba8a6e012432b0c6832a0528b8e377432b03482fa0c68736052806a5aa94fe8c99625034c31a1cd80d2052943d0c6c32a0c683661a583d5012d6265bd96ea01296dd0f5cd028788d020528b8e2e78fd22e683d6138878a53f85ca58944e355085ca5a443d7052964e0be83d61e282fa0528b8a58981925bd43d76058db25a443670c6814a034943e01a814a034906a2e38b9a518856a527431b0c6832a05287b20d986de7a383d65aa90ee1e2975a2a38a0a52e9032138908a80da18e3cf83fa164875a55a8c0a170888653b99a10f5c06a1ec8ce60a18c361dc8dfe3b6866e0f584e32e78c5a40c8cfa3cf9fc23228bc655a84e21d6908a81d44e312685ba072846215043671b7832a043814a0348b9e0d987ba13896aa1e2a23e5d644e38718ce21ee8b9e052a1a60a18c362018dfe3b6866e0f5a23e80686222f1846e17183b70ed82c50d9c0d22e7832a05283665aa878a5d68a0a2a3a23e422a0221b886e613895a50d9c14a869806a0be8ce60a18c362018dfa37f8e0238285fe2eb8f3a3b68fb619b83660b185c687f96810d9cb9e01a814a2a68c328088bbe29b8a6a2a38cb22ba9f661888d121598366252878a25989a220b96dd0d9c5d25fd856e605431b05280d20d994520ca806a50f831a16d946239c949e2828a8e518943e41a903280d908a33f8cfa8638fbe3cf8f7a1d694861269fc232c89f21708b9666893ea0898a350c6c14a034943e0d9945241a806a1ec85b65188e725278c5a40ca03633f8f3e7f0831a32245b77a3836705280d2506806a514832a50f85ce17193fe16d949e39c865651883960d9875682d45b741aa23e16d87b9173c14a034943e514806a41a85ce1ee946239ca23e52745cf0ca814a034943e506876e01a85b6527983e3cb8eba79045b741a8a0a2a3908a88fa0221b886e64ff84e3136a24e3568f3e13884d512ac9f258b40d33ad80d1102c10687e40d3034832a0a485820dc873a12f84aa080875a16d9c120f7dbe212f84c21329b9e7c499e9036ce82092821d034cac638e832a0f782c601a814a1ec8dde102971643b96aa0bf8c3253480da2828b6e0b780d1102c2c6173806a1b7810e0528dde23e8b9e30c8a6e10296260348765102c2fe01a814a0dc8a7e7d9840a5b796f65ba96fe20489061f9827a089887e3568c3a1d8cf2640aa1d9102c5121d8814a01a85ea39c840a17497f6605822621f8d5a30ea1da3bf8f023c28e8e3b68eba1b486621549e4129fcb9e034476739c9691173c06a339814a37787b25ae910a443911223e8c325e686aa0438a6e5e0978e27c8a8221e890603497a232f8e7608f8a923c985ce7e940d30a483720c2885e04189c64748fc63d8804e2708c820678e6603446df1ec86a9173c5ee7c2447f34b847e1b743df16083290d9c06a1cd8df10a2c3de0a2432b01a832a2ff8d6e05287b240792420d98b9a08b878a4864367052806a48a8702486432b052806a35b8b0246e428b0a2866d0b4cb96875414b0d989fe1ec82d22a29c0208b82fa052832a2a28fba0ce920e24a90be485a16e47c804a48443670d990fa2a582c627f87b20b48a8a700822e29f814a1d988061739e8e1718cc52a5c9fe1ec82d22a29c02291822d1d9cb8e480451329f8ad50b4ce7a3c78dca0df876627f87b208b814a46b82d214447673c7837e39e892a27f87b208b894a372814a01a942646b942e50d8b8e2a5881250887663748fe1269d12e0b1414b27f87b2052878a785822d052de162ff8a8a01a89fe1ec822e60f8f2e3668cbe08f89de1cd94d237ca05a0bd815a39e91b20ac90be2508e960358d02269814a07b4bff1ec90fd012c04a06483230c88e012f9c5c68c44b031ec90cd296c7b21ab485f0dc885d236ca5a23647ab1ea8dd922fcade40947db01888bd144ca7e14447ab1f687a910fc05e10f47ef22887ed1c3ccea1c34ab70188ab51e2c78a))) (q (q (ReplayFast.packedGroup 6 0x7ab8da615680b21ce811e6ad9c8271f88921a3455b1569925097dd6a71499627589d5e20d8665095cc8a1fa825e662825664947eb7148886658457741b803215d874f2fa8c9115dc3be23c813a00c8bb62f18bce1fa9ff60b1841a1d3825e15d47eb04e8c0281c84b62c185a235195627a047571fa8789095cb2631d8ad2663997e09583851d3c756658468720ea35a37d455b0e1997d0d0c55a1a140f32f48b9603c40331d3834200c87ee30e83a23518cd6324804a53c952a875893208f951e5488aaa54948bf75a99627599d5e226cb0e20e806241547ef0d08c921d38c3a00c83a20128d4632ca1d624c951e41d953254895264228f2654a47eb7c983891d3c34232047477309cea1cd87ee70940f324c951e54895263518cd632c80f254a43430d080321d187ea31d89720e8804a1d39f4222695211fac7460e8804a00c907628d474700c87ea1d1425f152825e32247eb1fa874d1d1c746152488775a8b2675b8c8a072817e6b084be4bda09d1d3c3a2012952e41d9f56548874e2f894ae24f95262429dc51fbc05e4ae47eb15283be04e815a0e8804a54b907654c8d467d5908a80689ea32c952254a874e2f894ae549890a3818b221fa87ee24f817a32285a252d47ef05f893e12f9e62720474775a83a201290763519f564229522864874e7578be2224893e75846b30769c110ebc3ae10b842a661403300c86b21d18c920799bb51d1c6b200c95821529c26076a30d1acc032730993e1ec87da0d08b4225c9bb615198a21aa86ba0b382ea2de893e2e38f1100cc03222180321ac841e1d185491acc8861ac40331088b4a00c842e10a9986351a18202488061fb40330e89d6a3518396012a18200c80a202486aa7579a4222897ce5b18b9a19585d11fbcb4263a998a3519f4265f882e2c88c1e3e69ebe1fb862620a895e22f8be12d2cb4a10b842a0d099852d2d96210c834275944231ec84227144ae302ca2dd0f0c3c60f08ae23ca4b1b14892092b6d666012931d2b2cb86817840e00d8b8e78d40732da883a01c4a9b2a69dba20f997d2a6c83220d9985226e1ba226889269943a315083a1259c5a231943a325983a23108c56313803e4264a5b0e09be1108c42265849738678d45259cb1a75a83a23168c56351803e3d8896625c8a9a8678d662964a9b78f8b0125cc966315803e3d88cb23169d6a10687662d58d665598abe7579d4e32587d22c8839225c9d662289a422a6889e74084be2fb9e223e48ada2da844673049733158c3a31d8bda7588b8a22489711d9dd6a0ef854a714a0728648b2612f9d5e0e18e223658ea63078c162248aca7588c767598ba620e87652c6cb4a2c68bff2508c912d2cd461b28b491e3c78e3514beb15281de11b4b4b2c68d4632c83a230e8c5a3158d4e2a38bea2d28c2687585ca2e24beb0e88d463158d4e2a38cb230e8a6e2fa4b1b2c68c5a0e84b1b0e88b722ff8c3631183be2e78b19311cb7242aa2ca15180322c64c3731d9f562dc8be23728b4a3108c562e78d4e2938c2617293824dd937a8068fbe24286ba39980fa738842a6604c274b692ca35b92d52ffcd4632c83a230e8bd629b8c563538a8a2a38beb2e289722fa93c24ec93ba3c993952facd6e4e68bab0f693b52e2d3724e193764df8f264de4b4b4c8930a35b931d1e3c3be1e38ff52c6cc024264b030ef8c023d24ad702e846d2b1ddba6b39f1e7374a9b145a0712a5cf32202455b1569abe1549ab9156c55a3974a7f2dc8b422f84a5b75788a26904a37356908a35189a333e9f7125cc94a4ea49674ea9376252cd6e4e943a30e88c81221cd6a35143a30e88c8a24f9ede22183420e88b422f88af235188c789288c5214cd662149dfd231df7223186b9221c4620e8482f63a998a228997d151c5463b448078cd98e91f6c44210a9ce51e2dd2e772848a6b546b31db85490e8c3a215285776f881e232243a31e283a1123c4f277243a30e886b20ef848e1ec875610d841a12f8b526ad9c8a152813a6e781e272087da7059c7d0e8c54a15d83a11d1c1da6e745770778c890e8c48e0e89c8e10d998d0e8cc8a201848e1ec854a0ef8c822b4882e7229c7e6ad8bea2c885761d19c7a1f183a120bc54a12384360789911201c48e1ec841a0ef9bbe32047b34f78436107993d1e2cc8a07785491dbc1da6f847670779961123cc8a123854a07881de644475764984f266247471648e651b7c83a1b7448f320854a1238c891ceddc6722805e03a882a20d87f276f425f2b4825e1d146b377384f2723448f1ac848e1ce87471d082c613c9059123cad212f825e7149d6e017874a3839efe82781ca6b0425f12f848e072825e6b79c8e15985d601789721d2425f09c8e2a7bf8e12392811e0979ab5123ddce7228272017848e1d247371cd9c251acd05a1ac873a0b184f21d0c1e2704473b0789be11cddcc213c9ce91acc4be1ce81ca1ac9cc27099cea73b9aba047897209746b312f8ad20ef86b215385921cd9c527229c7e7239c7a) (ReplayFast.packedGroup 6 0x4d093324cb93363c99339178d2a64ad81324aa8f2606945972a29c02250888243f45931748c1a466456b0c0887514cc76a8c844af1f989da20487610fbc7e629e83ed122d1a64db93b64e687d63734453222a06510fc2763398045103c226260852109ec7161038a8a3ee9c02012871639e843e113827a1e782fa0bf81668959459113c95e01282322c6443f012924a04c9efa5b0440f012924e39e8a4651b43ef2048f690f2c3024d743a3171a31246743574c68be64eb434308b93bd0add3222f993b5097c2fa09b825d09acb9631f425f278929208c82b5069d47601292ad04cd46a01292a103cc2fa516401f6ea9c0a1939b99004c012640863600740cf08b937d032c83e835843d006c0ce03c80ca00680c282e85b204c81ca323401b03380ca03c801a06985321658269069c0ca033859603c801a0e883d104cc01a03380ca03c8c322d4a03a0f440f303280f200680ce04c826a0f4413330c956d03fcd0288040e32a68489032c0ca00680e203f80ce2e18c5a42b840d03fc0ca03880ce0068b8631c81ee82f859a03f83d1038c0e2032c01a38780c9042c1a6244890a5ec40e3033801a31c845207b8c5a0388c2a2e18e1e47684161a0a01903cc446033c0ce316801a03c810a097853214981da04c425f00680ce316825e0f480e20b183ee33c83ae0538a663168c722f28c2a34ca01a56d8d71097c10a03c801a03fcb4e02180fd042c0f20338c5a006810a14c8526097826b0718131097c0ce316801a04285260568c6e09780f231c8bca3158c0e0d094ea538908a22c410b00680ce03c8c722f28c5631681ee07e810a0f48c32825410b2d3a01a0d58ebe03fcc320f240f30338c56316801a31c8c6e03f852604281c204581da09a80f2149834212f866615a804a113426b00680ce03f845e042cc6e7db846d03fc0ce3158c5a0068c6e042826a11b83d203f81ce04681462bd81bd09ac45e09a444f596a236599426b00680ce3168c560428c722f28b4e8068c7230c85e1042c01a0338c722f28c4e3158c5a2fd81ee07c811603f810a20985920f48c2a30c8f3e30f815212b89561138f8609a459300680ce31c8591199dd626b49dc27c79ce1189c9560158d5d17ecc6a00f8965178c1fa0d58ebe417426b2938269164c45e07b457707ca0c607b455b5f9804a4f0421b0868615122ddc2660883a76d44671329a690a7c29e8c0444f20780163df44232cd88e50fbcc127a39ed50facbfa0c543bf00b86150ebd89663384ee614425f0eb825e73043a330ca039097c3ae1f6993d095c84e03241a75ee89065f5413330c80f340b82c5038cc3200640cf213801a032cf3e356403b10887b273040331648131006c01a033844600c8c5a0068b862c08b8e10580aa00e80ce0328c9215281de03c8a9605e84be8758c5600f841a0e8804a35186ca422a2fe1ab876609882ae1789b163949eae36980e215640f3033801a11183bd033c01a00c8c5a2b2878d032c01a115801a00c8c5a82e8aca009a2ca0ef40330068c8232280ca151854a1139bbe1c8893e00c801a152844e2df8b422f885460978ff5032c01a32084563209f56322893e0068b7e2f880f282ea0da03380ca33d8d4617e8d4d03cc01a32083a20128c8a7d58b7e24f8be203c82560e981e207783ea069869e2969b9e10d99110fac2560068c823229f562df893e2f8884e83291da097c49a4264257320801a0ef844e42a41232e1a2d20fa407f86080a2231403382e80268b2401b00c8122006845e152401b048801a0778c91006c12201f801a73a9cc20e8804a00c841a1198bc62f69c261cd8b26798880201e9cdd048c01a73a9cc20e8804a00c841a64f812211b9ce60959a0e13f85e23949ebe8ab9cde29b9edd095c032048846e0069cea730841a32483a672e848a0729ab9048c01a64f83a2012803210684621d1411f2798f9d01bc6f60914057299a1360539e35006c3a200c841a04785461528a6e0158d0a2f593023209ede117804a22f857601b81d682584be1788e520069ebe36981222b89ffa0959dba2da8b0e2e842578ab9c0d048d98665f8b6a2c58ba1015c11e1528032117803229b811e152839615183a2012841a0958c827b788be15d806e825811a12f85e23949ebe369812202c805603882ae43f4123012998a20b997e18997ce19596c501bc57601283ee2b185e201b8e523938da6048825e2b8883a772a2c66b5425f09799850fbc80613f81667729ada76f85660fb457769b9a7263a889a699425704780321188549047c3a201280321068a6e15d84be04785167b7825632481ca077834222f878a1d5825f7c798f9095c11e1188031047c0321d3857612f803229b83a2012841a1fc825607081ca09785e23949eae7af8da615680b21ce811e7208ab671f425715d803229b87f20ef817a05d84be0e8804a1068e1e095810e07781da3228c021db85e23949eae2ed841a535825a6c5874a6e7425729b87f20e8804a106825631d825e1788e52)) (q (ReplayFast.packedGroup 6 0x2aac4be81c4a9b12fa0952a5c4be7e24a8712f9ded202c4be202448712f84852a0c4be7ad4a5b12f9ea5291c4be7a64a3712f9f0d28cc4be77c43b30ec82c514ac52a0b1451714582c5147c51e0b14a2f12f9e25126c49a0b1449712582c50f1c4be0f1417f12f817d12dc4be12d44b312f84b1289cc2e0b1417705d82c505ec17a0b14a1b1cc87cd25ec4be740a0ea862897a67f40030008a1a13184c26254a1b63384d26244a131588601267e0460349fad1dec77a13d84c6638477b63984de652450b7719c8213c9d6113bc63613b850a1de498330087d9065cb9e06546cf2e786cd058cb9e05842bf2e782bd09ecb9e09e468f2e7868d108cb9e108440b2e7840925ccb9e28b49672e78ae924dcb9e42648f32e78d71239cb9e26748c72e7a019230cb9e30f48bf2e79ff522ccb9e422489b2e79ba1224cb9e7b0488f2e799a9221cb9e89c48732e7a2bd217cb9e53548532e7a305213cb9e89348472e7a17120bcb9e85d48072e7a15d005cb9e00548032e795cd1fbcb9e3cf47eb2e78fbd1f6cb9e2c1404f2e7804d123c7da721848e75947db1f684ea1419d891f6dcaa13e9c5d094c4c6647409f094825a02793f91f5d46e01292a51f2c4ce13998e51b6c83a1b647b37559a621329d211eac5621b6479f2fc9b3d13bd08275584ee698478f7f999b91e2d8923fe98411dec4f268f476f72d84fe68147678549a2d1d8cb9e2ee475b24d880114cc71a14c474f4c1804a587474b5b4804a4cf44931d7800a21b43cf1249c3a18f9c490acc2360ac43670f383651cfc7ca00644837139c6618f9b110f7c20270483de6f2445b012929a1dd930509dc2767d241970dc81620d681950f8c482116804a0f847275f2804a4e942c30b0858a1b3ce3a2e3a16e164908a3108afd1b1d77a198c04a4db46531cf87261cc935d16ad3ce012928d162ca0a253829a34189ce2e08d59160c51e7d1447f536804a4af445b4b2871a4b143e31ca95050f3ca121318d510efc2fa87c433309d8e1628c8f5d0b4c3be0f342bf3ef8d5d0a8cae6187429755180d24b6428b34f8f75057c4fe758414b7e59e523fc40d30a5832e0528296282828a034804a43d80da25f885e38e908a0a8875a2238c32893815d0a5c29616081490a5c28a0348a9e012977a5dc96b20af89ea60f823e32f8c323b58e3a2eb976a5db970a3f282f24fa82d25d9428b6698406052427f08f8b2d087cbbe0b141630a483720a540d32a780d238e88ee0528a0a79e821e3ad8c322718cce2af8d62057cd5a2708a0a0a483720c28b9e0418b6e320824a0b78e6611640d32a786be087814a30c8e3a10180d229b86a9034ca9e3ad8e3a0878c320528a7601283723b585aa44a91265ed97e25b3972a17496625f4872a17a877a21e80d20578846823858a163909e1b4415f1de85ea1ca8ce60bf8efe3c085fe39a8e8e3b68332194847e3e886620a281620578cba32d827e0f840d30528372089887e0348d5916ac04a16a823e1b186ce39c97be0bc97d91b3d71e0bc97251b1c04a5f38e725c845ab5b596c25b196ca12b82f230e822621f8d59101ca221b28cee8b586ce34a42f32aaa0fe16a421f1af875a1b18019036ce82092811224f991a0a483720418a0a0c2885e1ea80da0878a861a084050a8c3720a882f1116d102013421f013821e440427b0a48279101d3c639584050a8c2920c18e860d7861a06a8af232a828d09ec35e84f8871052ce3a05299a61ab414b1d282a238e8a9e0af814a240827a2e78c322718f62322427b2a7874a0af82a238e804a1d3822e116970a09e9779116c04a0bf9fd61ca94d25cc42a31d2804a402845a66987a6357853e2bd925e33881d68068c2a80d8c920a89255116c04a38e874a1d8845a3b592511d8ce3a1d5c8ee1ab445b012922648b85ea1ca8a7614892562758e724979e1a30e845a4928aaa493445b1168a1a33b8d2a2f786a51d2d0ce012920a33b8e3a5a788ee5b3a06e1d28fd25b2474f052890230c8b31052c9ee0128ac25008f5605297090afc04a0af875a1cf80191d2c90a5b147472f4a1d512bc90612b43ef24183ed1b7c59a2a5444311086dd1cec8527b7412316681211cdc03e36d46cf2ec86cd127c696127472300f8a251c2ca72230428f256828d1bdca8e2b346db10c87091a3cd3630a8c2240d46672728dd635745e34d3934a0f69351165c90a21d45933fa8d6115ad72e0129355122d47a01292b10d0c5c66f9427b0128cbe39c904e48b403f785848a012871600f8a8209e856a27f85920d0925606996ce1b68d81164c48a15a827a1c58e9e012947e291925d15ace3a53186ad09ec48a0128d0a09e89fe033427b09e848900fc92a00f848a012856a8c597cd15ac48a012924e15a848a0128d0a1c58a4651b8e3a0ab86ad15ac94277f85d1122ca8a3ee9c0224a8f062508e9627f888226b8d5a357903230e875e165875a30c8d4232c8b8a1788666164848a1a3931a4eb936686c85691a3e21e4658f264674667) (ReplayFast.packedGroup 6 0x985f634784461a8869a3458d220c38c820aa8c910c3c30e09042ab29782aa27388de16d84251a7d9967749dd61ef9cf119bcb7226040ef3f79a4a6958b222b080866398a96671805217d841a09984621119a52682883a02c8bbe3e08f8a3b18daa03b466b01292d635b92d9198c6522f2872e1c7932918dc636019464f5cb80d24d141f32a681f118ecd4218dca8e2d445ff79f8f4e3808fb6418898e78c4357099857e0d5804a54191ee54a45eb3b78d29179c6a62f586ad003c2ca0b8800d170c6aa1ab82de11b45bf6cb8636734417320c8b1605c458f029804d12ac7ba21b84a9120c482135c4d66d0863a6d744d718d908512ac4d612a401f007a1066c1457f4a3829a4b242775828eca09d457b1fa86d514dc03e83342b70ad85bd14cdc5a75486366d444d71359c9218f9c69135c64e18d9d9d12adb626c6863a6df43d70f59ca671b863e6c743d70f59da618d9b89108d34617a935d0f5c63a1939b650e8d37a0a692a90e6c29a4e0435700f93d20a6952d0d0c39a61d986618d987d0c0d5ca1ab42f770c9b0a18f9c210aec57a18042a700f83810a6c2a60a683420d583020ae869e35b8d0201293223f493b61c293a90aec2a60a68d02356834235b804a09982ba4698e3e31386ce4ef42bb0a986be09083560d0830201282664f986ca8b588e627182f638f93924c682ba4eb42f7012918646782ba465429b0ce82a61af83561ee83420a6804a36082f50d5ce7e85b83550d0c3420a6803e15a869e10882a60f5803e0a6856a0d0804a09991a214c85ca0e8442300f829a15a85360d043a31a692d50d0c29a00f834285b85690d0c2a61af829a0ce803e15a859231386ce00f804a4ee8726099834232f83a20a986be1da83d64f9803e01287160c0833a16488fa30e93b20648f264e58a6e28e92d50f5c03e2b643a30a986be0904343012803e4f042b71a085b9048e1ca34081221c442a70a98b8e0ad42a70ad82a60d083570a6804a00f856a0bdcd6e4d642b70a984060ad804a35b936d0adc04a00f93690a9c03e0a98bb235b82a60a682b639fa16e5c642b70a9833a164849230e8c560bd88e60ad83a20d5923a48c83da48d43a3591964a0f696410d5c26e09982a61c585ca1f38eaa3ac9e7e3a8a34a8a185c25e542f735b82a619842b71648c5630e803e36088e61ee869a3ff42a70ad8b8e0a942b70a6804a35b8b8e4d69e1a8b588e630e85e10a9c29a00f85690a6c29a012826600f82a60ad93c21c088fe4da42b70a9829a0998286196833a0128d6e23f936e7b18dfe3b687050a9ccee0a6865a0ce88fe871429b0a6824236086e22248266090829a0ce82a60ad895e08d8d821b886e600f8382096868e0f542a7090829a012871678682a631583a246142b70ad88ee0a642b7090829a01287167a3a2d60d5429b0bd87160a68d6e01282b60d3cc5624c8d5a27091d63238422322434336086e2224429b0a682f77a382410a6c29a090834236082660a18772012803e1c58ada4f085c68c48ce628689924ec8eaa0bd9e7e3f9a21219a818217987122b188f50d0c2660a18772196833a012803e1c587ba1b886e62b68382171a31228693b23aa9e7e3f9a21222493c2339866e15f858e3159d150a6c65a0ce803e0a687ba1b886e62b68342224865a1aa803e0128ada17193c21a38ce60d082861dc8a6e4e589f213593ba17f887e3f48d5a4ec8c3a12a8192204834e8ac8a4117fc03e1c987fe2d487e68549a49135c94e2598a8e2008066135434317182661dc865a012803e4688a1a3ac8ea217087564ee429b1dc803e0d08ad9099c03e1d282662f880d20a682fa1a487162e3969e23f9e8e587a25a37e85fe87996c5099c692099829a292c0d24ca42671a48bea5b589ea5ac932a090826685b969e0a1877e0dd89024f989d73168c89099c692587833a16486925ac87824ca8bea5b589ea275826679f8f4e31596ca41896c5275c69206488fa5b243632758a4a0d84beb1a48be733b9e1a3f488e630e96ca5b183da5b04a9321e8a9230382f12f8d32a1a4cd6e01293427868c3a8b588e64cd932e0f693310a6c03e50f942a35b944278688e68b58c3a50b94320f69435048c29a1a486960484bd33589f562f3cc020af4bcb4c9804a5ac4bbf2c38b6a10c8ba512dcc0212d4bbb5dd8bb301293692e8dd72733857a7444b9f47a83152e6cc9e76384e669647b373f87b21399a3d2e4cb921f647bf2c5883a1ef4b8b2b29d3512fc4be408412312f81210f0c4be0f04b8712f8d850fac4be0fa4b7b12fa0e11b7c4be1b745b712f85b50cac4be0ca496712f8db90b1c9660b14b5f12f8c11161c4be1614b5312f90392d2c4be4764b3312fa3812c9c4be386406712f80652c6c4be2d7431712f8315136c4be1364b0712f8bcd207c4be2074b0312fa0e92bfc4be7b54aeb12fa2192b4c4be3dc4acf12f956d17dc4be17d489f12f889d2b2c4be8bc4ac712f8cf12b0c4be7e147231c882c5201c8060b14ab712fa0e5)))) (q (q (q (ReplayFast.packedGroup 6 0x34781ca0ad85ba11586a917dcd3a34d90123148c5e312885e2d99e1e084888a299453b54b804a4b5450b2c084fb1b986ee1bc8b9d0f7c04a1038539003c00e17d4317142831613e84ea72843c70f783c519ecc9229f8c89189c7c20064607294860330287ea35645f7208a13d17bc6ee090412b04a952d09acc0e09a45cb41c99d9150c6e2090450320e8f8a36a8ae10ebc3ae251947e1df97310ebc9465de43670d983ae13d8502624451b12d85ed134c03e15044b73008bf60bb4467461919e45f917a464918e06485ca18143670d983ad0f7d04613284f674943c741184c668b423b68c823a69b436761384ea610436374a846675842530e484ea09499210c9c01e099421b34989ce19e821908ac22a0f742a32a2900e2a9423b1319a5108cc3224ca422b0d9822a13d84ea1319b927db99e108adbc213784d26799f6e6e5420708183c600b82a1063cb5e00a8519062cd4a3328cd212d8faa1fe40e70c880e650a8e7a29296d1039c3224ca80e617d83222f996d1039c5f60be826600683225b496d627a88b25b196ce180831e03996c20528ef232c96ca3518c5609540e70c8826617d96d25b588b25b382fa27a860208e822a08c920a5b190c6430882a24f81120c996ca41883622428f4e28f818a064818e35d874e36780e600146030c8826622c96ce5b18b2e5b083265b2890a3d09f020598cb24fb432720b8a5224842330c8826617d96d222c96ce5b182fa0ce82ae08c838209683262cb9b825b0818224f885a87b9afd17dc32217d96b2785920a2509dfe5b389e24ca844e0be86021d3a16e7ea969d180c78247945f70c89e16482932a2509dfe5b39e8e2e3874e7f2969d11dc1462d7445b171871e11d89790d2c87a242877606485fe0d2a02e266a28d0c8c04a0c886924cf432301285f64a69e16462933224a93360998a8a37288464cb845a0c8930517dc04a17d8e7a4cf45f7099804a2a78d6e006934266986ca19893ed0a7c30a0a788bd048c79a04845ef82082ed177c0621ef457b32987d9141c84e80d8ca62af440736086ca2239e1a33b8d2a31b8d461b8867210185e5015c5a201544db33e8625127ca1e12741b717493ae4e4a1b206d432306483228a244b72308d4d11ed7b2012938d0e4d052648427309c99650e2d7be01293990c5c31676142eb0e283920ba99210e4c4f213e99250e2d97264d84ea66243171419c590bac50665842ab13a9c9909cc4ea64a420b13a9c9505bda9213e9a4d04ac0d24b240ef02c816e09c40734e180d25f9405373386da762402717d8462111802634d82aa1068ac2021805200a8b1a2a58d3a11e831603b9cce01c8ee61b99d5675c865e1af407311e80722e38a3503bc20a2c68d362a58ac200a805202185f610682aa00984461188d3a11e831603b8fde139812a7439cb61ef9d0504ac20a2a58b1a2b0802a014808617d841a0aa8d3600984461188d3a11e83163f78ee61b982ea04a84b609942eb61b9b4e6ca9b5647a860215384b104aca962c68ac200a805202185f610682aa34d8026111846234e847a0c5838a0ba81290e2c04a0828b1a34d8a962b0802a014808617d841a0aa8026111846234e847a0c580ee3f7803e0ba98d2228894a1a142eb2d582e9082cb562a58b1a2b0802a014808617d841a0aa8d3600984461188d3a11e831665c87ca08282ea65243173f7826615e8ee61b983160e284fe0e498da63b87c630186ce2b1438b66584da64143173f7857a1b982660c5869e17b85621a8838a7bf8e4a1f185dd1a8c2661369b8d17bc2666cd84db1f184b7148840e13685761ab44132c5883a2da8562104431713f84b647a831615385ee69e9a121809a7517bc4fe1b586a217b99d11b5c5ee67546cf1488c82314885d1a8c54e13f860266f85ef3208c521f1885e14844b713f985e6169846284985511ec5f61188d362b0802a291807212d8c810e4d82a299420b60c8a6504ad8d6299407317d84621118d361068ac202180523f78b1a15e80ee1eca15204a84e61db8b222289d0e01c994904acd363f78b1a03ba1521f4839217d8462111841a2b0808601482662a5879e74499727339d8a082812a20e80b22da8b161af8d8e25a85ee0e2847a3cd457b15e84fe1b3457b15e9a3663d9a8a6859a9615485b720e8b162da841115ec4ce1db876668c87be638457726ba2810bacc06296857a2b1402717d8b561a8896637885b60ba85f611886a20aa8ac2021802a0098fde2c6803e2d58d3a2598afa3378af232886d615d88268cb45770dca32e29988e223585751b5c86a2059fb516dc5f61188d360aa8ac20218a9626f8d3a299802a32488da32042ab34d82a90cac4ce1db876668a9a3228498e10aacb1a0aa830e00f82420e086f28d842ab0aa8a560ca85f62c68afa28b84623208ac22d58cde3288a5e009844616d8c9224c84268cba3611b3c4ca8549d4672f87be65746bf17d841a2b080863f78b1a03b997275f9cce76280b2620883a25a42ab2b0802e) (ReplayFast.packedGroup 6 0x1388fe35881223fa81660b6a1ae1aa846a3998d5a33e89c22728bc62f681ba34e84da33783060d68fb209e41bb063822600c84d601388fe35881223fa81662e5875e3568ce286b93e611c826600f871635089c629a81ba012820e37a86c6267838a1b48e924ea41bb00c84d6099803e01c8dea06e418f01388fe35881223fa8032135a1ae35689ae2db412386b804e23f8d5a33e861a27089ca35893e6126859e1fa8122320804e125803213581564f9851e2ce8b3e1aa84e6040846a088858d048cd621678032013851e04882de07a412335887b614d4033013812238e815606386ca00c418f4338121059c04e4f98c81048c04e23f816614b825a8be8a8e01388fe4f989c60488cda1268281059c166063867219f8d5d063c04e23f81568b880321ab416700f804e0e08156099801e05986ca1ab416701393e600f838223f81560d082660078d3a04fa1ae85b9e35048c4e278da1b5027e1460918d5d013c09e013802609086e63608b8e3578d622028cfe33e8c021f68b3a170409f090804e0098d36027826617b81221e283fd048c4ee1e3409f027804f0138241027c09e09086e63608afa7a38581027c94e34d8cda3338d3a090850a3ea85b5013c6e636084ba05586e60138a3216f94ba12c404f12e81568dc804e1b98b8e0c08d5d013c4ba05586e60138a3216f84b20b6809d013c4ba0558fde0e586ee1b98266013815a7a3818e0f08d623578aca30e8c022a689ae1fa89860a988ea1a182b613f8c5604885f60c683a20f685d21738431048c2661c5804a05985d219597cd013c4ba055804e1af86ad013c4ba05582661bb83a68dc8fde26286f21b9a14e08f8d623578aca04886de3008a9a27087ea23a831a07ba13e0ee85f68bd869e240804e2798aa21288f522eb85620a685c64a545634dd938689a937d08fc6ee09984ba055832a1a483961b9803e0128b8e1aa84461a7823e12997de34380d27a39a1a6a085620c3423f01282661c5823e19599ca67399be197973112ecb8e12e46bf1bc803e0e087ae5558a9a075847632244bb12e86e636044bb12e88fe1aa86ae1b98d621b78617043846d12ec6e636086aa1b98d623578c022f187e900cd3e61358d8233b86e67868c0204685a200c84e612e87ba01086164f887621a989b2349835e11b81e64c046a302682d5032c05e032467726b9f1918fc13a05f45cb12993ba35b937d16ec6c61cb871e4e1410b042804a2ac43430d0826506cc4d606c44e72958d41135ca2210144bf2339e71120c4be152443b3338cda1f6423b08e903e41244336b29ac62589aa10ebca5e29586fe20741f307c8c850e6dc066c0863e706431b00f839a12242f7120831a0bd842e16e431b135843a10786750c4c29a527430f505829a59842bb02685a50adc312172420726d89562e441bb4df80d25f740533f782420eb830e1b88b9a8dc820601481ba6879a526929a4663982ba68241bb2c784e68549cb6743994a10c82b5014da5675f99722e88051027c03e0e0831a02781b9048c6ba04886a91a7da3e696863e671469369799d618f9a99027c9b20274687043a36d0ebc2660c38b9a1ec863e0eb46776cc9cd618f9cf517dc1320a6937116fc52e2598b6516edcae6c8863e71c45b7322893242d43cb0e08d190bfc94e37840f30f282fe03c43cb0f2929d162c03e1c5820e06985d25f7937e7bd890a4464557099871653444db34e8b3a09289ba78a87e9092cd5a092866e22d84d9085c2161b8a14635745031868caa871420f01284a635b93b904fc13e083901913ec03e012829a4ad8d6e12244a74ef804a5f844135f3804a4ea43ff7a38d3a13e43fb16f9c290ebcbf26ce43130c4841a11884460fe83ae66c9de273e9dde1049dd90fedb8e6e19b7a6419b3620e87a90ebc63e7689daa7369d9a10499790c4dd8e6d6863e755430f3f78026099830e0c48bf213390726a286e269f85568dc98f60819a1610a85b66a5832b1188ad1081c67611182050c4c0260c38fde0999a3632799c218f9a221b8a3720c48ad208186760ca431311884460ca430f09984ca13f9d4a0c49b3e3f79d3e2ca8aea3f79d3e8dc830e65743133f79d3e2ca863e748a372657830e2b48206751865a19d8b1272f8ec22da84327bfa0a50c3c41a11884467519cbe0adc83a2da85022e942831fa824b17e8d59083c14e79a40830838082092424f034804a51f97320eb8795092e16e09086aa34d90327f08b7633e8b3a11887da12682b6406420f34d8cca3348d1e21c4083020820e0b688fe2a58b5234d86fa23f408308382da23f8a9634d86fa33582821aa8cda083824e0928cce0b280820ad813a129804e1f683fa068a2250a0ccda333820e23f8a9634d858a1f684a60ad85a5083c8fe2a58d3634e825a2538cd63368cce1aba2c208383120ff830e0a043ff14d86f9083c21208382160ff8971020c2de020825a08382163358cda33385ba1ab84a60ff87d916ec212092a2c21c442b734d85f63208c8a)) (q (ReplayFast.packedGroup 6 0x6484bd00cc01238e80263208c42313885e23f8c5630e8c9200f893e00c8072193814e4de937e00dd37612b937100cc03e012820e00c93c24ed838a0f693a900cc04a00f8d6e4ec872612b939500bc6c600acd6e2ee40270038b4200480260bf80322be8cde23f8d3a328885235684620b5804200a802e38e845100cc0260038462333807e00340270038b420048026231803223f8d421818c5a2af88f21ee860e027402700488fe0038b4200c8e3a350860623c84620b4401f00f83125f74013004800e0ca8c82324802600c82421398d422938a8e014809a2a1a23209682622b787120b282e20b68d562378b260a34013007800e0ca8c92078802600c826600482020e6401f003802618e4013003889e2b982422e38b06187400f004812600780ba1ab82da00c93e6169808e08982661c588fe003808203d8d4227184fa03c812229a858a00d8cbe27784227e9400f00480ba04988fe00780324f985a6031821204d8106003a2f9031c12623f801200780ba1ab82da00c93e616980c603f8d623c394460728c89003c6ae0b7800d03fc0c633f812600480324f985a640480fe2a389c6795843903fccfa004812600780ba1ab82e20b2804200c93e61699012370a00e05885c1031c12623f801200780ba1ab82da0b882ca01080324f985a64048d5a35790a611287ba17094462f680c502ec012340a1ae357867202e884e09640bb00c81264f985a600482c23708b66787a1ae4048d024298b820b88e3a00fa0ce85b8fd206f9e960a3401300c81264f9801e099803e00486ae1aea16e2e38e3a03f84fa0e080ba1488a6e6ba9aee6b9855242340bb00780122f086ad004c1264f98032169815a007826600f801221f8d5a30e810201080ba0128fd229b8802083810e35b8cbe4ec93963c993a5043d3aa4f093b64e687e629e810a22a8eea87640bb04088fe0ab803e1c5810e01c86c602e947e04697320669f5e7b1410f0408042043887e23f803e871800e1938e8205393824df93764dc8fd23bc9379053c26600f80d22ee8e725f7410321f82ae00f8e3a0b0869679684fa040814e4e0937e4dd93723f48ef20e8414f23f84fa03c8d5a30e803e00d97de17497b63f483da5f4410313e826602e811a12997ce09f8389004c12623f82ae4f98032169815a00781da07883720408d020b080fe1a58d5e19c8fd200484fa03c8166053401309980120fe83d614c842a32c8355059c03e05580364e083a22429375055d7de5f4890a174414f1c580ba04697da12997ce242a04d040c37204988fe8718126010837200c93e616981c60b388fe09989c233e861a0538a5634e822212a8102201414f049804200c93e616981e20078d421f78cfa07889a633741270078032049814e0558d021ab85a605981e221f416700c812605385a6007815634086ae0108cfa21fa25e32281632f18abd055cd5a357814e04980320998fd2310815609086e21ba85a632483ce0ea8d3a504415700c814e35685a631d8d5e0908b8e07780422d28ad5053c7ee357813f150868d049c1264048635049c24208580321a385a5007c01e13588ee096401f0498d821358032099803e09099a61b883ca0e08d3600741271b281264f980fa00c901a05e81767868cee35084e6293814e38e889a010813e078930104fc35e07081aa067833611b813e0c9414f04993e603e8d82135826600f83820078672140413f2f7842608640fb13580f9049de1a00c93e64068d8233b84d6099803e2e399a61b880420e086ca00793e209685724048a061f89f8e1d88bde2738c62109412300f87165f9824e02e411b00f97e61359259041c03278782ba098400f1ab82920dc830a4f9803225389c628291d2041840a2db8162065800e2988c0a10e40fb06c89c609640bb4ad829a4e140570ed88c5013c50627140431a984d61aa40374f9803209987161958dbe0e5812500cc032135804e23f815604880fa00d80420a48e3a053811a0da85a2212404300d80422b781662b980fa01388fe0488032135815609980ba06e88561aa82e60b78d0285b8d5e22d8ee20bd8d3a0d0805502ec03603e804e00c815618540370108ade01388fe048859a78d803603f8415010c04e23f812230085fa0af9e3600d804282a818e02e404300c804e23f812217e866630082be03e84d6055804204f87ba212814f28086a904fc04e23f812217e9e3622d814e38c8e3a06381b9010c13e01388fe04885fa78d88b60538e322d9804203e8156099809e0bd413f01388fe04885fa78d803213581564f98d3a0bf813d06ec03213582661c585aa15f829a0be95325349529063c69600c40fb0488c0200c804e23f81ba03e86962f185fa1ee82bd03ec04e4f9818e3508a4e0488b7200c84d623f851e1aa8d023158c7603e8f1106ec04e06393e6139803213588fe048811a0a48e3a1aa836e1689e36010809e4f88bc619b418f0488c0201388fe34e8b3a1fa8249059c122300804e4f9885d048c03206384d6) (ReplayFast.packedGroup 6 0x15140df00380dd043c00e22c41070039d35040c00e15240ff003884503ec00e86540f7003882d03bc00e7d540eb00383d1035c00e69940cb0039d25031c00e75740c30038d4d02fc00e66340b70039c7d02cc00e64940af00382ed02ac00e770409f0039d65026c00e758408f00398e9020c00e65840770039d2901ac00e653406700380660579a69019c50e05b406376184f66a4405f5ee80d24dc405b0038229014d50601292c5013c2320c880d25b4403b003851a86b40230038039006c00e75a800e017998a01a9dbe021801a01887d2016804e0149ada07b80ae019a0ba1538c8a16b859a76b9d320bb87c60e3812e2ad85da2018e5207f8021019cc86316a0a9014c00e021805e016804e16c8c860148075006c00e019800e01680c26b680aa017998a01a9dbe018804e771883675a81ee07d801a2ff8a9e0de8b4a020843642a9c89020c0ea16a8dae36a8f16396891a06485d501ac082324800e1d08069020c08601a80962cf808101ac00e017805a013808601a8076772408301e9ea901dc00e1519bbe07b406b0038b96016804e01a9ada16c8c8501ac05e06081ed017c00e01781e6704405f003805e3218076428405f003805a02f804e82a859a1ac8545016c00e73a805a66286b20039cea016998a0179dbe81f9dca75a842e2da804e1528a822ae8081017c00e73a805e0039dca016998a0139d6a10b806a6b681c207381d269c854607c9dc605c8896012952101ac00e10b8b162da80b638d8ea62e98832026405f0039cea016998a0179c8a75a82ee152841e0709ada2e185660e78385017c00e73a805a5609989016c00e016842a75a405b003804e016806a20a805e76f808e772883e026408f021807a3f3405f0038836026405b0038062017805a76f9c8a6dd8b5a28a406b00380b201380ea36b8ea601a9dca177816a76f9f42722406b00380b203a8daa3968dae3c5804e0219dc60068a9e247806a1ce8b4276f889669c8b7a0e99d6a74c8552175407b003807901ac00e021806a01eddfe006406b0039c8a02c80ea3688e1201a807a2c29ee501ec00e72280b203a8da2384854a01a817a0e19eaa76f406b0039d6a0bb854a03b9dce12d84827a38aa9013c00e1069d6a01a9c8a152808e7728bc62f680867a49dc676f807a013998a20d809e0719ada02ba0b23679efe1159cea15983e619685e67858019027c00e704404f003806a013408f003806a15286b20038b960239ada01a854a0bb813a75a998a11b809e1219dce1109dbe02ec09605f409f003808e6b680ae01a9c8a10680ca026c066771408f003806a0148549021c00e01940836b681ce704407700386b101ac00e18280672508019014c1c6704404f1ac854900fc00e2e24037003801a1c68321000c00e2a580020f48b460d98d3220788860fa40032d180362a5863600389560008bfa1f640370038a962d18d3200d863600082fe062852500dcd320238a962d18c7231e80660038aee26e895a000820604e84021494033012a251009c00e0064013351800f00380124f98b4e04f88c5007c26e3d74013009801200380325608c9233b8e3a1b2875217a81e6074829d004c00e00c8086035803e1c58012122831a0a68036342811a097801e23986f500dc03e004848a0a697e60138036007404f0c6803e12282fa15540370038032560804e3204013004800e00c958232489023208c3a00d84d67f08c5601a8c4231384fa00f88fe2178082014406b13e83a24a7930a23f819203c8492233834500dc00e00c95823208c563108c4e7f0801200d84fa00f8c3a324890209988fe2178052033852232f9f0100dc0320048e7e00395823208c4e01d8d821d78c428b5803e0e08c3a3248902035826623f88e61b2885e10180fa1eea2f6274869a19c8aa20e68f4e3d594be3a880360f783526b94037099871611982b206d4033009a2d67868c3a00c804a0a680360c683a223981320f687d500dc03201280267868c3a8b584d6099803e38e88e623b86ca1018d422748a6a00d93b24e587264ee91a208d82f100dc5e200d93ae4e3939e2d8919d00dc036174919a4e2890e09d40372ac83da4e4827646540330099e1a30ea2d6135826600c88e623b840e00d80d24de93720f6937500dc03e5f597ba1c982f25f7403300980127868d821d78c42313a2d639f8cee1358d0a003852a099803e1c5803200d848a046a2ba217851100dc012009a2d61358e7e360875e7868c3a00f8382003852a33b803200d94721d181320f6946d00dca76003852a09987160bea2ba47d9252064834686188cd00cc03e0e093824a7930a0e8919206489ee86188c9009c01200f80263248c822408c3a7f08c4e3108c5623f885e00c84fa014806a0e8937e24f803501ac03e004802632489023208c3a7f08c5623f803213e805203c8c42313885e099871601a808300488fe03c8c8230e8c9224089ea29d82661c58aa25348f4e06997d2174830e52fa1f5014c6c65f9947e5f6966a))) (q (q (ReplayFast.packedGroup 6 0x6fc9bb22da81121459f6e6f09bf63248bee05081ca6aa411300980e61cc804204b810a0ec805a00f8d6e67993e604381626fd87262289be9042c026039812e6e58646190862a6ff9aee3899bdd041c13613c883602d40c720e80c503dc022014400f219800e01740f320e805d033c0ea05a83e900cc6b61178462003401f2e380ce0078d023f497d600c9379033c01e38e810e04280ce122929e06989ea03bd06203d8f51033e16e38e80f204280ce4e089ea29c80ed033e16e38e810e03c810a14480ce0418ad9033c10e06480ce2ee81125f7410b51b80ce5f2410727a80ed033c1060ce80ce04297c285b8b8e043965a5da85d2064811379c80f637e410b04182fa29d89ea00ca16e03b410787388f900cca9e2e3803200940f72eb80d903bc33a34090622428f4e52f8b8e35684920a240cf340937685b8b8e3f4930a03c85964de402b0338029034cf1a00f89ea29d8a9e2a880d2038cc560438156036d83e03940d324f825632240cf01680ce01686ad033c97e036849e1aa40bf3218a9a04640b305c816e02c84c201a409b1de808e020806a15780bd019ca52030403f00f834e033403f019803e0129322034855a026834a10440d325080e20348c3a019803e0129322026877606484127f48f0a382a28a24591a5038ddfe12980d230e806600f804a4c8809a1dd81920ce88ba104887a241805e7858a0e469826e278a28a37f8e023a88fb636488d220388624108ebe65040d3019803e012932202681921049dfe21e84a629e8dca0178812241856e1f989da3bf8f023bb8e9a229826a210409b00f804a4ad802a24f803e01292b6034802a38e809a1e9810679b811204f8675026c09a00f40d300f804a39e92b501cc2fa29d88ce0cf89962669f5a2a8403f00f801f2a28fba007403f03480ce019966a4e1855a01c947e064803e5cca25a17f841100fc0262e3803d034c0ee24b80e24e180f651f891649780d237e8bae042896d034d386019966a8968aae03440ef03881224e1855a00980ee017841279d8f523bb8b2e05287e60c78cb206240e303880ee017411304481161ad40e3129812203d947e019966a4e180e2497892615689e646a82c25cc40e327d812203d947e019966a4e1a1c21568a7633080e1048c92a03b805e156891210440f726a807103bc8163988a5203d403f4e1803e1b140e346a80d31b18b8e5cc40674378065033d3b601297d9019de8e01985ba00940677a3804f4f98c5a85b8d5a3ad80fe7f0818633f8a5203b87da126860100fc72a5b54037052805d007c10e24a801e3a7802a0179e1608b803651b803e51c40377858e9e00d803e5f3924e7be80e500fde1611389062a4403724a97c265d9251007c02a4dd89fe4df8a7a4a78e9e4e19e16464801e039402b38e802a3f08e9e1ab402b00a8122016807100ac10e009802a0348d0a017803e00d85c900fc02a35b806500dc0e2013402b38e802a15a810e00d93825f78e725b4402b01780ce012812200a87a604a832e358803e0878c3a3158a1632c93b24ee8f261c9412b0338d6e048402b033812239e8029033c05e04a935e0348bba3a7837a26a8e3a1cd86c683e91c25db970a32c922e033843e5da412b669853e2bd803e06381c60758a26269867a0404123012805e048812a4f084d2303837a26a85f247093aa4ed8c3a0fb93bd04ace9e66980362ee4123012805e065805a1b187a635893aa30e8c562ea409b2548025017c12a04c805e012809a4d88eb64c38122056872104ac05e048809a017804a785936227f91964e48e3e039409b0178122026805e012892a3a79e8e2e3847a00f838a4c3934a04c85c61dd8ce6785919627f89fa4e4a3120cc80e5026c05e2858121017c09a4929e16017409b017809a27f97b5026d372017873632c809a5338131042ccb21cd409b39e805f4dc809a0178132016838a27a810a5c7828604a965631694ba095875e27589020dd412b02693720178132042971e0bea25a04397ae5ed86c25b0410b85b96560269372017813234082fa3f497ae11e810a21d41230268d6e0168389026c1825ee4053048809a014847e39f8669014c05216a812201292ce026853a0d2866a8b592d1014c122026853a0098d6e0a5819a669871e01441230269522043952a14e812a4f392ca0be8122536802653c83e21b08b8e8969501048e16e0438c5a52e950254a82561d782868b689d5026ce9e78586b901bc09a0208836031405b1018cee0678d5a3108c4e35799a62888e9e1b2821e0488382230805a1c3861201b419f3a780e60668652009419b4f986ca00441972a78035019d3760348725018c0660188019063c81a1e98bce041418b22b8011060c04a4e540e3052864a2cb400f00380e105fc00e189417b003823905dc00e1464173003839105bc00e094416b0038365059c00e0d841630039939057c00e0f1415b0038459053c00e0ba413f0038bd104dc00e0c5412f003873d049c00e12341230038935046c00e) (ReplayFast.packedGroup 5 0x1f593760099659003cc5600689ea2e3802a043800e4a7947203b9475003cc5630e801a7a38b8e00396324d19726064890a01c400f315801a27a9e8e008937a003802746aa25a1fd80e1008c9ea04390623d38f5279f8bae1e8930a0369661006cb8e00a9e8e4e0872651e972e2b68ce60a187860068c3a31597d606483be37e8e022eb8fb60389fd1006c10e5f78256322801224c893e32c801a5f5401f009866200293e600480222d588c600f802e355803a007a1c500ece3a00a402f04380122688d59008c04e4f9803a05d802a164401b011805d005dd7620e9d81003d316012965d000c002006800e83d807a000801a003808e188400f0008026250800e2cc80020098942006800e245801601780222a98042220802d010cbb62df80f500bcb362fe8976149a2b61cd86ae15e83f61e48575008c06e02c80de00b883613080b5006c086322800201080ae006848600880566648051015c13a02e40430068086000804229b8a81010c00e6648ab5006c086006800201780420249ede01b84ce18f802e01a404301780020538136010883e1fc8125010c14e006810601b402f032883601d40030098942005805e0108002006802e018806e20d84fe035404300081020288b5a010875a009404301080020408a8207b8bda02f40430009ede040400300080ea0159ede015805e000808205e8042027883a01f4057015808f24e8025020cc7a015407f02384ca01a40570158c6e00081660208016017806e01f841a0268836027c0d613280c901fc016015800203a8026220873641f807d020c05600080ea1188a81015c00203a8fde0034003000808600cc1ee2a68c8d000c00201780173728025000c00231e81ed000c002009882a27f80f9000cc7a07e847606b81a216781462bf8ace05480261cd82a2220837e2a980020eb801615d8032029404302080c6027402f02084fe023400b00980e61c6805a0028b8e00b400b016800a00980e61c6873205f812e1aa86ae0b6804201293e6004810e32c803e0838d6e4d587262ee8ce61e9848a29b82c60a1805e01193b1010c05671586426d2400b010800a042804200980e61cc812e1a286726f7862e18a86326bb9b966ff8d6a07a81124f98119044c042167810e2d9879a78d8d59042c04200980e61cc817e04b865a6f986721a09bde6ec862e18a86326bb9b966ff86a21459f6e35a9bf26f09bf66438bee2c39f3e0fc404300980e61cc812e042804210683b20b58446)) (q (ReplayFast.packedGroup 3 0x1c83220e8005003c022003801203f80cd003c00a372805e002a372000894200c9ede05e800e20c815d009dd8265b883675e402300480c1007dc9e13a9d81006cf1e002400f000801a00384de655401b02a9a8e1379d41004ca8a002400f6a198f26a3886603c400b016801e0438b8e7a3803e00a800a00689ea0038026008801251d40232e3803e7a3802a27a802600d8d5a2708d621d7802200b937a09580663984037043972a004c2560048c8a32c893e00d402f0be828660e811e79f805e3d380d1009d7221f5937659682566f191a9003c01a27a8b8e00a9e8e0039722) (ReplayFast.packedGroup 2 0x584c60078006655883220f9951007c00200584c6219805e0019d4274e883665640071499f6e0014017219805e00780260059969009c83220f9965007c866009805d001c8660178002001801e00a883665b84ea64c402b0aa9d79001c8660178002001802a20f820a005402b09c8001))))) (q (ReplayFast.packedGroup 1 0xa1c880220008c6e0954003008801a00381e2000809602280121614003006800e07680020788022219805e) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  intro h16 h64 h72 h78 h81 h88 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28040 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z981,(zp true [14,21,59] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R Z1780 u102 102),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z175,(zp true [28,38] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1112,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1112,Z1112⟩,⟨Z2049,(zp false [3,9,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1278,(zp true [21,38,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1514 u125 125),(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1008,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1008,Z1008⟩,⟨Z1858,(zp false [5,17] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [17,20,39] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1144 u88 88),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u72 Z2095 72) 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(zp false [20,39,51] [] 0 0 (by decide)),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,(zp true [11,28,47] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1324,(zp true [22,28,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1540,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1540,Z1540⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [21,22] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1063,(zp true [14,35,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [17,29,39] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z300,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z300,Z300⟩,⟨Z1161,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z2204,(zp false [3,29,39] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3320,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3320,Z3320⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [11,41,47] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u92 Z1391 92),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.2.1.1,(zp false [5,30,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1586,(zp true [28,35,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.1.2.1,(zp false [9,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [25,31] [16] 0 0 (by decide)) u90 90) u96 96),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1096,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨Z2017,(zp false [20,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2967 u62 62),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u72 Z380 72),(zp true [11,19,21] [] 0 0 (by decide)),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1199 u88 88),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3380,(zp false [29,39,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1467,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1467,Z1467⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u64 Z1629 64),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 57 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z986 u81 81),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2744,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2744,Z2744⟩⟩,⟨⟨(R u72 Z185 72),(zp true [28,47] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1126,(zp true [19,28,38] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2060,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2060,Z2060⟩,⟨(R Z3076 u28 28),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1299,(zp true [21,41,59] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1518 u125 125),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z35,Z35⟩,⟨(R u92 Z1023 92),(zp true [14,26,47] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1875,(zp false [5,29] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2820 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1149,(zp true [21,22,28] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,20,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1330 u28 28),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z753,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨(R Z1545 u62 62),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1070,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1070,Z1070⟩,⟨Z1955,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1955,Z1955⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [17,30,57] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z320,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z320,Z320⟩,⟨Z1185,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1185,Z1185⟩,⟨bk43.2.1.1.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3326,(zp false [24,29,30] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1412,(zp true [22,41,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 28 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1609,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z1609,Z1609⟩,⟨Z2626,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z139,Z139⟩,⟨Z1100,(zp true [19,21,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2022,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2022,Z2022⟩,⟨(R u126 Z2983 126),(zp false [18,24,39] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z386 72),(zp true [11,21,28] [] 0 0 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1223 u56 56),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2242,(zp false [5,9,33] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3432,(zp false [30,33,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1487,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1487,Z1487⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2671 120),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,59] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z992,Z992⟩,⟨bk107.1.2.1.1.1,(zp true [41,47,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [17,18,24] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z194,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z194,Z194⟩,⟨Z1130,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1130,Z1130⟩,⟨(R u120 Z2081 120),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u92 Z3094 92),(zp false [20,24,53] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z455,(zp true [11,26,28] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk107.2.2.1.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1522,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1522,Z1522⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,17,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u92 Z1030 92),(zp true [14,28,47] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1885,(zp false [6,20] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u127 Z2827 127),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z265,(zp true [38,47] [32] 0 1 (by decide)),Z265,Z265⟩,⟨Z1153,(zp true [21,22,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2175,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2175,Z2175⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [11,35,41] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1381 u28 28),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [5,24,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 24 1 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1573,(zp true [26,47,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.2.1.2.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [21,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1082,(zp true [14,41,59] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1962,(zp false [18,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z332 72),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1189,(zp true [21,26,41] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R u43 Z2225 43),(zp false [3,39,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,(zp false [24,33,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1459 92),(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R Z2457 u16 16),(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 30 0 (by decide))⟩,⟨⟨Z905,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z905,Z905⟩,⟨(R u127 Z1613 127),(zp true [28,41,47] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R Z2650 u56 56),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1104,(zp true [19,22,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2035,(zp false [3,5,20] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2999,(zp false [18,29,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z394 72),(zp true [11,21,38] [] 0 0 (by decide)),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3439,(zp false [51,53,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1493,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1493,Z1493⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z954,(zp true [14,21,26] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1731,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨Z2678,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z2678,Z2678⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z999,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z999,Z999⟩,⟨Z1849,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [17,18,57] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1140,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨(R u120 (R u72 Z2085 72) 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u126 Z3201 126),(zp false [20,29,53] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,(zp true [11,28,35] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1314,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1314,Z1314⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90) u102 102),Z696,Z696⟩,⟨Z1530,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1530,Z1530⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,18,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [19,21] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨Z1889,(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(zp false [17,24,51] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z273 u8 8),(zp true [41,59] [32] 0 1 (by decide)),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1157,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1157,Z1157⟩,⟨Z2199,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2199,Z2199⟩,⟨(R u64 (R (R Z3289 u56 56) u63 63) 64),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),(R u64 (R (R Z3289 u56 56) u63 63) 64),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(zp true [22,35,38] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.2.1.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 25 4 (by decide))⟩,⟨⟨(R u72 Z808 72),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1578,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1091 u81 81),(zp true [19,21,26] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1967,(zp false [20,30] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2946,(zp false [17,53,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z340,(zp true [11,14,28] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1193,(zp true [21,28,35] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3372,(zp false [29,30,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(zb 31 2 (by decide))⟩,⟨⟨Z921,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨(R u127 Z1617 127),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [26,59] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1108,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1108,Z1108⟩,⟨(R Z2044 u111 111),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1260,(zp true [21,35,59] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨Z613,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1500,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1500,Z1500⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨Z960,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z960,Z960⟩,⟨Z1755,(zp true [35,38,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [11,19] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z983 u81 81),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1781,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u72 Z178 72),(zp true [28,41] [32] 0 1 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1113,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1113,Z1113⟩,⟨Z2050,(zp false [3,9,53] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1279,(zp true [21,38,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1515 u125 125),(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u92 Z1017 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1859,(zp false [5,18] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2816 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1145 u88 88),(zp true [19,47,59] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2102,(zp false [3,18,51] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(zp false [20,51,53] [] 0 0 (by decide)),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z485,(zp true [11,28,59] [] 0 0 (by decide)),Z485,Z485⟩,⟨Z1325,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1325,Z1325⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1541 u62 62),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1064,(zp true [14,35,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨bk109.1.2.1.1.1,(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [17,29,51] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z314,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z314,Z314⟩,⟨Z1163,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1163,Z1163⟩,⟨Z2205,(zp false [3,29,51] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3321,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,41,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1392 92),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk109.2.2.1.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1589,(zp true [28,35,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [25,31] [32] 0 0 (by decide)) u90 90) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1097,(zp true [19,21,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2018,(zp false [20,54] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2971 u62 62),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u72 Z381 72),(zp true [11,21,22] [] 0 0 (by decide)),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1203,(zp true [21,28,59] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3412,(zp false [29,39,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1468,(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96) u102 102),Z1468,Z1468⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [6,23,33] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨(R (R Z931 u81 81) u90 90),(zp true [14,19,21] [] 0 0 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u64 Z1634 64),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z988 u81 81),(zp true [14,22,41] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨bk107.1.1.2.1.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z186 72),(zp true [28,59] [32] 0 1 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1127,(zp true [19,28,47] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R (R Z2072 u8 8) u56 56),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u92 Z3082 92),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [21,47,59] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,18,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 17 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1519,(zp true [26,28,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 39 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u92 Z1024 92),(zp true [14,26,59] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1877,(zp false [5,30] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u127 (R u120 Z2821 120) 127),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z244,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z244,Z244⟩,⟨Z1150,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1150,Z1150⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u127 Z3255 127),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1333 u28 28),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 23 3 (by decide))⟩,⟨⟨Z758,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u126 Z1554 126),(zp true [26,38,59] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [21,37] [16] 0 0 (by decide)) u102 102),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1071,(zp true [14,38,41] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1956,(zp false [17,29] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2893,(zp false [17,33,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z328 72),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1186,(zp true [21,26,35] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,30,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3328,(zp false [24,30,33] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1447 92),(zp true [22,41,59] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 29 0 (by decide))⟩,⟨⟨Z883,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1610,(zp true [28,38,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2628,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z2628,Z2628⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z141,Z141⟩,⟨Z1101,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1101,Z1101⟩,⟨Z2023,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2023,Z2023⟩,⟨(R u126 Z2984 126),(zp false [18,24,51] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u72 Z388 72),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3433,(zp false [30,51,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z602,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1488,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),Z1488,Z1488⟩,⟨bk49.1.1.2.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨Z936,(zp true [14,19,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2672 120),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z993,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z993,Z993⟩,⟨Z1833,(zp false [20] [40,46] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u126 Z2769 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [31,41] [16] 0 0 (by decide)) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1131,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1131,Z1131⟩,⟨(R u72 Z2082 72),(zp false [3,17,29] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u92 Z3098 92),(zp false [20,29,33] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z459,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨(R Z1306 u81 81),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1524,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1524,Z1524⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1031,(zp true [14,28,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1886,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨(R u127 Z2828 127),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z267,(zp true [38,59] [16] 0 0 (by decide)),Z267,Z267⟩,⟨Z1154,(zp true [21,22,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2176,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z2176,Z2176⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [11,35,47] [] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1382 u28 28),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(zp false [5,29,33] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z774 u111 111),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1574,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨bk49.2.1.2.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [21,59] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z1083,(zp true [14,47,59] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1964,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1964,Z1964⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z334 72),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1190,(zp true [21,26,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3353,(zp false [24,39,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z906,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z906,Z906⟩,⟨(R u127 Z1614 127),(zp true [28,41,59] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2651 u56 56),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [26,38] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1105,(zp true [19,22,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2038,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2038,Z2038⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z397 72),(zp true [11,21,41] [] 0 0 (by decide)),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1254,(zp true [21,35,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u92 Z608 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1494,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),Z1494,Z1494⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨Z957,(zp true [14,21,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1742,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨Z2681,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z2681,Z2681⟩,(zb 63 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1001,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1001,Z1001⟩,⟨Z1850,(zp false [3,39] [40] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u126 Z2778 126),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1141,(zp true [19,35,41] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨(R u120 Z2092 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u126 Z3202 126),(zp false [20,33,39] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z475,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z475,Z475⟩,⟨Z1315,(zp true [22,26,47] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk45.1.2.2.1.1,(zp false [5,20,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1531,(zp true [26,35,41] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk113.1.2.2.1.1,(zp false [9,18,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1044,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨Z1890,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨(R u120 Z2872 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z276 72),(zp true [47,59] [32] 0 1 (by decide)),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1158,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1158,Z1158⟩,⟨Z2201,(zp false [3,24,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3317,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3317,Z3317⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1388 92),(zp true [22,35,41] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,30,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 25 5 (by decide))⟩,⟨⟨Z810,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),Z810,Z810⟩,⟨Z1580,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1580,Z1580⟩,⟨bk113.2.1.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1093 u81 81),(zp true [19,21,28] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1969,(zp false [20,33] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2950,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z343,(zp true [11,14,41] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1194,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1194,Z1194⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3373,(zp false [29,33,39] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R (R Z2486 u111 111) u128 128),(zp false [6,17,29] [] 0 0 (by decide)),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(zb 31 4 (by decide))⟩,⟨⟨Z922,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨(R u127 Z1618 127),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u120 Z2661 120),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1109,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1109,Z1109⟩,⟨(R Z2046 u111 111),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1261,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1261,Z1261⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z618,Z618⟩,⟨Z1503,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨Z967,(zp true [14,21,38] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1756,(zp true [35,41,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z984 u81 81),(zp true [14,22,26] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1782 u102 102),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2731 u125 125),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z179 72),(zp true [28,47] [16] 0 0 (by decide)),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1114,(zp true [19,28,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2051,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,⟨Z3052,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1280,(zp true [21,38,59] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1516 u125 125),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2522,(zp false [9,17,18] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1018,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1018,Z1018⟩,⟨Z1862,(zp false [5,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2817 120),(zp false [17,20,57] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1147 u88 88),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(zp false [20,53,57] [] 0 0 (by decide)),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z489,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z489,Z489⟩,⟨Z1326,(zp true [22,28,38] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u45 Z2312 45),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1543 u62 62),(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [21,26] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1065,(zp true [14,35,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R Z1939 u102 102),(R (zp false [15,51] [40] 0 0 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [17,29,53] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z315,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z315,Z315⟩,⟨Z1164,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨Z2206,(zp false [3,29,53] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3322,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [11,47,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1393 92),(zp true [22,38,41] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [5,33,53] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1594 u63 63),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1098,(zp true [19,21,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2020,(zp false [20,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u126 Z2973 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z383 72),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1206,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,9,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3415,(zp false [29,51,53] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1471,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1471,Z1471⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨(R Z932 u81 81),(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u64 Z1640 64),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2669,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z989,(zp true [14,22,47] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2757 u56 56),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z187,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z187,Z187⟩,⟨Z1128,(zp true [19,28,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R (R Z2074 u8 8) u56 56),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨Z3092,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3092,Z3092⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,18,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1520,(zp true [26,28,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk49.1.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1025,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1879,(zp false [5,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z247,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z247,Z247⟩,⟨Z1151,(zp true [21,22,35] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,20,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1360,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 23 4 (by decide))⟩,⟨⟨Z764,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(zp true [26,41,47] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [21,37] [32] 0 0 (by decide)) u102 102),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1072,(zp true [14,38,59] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1959,(zp false [17,53] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.2.2.1.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z329 72),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1187,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1187,Z1187⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3339,(zp false [24,30,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1448 92),(zp true [22,47,59] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 29 1 (by decide))⟩,⟨⟨Z898,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z898,Z898⟩,⟨(R u127 Z1611 127),(zp true [28,38,47] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2642,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z156,Z156⟩,⟨Z1102,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨Z2025,(zp false [3,5,9] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u126 Z2989 126),(zp false [18,24,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z390 72),(zp true [11,21,35] [] 0 0 (by decide)),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3434,(zp false [30,53,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u92 Z603 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1489,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨(R u49 Z2505 49),(zp false [6,29,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 1 (by decide))⟩,⟨⟨Z941,(zp true [14,21,22] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 Z2673 120),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z995,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z995,Z995⟩,⟨Z1837,(zp false [3,5] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [17,18,39] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [31,41] [32] 0 0 (by decide)) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1138,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1138,Z1138⟩,⟨(R u120 Z2083 120),(zp false [3,17,33] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3099 u128 128),(zp false [20,29,39] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z466,(zp true [11,26,47] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1312,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk45.1.2.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1525,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1525,Z1525⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1887,(zp false [9,20] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u127 Z2833 127),(zp false [17,24,30] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R Z270 u8 8),(zp true [38,59] [32] 0 1 (by decide)),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(zp true [21,22,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2177,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z512,(zp true [11,35,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1383 u28 28),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,(zp false [5,29,39] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1575,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1575,Z1575⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [22,25] [32] 0 0 (by decide)) u90 90),Z88,Z88⟩,⟨(R Z1089 u81 81),(zp true [19,21,22] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1965,(zp false [20,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u72 Z335 72),(zp true [11,14,21] [] 0 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1191,(zp true [21,26,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3357,(zp false [24,51,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z559,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R Z2483 u111 111),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(zb 31 0 (by decide))⟩,⟨⟨Z907,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z907,Z907⟩,⟨Z1615,(zp true [28,47,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R Z2653 u56 56),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [26,41] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1106,(zp true [19,22,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2041,(zp false [3,5,29] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(zp true [11,21,47] [] 0 0 (by decide)),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1255,(zp true [21,35,41] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u92 Z610 92),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1495,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1495,Z1495⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 37 0 (by decide))⟩,⟨⟨Z958,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z958,Z958⟩,⟨Z1749,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1749,Z1749⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1002,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1002,Z1002⟩,⟨Z1853,(zp false [3,39] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2787,(zp false [17,20,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1142 u88 88),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2093 72),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 Z3203 126),(zp false [20,33,51] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,(zp true [11,28,38] [] 0 0 (by decide)),Z477,Z477⟩,⟨Z1316,(zp true [22,26,59] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z724,Z724⟩,⟨Z1533,(zp true [26,35,47] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [19,47] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1046,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1046,Z1046⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2878 120),(zp false [17,29,30] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1159,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1159,Z1159⟩,⟨Z2202,(zp false [3,24,53] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3318,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [11,38,41] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u92 Z1389 92),(zp true [22,35,47] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.1.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u72 Z812 72),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1583,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1583,Z1583⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [22,47] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1094 u81 81),(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1996,(zp false [20,39] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2961,(zp false [18,20,29] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨Z346,(zp true [11,14,47] [] 0 0 (by decide)),Z346,Z346⟩,⟨(R Z1197 u88 88),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3375,(zp false [29,33,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨Z925,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z925,Z925⟩,⟨(R Z1619 u96 96),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2663,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [28,35] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1110,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨(R Z2047 u111 111),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [18,53,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(zp true [11,22,41] [] 0 0 (by decide)),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1275,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1275,Z1275⟩,⟨bk43.2.2.1.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1506,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z968,(zp true [14,21,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R Z1778 u102 102),(zp true [35,41,59] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z985 u81 81),(zp true [14,22,28] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1784,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨Z2734,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z184 72),(zp true [28,47] [32] 0 0 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1115,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1115,Z1115⟩,⟨Z2054,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2054,Z2054⟩,⟨(R u64 Z3063 64),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1296,(zp true [21,41,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1517 u125 125),(zp true [26,28,35] [] 0 0 (by decide)),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zp true [14,21] [32] 0 1 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1019,(zp true [14,26,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1866,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1866,Z1866⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1148,(zp true [21,22,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z500,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z500,Z500⟩,⟨Z1327,(zp true [22,28,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z750,Z750⟩,⟨(R Z1544 u62 62),(zp true [26,38,41] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [21,28] [32] 0 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1067,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1067,Z1067⟩,⟨Z1950,(zp false [17,20] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [17,29,54] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z318,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z318,Z318⟩,⟨Z1167,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3325,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1397,(zp true [22,38,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [5,39,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1596 u63 63),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1099,(zp true [19,21,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2021,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2021,Z2021⟩,⟨(R u126 Z2978 126),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u72 Z384 72),(zp true [11,21,26] [] 0 0 (by decide)),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1222 u8 8),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,9,30] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3418,(zp false [29,53,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1477,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2670,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z990,(zp true [14,22,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk107.1.1.2.2.1.1,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z191,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z191,Z191⟩,⟨Z1129,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1129,Z1129⟩,⟨(R (R Z2075 u8 8) u56 56),(zp false [3,17,20] [] 0 0 (by decide)),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u92 Z3093 92),(zp false [20,24,30] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z688,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1521,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨bk49.1.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u92 Z1029 92),(zp true [14,28,41] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1884,(zp false [5,51] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2823 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z256,(zp true [38,41] [32] 0 1 (by decide)),Z256,Z256⟩,⟨Z1152,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1152,Z1152⟩,⟨Z2155,(zp false [3,20,53] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1371,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1572,(zp true [26,41,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1076,(zp true [14,41,47] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1961,(zp false [18,20] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨bk49.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z331 72),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1188,(zp true [21,26,38] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,33,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3351,(zp false [24,30,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1449 92),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2435,(zp false [5,53,57] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 29 2 (by decide))⟩,⟨⟨Z904,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z904,Z904⟩,⟨Z1612,(zp true [28,38,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨Z2648,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [26,28] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1103,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1103,Z1103⟩,⟨Z2028,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2028,Z2028⟩,⟨(R Z2996 u90 90),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u72 Z392 72),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3436,(zp false [33,53,57] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1490,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk113.1.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z953,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z953,Z953⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2674,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z2674,Z2674⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z996,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z996,Z996⟩,⟨Z1840,(zp false [3,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2773 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1139,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨(R u72 Z2084 72),(zp false [3,17,39] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨bk45.2.2.1.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z471,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z471,Z471⟩,⟨Z1313,(zp true [22,26,28] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk45.2.1.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1527,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1527,Z1527⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,18,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1888,Z1888⟩,⟨(R u120 Z2867 120),(zp false [17,24,39] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z272,(zp true [41,47] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1156,(zp true [21,22,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2178,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2178,Z2178⟩,⟨(R u64 Z3283 64),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1577,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1577,Z1577⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1090 u81 81),(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1966,(zp false [20,29] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨(R Z2942 u125 125),(zp false [17,51,57] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u72 Z336 72),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1192,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1192,Z1192⟩,⟨bk107.2.1.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3359,(zp false [29,30,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z565,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(zb 31 1 (by decide))⟩,⟨⟨Z908,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R u127 Z1616 127),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R Z2654 u56 56),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [26,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1107,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1107,Z1107⟩,⟨(R Z2043 u111 111),(zp false [3,5,30] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [18,29,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(zp true [11,21,59] [] 0 0 (by decide)),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1258,(zp true [21,35,47] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1497,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102),Z1497,Z1497⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨Z959,(zp true [14,21,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1754,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1754,Z1754⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1005,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨Z1856,(zp false [3,39] [46] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [17,20,29] [] 0 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1143 u88 88),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u72 Z2094 72) 120),(zp false [3,18,29] [] 0 0 (by decide)),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u126 Z3204 126),(zp false [20,33,53] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z478,(zp true [11,28,41] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1317,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1536,(zp true [26,35,59] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [19,59] [32] 0 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1057,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1057,Z1057⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [17,29,33] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1160,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1160,Z1160⟩,⟨Z2203,(zp false [3,29,33] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3319,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3319,Z3319⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [11,38,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1390 92),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u72 Z821 72),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1584,(zp true [28,35,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [22,59] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1095,(zp true [19,21,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z2006,(zp false [20,51] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2962,(zp false [18,20,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z352,(zp true [11,14,59] [] 0 0 (by decide)),Z352,Z352⟩,⟨(R Z1198 u88 88),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk107.1.2.2.1.1,(zp false [5,9,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3378,(zp false [29,33,53] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1466,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨bk49.1.1.1.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z928,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z928,Z928⟩,⟨Z1627,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R u120 Z2665 120),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1111,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1111,Z1111⟩,⟨(R Z2048 u111 111),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z406,(zp true [11,22,59] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1276,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1276,Z1276⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1509,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 38 1 (by decide))⟩,⟨⟨Z980,(zp true [14,21,47] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R Z1779 u102 102),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
