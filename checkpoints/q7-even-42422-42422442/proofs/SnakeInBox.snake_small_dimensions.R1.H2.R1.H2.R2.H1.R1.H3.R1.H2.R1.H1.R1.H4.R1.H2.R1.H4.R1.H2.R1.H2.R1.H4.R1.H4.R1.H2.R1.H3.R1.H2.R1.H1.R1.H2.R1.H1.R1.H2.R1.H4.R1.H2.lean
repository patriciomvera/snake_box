import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s32052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 417827) (lf 7600869289869380583448) (lf 417827) (lf 417827)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 6936741460621285212172) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 954870333587488792) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 1144013269854748700) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1004410478438940684) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 801728704534691860) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 927820697673220230) (lf 13423370312) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286613) (lf 123155906297886) (lf 33538930286613) (lf 33538930286613)) (node (lf 581655) (lf 1071979318001647654) (lf 581655) (lf 581655)) (node (lf 1121531563521933528) (lf 103364830920760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 7084360451406527102992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12684976283) (lf 15033172014) (lf 12684976283) (lf 12684976283)) (node (lf 6510321749) (lf 765699906710355976) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 9002812842170206535722) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 9371873843126332932172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 1062926485121597452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 286748) (lf 2885787659) (lf 2885787659)) (node (lf 7449468971) (lf 1117004865827602460) (lf 7449468971) (lf 7449468971)) (node (lf 131405532717199) (lf 1004406080526581774) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 765693304271880212) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 1144037463741677664) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573461) (lf 7822239236948668891180) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 1099000916034355242) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148555360443678942) (lf 9002758795676143108132) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946378259) (lf 9371810759746200797200) (lf 1946378259) (lf 1946378259)) (node (lf 35738221912093) (lf 105565196386356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 8707709954294892953608) (lf 1827023) (lf 1827023)) (node (lf 3244337) (lf 9003083058147849257002) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 11141415048) (lf 810734797835190300) (lf 11141415048) (lf 11141415048)) (node (lf 12101532535098123534344) (lf 139653010145376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16712016073) (lf 6936642382528994508814) (lf 16712016073) (lf 16712016073))) (node (node (lf 42333143965709) (lf 107215269134382) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461201) (lf 9371720695450234617886) (lf 4362461201) (lf 4362461201)) (node (lf 1843401) (lf 116009886548010) (lf 1843401) (lf 1843401)) (node (lf 1117027414004498644) (lf 1098959680723943444) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801187861) (lf 864770297587531792) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 8265096202707324796972) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 1004410481660166204) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 846766893926121508) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 711652306021744664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638307647519) (lf 7379562420672666271798) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 666609714423037964) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1071960072789655608) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 878307490117713936) (lf 2617434119) (lf 2617434119)) (node (lf 3020251149) (lf 1116987273641295900) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 1071979315988381704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 8560054940210190172174) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 1008913531129298998) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 9371765731446508404766) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 122606552809508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 765703206855852070) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 774698303832293392) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 1144014369366392878) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 720652915320127496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326229) (lf 6936741474914936373286) (lf 3326229) (lf 3326229))) (node (node (lf 106113677910161) (lf 7527046284777389129752) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592317) (lf 9371954895824997842998) (lf 4362592317) (lf 4362592317)) (node (lf 7852597349) (lf 1062937482385784844) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 9003083069142965534782) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 8707628891700623392780) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907719) (lf 1144021517937393688) (lf 9731907719) (lf 9731907719)) (node (lf 103915460010125) (lf 900825483422728220) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1062972117002059788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1044923084413141012) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1144026463994478627) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 819749693805674540) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 950362886877184042) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 129753110380600) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954929301) (lf 9371756716550672252944) (lf 88520954929301) (lf 88520954929301)) (node (lf 16845889715) (lf 7084369478396991160372) (lf 16845889715) (lf 16845889715)) (node (lf 6241820701) (lf 6936714436824497684488) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 1098971775351849002) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3260781) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 112160387203096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 139651667968076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 8560136003903971360780) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403029131) (lf 139651063988252) (lf 10403029131) (lf 10403029131)) (node (lf 4228243471) (lf 14227767324) (lf 4228243471) (lf 4228243471)) (node (lf 15101190345) (lf 1071979316391034894) (lf 15101190345) (lf 15101190345)) (node (lf 66528305913909) (lf 8707628896098669903892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 17047249022) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 1062972119552196658) (lf 8120901717) (lf 8120901717)) (node (lf 9408965512754617893054) (lf 7010528450110397169700) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 8265060158517142978576) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 9150503893848021368884) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 720654015100207116) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162419) (lf 9002857882564526833714) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 15570600072) (lf 918821190502694940) (lf 15570600072) (lf 15570600072)) (node (lf 15638012101) (lf 630578720192692232) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 765699907113009166) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 123158389325870) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 167128854790160) (lf 1008893184392413214) (lf 167128854790160) (lf 167128854790160)) (node (lf 1008919579920498832) (lf 14966587448) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1103514964915290292) (lf 9002857866071852417044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235091) (lf 1008885487810871312) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 1071972722408276028) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 1098968476816965668) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282395) (lf 918817891967795224) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8559955859918876213260) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 1099005860212703288) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 105557411610652) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124504285601153092) (lf 122606285062156) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1639370194458083372) (lf 9002812826777043746830) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 1062965521542905892) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 1071947981517602854) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 7600833256674315042832) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023605) (lf 1144019866924613678) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 6936606350433440595976) (lf 2056413) (lf 2056413)) (node (lf 3473689) (lf 7010609516003201613862) (lf 3473689) (lf 3473689))) (node (node (lf 123705863905425) (lf 9150359763266782461976) (lf 123705863905425) (lf 123705863905425)) (node (lf 532543) (lf 7600959383852160712768) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 6567779557548658819084) (lf 7315693637) (lf 7315693637)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 7822239225953552613400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 113263120072776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 6936777489418304241676) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 100066497314844) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 1008911876090232860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879339945998) (lf 122606285078542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960233) (lf 6567779561946705330196) (lf 16040960233) (lf 16040960233))) (node (node (lf 1140957193) (lf 13826023502) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 1144008871808188460) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1004410480452206634) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 1044938478381236284) (lf 2056427) (lf 2056427))) (node (node (lf 720660063086346376) (lf 100065222246416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004373065187498) (lf 9150404814656219037748) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832804045) (lf 7010528434717234380808) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8707709972986590625834) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 9150539907251877609496) (lf 12282290311) (lf 12282290311)) (node (lf 15503843527) (lf 139651802185806) (lf 15503843527) (lf 15503843527)) (node (lf 1908967) (lf 7231979437793722482700) (lf 1908967) (lf 1908967))) (node (node (lf 11476787339) (lf 918841536971112478) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 16643981340) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190289) (lf 1004396185324437524) (lf 15101190289) (lf 15101190289)) (node (lf 13724918087123332661300) (lf 7231925398996240449556) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10403094675) (lf 7526956208386795044880) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 7600977387255553949740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288921) (lf 122608163455032) (lf 6510288921) (lf 6510288921)) (node (lf 8120967233) (lf 801730897383931940) (lf 8120967233) (lf 8120967233))) (node (node (lf 10478020865789331144716) (lf 9150512881256066826256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105565801316524) (lf 113261777895476) (lf 105565801316524) (lf 105565801316524)) (node (lf 843877) (lf 7231763265011608305676) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 8707908135768241799218) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 10994736873683535806474) (lf 1116979577059786780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 122606285029384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 882793497424855054) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 12080930868) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 6715425577628246376478) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 122608298491966) (lf 679955) (lf 679955)) (node (lf 8121147447) (lf 765702107344224292) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 6346391609265000529936) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 918833285130780718) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 1062972120760156228) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 8707709969688055742500) (lf 3244301) (lf 3244301))) (node (node (lf 8191075032088930599054) (lf 6641539518842936737816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117047) (lf 9150503894947532996662) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925315) (lf 738678309214519308) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 8560172059089269456956) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 734173610880778264) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 136347495284764) (lf 7315234853) (lf 7315234853)) (node (lf 13758980237) (lf 950352989259120652) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 7231970431693979353102) (lf 15906676941) (lf 15906676941))) (node (node (lf 43432789811215) (lf 1008913531800387648) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 1099000915631702052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 855777398426681386) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546515) (lf 9371720687753653223440) (lf 10671546515) (lf 10671546515)) (node (lf 11511308769138242404404) (lf 1144026463994478638) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1728715) (lf 720654014831771656) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 8781496947082539794470) (lf 3440925) (lf 3440925))) (node (node (lf 1008894837821472912) (lf 819738698689396760) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 532537) (lf 109964048269376) (lf 532537) (lf 532537)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 7527136356769936703512) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 123158724870216) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 9002812825677532119052) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 112163272884252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 1008916274136809500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714439) (lf 1004396184921784334) (lf 16040714439) (lf 16040714439)) (node (lf 15973843176) (lf 8707601874500905631764) (lf 15973843176) (lf 15973843176))) (node (node (lf 9731956877) (lf 15033172003) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 98967589650476) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826967) (lf 1062972119015325738) (lf 1826967) (lf 1826967)) (node (lf 8523735103) (lf 1071961175657136190) (lf 8523735103) (lf 8523735103))) (node (node (lf 972865490711134344) (lf 7600923328666862616592) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372394033306) (lf 7600923348458071916596) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 778319) (lf 9002812823478508863496) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 8707718980185845383210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 9371954879332323426328) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 136353669906516) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016101) (lf 9003056020057410568204) (lf 16712016101) (lf 16712016101))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585063) (lf 7527046288075924013086) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758963857) (lf 1062972117538930708) (lf 13758963857) (lf 13758963857)) (node (lf 136905641205973) (lf 855765297222058004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46730922074131) (lf 774698303697944592) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930803) (lf 9371864818334892130348) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 130856849883192) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 8560090981101837107236) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823350956087) (lf 9371900851529957670964) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 720657313635139596) (lf 942183) (lf 942183)) (node (lf 3211577) (lf 9003074055346641010738) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 107212047613968) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 900814488306286620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 1004400582565707784) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 747675607227482126) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 918841538581725238) (lf 112711552868493) (lf 112711552868493)) (node (lf 11289920812058490978322) (lf 9371756724247253647390) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728659) (lf 950352990869733412) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 855774099891798052) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087250813074) (lf 7526983229984559317008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 1144013269854748718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 1099005866588143720) (lf 679963) (lf 679963)) (node (lf 3522833) (lf 8781695104366632828964) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140077751713934) (lf 86871619387416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9371873831031705026614) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 846764700271607820) (lf 1597603) (lf 1597603)) (node (lf 3539273) (lf 8781695117560772362300) (lf 3539273) (lf 3539273)))) (node (node (node (lf 40133315338247) (lf 878307490654584856) (lf 40133315338247) (lf 40133315338247)) (node (lf 33538124849165) (lf 918833285130780700) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 846753701330124812) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 8560145012202737745934) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365063) (lf 1144021520621748288) (lf 87420906365063) (lf 87420906365063)) (node (lf 29140480991253) (lf 9150512888952648220702) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 950362886608748582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 1071950180540858410) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1008885487811018768) (lf 1253401) (lf 1253401)) (node (lf 12819341467) (lf 1144027563506122798) (lf 12819341467) (lf 12819341467)) (node (lf 1663131) (lf 7010402333927667777544) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 6936777505910978658346) (lf 3408159) (lf 3408159))) (node (node (lf 1008911880453030032) (lf 6715425574329711493144) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115624304800) (lf 7822347334334842257472) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241445) (lf 6936723446222775697420) (lf 15638241445) (lf 15638241445)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9150539929242110165056) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7010528436916257636364) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205143287027277830) (lf 1008913529116033048) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460059277) (lf 918834384642424860) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1044951121422778380) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 87970862792724) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927828394321764490) (lf 1144024269602144328) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524332597) (lf 9371954882630858309662) (lf 64325524332597) (lf 64325524332597)) (node (lf 974871) (lf 950357389318963242) (lf 974871) (lf 974871)) (node (lf 136905708339416) (lf 104464342564920) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560988180) (lf 7527082309176361648144) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845873323) (lf 1144037459110920238) (lf 16845873323) (lf 16845873323)) (node (lf 6510321741) (lf 87970057486344) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 846770192461004842) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 7822320290746845429784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 116561923440716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 1071933684510556172) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 1335324) (lf 5033271307) (lf 5033271307)) (node (lf 4228243495) (lf 13690830876) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092016033906830) (lf 1004407180038225934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 6936741465019331723284) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 16644595832) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 122607492333618) (lf 1777753) (lf 1777753)) (node (lf 1148555360443547838) (lf 6567806592340562624548) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1946378251) (lf 7527172381168909221904) (lf 1946378251) (lf 1946378251)) (node (lf 33538661785629) (lf 7527172400960118521908) (lf 33538661785629) (lf 33538661785629)) (node (lf 2089183) (lf 8781496930589865377800) (lf 2089183) (lf 2089183)) (node (lf 3260721) (lf 846774590507515954) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 15570616484) (lf 819741997224149020) (lf 15570616484) (lf 15570616484)) (node (lf 12101532535098123517960) (lf 139654620758136) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 8707529813608332689422) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 109964249595950) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 819741997224280094) (lf 4362444817) (lf 4362444817)) (node (lf 15101141137) (lf 122606956314666) (lf 15101141137) (lf 15101141137)) (node (lf 1117027414004498612) (lf 7231970434992514236436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840614172431630340) (lf 900799095143366672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 9150539918246993887276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 1044951124644003900) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 774702701744455704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216672815) (lf 7527136373262611120182) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 6936642381429482881036) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1098981670956531768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 7315234859) (lf 11543085084) (lf 7315234859) (lf 7315234859)) (node (lf 1679437) (lf 1099000913752653832) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933164) (lf 8707628892800135020558) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 918828891648401546) (lf 12215148598) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 950362886474530852) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 91270202982438) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579607) (lf 6715389541134645952528) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023607) (lf 927847081589604398) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 6272523563778688778248) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 9002776811174164250662) (lf 3375385) (lf 3375385))) (node (node (lf 123705863954577) (lf 7600833261072361553944) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592317) (lf 136351656640566) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 1071944681640542220) (lf 7047258181) (lf 7047258181)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9371756720948718764056) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 136352327729216) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 8781415867995595816972) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778631) (lf 107212987154460) (lf 10268778631) (lf 10268778631)) (node (lf 130304812884133) (lf 918839882200645660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1071979316256817164) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 1144026463994478659) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 927836086473179180) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 1004406082405629994) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 134151156957240) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954929289) (lf 7084369458605781860368) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819194011) (lf 7527091336166825705524) (lf 12819194011) (lf 12819194011)) (node (lf 6241755165) (lf 6936723444023752441864) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 7010609518202224869418) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 7822347312344609701912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 116562057658446) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311496) (lf 8707709956493916209164) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 11476770955) (lf 107212987285534) (lf 11476770955) (lf 11476770955)) (node (lf 7449600047) (lf 1144030862041055260) (lf 7449600047) (lf 7449600047)) (node (lf 1695945) (lf 116009215361044) (lf 1695945) (lf 1695945)) (node (lf 13724918087124272316468) (lf 9002776801278559600660) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 684626310076760080) (lf 3422724115) (lf 3422724115)) (node (lf 846776247694688404) (lf 7600959372857044434988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385241) (lf 1098994319501459506) (lf 5973385241) (lf 5973385241)) (node (lf 8523817057) (lf 8560054952304818077732) (lf 8523817057) (lf 8523817057))) (node (node (lf 1269907) (lf 9150503874056812068880) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 15101304993) (lf 6124958620587021942796) (lf 15101304993) (lf 15101304993)) (node (lf 3227955) (lf 9002866889763781591090) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 927828389891653660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490495625) (lf 1004379691844468744) (lf 13490495625) (lf 13490495625)) (node (lf 7449960491) (lf 87970460139534) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136196747268) (lf 1335342) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1369129474180087824) (lf 1116979577059917854) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1728595) (lf 116011094507580) (lf 1728595) (lf 1728595)) (node (lf 1117027413064843444) (lf 8707745989688981749780) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 117110136283283) (lf 1116971880478375952) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 1071979319478042684) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 7010609514903689986084) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 954846689523630104) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575583) (lf 9150449851752004452406) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 1099008059235991608) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 109955994992668) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249052438445024641036) (lf 950349690724188172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726093) (lf 846754799298215950) (lf 15906726093) (lf 15906726093))) (node (node (lf 43431850270731) (lf 918841539252813888) (lf 43431850270731) (lf 43431850270731)) (node (lf 33538930286643) (lf 8265006123018195828766) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771093) (lf 1062972118612672548) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131113) (lf 801734202898137130) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671562903) (lf 8264916043329066860560) (lf 10671562903) (lf 10671562903)) (node (lf 66524279119897) (lf 927851479636181038) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810587) (lf 7010393326728413020168) (lf 1810587) (lf 1810587)) (node (lf 3522841) (lf 7231970444888118886438) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454617) (lf 94568200896536) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362575929) (lf 7822320312737077985344) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 738667308461096972) (lf 7315693605) (lf 7315693605)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 9150404799263056248856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 9371873840927309676616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 7231925394598193938444) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268844169) (lf 107214597963804) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763674276) (lf 12885426204) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339913230) (lf 1004392886386851854) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1958125) (lf 738671706507608084) (lf 1958125) (lf 1958125))) (node (node (lf 1224988445433233416) (lf 1008922877850550356) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023635) (lf 1044951123436044330) (lf 2023635) (lf 2023635)) (node (lf 2089087) (lf 1062952876890751036) (lf 2089087) (lf 2089087))) (node (node (lf 7969714099905612644488) (lf 9371765723749927010320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004373065187482) (lf 100067638165556) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123160135106764) (lf 8781415865796572561416) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326247) (lf 8781496949281563050026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 116558433779736) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 9150593983432754987092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 8707718963693170966540) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 954870333990141982) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 17046683676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695889) (lf 950362885400789012) (lf 1695889) (lf 1695889)) (node (lf 136905641320661) (lf 8707664924895688933396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 83572547584016) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 122608297689144) (lf 8120901705) (lf 8120901705)) (node (lf 211114286383168) (lf 6936777502612443775012) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 10478164980977407000588) (lf 113259361976336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 9371873829932193398836) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 8559928838321111941132) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 8781695112063214223410) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 10603446300) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1004392885984198664) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1071944681774759950) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289650596080848748562) (lf 7084360459103108497438) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1745107) (lf 129757338665068) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 801730904363253796) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 711647909048991760) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 927840484519739438) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 1099000917779185732) (lf 1007709) (lf 1007709)) (node (lf 3293453) (lf 8781496945983028166692) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 6715326495137909162008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 112162400469046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 765699906978791436) (lf 1925283) (lf 1925283)) (node (lf 3408201) (lf 8707746011679214305340) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 107212584632344) (lf 11208417415) (lf 11208417415)) (node (lf 4094009357) (lf 376860) (lf 4094009357) (lf 4094009357)) (node (lf 130305886871749) (lf 1004396184787566604) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 8560136005003482988558) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863553039) (lf 12886237248) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834789) (lf 9371846796239801221150) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 950352991003951142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121032761) (lf 882798996190953514) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546503) (lf 819734300642885648) (lf 10671546503) (lf 10671546503)) (node (lf 11511308769138242387992) (lf 954876376337989678) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 2056403) (lf 6272532570977943535624) (lf 2056403) (lf 2056403)) (node (lf 3473693) (lf 9002857875967457067046) (lf 3473693) (lf 3473693))) (node (node (lf 1008911880453079192) (lf 864774695634190360) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 7600977398250670227520) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 7600923333064909127704) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 136352864600136) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 846753699786588172) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 116559171977244) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 13422362652) (lf 3154468903) (lf 3154468903)) (node (lf 13893165199) (lf 1004400582968360974) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 9002749779680795328532) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992841) (lf 15033720928) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702859460787) (lf 7379517379178834346028) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 1071972721200316458) (lf 2023623) (lf 2023623)) (node (lf 115457101795695841518534718) (lf 1099005863165591656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972865490711117960) (lf 8265006115321614434320) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548349) (lf 7822284277342989189172) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 846751500763332616) (lf 1040479) (lf 1040479)) (node (lf 3326251) (lf 9002866885365735079978) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 136349643374616) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 9003074034455920082956) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 7600833264370896437278) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843405) (lf 1099000914557960212) (lf 1843405) (lf 1843405)) (node (lf 136905641205941) (lf 882786895388934164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004497941) (lf 79167924437008) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 7822347323339725979692) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 134155384815672) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 8707664933691781955620) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038557708) (lf 9371954874934276915216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356146207) (lf 123157382692916) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 6051198665889813790732) (lf 942187) (lf 942187)) (node (lf 3277113) (lf 855787287454646328) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 918828887084204060) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 950362884595482632) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 6936723447322287325198) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 954863187500105782) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 7600878300367170224158) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1004396186398179364) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1044925284241702948) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230218758660702340) (lf 9150296708473952649232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 864791188308672558) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 1099005867393450088) (lf 1007691) (lf 1007691)) (node (lf 3178773) (lf 9003056033251550101540) (lf 3178773) (lf 3178773))) (node (node (lf 88521357598865) (lf 9371657641756916432920) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551833759) (lf 116560447045686) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 855771899526365196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375437) (lf 8781713131959281877052) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852274697) (lf 900827138058944536) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 927840484519739420) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 950362884863918092) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 9002866869972572291086) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 918844288233209928) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 113260301500446) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 1004406082137194534) (lf 729159) (lf 729159)) (node (lf 1121531563521933528) (lf 1098971778305130538) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759301641) (lf 1116971880478523408) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685041835) (lf 14227767342) (lf 12685041835) (lf 12685041835)) (node (lf 2056347) (lf 720657313366704136) (lf 2056347) (lf 2056347)) (node (lf 3440927) (lf 7231925411090868355114) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 106115624304800) (lf 8265069192104676802624) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443613413) (lf 8781397853597086302220) (lf 16443613413) (lf 16443613413)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7231889365801174908940) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143287027277828) (lf 10939990040) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304812884139) (lf 1008906378532012060) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 1044957718492545036) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 855771900063236116) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394321764486) (lf 954875284275494988) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038938879508502) (lf 116009885696042) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905574121688) (lf 107762877497400) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560988168) (lf 9150395787665754980368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819259563) (lf 16643981358) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 846764700003172360) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 1044928579018096682) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843598311524) (lf 1098955282677432332) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2885804043) (lf 548892) (lf 2885804043) (lf 2885804043)) (node (lf 3154436111) (lf 13825064988) (lf 3154436111) (lf 3154436111)) (node (lf 15101190349) (lf 1044957718626762766) (lf 15101190349) (lf 15101190349)) (node (lf 9224480056519836713138) (lf 7231889370199221420052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 1144050655733727352) (lf 10805715085) (lf 10805715085)) (node (lf 134702859460773) (lf 9371765739143089799212) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 1004406082942500914) (lf 6510288981) (lf 6510288981)) (node (lf 1148555359906676926) (lf 765702100364902436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671579283) (lf 109960827043856) (lf 10671579283) (lf 10671579283)) (node (lf 11658630518499183001628) (lf 7822320306140008218676) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1826975) (lf 9002857859474782650376) (lf 1826975) (lf 1826975)) (node (lf 3309873) (lf 1062947375842525234) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 864777994168942620) (lf 127554490237064) (lf 127554490237064)) (node (lf 110514274869385) (lf 116009886015530) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 738678309348737038) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 112163272884270) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474180087824) (lf 864777994169073694) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1646737) (lf 122607493185586) (lf 1646737) (lf 1646737)) (node (lf 1117027414004367540) (lf 8707709960891962720276) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 83418980840616371454885892) (lf 918813493921284112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 116559775957036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 1062965523153518652) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1062939679261130788) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777367054) (lf 83565970948120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 7600923349557583544374) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 7010429357724455305228) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 1044942872669356088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 1144008871808172060) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1004380791624548364) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429720636300764741676) (lf 6936777490517815869454) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 13087719478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1004406082002976804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 846768000148668454) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 7379472327789397770256) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 1116998268757737518) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810643) (lf 6567671468958578475016) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 6936777503711955402790) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454623) (lf 7822194189957278826520) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592313) (lf 139650191573046) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 1098966279404814348) (lf 7047258149) (lf 7047258149)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 7084369463003828371480) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 139650862661696) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 9002776796880513089548) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 13086605340) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 927847081589604380) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 1098994316951322636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718415) (lf 1098966279941685268) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 1144026468625399884) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299813) (lf 1116987273641312300) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 950363986388828202) (lf 2023641) (lf 2023641)) (node (lf 2089211) (lf 855787294031331388) (lf 2089211) (lf 2089211))) (node (node (lf 88520954912905) (lf 7527091316375616405520) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845889707) (lf 7600878312461798129716) (lf 16845889707) (lf 16845889707)) (node (lf 15101305045) (lf 6567806576947399835656) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 7231970447087142141994) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 113259898847256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302198343) (lf 123159127523406) (lf 5302198343) (lf 5302198343)) (node (lf 1621361843598295112) (lf 8781496932788888633356) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 13624254603) (lf 864780749256523806) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 15033171996) (lf 7449468943) (lf 7449468943)) (node (lf 13893181585) (lf 122606285127700) (lf 13893181585) (lf 13893181585)) (node (lf 112434528969722038816768052) (lf 801722101290909716) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422773267) (lf 6346364587667236257808) (lf 3422773267) (lf 3422773267)) (node (lf 1098981675319574692) (lf 9150485875051465343020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 1099000916571226162) (lf 6510288969) (lf 6510288969)) (node (lf 8523817025) (lf 8707628904894762926116) (lf 8523817025) (lf 8523817025))) (node (node (lf 1269899) (lf 112159850332176) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 15101272225) (lf 639588116658765836) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 8560172053591711318066) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783114616866) (lf 954849988058529820) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119310502109321) (lf 1004380791356112904) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 846764700405825550) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136398098436) (lf 1597486) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 167130062766096) (lf 10603577374) (lf 167130062766096) (lf 167130062766096)) (node (lf 696403) (lf 122608164274236) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 9663905808) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 139649520484396) (lf 135802505322663) (lf 135802505322663)) (node (lf 9150593986187708924056) (lf 1098994320172548156) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326217) (lf 7231970443788607258660) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 10200776728) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 105565330604086) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 8781316788803793485836) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 8707718990081450033212) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 1144021517400522768) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 112155286683676) (lf 4094009381) (lf 4094009381)) (node (lf 12249124504285601103884) (lf 1004392886252634124) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726061) (lf 855761998687174670) (lf 15906726061) (lf 15906726061))) (node (node (lf 43431850270727) (lf 954868685058244672) (lf 43431850270727) (lf 43431850270727)) (node (lf 31339638579237) (lf 9150449838557864919070) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 1071979317867429924) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131097) (lf 93469226237994) (lf 8121131097) (lf 8121131097))) (node (node (lf 10268893319) (lf 9150359758868735950864) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 13422362670) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 8560136018197622521894) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454609) (lf 9371720692151699734552) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362575929) (lf 8265042170506912530496) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 6936714439023520940044) (lf 7852564549) (lf 7852564549)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 100065759117336) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8560090967907697573900) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490069641) (lf 107215269134364) (lf 13490069641) (lf 13490069641)) (node (lf 1062944631225090188) (lf 918844280247222300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 1004393985898496014) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958121) (lf 6936714443421567451156) (lf 1958121) (lf 1958121))) (node (node (lf 79724190736521) (lf 14228676692) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 7600869300864496861228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728663) (lf 1044957720505810986) (lf 1728663) (lf 1728663)) (node (lf 8523833455) (lf 1071960076145508412) (lf 8523833455) (lf 8523833455))) (node (node (lf 972865490711134356) (lf 7379562399781945344016) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004373065121946) (lf 7379562419573154644020) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826911) (lf 6936777487219280986120) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 9002857878166480322602) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 9371900836136794882072) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 8707745985290935238668) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 10940039198) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585067) (lf 774706000413687838) (lf 61027123585067) (lf 61027123585067)) (node (lf 15101173961) (lf 1004410478975811604) (lf 15101173961) (lf 15101173961)) (node (lf 136905641320629) (lf 9002812830075578630164) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 9371630615761105649680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 9150503889449974857772) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973286937) (lf 127557509644344) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 7010564478907416199204) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038606868) (lf 9371873810140984098832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356211759) (lf 9150539922645040398388) (lf 35738356211759) (lf 35738356211759)) (node (lf 942181) (lf 8707502790911056789516) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 9003056040948131495986) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3277185) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 810742494416699420) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 1004393985495842824) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 6567779558648170446862) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 1144021519816441908) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920813158069854242) (lf 7600869293167915466782) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728707) (lf 130856850292846) (lf 1728707) (lf 1728707)) (node (lf 16712130803) (lf 90170691354660) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 6715326490739862650896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 1116991671687872558) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 1062977070374420584) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 9002857874867945439268) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104910) (lf 7084261376612771282968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9150512902146787754038) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 801728703997820940) (lf 1990851) (lf 1990851)) (node (lf 3424585) (lf 8781532987974186729532) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 139646432821276) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 76971384438796) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 8707709957593427836942) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 13087801408) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834773) (lf 112160789856286) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 1004396186532397094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8120901689) (lf 1044928582776586282) (lf 8120901689) (lf 8120901689))) (node (node (lf 12282224791) (lf 864770297587679248) (lf 12282224791) (lf 12282224791)) (node (lf 12819341491) (lf 1117005965339246638) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 639585917635510280) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 9003083055948826001446) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453079184) (lf 954846689523777560) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115624304800) (lf 9150503900445091135552) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 7822284261949826400280) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 139651399532616) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 882782497342423052) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 116561319460892) (lf 1006739467) (lf 1006739467)) (node (lf 4228243499) (lf 927853678659469340) (lf 4228243499) (lf 4228243499)) (node (lf 16040714383) (lf 122605076414478) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 6936723450620822208532) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956873) (lf 15033172035) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 7527091331768779194412) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 1071979318270083114) (lf 1630359) (lf 1630359)) (node (lf 140204578824383) (lf 6567788577942053109796) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 8265006135112823734324) (lf 35738221977645) (lf 35738221977645)) (node (lf 778271) (lf 7231970428395444469768) (lf 778271) (lf 778271)) (node (lf 3178801) (lf 8707908131370195288106) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 15637733513) (lf 139648178307096) (lf 15637733513) (lf 15637733513)) (node (lf 12101532535098123534404) (lf 136354475212896) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2040041) (lf 720657313769357326) (lf 2040041) (lf 2040041))) (node (node (lf 15944059559941) (lf 107214463729710) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362461229) (lf 9150359766565317345310) (lf 4362461229) (lf 4362461229)) (node (lf 15101173905) (lf 122606553661476) (lf 15101173905) (lf 15101173905)) (node (lf 136905641074869) (lf 1044916484390191124) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 810727101253779472) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 9150512896649229615148) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 1004407183125233724) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 8781451909986754379812) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 136349106503696) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 136351522422836) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326265) (lf 882808885621522488) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2617319431) (lf 107212047761424) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 927836086473162780) (lf 3020251173) (lf 3020251173)) (node (lf 13893197963) (lf 1004406080123928584) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 765690005736996878) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 954870335600754742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 7822239229252087496734) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 950357388916310052) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114783987) (lf 1062939682751217700) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 86871082516496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 1008906378532012078) (lf 31339772813337) (lf 31339772813337)) (node (lf 614427) (lf 1099008066416705644) (lf 614427) (lf 614427)) (node (lf 3277077) (lf 9003074047650059616292) (lf 3277077) (lf 3277077))) (node (node (lf 106113677910169) (lf 6641602569237720039448) (lf 106113677910169) (lf 106113677910169)) (node (lf 1144019871287656606) (lf 9371900852629469298742) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 882793497290637324) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 9003074060844199149628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9739988966106397196292) (lf 918841536568459288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059301) (lf 1116991671687872540) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738445) (lf 846753702135431180) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324303) (lf 738678309751390228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 711647915559436422) (lf 954873085252239432) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 9371873817837565493278) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 1004407181648838694) (lf 729111) (lf 729111)) (node (lf 136905708437736) (lf 97867272749106) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31337759285257) (lf 9664053264) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685041819) (lf 1144030862041055278) (lf 12685041819) (lf 12685041819)) (node (lf 9224371956932425629850) (lf 6272559592575707807752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 8560090984400371990570) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 12953567392) (lf 9150512907644345892928) (lf 12953567392) (lf 12953567392)) (node (lf 15906676933) (lf 6567806579146423091212) (lf 15906676933) (lf 15906676933)) (lf 3539287))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 9150395792063801491480) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 12214255644) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 1062965519932293132) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 882793497827508244) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 13691805772) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 139648580960286) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 122606955462698) (lf 1777875) (lf 1777875)) (node (lf 8523833451) (lf 127554087092280) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560971784) (lf 98965710602256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819259547) (lf 17046683694) (lf 12819259547) (lf 12819259547)) (node (lf 6241820749) (lf 6567779555349635563528) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 1062942977796014122) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 136353133035596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 7231970430594467725324) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 1597468) (lf 9597722763) (lf 9597722763)) (node (lf 7449468967) (lf 1117009263874179100) (lf 7449468967) (lf 7449468967)) (node (lf 1695949) (lf 1062972117136277518) (lf 1695949) (lf 1695949)) (node (lf 2007157) (lf 8560054943508725055508) (lf 2007157) (lf 2007157))) (node (node (lf 10805715081) (lf 17046986878) (lf 10805715081) (lf 10805715081)) (node (lf 134702859460757) (lf 105564659515436) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 1004410480989077554) (lf 5973385289) (lf 5973385289)) (node (lf 1148553160883421374) (lf 6936741473815424745508) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579275) (lf 9371846788543219826704) (lf 10671579275) (lf 10671579275)) (node (lf 1423172670715232300) (lf 109963242962996) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1843297) (lf 8781505937789120135176) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 1098976173398360114) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 15570616456) (lf 900806791724777500) (lf 15570616456) (lf 15570616456)) (node (lf 13490512009) (lf 122608163643452) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 747685508603494414) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 116559171977262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167130062766124) (lf 954849988058660894) (lf 167130062766124) (lf 167130062766124)) (node (lf 1843345) (lf 14161281080) (lf 1843345) (lf 1843345)) (node (lf 9150688575524852891828) (lf 8781496937186935144468) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99516071190675) (lf 927820693310242832) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 9371900847131911159852) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1062972120223285308) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 1071946878650089508) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 864774695634042904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216607263) (lf 7822284278442500816950) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 7231790286609372577804) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 1071984262045827128) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 100059182383132) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 1004384090159480844) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860736556) (lf 8707664921597154050062) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 918828891648401540) (lf 1144021519950659638) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929043885775664726162) (lf 7600923336363444011038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007239381) (lf 1044957720103157796) (lf 134705007239381) (lf 134705007239381)) (node (lf 9372063017957968363702) (lf 855775199403425830) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691241495) (lf 7527046280379342618640) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542169) (lf 12885426222) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 630578718380752904) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 846767993437749286) (lf 3424537) (lf 3424537))) (node (node (lf 106113677861009) (lf 8264916047727113371672) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592313) (lf 7527172407557188288576) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 6272631652368769122316) (lf 7852630117) (lf 7852630117)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 7600878297068635340824) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 42336097181701) (lf 112163608428616) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 801717703244398604) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 98960543219740) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884109) (lf 954868679756480540) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423038629232654) (lf 1099000914021089292) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1144045712696983758) (lf 6272631656766815633428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1140973577) (lf 954876381639639118) (lf 1140973577) (lf 1140973577)) (node (lf 64325524299797) (lf 11543101484) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 950367284923760682) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 882808891795603516) (lf 2056435) (lf 2056435))) (node (node (lf 119307817394313) (lf 9150404794865009737744) (lf 119307817394313) (lf 119307817394313)) (node (lf 855787295240175770) (lf 8264961099116549947444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 6936741458422261956616) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 8560136020396645777450) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 9371873814539030609944) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 136353267253326) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 9002857861673805905932) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403045515) (lf 900827138461597726) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 1144037459110920220) (lf 34637770743847) (lf 34637770743847)) (node (lf 1843407) (lf 950352989795991572) (lf 1843407) (lf 1843407)) (node (lf 13724904574675183108148) (lf 6936777493816350752788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659219) (lf 7084234350616960499728) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 109962706092076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967257) (lf 116011093688376) (lf 8120967257) (lf 8120967257)) (node (lf 8523620417) (lf 9002776810074652622884) (lf 8523620417) (lf 8523620417))) (node (node (lf 33537050976269) (lf 9371864802941729341456) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 7822347327737772490804) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764448) (lf 6936615359831718608908) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506485) (lf 8707746006181656166450) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1008893184392282140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 1004384089891045384) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 855771899660582926) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 139651063988270) (lf 95117487743115) (lf 95117487743115)) (node (lf 167130062749712) (lf 1144001175226794014) (lf 167130062749712) (lf 167130062749712)) (node (lf 942163) (lf 116011228725310) (lf 942163) (lf 942163)) (node (lf 8523817079) (lf 9003074038853966594068) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 1143993478645252112) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 819754091852234798) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761939) (lf 1071979319612260414) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 8560136017098110894116) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 6346391613663047041048) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 8781505966376422457404) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 107212584484888) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 113254932529180) (lf 3020201997) (lf 3020201997)) (node (lf 15906480331) (lf 1004393985764278284) (lf 15906480331) (lf 15906480331)) (node (lf 130307900154029) (lf 1062927584633225230) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 954870336271843392) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 105563719991326) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1098994318561935396) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 846770199171924010) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282175639) (lf 94567664025616) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617616408) (lf 13690830894) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 8781280757807751200776) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8707709970787567370278) (lf 3391773) (lf 3391773))) (node (node (lf 864779649745617040) (lf 810731499300438040) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 532541) (lf 9150485886046581620800) (lf 532541) (lf 532541)) (node (lf 7852564517) (lf 7010501415318493364236) (lf 7852564517) (lf 7852564517)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 7379562404179991855128) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 116561655005256) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8707664920497642422284) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490135177) (lf 109964249595932) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674252) (lf 927851479636181020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13893197967) (lf 950352989393338382) (lf 13893197967) (lf 13893197967)) (node (lf 1941737) (lf 7231862348601457147924) (lf 1941737) (lf 1941737))) (node (node (lf 88520417992845) (lf 1144030866671910996) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996995749) (lf 7822230229749414133804) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023647) (lf 1062965521945559082) (lf 2023647) (lf 2023647)) (node (lf 8523800639) (lf 1062953976402378814) (lf 8523800639) (lf 8523800639))) (node (node (lf 972861642219094152) (lf 7527136352371890192400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126003272882405530) (lf 7527136372163099492404) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 794719) (lf 8707664918298619166728) (lf 794719) (lf 794719)) (node (lf 3195179) (lf 8560145027595900534826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 123155503644696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 9371954912317672259668) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 8781532961585907662860) (lf 1908965) (lf 1908965))) (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 6715389548831227346974) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679561) (lf 1044957719029415956) (lf 1679561) (lf 1679561)) (node (lf 134706483601589) (lf 846758097833099284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 129757338239032) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 7231925407792333471780) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606860) (lf 116557896908816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356211743) (lf 116560312827956) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 8781289767206029213708) (lf 876647) (lf 876647)) (node (lf 3178809) (lf 8781713126461723738162) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7231862348606289805445) (lf 878285499884830736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 819749693805658140) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 950352988990685192) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 6936714440123032567822) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 900827140072210486) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 98966650126366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 1004393987374891044) (lf 1990867) (lf 1990867)) (node (lf 17114800375) (lf 846766900637040676) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 7084261372214724771856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 12080021550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 1071984269629177960) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 8707718976887310499876) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843072142) (lf 9150296712871999160344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 113261912113206) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 87970325921804) (lf 1990819) (lf 1990819)) (node (lf 3457353) (lf 8707908141265799938108) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 864790088797028380) (lf 7315234829) (lf 7315234829)) (node (lf 15906480325) (lf 116007872430092) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 8781496933888400261134) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365067) (lf 1144019869408149568) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299827) (lf 8265069173412979130398) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 1004400584578973734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643491687329514818043960) (lf 1062942981286101034) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6715326495144419672198) (lf 918813493921431568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819341483) (lf 13825065006) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 6936615357632695353352) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 801734195918815274) (lf 3359007) (lf 3359007))) (node (node (lf 8265006124671624741008) (lf 10200924184) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953567420) (lf 112163071557696) (lf 12953567420) (lf 12953567420)) (node (lf 15638241477) (lf 9002749775282748817420) (lf 15638241477) (lf 15638241477)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 9150449835259330035736) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 113263388508236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 1044912086343680012) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 123158389325852) (lf 1812045835) (lf 1812045835)) (node (lf 3154468879) (lf 1008918473160097820) (lf 3154468879) (lf 3154468879)) (node (lf 113813078204559) (lf 950362884998135822) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 6567806583544469602324) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715087) (lf 15033983072) (lf 10805715087) (lf 10805715087)) (node (lf 134702322573477) (lf 7600878308063751618604) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 1098994318964588586) (lf 2023575) (lf 2023575)) (node (lf 140204310388927) (lf 6936723459416915230756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080612379) (lf 105562780467216) (lf 2080612379) (lf 2080612379)) (node (lf 35738221977629) (lf 9150449850652492824628) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 8560136001704948105224) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 9003074050948594499626) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 86864505847836) (lf 15637717129) (lf 15637717129)) (node (lf 12101460469257547055112) (lf 9372063005305799114848) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908937) (lf 6051198666989325418510) (lf 1908937) (lf 1908937))) (node (node (lf 24740957921293) (lf 107214597963822) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 94568603549726) (lf 3154485265) (lf 3154485265)) (node (lf 1679505) (lf 122606687879206) (lf 1679505) (lf 1679505)) (node (lf 134705544077493) (lf 1062930883168108564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 819734300642738192) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 113261241024556) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 950367286131720252) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 9002812838871671652388) (lf 3318163) (lf 3318163))) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 139650057355316) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 6567707499954620760076) (lf 1892581) (lf 1892581)) (node (lf 3277117) (lf 1062952873400696888) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617368583) (lf 878301992559493136) (lf 2617368583) (lf 2617368583)) (node (lf 4094009387) (lf 954857684640038940) (lf 4094009387) (lf 4094009387)) (node (lf 15772246155) (lf 1062972116733624328) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 6936741461720796839950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 1008906383028650038) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1098968479770247204) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813060) (lf 9371657637358869921808) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136309) (lf 12214255662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007643) (lf 5460866824533992112136) (lf 1007643) (lf 1007643)) (node (lf 3293461) (lf 9003083054849314373668) (lf 3293461) (lf 3293461))) (node (node (lf 123705863954585) (lf 6715389545532692463640) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1044923083876270092) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 9003083068043453907004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 954852741401444376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 12080021532) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 1004406080392364044) (lf 15906480269) (lf 15906480269)) (node (lf 69826438094895) (lf 765699907515662356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600770206283894702214) (lf 1008916280780783688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 116558836432926) (lf 33538930286629) (lf 33538930286629)) (node (lf 680007) (lf 1062972118746890278) (lf 680007) (lf 680007)) (node (lf 136905708437720) (lf 1098976176351641650) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330428896601853558792) (lf 1143993478645399568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845873331) (lf 1117015860944044078) (lf 16845873331) (lf 16845873331)) (node (lf 1810525) (lf 8707529810309797806088) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 8707664936990316838954) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 7527082313574408159256) (lf 352291) (lf 352291)) (node (lf 12953551008) (lf 113262583201856) (lf 12953551008) (lf 12953551008)) (node (lf 15906676901) (lf 765688906225369100) (lf 15906676901) (lf 15906676901)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa895c6d90c5e1bea894c5210df618ec219509f85b6427a810c6e3204243ba885c52b2215449e0b585a503b607440cc819501ee051c0435125827a06d227ac4d309e9408638683d70352448c81083948297054c0a5802aa24716940ba81a903b1448606081b288ab11542be511f829200aa844c1410b121aa485543518792167c844434f869e147c1a8511d8b1204f40b190b4a23715a42b58392a17b169485e51198b3e444a88bc49d0205432e2b585632195021e046808700554456266840b09c11ece42887b2a22715142d747f790a21fdc28251118dba1b842ed485390a61f9e41b87e6a21f01ec0c2510d818201ec6b3510b827a060a881c3d30b4a1c3488187229fe316941ec8ff089eb054427a510989ae15f2883c6db0dfd441603d8180a203169488045a98a5a16a2881c5170a3e44061e58ff0a0ef134c83b477f8f861dfa87fc77b06861ed642387b4a1fb202c3b3c8470ecd43ee36c86d50bb53126060853500f610b4624818521f314143b188510fed433e2d183d303a615ec3914777a19e1dda87bc70b0e12176a87ac04b02aa008407250f389ae1c2435250f18b2e16a2877c5a30e1a0f6439450ed89a6164427a50eb89a613d2278c41709e143a61f58f02a1cf134c27850e5836a438e3b78764a1c3067c0b1909b0381437e7fb8182a14718d485150dd8c461c0a86dc6b50d76176a86cc13d2157133485550d785b60e3a86ac2db0725434e34286890bb543462a58194a19f214440350cd8b4a0f3c865c17503a543262a590a0834f069c07b81d0a16b14ac26690b4a18f1b6c862c547218718ec381484f90a2213a860c6db02ea42fe16d8352a17b0f540ba8ff0a1770f5c84450b9818201ec6b0444388861fb63f690b7909a1f4a853c54b214d1fbe42387eea16b13940c190b38fda21343b250b18e1a1b5c857c5a3079a1c8a856c7ed109a1de2855c4e521531fbc42387710369429e0ee816b032942963088720a1471b5c2d1862f0bb61c2c3428720a14305bc0ca476f909a1dba84fc16f0dc60d4a84ec19f1fe6426e0da90998eee21443b6509782d63fc222fc45f0af9425636b90938d7a424629e86fea11f069c0e9421180820842846c591082e13ca80fc0ab203d422e30f861d0a41422638690878dc61c8a842c5e10dd61892841c04b01c942062f586648f2f02ac06e42cb8f2e212c3cf82caa0ff0a3c1d85045a08a1e0a839c33f0c1a41ca82bc61520ad41f62fd867881cf1bcc31240e381c60044073507b8a96065a813c61b0cb2409c11b506f8a3e065a3c6c4670cc90ade32582b7014a093a158c05f056207ec3c6822d0b6216dc107906f20f11e360fd878d0f1e212442587810f2e083c2d990788f7f20cc3df47b983f61794379820f06e21e0c42587b8a0f30294158824ea0ef163427a50758c821c02839c1fb057208aa838c40108ce1052837d02b0f0141b600780fc8f9b20143e6506ba0861e0223ac475090e15f2834c13320cf012c0aa50658802137c209424b853e0294125506383f617bc186820ea0c31914331505f813a0434063424b83f60974125500780a613bc0ae48418cda176a3a0c053200d1c163a088408dfb1bf42868704a0bb0b1c312905b8f42206e421881aa0b306b40d5802aa0af01bc11b474f90961d3a39ac7350019415608682c4a0a70aac16345bb8b76198a0e7c1cf01f9414632982588cb7196c2be504fa0760b32214c403090a10a241fc4010bda137c20a448184060144191822288e71204239857c8f5321243d4476b830a1d0e3a1876a8e7f1cfc41f504d880610a2825c0750a4120f637786aa8f971f2c419883ca0930b1c823d04510491cee32986788e6f04ac34d82010f8a1f2c39b873b0f521d7441e82d70d5a0d940a1504590961e7a415c7411055410e424878c8f230284233901d04a11ce639c8790a083191c12647958f2a1cdc3ce82c6a07f193c328857ca07b0b1c81dc78d10921e7281cc79d059140de10186030d46088c00982e6a06b1a8c361503387de0b1a818c84b0f2d40be09582d2a05b100c02a860508491d7e20180550c0a109a39fc73f0ebd40ae4248794a013080419d9008a0531e3439b88170c494026804800905ad409e00c8258a04b143c1ab4753900a1d4a3e4c8430f91408e413878590861e12810c0b1203f196412c501d8cca406e3ca88491045406630486249b4f07fc02f82b10459041642887768207040c00c81049b270174305822c9b233644150829d1b4d36466c982ab1b2135e635185f50d8135ce6b98d91053e35e26b9c2a9053a35ca80bc61b0c9a1a3a3ebc8370fad40562cf84d30a721482809c59f0a8616ba808c65b04b1403e1cb900d8e221c3c2ed500b9fea07640d3802aa013182c1175007880613bc30084288caf195c32a857ca00b15240cb5003901218b642687ec8c5718b42d8862aa003162427181b31fff1fbc42387709ffb114c235445d88ba128a7fdc70d0e493fe60c28ff78eee21443b143918a9606620cdc65d0af906460cd850f03210e3e1c8857b071d3fd60b881a503b13fce2ce819f17213fc60d481d29fdf146c2868bcb812e11425c8c3b71fd9284e5098b9117960d745cf4a13943e284c1ad8a0697230d9c1b08b909fdb059c0e04feb815202b42be4fe98ba6170402882229fcf04cc1734fe583f608427f1c04b01bd) (ReplayFast.packedGroup 6 0x48963008420a4471a843615221814e037290fc16f033148760cf81b4a437022c0b6907aa433013c21152178a96484490ac51f0329484e3008426a2ff10b48bf52118a96483e31e8702a41b01bc11b51d1885a4742905c51f0e0548263bb90f0a40f024c0c852058dae1c82901c0930331480617286a4a3ff18e42ed51fd8c0a41326bcc32b1af20cd28fdc51f033120363f3880ca3f305ac0cc51f5a3ea13928fbc4e323eb18b440490f0a3e7140424751f18aba06fa820c539208147be0348242a3db1dbc0d951eb8b1e404a8f4d0fd22f946fe06091bea3cf05941b2910aa3cb102423544438816161c22184e2a3c7013c21251e182c603c40c091df8ece46b28eec0a701c1476e28f81d2a3b318f437e50f9885a03c487c91aca30f461c27250f98faa11022a0c5410b5d31d60b283650da2061463a90f8a3af012404c51d58fbe1dca8c1d18302fd474e0328098a3a303c442a51cf87b2471a8e6c0992397006c0aa51c98d7a1bfa8e3c70d0e4547163f3877ca38711fc07050518d4e41428e0d16308a146fe2c5876f0fba06cc2ae846aa37b012c06e51bba16605fa16ec6df05ba1a928dccfeb01c146de28287d7088146d60d481d8a367011404c51b1804205528d7c5cb0d811fb63f684e0a35b1dec3f28854a357140421f51a98086038400c80988943195c2508460830b05941b28184a34f10b424751a58092108a8d1c4570af946860b1819f037d1236429848ca33f102c2718469233b1f7c3f851598b0e102c8ac84e282e305c4015519b835207428ccc6230e01465e107878b100a1892365c60108491b1636585c30d8946567f29045059d464e229848ea3231574247518f8fda10fa8c6c61b046d436627c902d066920062c5813d2216102c86c400d801a20028c5c6e30e4546262fb8424a30f42cc0c05185815603928c1c6ef09c9460602a8605044545fe229848ca2fb16148bb516d85b60d3a8b4c6410df944e689c90e6a2c7146c381513980a61092870c6db046d436685984e2a0f311bc2be50718cc21a62820c58d0b5d40be3b3880b22ed409e022804909e5402e0358520a003106c87348558b3245b2428c53f22c51e462f48790909b162489c484b8b3a4382424c58921b11cde1788736908f16948054845899a4002421c30f22d116a62cb85a8842317c4108483b8bbe418241bc1fd20f120d62f490709067081c813482d840240ba3e1c1ff2081070e2ce81c2845307f411442d784020b5a16ac20105a90b6610082d885a70804169422d83fa08b2115c1fd0455093e0ff824e84a307fc128424d83fe0932208c4010821104e2008412882b100420a420f83f6083a247c599091d139626684e489c3133427041c78b3a071a0dfc59d037d07162ce81c48e37166c38d44958b321252249c599092512362cc848c89231664248421383f6084a106c1fb04191ec63e187b08e93210c3a44825909620ea3e3c84b0f8d1e0e42587829043212c41247df906e1f7a3abc8370ead1fe642387f8902b211c42247ad908e1eb23fdc84d0ff51f7642687dc8fff21443ff47c18f8220d2402c7c110411f3e3e087ce8e9720143a54813906621523ddc8330f751d76419875c8b7b21242de473590921cd2401c849105916f640985bc900320542de4561900615823ffc7ff0ac11fee40085608a0b1fec28247fd8ffa14123fcc7f90a0945ee305822f83fa08ba8bcc167038316740e051778a6243c2278c53b0b2213c25c8c59d172142962d190a4a2eb152c8a4508f8b4a423a41fc03f107d415e1029056856f07fc15b501f840e407a81bc31f206d404610390109ff7168c7fd445d8b421172111c203044510862018420884f100c21346a589ae1a9209ac4d9026908de10282368b5f167c2d744f989a613e2279c4d309e513de26984f688c3101c23044238806108a212c403084910ce202843284b3081c12c44a38b42128a394c5a30e511c862d187208e4b168c39242e784120b9a7f3c2091fcd45ce0b7839083af16940eb41d18b4a07420e9c5a503a507562d281d48e47168c39147278b461c9a891c3d5224543ce36e90f29feb16947fa51718c461bf20ecc5a503b145be1d9914ca2db06fc2ae848ea2d7006c0ad50a58dc242928b4c30906223d028b3c6d722cb1bfc38186b32145458e0ca81990292021a0d3c5a5034d45861ea817506a5457e36b8702a16f10b47fe843f216e1f728aec16f032d456e36b86ff0e061ad485151598fda10f28abc16b1fe14556872817ea2a7077c0ca515183be42f284bc59f03be425a8a7c4bd03dd45362ce816303811f5642387d48eeb1f0c3ba47ab90861eaa8a5c7710ece05fa8a4c6db0e05421e2d283db210d451e3f087d081af035c01544e3899a138a8a2c0c1036d450e09d85890d5242d28a0c59f0b5e44fe26381eea27b04f485a51218b164482855c589215544ee2a586fe8c271c0c3098520a273050485551378dae1bfa89ac14103691cf63bd87b50689003600688050e79427e1eb909ea267058c0c14fed8b3a0f147f650bb8b4642ea828c4cd026e1392407c59d07823fb23f9c80f0fe51d663e187588fc321443f04187840e41420bfc18709fa05fa889c59f03be444a37dc6fb21e6428a2a9c55f0aa606d2898c4cd0a520504354858909c913c626984f0a11b134c846512f885a1102896c50f0a3e)) (q (ReplayFast.packedGroup 6 0x4d762b7856d26b94d862c1845321e213ec247535f8e061bfc31790daa4a31494928535d85b60e5a9adc61b0d1d4d6609281f4a6af019407f5355824a07c29a9c0a5053e4cfe99f82c4a6a300e4106534f8b421694058806f020d4d362a587029fc30c041828f549f374d347f082a11f354d3614e82ab1f414d2e0588258a69300cc7f2534181424d029a3c0391fc94d168168425009209229a1c44b20594d0632582a105924cfe818824ea67b017c305933b854a40ee164903b04594ce62d885b70cc94cde3e7874ca66b028414d824e9d5b4cd4756830b1e614cd617a82f31d254cce2a281eb03294cc628f87210e46186c1a58236a65f1a8c17352f78086045497b532da65a0c141778f3aa65b3d1417c8fa4a657113c2fb8049084d11b6293846c815f04c4057802aa65301bc394532789f6140487887770381023629f808d029e064a992c6390e014c8e02485f7089e1092990c27f009a0392836d06d01bd4c7e98f8f4f04de38a298fc27304da37c298ec68d09914c6e008802102ad4c66007801b02ad47d629291f4a62f1bcc70d53158de63e0a0e9c1dd03a5057e292815e8f631aa43d8498d818a02fc4c649e793ce1de297fc64d0bfe4bfc111531384ba098c1308f311f4a4a4470753119fd646f2987c7650ede06c23d8d13102821fd43d883149ebb3cbc1318f5ca61b37dc13b8f5ca6170244045802aa60f4c1c131825d1e754c26010815ca60f3dfc1388f22969f3fac96a80dc93e327c41b2835f13dd27c64f8836b169d3ad69838eb51e7e0c247484eb5860e0c1475a53079f4e3ab41888f30a60b098412e8de8a11314a484453039bfa09bc79153018096057297fc015002e4442906c58b018a06e20ddc61b241906c60d8855503754bf624885518aa243c297dc7250e4e1b8487b45578aae1fe297cc04f25ef029c06f52f589924bce24e8698a5e3014427c52ef80a201542794729846e1b8430d8728a5db3fac06f52eb8efa1f9c3bd859d01e210b43fc92e98aae123a8f6d1ed0ef14b9e3bc80c10b1647b296dc5390b1a4b6c3518fe725b94b9635192e38bf61b0a970c59109f14b7e0d481f0a5bb1b0c30084f2a5b743ac873813300a6055296cc79d05994b5e8458236a11b14ec8464ee9854a3ba2246c3c309194b56025804f09e5123633f842d08a6123438d408f9fae10ec7e94089811e02240155291809a4a4273dc3c11cf54b4e0538100a5a347a488552cf8c6218dc28d9248a15f1c3485752cd8c4e20143c541d5835207528f3c53123ce1d9c4059250a59709c479452c987660fea963c2f706854b1691d8410a58708941a252c18796075295fc2a70e354af62f29194a577189c03f92b98e96207a95bc04301bd4ad63f092b388a61242958c0c10816371a957c219222105c60b98170a55b03046dc50df827a14ac0cf90dea557059c21683c12545476e8ed85af0a1a143c86751db8ad615a41e991db25530f4c39151b78b3210b48db513d8b12059489e52a7833e4532952c53700f60612951c0f524c7498c0e3446d8b0e102c23650df82ce437c8bc47af885a4782189c4e50f5e0c4a367c6d10d9e2f9294fd29f04ba09bc1368e00a53f4a7c6f382731e4d4a8612e827104da3e4294fc26104be37b294ec25d04de38328b5c00f22d54a6e02892998c06088a94bc16321be453294ac0532099478603d91e0a52716042724a258a4a14ac2938a24a52317fc1468222830705940c1528f97b62bfc1e28c3aa51b310c1e28b04a517102c27152898d52261a943c6cf0da22f82942c9bf0e5626e2941c287030d1fce12a85da8f5f1fcc3d752718d5228ca818d0310f3d35c66d481111ae10d461a88b44a4bf04ec92f435186a227aa935c3c907520b6c88d49e78ede06da1a8cb2713ce07940f68a63164e0d4455f8163033e14ac09e858912de49c48a687790ef61dbc3b381b30302030403d926aa4e30f1c5874b09878a0f1c5844351a4e20d445a65271a50649c45a55283957e2c8c0b191e70ec604144b7924b161d057e3bb925082b3057c0098158a4f30d9455b5259820a48d24f3ca6324f227ac4f39258a5031a9c8ec52599692496409e85890c7a1bf435391f4a4ff0f2493a527d87960fda93cc9eb24f242ec5a6527994c6279c2c4927916922d2c59191e724f71d9c40590f0a4f349c45935277a1461bf293ac3a907ed49ce30a8236a4e342c45a6516fa2de0fda937c2e505b61b22936c0110131467e293919ea15b070485684e4a4d72cdc25a8b2e9fef3fdc91a47ff809a0372232c4650ffd49a61e483f6a4cf196412c526587360fda931d1c50925498609f925f86ba060a92dd25b1691497630186c0a4b72d3492cc72b1695495e07a81bea4ab0ecc1fb5253885a03cc24952518b0243c2927c105100e16a2926c51f03b1492e1e080ef0389492687b8720a48f143c28683c9217d42d60b1813f06ba060c85a87630aaa04147f65245809a088a921c5fb248319342ed523f8e1a0e4a8f8c0f123e2124291ec0f102252d0607881be93cf279c4f285311681279e295852513cd48ee3e7878aa47317f4212523788160504422522b8e421c8c33d83b32456124a91ac19f1fd948ce0cf81c0a46310cc290522f81e2469a236c4e1233a11b2916c5871ffa4674270522b8fd21dfc0e152298eda04143f091f3a3e606fa913c5cb0d85) (ReplayFast.packedGroup 6 0x142490742d5875a15bc2b682d5189a0e4a232c3ad0b750b5623285170a320b541a94465875a34941f68d2285ab0eb46ae833716f20854002825b05d2165428b851906560cb41aa8137269e314408483ef19ca311c650803926a202743c087890f521d4c16a82d30192031c34e812d08c6162c0da87410eda11946a04c518b3e16940fa4b79875a2de2626c5a30b4a0f725bccccd07d63322418c3f11a61184602e8c52889f0ab41538ca3269e33f2158c59f0b4a04240fa8c50849b167c2d28109021a07d46484005875a20c415882e904b600cc10687830f3e1e1c3df85a10b4a319c00281090582043c08183a71941001612d800505620ba44188033041a1e0482187830f3e0854815824d00ee113c5bc86110489312e02e822e9077168c2cf872d0f571cc462045bb87de34f2227c25b000a0ac41748831006608343c1879f1a963134167424d83f6096c14982910b7620ec227824d0d221eac164810f194a364c64a47ab84b61eaa126cd0100ba08b42db824c889f16842d2844f0d26092c654483b8b42168c68e86911a2a364c80b8cf48b7716842d2883b014e041c081806f022e32fc14d8cc285630014418821505d216ec14982b1052120ee2d085a31076405c6258c9905363252625c29f054a33d241dcd1d053e32a2158c6931a3a318412d883b19520ac4680823d1aae179410787812056092a41dc5a10b4a35423d5c5a10b4a0b2408481028b770014418825b05d216ec1438c8b18961a4464285e5041e1e0482187ab10762de4637483b8b421694305822d00b2017c63280b1020d1eae2d085a30b4a405c63782a518ca02c462f45bb800a20c410a825b05d20a64055883b0f021e1c3c5878320861ea43df882b0f3e1eac62e85bb18c2320465482a51a0208f434c4c4d87d634e22ddc0ab0b4216945bc85bb18aa0a946268103022e31422ddc6590b42168c347860716f20ba46408c9b192a33fc15485eb19fa0e1467b8ca70b760b52653c5a30b4a0cdc1ee83df074d326e17482a50546328c1c28c9b194e08bc00482d2994f0cec64e4c818b42169462f4c5d8b4216946a58c5d16f233ec1528ca118bf0194083483b841e317c2f58d468f57096c163825b05d216842d185a507be341c3d58d471a9634f42f5865916f21a3c1ee820f19f6181c19b8781208608aa3d5c5a507be145c2d1851907d634cc1ee83851a722de41aa400584b620c441d82e9190200141438cb1194e1eac6904c5f83f60844106820f20c600f42f285eb18bd348612d883110760ba46408005050e32c465382c70b3e16941ef8d2107d607d46644d218b3e16940fa8ccc9a0f0f841f28d30994f0ba415382ad1a0e329c2f58645041e34463c5882b0cc5341e2d085a502064d3c08a8c5499630a1c1748c8104b616842d28cb1054e0ab46838d11020604241674d11806608343c5882b2066329a683cd0719420fac64e4d078b4216940818117269e32fa658c2e904b63204633c7ab0b42169416382c9021e0fbc0818ca08b6b1914840400585d220c441d821504b60a4c0028781205616d2631c64b049d16d612d8c810b6a318c325824c98c7342c16383eb1a0d0016174820d000a083a3d5c10905911e662f28609259a083a2eec6090c4d16d62d085a505420a9c1568cf51932113e03780a7020d00162f785e50be216d42d985dd05d200b40018005006600f463382a1049e1e643d5844f196a354c19082d91a4d113e2428425089e1d046ad932318c5113e627844f196d32060fd825b0f421e743c2902b042208341078003006600f42ee85b30bca17bc2f58c5f050e319c150824e98cf34446588d21090a13bc94a4c5f98be355241dc83104b631fc1749355107608343c1879f07de418241dc5ef191e179464285f1190200cc01e8c4b1076319a830c5a10b4a41829aacc7f05d216842d2820f0f061e7c1f79061858e0b3c156810926d50aee02f82bb18a540ce2f590609abb168c2d2935d07b9354608a810299732de41214c5f98be32e46ae8d51107713bc9954831842a20c4819883aa07740f41155033875a1a5c1494c538c1a08b241dc21519ce20c466d8c6d04b60ba42d085a518a605e481983df19c240ec0818c93053e20ea81dc5190a12079c0918198a067167c2d29359197920ee379883b06e5314e2cf85a526aa32f241dc2c70f761e8a418c21518da20c41418ce50156096c2d085a5107618446768c5319ae0a9c30690331926040c083810900b240ea819c05f045a410c3ce903298a71844676934f19260ab42cf823d18a6043c9b689790c7a1cac4bd483b850e33ac1418ce504b6339c121934f19262de467682ad26b60424164879f104220ea9adcce719da18241568ceb0c8a177c2d0859f19c20fac16387a10f3e206c41086270cca10d423184c896f316842d1903890630854636828719d602ac12d85a10b4620c49a78c9326e2339c5bc8ced207319649ad4b798b42168c2d28645055a18245678b790d0203c44019038a6e34d3c64985a3047a18446298ced021e0ab49b6897e9063335c121861119da191415388308c2316842d186590c221a3a9b7c6090d0120c62d085a50c1a1a0441888030e721e7411682c900b2017c08480ff19254db60928cbca677183499d536b820631929b4c19f0b0a06ca9b3c59f0b4a049c0fa5365832e07ca9b1c80724a1))) (q (q (ReplayFast.packedGroup 6 0x462e1e8918aa6ab17042e786c0a69f1804027904ca6834cb475f8e9926770bb475953358dc61c9a998c5090af94c8635190d8982b14a42998c14a56719fc07992b2a52b094c94a531d8bfe088a070c0ab01c14b362598c2ca53704146a95295846200aa838c62320e14a2e1e68ffaa3df47bc1245285979e01ec4c852838d8a3b0292fc3d107ed40962869024a49731a410a91efa3de026290ed31d0d3148561e683f8a3ff0f341fb50d98c061b0a29dd0eb0a7643628fbc203065547d6007801101f9476e22980f1037e47268e2848ea2b318c431b90f6a28b2e843548c04a1d3085412050d59f0e1bc47cf40d5880a135429040cf819e035401550ad85be04d27aecf5d04e209747cf413582d204d2840c5070a2a0652831c50d242941866e582711b75226e104820506a9224644d889d00551fb64498891005502163f6843c8107020c0008084a0ab05bc9015033916a22dc01550178dc61b741734fed8b0e4a2a7f0c58b2289364e0b2925e8887149c2214d5d8a4e456268ac5371a2916561e385949ab7098499a4d578b0247d26aac3091fc1354e0b3924a830b14dc0c24d518b0a487267ec5a319f9074e0b581d29a9f01cc9984d4181564c8269ec543226d08460fd8210906b00ec41a4d398fd604148a64d338a4a16048fb4d2182d634824b0c53912c134c60f291da86530ca494d42e185c243ca693c16f266534960f590409a4307748804d1d8dc21b7487b90d30e4912862be80b30941346619a832b0d461b0268ac6d106ca1bda683c1db02d606640d380869a03114c8d34cff91ea1cc44914cfd89aa10142a586d70a410f861f090e899f73efc70d84671f7933de46986a9122933d629c858d21cd33b61d783fe99cf03144324cd78b1e16ba66ac4030baa171429f84f321ce05443614cd39d6a3b041768e9a999b18f41234cc3871615f25e5c25d04e23e1a0dcc775037115262a48403080a18fc5e54c898b12322265cc0c11b8d32c6738829f1f1932a671082631bfd329e29e84f2994b152c26a84050db605bc2904c9382d643420afc15f038132260a0819f21592c2e1cf8b0a98d308541244b2582ee1482585c1410b124272584ce8105f639f2477c8eb081623ba4b5c90d1206102c48b4969a01a0e4a4b2c3ad042a0cb24b0c58d09e5254631991fe909314ac424483b90762c2c0778968907703d407889608a3302c4933424d8b4a0934084883b07fe167c0f88005164a31a2126c831000a2c941268b090a3124e609382488a330ffc41d424d800a2c9441d859f049a25ac0f38ca4849b0014592883b0a321424126819903ce25ba126c005164a20ec2d085a30b4a01dc04b809312ca25c44b48951085a14b41ff818d12720cac2c2819f21e2201c40581050faa3fb422089630c46090c1a3824d12c203d40e14c698b462d3428b859f16921cac9088b4a9613145c284835123922c22227c10f089d2c96648826719422c465888d0b04da336a588c25f19112c262d1859f24b52ade007801901c1099e133826d04ea33aa214c04f0bfa10a241dc00510622c9c41d8c91156e339412f827519b632846754ab7800a20c4593883b192209b412e82671942342a41dcab710764d9c649483b8652145c284883a956f00144188b27199a2adc12f8275198632846694ab7999a09cc6344ab5801e004408348cb919623342ed424d800a168c2d28ab7156a2c441268b08956f0014592824d156d2c9600285a3078e0f041268b24956f168c2d28ac1156a0f0c55b4ca58a3214249014ca381e62bea650c0ab250532761048207072d326e32f85da83fb07f46c94c8984ba3392133cd4704e23392132c26518e6099c644426584ca09ec68c4c9998da336c1358cea992b09dc69b4c91992231fc1368c6c992309bc1398ce4990b2d243978b4c9063321441883df0a2e167c28c85a50a1207cc9b38c91032d324e2cf85190b4a14249b24c91864e20ea645c261268132161f88cc899031cac5594c6f9296253c395894898cf24a4395891e90630fbc418483b8dfe20ea632c647049d31865588ab30e562ab262fd285137920ee2d1859f18be20ec621872f1879317e2d1859f181a30243958c0a98bb2e1c5c08c558e562e12628cbe317be1cac5f24c4d878a2d7a623c7bf074d2d6e17086a491832d8c07889748b7719143324595877e0f145ad424d8ade15b486a4005849a0eb400280bb04b60ba410a82990522165446085bb26a21e2c4028c47195232746268697194931362f2860901cd311e2dd93510f061e7c1ef8b79821a0b3a2ddcced19260ab42dd48c1a69e02c464082408b7733b41ef9055021a1e8439c82bb19ae32f42dd869d8d2e09222ddcce10a2e142411e8ce70e061bcc093897a88cb042c227c05b00f90b5602f933a85630eb41fb424d85aa0eb400280bb042a0a441c2824d1a0e1192126c2d5042a0eb400280bb0b42169414c8291049a113c2dd8595003e009408383850561113e16d838519a2113c15182a919aa32fc0dd8c90849b0eb400280bb042a0a4414c82d504b60ba446085bb04a609322ddc6530412167c2d28c5103e6024c12082490be6185417085da8563113c15845958d2232e2227c2ab089d0ac665482a91a9d09362d085a5197a4d443c1879f058a0424088824d26ae0ac216ac2d50b3e302416a85a3181a0b543958c0b0a2e) (ReplayFast.packedGroup 6 0x137c83287cb0d6151fe17c82fd1dbd333e6688ccf0a4151f667f891ea8f72e145c0873116cd3ba68cd83dc9c8f391c7748e529c8f0ab41538e46a7db4fb451d5479a8f200f40208ec2a8f33a5401f8f4ca8ef1a6c16b54758bde0c4401e8212a8e7179410950cf8676433a3c9c7930f3651c61168007049d51be2bd81d883070d840c1546d81ea059c0e2546b8d1a4444924546983d24462887c535221d519e2c19176a8cb04dc91b546380ca4b4aa30c1eb223146ee8dd8feca8bf1f84082819f23e511ae2c5907719ea04dc204846b03614c9e07a83bb03864c9c8e4473f82da076c07c81d08d5f04ac26f869b02861cfc357545d86423f9aa2dc5f50df21b0aa2cc45b0945515e00d8021020106e60dc87f4a8ab079c1fe54538406081412054518b163092a27c249048651360348236a66f0f640d491c71ff6147c28c81d8a19f410c3d48c4b0b720b5a208c5e30876020c99b8410815f433c2868199032a019402280aea897481c04984810481512626c84d302b935663958bbe9a6b34d43778d58a88f0f3c1fe544580b600bc085807ea887178c0fe84110f8e1e3aa1cc1111b09502e89881410fea1dd40d8532980ca0264926c01102013f0ea1c940a9f5312849264fa78e524ca40b981d889eb14fc27a42f385e63cfc7d482ff1f4d0bce1798f5505da3f0a179c2eb05e63d2296ec53f0b224b7487654418d92329c361543f88ce50f604e80c8a877017c152822c9d273a4c17e8f48a87309c4136826f1c55502ea1c8275281550e66f982731ea148c68459230a7170f7c9c58a12a86f1b4c1a254358276212aa19c13102a950c626984d70d91214e0ef816b2335157e2ac81c68a0707140e185010a0615742af849510a61c6aa17d191252650b640392fca8571c343905429805e177c233942788761042893c28126393ade75b8ec1061a3a4a683c1410746370a0d2d127034a341aa12c6d72421197632e8258a84704f494b505583ce415292ed25d065d508609e884a913705bc36d889aa7cb30143978c3aa5fb07140e184fd27c947c63f0810523e14a4e3be92fd0fce13ec24950018d7214f480052378a4a4a4a900c6df240130562978c149fdb149c7f65129a25644a263ac53718e92d3e2698b4e891b1b4c24648018a56200285ac52b2169461e29392368f2314ac8c341ff83fe1e42a0fc4770d31154629680f10aa1507622b865ea8370c7c9ddc6a30d91458e285916296eb03c40778b74a6c746449b1449181e24eec24854198e1a48122a8c42d0aa1505e07a8554a82b04fc6ab541397e21cbc60e541186ce0d745e6540f98161cbc621485581e214b42d4842d100e15443f08854a81b180c364540b84ee37b2a04c5f9280f0144111540586ea0d5aa01c5fb0d91106e94c841b0445500631e8248a7ff136426b82e6a7fb4eb435553fb901a123a9fcc95104914fde29e90ec8c6b18d437e51918fc2041407881c5038614048c84b89971227ec1af8a0ca737085404b939aa7eb0634123525da4ba0caa9f9cfdd04c63e529f8c4d70d8d47de10491f688ab168422a441d883a13ca9f7c0f513654fb63958a3ca7d71f1c40c51f181e247c42808492a7d301dc8ae45518efa04143f388070aa2123a2aac7210e4619ec1d992fd038615542ae90f1101a12429f3c58321e144262ed900d22114f962aa90f087a31b8c1e88726a3e7114c07891f2a7c701ec08952fd8efa04143f3880725f94f861d1920ca7bf0f040cf9178a7bb0e6c6a853dba1e6434a8fdc50d23f5139609e84e4a287058c1b59142a7b33fac07253d79a3a1c8a9eac5fd20994f4e01985eb04254f46028815ca79f181421353cd8f821e4a856c3dd22351b2e27986cb21d520be410882e828f051c85653cb82ce0edc0e253c984da1e629e3c19f02764a5a9e2c3a127554f0e216843ea7831c8417090d2a77f17f42fd90e6a77b012c0ab53bb8fd21dfc0df53b9a1c644ca8f2c45323c94ede330827719513fe60b18ff9037d0b7635b82dca76b019401553b382c6059c50a53b195522a6c2058aa2a75f26dc4d2840b135942b60d590aca43311e490c53ad8b7a20e29d5c58b018a06da9d4cb7701e225f220dc41b09f14e9e05f81b6887b10b421e53a580de03f2270c40b09c245fa8ead2d501bd11ae22991d508d54e8e1b69296a743106c67a539f87760edc5af4499893214829c8c409272148a60788453245206da855c5290d52067c0a0839f21554e2e1b1836906da27e2270d38b09c14e7620584e18a52161c270539b8c7e09229cbd39717754e56078845327294e6613f80e087af1b8c1eb8726a72f1aa461a47518e721d429cad1c90389118632e8460a45f114c91753938a261c8283bc53920ed2e261b5836517114e4609b8960a71f14e496a9366a71b1b8c3904b5d87760edc5ae538b8fce1fc29c4c5c70bae1b0a913c5bf244d0c2e7e1830b1e913ab67568f411f460be475b53878b8a17543614431846e10c430d84a2a70b186c12353838b9a175437380d4a703090482b8248a6ff029c9bec06501f94dee02a91fca6f3108c210902d009217dc12453778d261c829bac36b06ca2e4a9b9c05126394dc610a8334a6db029c07e536b8b7e1b9a9b3c53920ee1b2c4b053658896409c212535d8406081c148535b8a1213ca8c4c44923114d66286850f06a54d5e2e085cf0d85)) (q (ReplayFast.packedGroup 6 0x20477d94ef0e0902061388ed100aa096c302841b086a19840408ee1047653ac77a8de104ea1bc4777862b0902207c73f874b006205f4783408184e23b4402a825b0c0a088c174841b086a01743a68e7f006205f4040874502563bac18b8704825704ac867474d84e23b4412d860509021c1613a8eee8d5f410c41c45bd86460c9473f8efb0b7a4192356c59125e116f61928efb09be0c5c77587371dd9106e12d82711da21984a758de1009a09d477794ef1df6179c7248d810836120419185f90c0a3bd4779843b09061f3440f85bd0c55120e01a843b0826509c26d846302ba0084841441b84b609c4768866129d6378402682751dde53bc77d85e71c92360473f80310d5e3bcc81693cf0906136c20d82e9062e3bac776812b0d3605f40a1875b0ec2433c3828ee10d5a08ec6f146af8062096c1388ed10cc253ac6f0804d04ea3bbca778efb0bce137c35787cf0e9a3bb40be87371e0e3bac21d83171dea17e492246af8062096c1388ed10cc253ac6f0804d04ea3bbca778efb0bce419421d8ef50bf2088c77682e9062e05f43578eea9c9309c4768866104b6011c11f8ef50bbe53ac6f082751dde53bc77d82391dc23bb430586f10c4a205c821943b1c92045491051fd8032037278dc46301c53c1e040808300b604249108e489df3012491c4de58b9e1b22495cde5018603144954de5926202fc4e44ddfa6ae19e2314c629017e030c55045bd8de23bb2100c2011e161bcc78d42018dde1bac7834037a9e608042008037008e16f41308d810222377a6f1c6f11de9377e4a68dd3818a26b2314c9ab018a252a2ded4f30802080401b804700aa00b4a7885ff04b637746b085bd1bca0c9433c85cf26ae1b24374863d09b653dc6ef45bda9e610041008037008e358402a8ddd04b653c42ff84811b721a4c34b8de31bbe18243758628880310046e9825d1ba1100613782611da10806100827304c23bba100cdd904be374a01bc25b29e24c7417494f329de0c5c01b8dd71bca375434d8201205a47f421a84db0c7e377c2f086f129f218aa100cde5062e375434d82010bfe096c2408dd70cf237946ee85ed1b72137c200864d1bc6190c17486971bbe1bbc30493ac806f53c412d931d0bfe1204a7782611df639fc0a2864d1df200dc26d84df29d9051612d85ff0cf100de1308eed062e3baca7885ff04b6120473f8efb05d204ac34d8201006e17fc12d86790c8653ec8168ef3080217b439b883f018a05143ad86970b7a182477a54fb886a18fc77a85e10c121bc431394f99032209435654f78bc610ec20993eba7d618aaa7ac5cf0cf113a6240832529de1b24a2084e925dd53ce12d80e2a9e3096ca7580e31bc153be1929298a9db47f477954eb84ee098477b4de19bc2098c6e9439181260e42a74c1e32179539e0f594bea383151c8e0523b8be2104c91d8210a9bf537c7f652f180aa4bc2a72c1f903ea05ac8da50df876e0d8486f54ab82ce1b4c1e294aaa9c710b424946fb8dae1beaa70c13d09c5537e3f594dd8fc245faa6dc6d7238d534e0f69012a47b1624272415382a6534a8a5c13b229606c23aac0c128be1d5491e47c58e6a1f1420a54d98d7a4fdaa6bc0430132535600c80de8367162409e81b2a9a7462437e54d18b1603047fe54cf8dae473aa66c105246544ee2a581a488871bf489d86230885532e0488196a99303bca63c3c70385531609b9120a98701dc83d5229833e030491454c1a8be1db2a5fc3a9242952f613b8da0a977024c0cb54b98a8e1c0a8b7c19f22dd4be623c92f8a8e30824102834ea84f178ca134da783521c341ec8394906f183432582b328e116de821902b1b4e16dc41b5029a05208b22abc77d0fce1dec2ce842d01ea155c24a4443a0c647ec09b807708850fd61e483f4a96f042c0c054b58766471aa59c0a901bd52c61768fb8a95f4a2456b54ad8412081c1cc54aba5d6071a059c0b302014a2658286a915fd45164de9289136d111e8a28c0a80d7111c0358432a7d304dc9f454a98d1a4812860c3d52181466636d90928d9b10b42cc8535099a04f42c4879103021a9c3b187690fee1f5c3669199225d153e0b28d9302760e7c3b187650fee1dbc2ac854f0369529e3ba87fca94b030485b54a38db64842a50d17f0a5a524e2c194929e4f4a847a882631e4d3ade2958163033e0504a1a929706063222421d09922690c2e75b884306150c361868f30a93f0bdc1794fa39f460bc41838f329f473d0417d8fa28e5301a4394549d885a03c493151358b1244d2a4dc1db22ad430e2a590c2a5830e7c2c2909ca48f1a54a4746298062178421d84df08264fac3144683854e1a0a8dbc1e5258145ce2168537236e1ff43798743221d25a636d835287f30f2485f816f22da1b6c16d92470752441c1fc87030d764b7c30a8968a19343248b9804502b9526636d83c902de0d4c2a5910722ea17d493754978d921c02951c42d2545075e2af848e815f0f4c0ee816b03a602bc0eb549582ba065aa49c80d21e14eb69d686ac8abf16743f287e90ff21dfc2af5491a346176a85fc6db217d523e85187092409523616d8398a91719c42ed5489a04e1b2aa43c58d204e4d9aa42c5f30df9036e06980db0055520e16387a10e720aea393c6d70e4d326e26a84d70ae215cc64d47cb8bda1f2aa40c5f7084d1f0e81587c28f97) (q (ReplayFast.packedGroup 6 0x14ec83b86bd095e2c5229dc13d02f202bc52b8b17164249ac2d744ff8182118c3b78fe1224206cc1cd8137027602bc5a28b190b1a1af429d44918b16067c2cd845323b62d0424884ff0ef21c543fd49e3815e13044f14e61833e2cb6a60912094af07bc1ef835093c72cbc084846314ae038c53180c113c62cb259dcee1015d278e23180af13c607ac69284231bba12bc2058b3a93c702bc25789e294af48bc3f4877f1cc22c9c3f1876f0fca03c42168a57033e3f840e1839b24a9295e05788b90b36270c692949914be295c26685271cdf1b4c0b387f89cc303c445c80af0a860efc9e581c3033e295c6d9c6db241d35d629a91048deb02bc37a84c712dd1bd637a8b2d964e0b045874abd87b64cd255dc0c103621dc43b383f102fd1bd637a883ba9ee25ba37acabd0dea02bc6988109165a13046d98b3d0a664a2c5878103157620ec6ba89e300f63fe40cf8a5c9aeb04245968db3251602bc69886f509822cf455e8533161e040c7308abb8cf604240578abb139e10b4079807b092635d43f284bb0d2646a43ea8ab91cde36b423393c29cc32cb459e86f513d63946078842d02c6477c8874b3d815e13045974b2d8dea02bc69881eb095e2afc08492ee957b02bc698871311722af4a7b896d167a07ac69284bb09822d0c2578b3508462cb42058b750206394259ec713117253dc4b680af1a622af437a84c113d22cb40b1910f0ec604143f091d11b662cf2211c423234a06426d9c4af015d1bd637a928a94c3059c9314963818236a237ac0af0dea07aca4e46f5a9ee02bc698868d02061c4c45c86f5139e27a4496883b0de61a5425d80e3138636cc06089e08deb02bc260868d1a621c4c45c86f512da2af45968b3d00f612ec78d8a608deb02bc2608d310d1a1c4c45c86f30dea0d9485d89628553398414f82a91f2d398673c829d1cc1258e4b19278a9ef131c05752ef820620ec7254b1fa5de4a6258dc53529ed258e0b18b1b163e258ca7bc07b21f149e655e9279139d53c6102820304852e462c4912493cf162c060819f13ce2e4252aca5507da3bea5a6c1cd020522ee25d8b3691732d340578543117622e436b92470e0548c66a7904ba09648c2042c527081610b404254eb8d4e44f61b0913ca8bb067c424542da0ee33d402984bb23114da60b58ac0a4b7067c6a8909903812d260cf80c10da648d40b383c50ef21dec3b787b526d23f8417a83010685066e0cd8398815f02bc5a452598d4651722a8c0f10aa24644a164b238db218bc38140af815e496ca75921123b218f45918c85896e4012591d4eb015e496c6428b2724221b6c5918b4d165e53c492c858514c553c6908851f0db653c4868525983ba16a45318abf24b2201a802c51f1fde025c3a09004a9e348448ec863d0db20ca4a2754eb815e3214593925b29d653c458c51cd87964732a78c3a907fe0d44a76c6bd23b1438e8718180a9d702bc5a4925b190a27ac593863d14c647a459186db0e0614f41a8946d87920ff28f4d1e92011509e1d483fea8430f3c1fb51cd83c20ff28b2c045239936060538fe29a3b079c1ff46e1a0460842057cb490dc202bc5938d811a3a22e445d92470df934765a486e1015e2c9c6c088b91176491c5a486e1015e2c9c6c086d7269a27ac3538d57027a298a057c3df09b602bc1a88d1d22062afa68ecd1d12de42ec8b28b229a3b0f7c26d80af06a227ac2c08d1d07fe0ecc1e9839b157e508453140afa1762c8c45c88bb015e2afc8b2896f28470f34a2a516582124a2c33d868d161e20ec59f83c1285d34761ef83fd28aa0d42370d0bb22ca2c9c5a488b91176508c55f83d3284e42bc3708d1d0c6e0874a275165968a22e445d8d810dae14f48b2542796322c8c5318585117222ec05789eb0a6249ee93d9008a8472c8c5319423284e2c64a36949d879a0ff2a36cb2707620d6c1cf8f00a84f298c5a48b45212a509aa11cb451646508c29f88b91176459c5318b49284f2d2c29793cf161d508e0de8b4914c616144f581f323fe2c3c1cd83a9078250d458c53cf8b0a067c904880ea75b00d4a13520383ce480a978c6850cbd345631186a71a294b0627992ad8d7a0552951c01f005205dc06a52978a7a1c0a91cc4bf0cf148a61e0946ca27f06fc40384fd21e1433e20590b68847014c211506582764ab252ac19f0a56508a41ecb17107a2952804c5311b253c6e3aa8b34962f04ec58b4f07969a1cb45a54efb8b12508277ac19f29393bce2c59228962f04f458b4eeb82ca01ec3664ee1895e2cfa768c07b0ea939260cf92969bc744fc8204de18a664baa6c0cb490e622d2a598c6b321a520f609f813b14bd209687e8182903f067c951454f8a6a10b42a747cf895e2cc23b0c13b25811d6e02d843b00fe4ae4315405584c601523a6c47923111c16379862a89070134a77832309051816412883c8907038c06e847d004205740aa841b8a7e439a040c7371e36105202aceed0e0a09c476880551de617a420d84350102198412d94eb1bc20134a778efb248a17e477a86f10c5620643e385bd1cfe120c6c08095012e53c427881588b7b00fc83240818b7a0c8c01f8e7e80ab106c21a82711da2096c302805504460ba477680811b0208fc11c8ef51dc2177c30582750c4e3bbc40b94ef062e410c3d48efb1dd61a6c80440819dda09c4768805504b6) (ReplayFast.packedGroup 6 0x1ec09e8d7aa3a3147c90851bf876648ca8ddc0f5298d46e62c88ca6830704f40c1491791ea1cbc49448d58276245c46a519d87520fea8c7c163033e495a8c1c1a9236d451e1e59274a27f16140cf80f1252647c489f512585ce0e62890c1ed208144162c29124a1f310b44805071827a3a1a455c0f3115524863968920a0470d8488750218e5a24a27cbc961065233d27adc3db210e05d4a374f49846e333275ac8070fc2538a749d41711892cde443807b1201245e2018137027a2cdc48b4b2b96563ad417882fb1d253ca629693ce96332c6479482611bdd3d0e28b86fe861b0bcc78d830d1f453c6e17983031f453c1e90492329dd70c1477e4ee1898a2402768c0170052009400f90329cf3152c908851f2405380e48f8585114d258e07889629ac3404c0f6886a9abb12ec4834d27898e21aa1c8c1db0721334e0b58cfc98ab1dbc404925096971dbc9e247ed802e00a4012801f0fda224442c8899112e05941b0852b221e01ec2058769168f1f5c9e14b458806005c014853d0b224b048734b3f89762192247c07b091d2cf62018017005225849568cf49677067c872913296731b6c06a4b378a7a1af427b47fb8d7a1fea271c1eb002e00a469384e302b92cce2c68cd4965f02fc6ec47fb8a7e1fea595ceb519a60bbc17c8f4881ab167c2a180d4965307ac1ff4b218db616940ba80d4963b067c9739232963719142f5866320464d2258cc26f04ba380a58bc65326952c561d780ae8f571eaca078c3e961f4ee40d847ab8f563032560c16316352afe71286f31c712ae609280e294cb299437586ef1e8609bc70f4a6594ca1bcc7a4826f1c4929967ad826f1c712106339884094c7180ca0d4a5f87ee0ffc08d8a5d839a4df252dc10d1ac1296634f936b0d81295e0ae800f249927b66f5825d1bfd27ae293848f885a102c22993c3228e123a4f2c4b7006d278e1ae813b1d05278662a8b86939f4cb475f49c3848249cc124439182d60e424b8c7e722fd25be2be84712371259e91e94e10bda4ff245dc6db0de922e689181a907ae1c348108519291a0ec241dc6df05ca0d4a3fdc15109ed1f4e02991888f9f0544a6c46f58a86483a272c6bd20ed138e1d483f4815f02bc59e41bf81c63772057c0af037e3b82249c07b0a66058c87c86f31ca106fe21681bf0a661bd405784e509c61f3c03d843f0fa21f8425d8b0f01e6124c247867f08a62ce23e7c6f50fa6138c0df80af0e5a2c9c531896f03da41043e78b450b16114c216813d29be35748cf867b20e1138e271883a8fa702bc263897089c71fec27281bf0a661bd405784e3026e1f4c2a288b914ca162c06094d1216e1f6c03b87e1032e48bc9b448b989ca06fc29980af0e5a2c9ca3081eb0afe0644531807729491f4e3fd845309ca10b40df85331386162c06094d1216e1f6c3f0810f091d138e0df86f5015e1f4c2719041117227b44e7872d03ca2c9a45cc0af208206fc37a8d2503be2c9c3968ac089c71fec272842d037e14cc37a88bb09c6299445c8b4689c706fc057872d164e51842bf8a63168a138c8ce94d091771fec272842d037e14cc4f289c31173357406086eb24591fee3fd80ae8fa7139405787d311761fee45c87fa917748bc3f187dd0c5a53447f68a5e8fa71bd43e98a6513da067c59688b88fa702bc820858d09ca06fc39688bb164e48bca3087e3237e270a272c1bf015e102427290410b1a258409b89670fa61cb459381ed28c227844f189c31cc224b24f1c0af09ca41040df87d30e5a2c9c4f081ed0812258409b85330f5e25ba4f0c1e5157d1f4e4b380af09ca41042c686f514ca131c4b887d3164e0794a308ac11da227b24b3c0af081213944b0813720821bd445d84bb167122ee45c842d037e14cc057872d164e07940f684bb13c22ae48f0896689cb02bc45d84e514be102c25d8a5a917722e42058b44917302bc0df86f5117207ac593872d097630a245cc0af2232163c59b44e5815e13944f2840b0ff712ec4f044e5968a102c272807b0f9d1f4e0df86e90dea3c1a272c4e5037d1f3e057896f097a2cda272c13d0b1214cc3e7912f0de61bac0bf90b309c91f3e3e987d90c5a1d0c8c144438b1214d48c794e0837f06fc5a580af098e1f3c3fd80af208212ec2608b3714c62cbc4b78b45167627ac22180c111711fee05784c70f9e077c4f547cf917605e40578543097613044f18b270ff60d442b584af219a295c53180af0a8612ec2608a590f9e2ca44b38b331dd62c7252cc0af09822cbc0bc80af097613044f1835114b201ec4b74a5981c63584060896e94af4ca431e920b03a1278e59b8a63165e25bc5a2807b027a0fc48dd48bb815e12ec260904103ca078c2578b2701c62cdc5318b2f12de2cfc2c580c10a6a01ec85b840919ea1af458c83b1073e0d9c70d48b98d4e102c293922c837f2d2c0df8abe8ff72c9c05785af28c20d420dfc0af037e22ea300c0f1295514ee97587f90ab22d020dfc1bf107513fe35e942d0df906fe45c859b015e278c0b181bf09fe03c42608a590a6a10b49ca91db235a1c5c2ac87f889ff02bc2578a5c837f22e44f18163092203040cf846309fe1de43b29235037e48cc45c83bf164e058c29d81371aea02bc26084af165514ee08480e302f202bc2a1853b1b7216ac52b896120ee18049b2810f1abd14ee05785430276))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04599848f114e24442018961026e12ec26084e30a6e21942298e6110c6217421680f52392463a271c19f10ae2cb443e44438982100c67a8915080633d4453891101aa123c22184e30b3213342948901085a239436881670fee1fe43f5877b226248d446994e71251110e4808d5d080633d423180170052055c20189150816110c44381ed20e12196432887d0f5e23ea42cc0bf19cd207e1308f828a93152447f41d782ce114c07a842d0a66075a366c3652239123e366848f123d110e443886b114e24544838901166e10b420584428d9b131c06a88b70d9a06a440f850f10b221bc66b8025003e13044398101236d21ce00b801f0132009406f887911d6225443090b911d121be06a9021116e207c436c51f239d216628f81cb10b2471c810481f916e009400f881f07b23fc48da81e30201207e45b881f10b2440447a485983ca23d240fd02101a91b3645b85a501aa1ba40b586cd103e15148a89382903f1b3445b8d21091e035449088f08d9b22dc24783d9212e247a247c48f116d163e36881650fed160e18e831f09f115462018017005205549c384f683ab53940ea448f81aa1ba467f80d50e5624a41e581a9004a007c88191cf03c2147c08081d881ff0b6c92e40d58aa23b44491858312221b3407f848f11f21b5ca6d942b01aa0ecc33d84c102c2131c44a88e91dea2182247c0ff0b06248c48890b11152067c24784bb09822434481842d23b621b2247c16102ce2ce447340ff891e03fc2d5858281ff160c2478017004a163c43980df003e154407f87131222216433f881f10ba258c44648599222216472980f101ea217242cc5d10b9a1a3a247c6cd11ea248c2c1891129a6518459e848f136e22040b184bb113a1244482448f9246160ca3094d31222220c43788590a5603c443d88990982123c44b48838b06248c6b0819f0b065184488887b120e517c060876d0366221a43dc4bb0b051b36491858311761b32436c4c710d9207e25d88c48d9b248c2c189110d9a130446b887b11ce1b5ca5a942b01aa19ec45f8161103e224a43dc4bb11b2130446b84c710be0efc078922f0fd21dfc44987ed833e070a366c5831222229c7f9877d0fce349c26084bb120e48bc48045518aa2247c36688731246244400b80290a862c8444581df167a055c455887b1106150c5908911002e009425d84c101be1fb4a678403121a25ac46a8cb89107533c444487b8a862c840ef88ab167a220c4378881097613042c4887d10f603042058527166e42da441cb3d0a862c8445784bb110522be2a18b211156005c0148b3d02ae100c01288af11ba12ec260813d01be236495888d6915f150c59088ab02ca0d843698b3d0b32005c012801f0976130406f8099115e241462488fc915f05941b086d30b321334295910b0ec643e43fb48ab967a217c4db885710b22cfc1b0816509822004431488b8d9a21cc49185431642244445588e5110e12ec260901306c2059482089071202222c40089149117163c2c6886f110713043f646cd90e6248c3668403002e009400f84bb0982037c441886111d623a444a80c11116077c43c8b3d013201ec4778d6c9117218447580c1080641044778ddc9107009400f810123051b362a888f107963484439888b236a147c0b0850f0aa2227c44188671246244486288ff00f613243668b451225222e4398025003e0402439c4c70b07247c2a8c923122217442e68551111621cc45788b11166533c3478583104b42f408f91228b07160ca6784c5120614b42e6801f11ce08dc45e81db21e2222441288a8917b533c2c184c5120614b446790f1100e1f8468080e91c8d209646a88249167533c8e688f89163222c4398713239a245a457c8af299e2432457c9110ba21734389872f11d61a3c462867f03c20f2c85e8f19118a0f0c46c48739da224444918551111622bc4399419122d21ce85884c5116214b445993e7100e202408287e10ede340407a88bd119e2234439923528aa0f2445f48bd82c622345a09233117a0ecc93a48b3921a140c46248b19206140c46148af898a244433d88b31162528445748b3898a22cc47d852d122217442e68cfd0e261a3a67ec90d0dae1c3474948b3916624425a0c13b27ba45ba459c67b29423b82445c923122221ac44588b30cf624448cd8ed0916717442ea85cd0b8a22dca0c89290a06232a445c5511166241c69088870796160c8bb880b0ece222c472927511a6402445348b39246533c48b48ab82d6009400f8b409123151c228488b804a007c459485587560fda281c0f50cfe0f1c94985028aa312fc4358911124612fc2d3888b112222ac67e8d7b1c06154425b890310aa059ca5188e68aa335ec48884b70aa2466e89f88a68aa31c642a889009af722447684cfda16207d2455d1d112222244455801f097e009407f85cd0ba233f43478e53125219fc46648ab81e222aa5a0c101233522466698d21122d222e4438923096e12fc00f888b004a2244459c101224522464888b451116239429885a71c0643c44058767101218b44038599002e00a4012801f02ca22cc4488897099a10b4a6787f70da622a2459c531116604f448a48b382ca35d447e92812479222e25f85a71222380c5a284b70a6243c44038105002e00a40ab85a703e2007c04c888b02c62d0442a819f112d222e457888b1166) (ReplayFast.packedGroup 6 0x347ca3a84df0f12343c3a583710c2a17dc22785db052a31c4088826f0106277421a866f26f10a561058d1704e20a544ee444f809e1d321b8cd1f0a26141c68987010de2281a16bc0a3042632bc0be803d000233cc1058c491a2e4f4c3c4874b05ae31c41b883a5889e325a1b8c077040a15cc2b889050cbe135c26a84d304924fe459042d79892345c10580bb04f609e614a80ae8427134c26c822f02ba014c13c8c490426347a13ccd0f014631c410585710aca345c244827b08ce0a5458942138146134c0ac81790a2a141c26c815d008a066462b80531a1e17c41178c710072084c3c387bb05ae1e243a5875304f20ec216bc3df0dde0dca13cc465192e134c12d811100fa020c00380c9081616c2051c2e9060a0c1c1768caf1a3e340c1178c7109b2401c6b68d0f0146315a117c04b2891028e6248d170146344c21d827b13d9028e2fa94308003000405182ff05da34241ba8d02814709e463882d70676340c104822f1aba028a117c22f192e000416b833b1a060dd468487830f3e0fac13682a5058d0b5e13c8c71045e1e043d4904300020b5c62b805d189608a43068d1b06e20a9464b437182320dc488b42d7874a08ac11485b90012017c16b8c971a0608246ae43a5854a325c4748371839a330213cc22f0f0e1eec3c087a90002028c41682791a3e0e9419b83ed0dde0dc21d2ccc10146000411787810f5220b41cd820b04f2136426b8d611a060b9c19a804509a6349a13cc001045e1e043d480a30f0e20b413c8d611a061efc6b68caf035e0fb41d24d6d89a61364022832102b935861cd85750ae60b441cb482d9a1233044628caf06ea340c19d882c9a1b134c26f8127136d231626984d9008a349a051c2250416090204ec4d3018e033404e80a308ce231464b85b1823e26da19fccfd195d08be11784d30b61000611284d30a2614541ab8d6d00021e3c3c1833f0b6317c42f58d0f1a2e10a4638826f26a10cfe000878f0f06144c28a822506ae35b4117c213005a00cc01e8c57195e355466040018a26145411283571ada343419f84d31ac21ea43c0800122f608bc68985b1042601040198d0f2656315a000c4d300020174109947318ae17c4689932b1a1d35b617482ed27fe340a6b0cd0d067e3584151822a9ac335846848d0d067e16e46b68d0305ae00246bc4d6d8c16344c68690731a360cfc2898515044a0d5c26b84d904120b9c18c831b195e347c34894751a2e1e243e68d6d1af30a8c1144d6d89a6017c02e8c9718ae4cac6ae8d0f18e2119c41f4d618aea15cc1cd83949abb010c26a84d9014e4ed26aac4d309b2349e0c6815699fb134c26c93bc98b732cc0be8c5a99ef141c9984ce984be38aa673c25b04ea098c70084811b7932a69db8ca904c23e1a66bccd704de09dc1308f2c99af33546f9825d1c11335613182711bcd330e137827719d132e618394b0989317eca184b45803e009407e47ab8dd21eac59b872b18112d06185837516552cfe293911496732cdc605496b92d61c0a24fc5a10a22127c2be4b378f562cce397872d18792a065de872d177d0c2e1858a811aaa3a541838ec8965b2fc42058c04861b1cb455942f3861a3e8c179430da93e0c32590c5f50d8d2a061858d5505fe0c0c74d4a0b842221f47e949ed88ce22024b5c6db0dae0f724b1c38d198524864f6826f04c23c92489ced907ca3b52488c1a9247d24369d480ef27dd241e21d8412920b029c08c849d00de04023e5c03f0f95240e2c48eb691ff00d4a214411806a1042440c041110111960178464810b161c04247af8a6a1eba385c70b25e123f6020923a91f714aca7048f98a72521a135c0f1285d07fe13581fe814b098c05248ef82324be2474c11526fd239e295923c8b7b17b42de48e18d3e516a230c58528a102de05b84608cbb02dc32e48dd8b22400246bc4b301a9235616082bf164d233e06a912891971c349e048c98a6e4e8a462c587233d07fe32381fe918716349c748bf864601440aa48bda1323f82459c6d90c2a4d32458c5bf0b961b6431988afa52e1b22455c5c9046d22762c28f0691330e849d3489780864882449ca0b027a2a02446c70f2401222e7e18299015d222602180ab02460372441c3e920a522062f892c5042121f62f58fe4814b0a7c0528c64883b164420e487b9e8a09dc6f548798ca641f2439c5c11bc921be6dd8e9904ee02ba432cdc11b9e0bc46df485d8bd64d2242bc5150af9214642882a7054a36da428cdfb055a36aa3fcc2f91dd51b3613e83288d833b941538f148aa33fc428f90ee891f024c83d40ff82ba00ac0b6885081ab035437480ff19fe123a2a4c0f50776070a247c91f01fe131c47a886b08870b04466438f875217442ea80250b8a0f2493582db19aa0e3c36082db12ca096207fc0d50886319c945867b217603fc24788a7033e24442a888e1119203d4407877d0fce538c2a4455181aa110c633928b0cf60f3485d80ff114e123c0de89110ba2175401285cd0b8a007c89f88e5119621ac08380f50782079c72740ff8886123c45380d50dd203fc63390af0a1a15441d491ff18cd03fe07f87f90d9a221a3fcd0bb18cd1b3648a86cd11c903fe00b802902ae1ba42ea8cf7110e247c07f891523ce239207fc3a901fd138e10a8d788887035437485d50b8a110c36091210baa171406a86e90886)) (q (ReplayFast.packedGroup 6 0xc662b800119b203240958caf006231c411d80ca8257134c26c805106460572065ccf300ba00bc08880c902fa01f43a280cb0272340c177812a8273135c26c85130a2a501417340cb8192000466c82e9062e04ac6814031800233642fc8c570192144c28a8507009a0a24111848104760ba418b8caf032e33cc1aa8d03006205f4095805d06761d143db89df00fa0b0c1b740c98002336406480cb063a050a065c17b019234240008cd90196345c13a8d0507d6085459340cb800233640bd80c91a12144c28a8d0507d6032c18f8d03027208e4679835506762f3209cccaf02f6342468283eb0a2a141c62b819702fa2882065cd091a0a0fac09c84d30852343c0bd8caf0a2a141c68f80cb09be17b450e819702720324174800119b2080c6ae823f0472325c6898cf30de2027c35786b082f732bc0008cd90192050c18f8d1f07be032c0bd8d0f09be04e410184d30a2a141c5198197210207740f38d5d15fe26dc64b80ef16f505ee0008cd901920c7c68f813905d23424269937b0852118c68b82750bce19a46238828819734140008cd909a605f462b80cb1a1e056e225875e8197347c0008cd9019234240ad8d1704ea032a0adc00119b204e40be8c57198204840bc80c905d20a3423f823f2352344c21a86f10f95050e2b98575072d04e66848c7104e603240008cd90197085405740c98002336426984d927a2342426c84d70ae615d41cb82e7066e0e541e4834719e603246388d0507d632bc18081af14ed032668283eb0002336410192911a2e09d4064823f1aba344c64b860b054a40ea064c00119b2013468283eb09a6136462b80c902b632bc0be830113f5032626984d90a2a141ca4a40a389a61444283845108f24dea04fc60b2875012602493d4813b0a9c308405389a6027201ec7ab1671002621d88fe80033414105800119e6081405180091a120fac136803d0c2a014c3c387830f761e7c06482c50196325c1568d1b013e135c26a85f32481032e68483eb09a6415c19b823d06de315c0bc817d195e330467e829106a103260658c9700de34241f580c88197043c11e8c568193185411b823d066e315c1b7811102f205f419f8c7080a70024684826d0146083410780530bd6345a01ec0091a1209b4105803d013f0a4c057403d807a3302029c4d3008200e4687842918e100f601e8c5701460024684826d1a261794107878b100a20ac029844b0195014e01e8c57001234241368d130416343c0298291015d014e0008cf300d2028c0048d0904da179410787870f76010c0908d55195e014c21a809902f20b5a029c0a30012342413685e5041e1e243e6800119e6081426b84d5279216f468d8d1f0c36490a01ec20b00ee0922005c43b17dd002666080090016048401e825b04e2038c23f8d16807b2314657803d000233cc051820d0f1620140298705047a344a029c8c5195e00f4051820d0f0e1eec0008cf300d2010c0908435013208f40bc83708017002410580530016092204ec43508764864687405384e2014c68b400b98ae00cc051800119e608343c487cd0e96002c04d8c9709aa1364102806f014e00ac0258caf0c2a014c68b85eb11de24146878c9b082617d426f8d1e8137016c087807e8017315c01980a3041a1e243a5800119e6002c6578cfd02f2014c68b8b1b1a3624141d2400b98ae000467981fb0a2a141c09b817d032e113c687800b021e325c4828d1b00a62c6c68b4053851e11fc55c400b824a134c4db892d08160ebc49884bb03f100260fd80a3000233cc2698c71007209bc10687810f121ea43a9874b013608f462b8111027210d40048d0f0bee5204210805308c632bc064817d000e01f2004c039014608343c4874b0f9a1d4c3c3875d0f021ea40fd800b02fa01f400380090192102c0a1400b873631142658caf013a0c9c18c8d1f1a06002c41a86971a2d002e21b843909ba102c06480070016027c03e9477036a05ec19e94a682730444a22808300fe325c0be8009195e0c9c18c8d1f1a0651dc19b9056813731c401c80a304de08343c387bb1a26026c16b40cb8092134c90991a5084e347c23185fd0de2345c99c86248137344c105824902f231c40008cf3040a15d42b884d509b201a404d80cb1a1e012401580b90236112c8e940cb8bca31c401c80a304de08343c487cd09a623f420a843508c6049c4db80c12761026e4628caf02f2179401c80a304de08343c588050f121d4c3c087a903f60004679813d0272417c64b811b0136012468784df1a3e0c6c68180cb1a361824312836505a5032e289851503760d4c0e691f4813700e4051826f041a1e243a9905f192e00046798069040a135426c802b23a6026c21a80cb0f32346c22586931a1e119c68b41fb8146000467984d30a26141c1098caf052a315c232823d1a2607ec68f87010de22ed409e8a7c83f7084c657803d08ca3304051820b000233cc14a8c57047a344ca3987890f9a1e042f2817900d208140fd84d509a613646248d1704e216c40218d5d024200ac8f78c97107a026c21a80d30b724d3c2098d0e8b7304f409c893d095629ec076888f0e6916c6624827888cb0a5462b800119e608f41098caf007a028c68994730f0e1eec1b8cd1305af1bcc1f88372852b084c65780a3000233cc10284d709aa134c28a850700ee05f40cb8a0305ae) (ReplayFast.packedGroup 6 0x346e17682f1261923be4778dba9a2f37a413b8f3a9a1b34349834d1383ce481a687d3052605340e7ae8d03260d34364fe82ef1069342649082ed05e2280a682c2ef13f9340e17889fc99fb38ec17e8e1699e7049476b40e5801e00640724ce980ba182c95d4cdd82420ffa66cc5e10dd60dba660cf93055a397a3adc0350eb532be82d82cc9937363c7c98c97813a3d8264acd691c5a02746fc4c93824a0ffa63fc0af18e33c9c950825f04ea3cb25e5cbcb015d2f865f0827304ea38825f0ce1b04ee3efa5c1c6991066090a581c6310bb52abe0b188e70fd60fdc08291be94732f845c18b03186e28e4557819f078234e44734b3f8b0e2cfa631c537278d315e62b8f4104ba3e0a62bc25f04da3c92625c015004e055c8fb47778eee1fb2623cc471c5e09847ca4c4784e6097c7064c45988a342c1398c72988b098412f8c7e97972f2c622826119d131165e58f9104e638225e5c27504ee098c7004129a52204a498e49e98042004c0724835906a09744f44bb5854a3d825d4c401015d04a602381289687006c007815c837305042c481b922612ce679882711f492cd6025804d16552c8602a8b2100aa3bda590c25d1db92c4e023823f25321bf2587cb0f1d423e2417e8f76961f2c3c75582ef1f012c3e18482f11d3d29f61788a7b9c1a09dc7cf4a5784c2098c6e54a31a63a32a2503c50d21cd27f65e589fc940737dc1308f2e93fb3c941318f4493d320d41318e9884f709ec4f48c6c939f09c4996933b139d27b61388e1705da38824f4c2711a520bb469b427b992a09ec13b8cea84f70bb413d8d2893bf025c320824893bb152c353910693af008400980dc92a30044984493d8156420a498c2f119b924b60c68911808a055247fc2771e8923be1308e8e918b0c4412e8ea0917b17e4240488f911e3d5c12e8f98911f098c965483f8c06491241ec40b1a6520d675482711d1d20b61b5813b0a6e2c3a414ce3304e237ba3e6c5bf235d1f2e1d580ae84d309a41d5921484d302bc1e6870d04b61f2c78b87cd040617fc134865327ae009412c42698f9a0f343e58f1704b63bc44148ddb04d23c34857928b07524bfa414c3cd233a4a423e6c3cd1db21f3412e8ef08f9b0f3476c87cb1e2e32841378dda8f970f3402a825b04e209dc13a8ed91bb63c3405583a904b2170492247c18dae52e23dbc8bd24691eae38693d68f37079c049944b048217e41234799a8ae295a3c6c16711391e1e985819083a70f2c0e9475d84b219740d6857c8e9b067c84447458a263ea239bc5470dae41d239ac5130cae43ea382c3cb23391b1e4a886fc8d63077c64946af873e050489a86779ffe3fb2337c3d912211846032849d023a17de058810088ab164422a41cf8a7a1482036c06d039d0a2e2ff828b090116f6131810f053e02942dcd031059116c61af89d68acb488400792d289fb1db427e94cc8a2b003c8e544dd8a962c8a26ac23306ad132e0a0813b1439122600891b086b3422c1ac4465880a035446b8b450d1a128a228d2811aad10e609f8a8e88530dac09f86a91d81109e2fb85f521cd070e94981c2882b44fc209c68d18551046a3888e287d7058c298889c874b16142d4437183da0ffa1b7c05f0c160a9481443478c0643da19fcef317ad0cf609d88c886470a4418bd29f015d0b4e1498f27015d0b1610c8291052619dc06f42958a96441a115c1cd023e07d2064c2a70191084e15682c8841f09cc13b8d4481970a9c065420d8bd206ba0fdc285015d06be322878c82f71bcc69a415b875200f20a1c27d015d04e6086933c82570eb4057403f8c12178401f40cb86760326306822a8147192c01886090f361f0434040818ae64e4a029c28b015d00fe378862480630a84631400180023364018823f0002336406480310146347c04080531a1e00fc0658323195e3434660403f8002336406480a31a3e344c68286f10a0e144c380803f18e2014c68785710aca17fc68b848904ee119c10c8b348197000466c80c90062028c68f8d131a0a1bc428385130e0200fc63880531a1e011c2b8856504460a2c11c8d17091204e42338d0305e22ea2051c4d709a6144c2838603064a032a040c00119b2135c26985130a0e02040518d1f0c06032e38186c68147014c68780311982231465784df0d4e020468984d30a26141c68287010195020601880c9007e31c466088c5195e014c687803b1a26178c0008cd909a6144c2838325062e347c68287011a06137c3788737107e08540618b42807f344c0298d0f0bc6000466c8031008e032414494ef1a3e04ac1918317014634146578d030212137c01f80808257000466c8031008e032414494ef1a3e014c6878d1309a6144c283822f195e341438084df01970c243788bb48147000466c8031008e032414494ef1a3e014c68784d3064632bc26f8123136d014e0008cd90062134c0ad40319a0a315c064800119b21454283812b195e065c0be80311a26032c0a18c71009a0a24051805329de27f41848d1e8287000466c84d302864dec25b875e8287315c08880cb0062344c0008cd9019204ac657817d0a0e14540cb85111a1e1144208843b08ce27f468b83091892347a065c0311a26315c0008cd9019204ac657817d0a0e14540cb84d30a260c9468f87010de228c426f82151a1e27a49bd875f014631c423b82771a2d))) (q (q (ReplayFast.packedGroup 6 0x5941b0880082bf057c1cf8bd516e62edc4c782e1095e12ec85d89851616138a4c2c95b05822b2a0afcbd502be0b844c282c116a92f562638bb7976e2f5417083df17a30b04a3d4bb782be0b841ef8ef5176e2c145de947b033e0e7c89a84b30eda04145e84ef582be0b8477a8b05177a2c2c5f14ef5a9362dca775c453264d057e5b9909f02bd3b862598c2e97ab0b844de4bd18a9230ba44cc19f1fe6426444c415f82be0b8476c415f898e057a4c7c1df22ad138e5ea898f1de62f420afcee105c2138c5f18b05033e059c1db815e89c70b8426d8b730e1a455ca4d83d903523e9c2714ee185c230f2586cbe3076a2e124b6c5bf0c6e513a271c4e312da0b041618b0c92db25ec15e896c9d930534a654b73a1760b8451d82e11d920b845b9886d03c63b665c282c113793b2658290df17c52dce1708a3b16e60b8476483b314aa2c12764c3df03e60fc47644b738b460f7c38681a9239e36dc4368c7f0a2607e426d84bf16e53b261f48f029d6f162488590b311f53ad603285f69d2707e44364e09875a369a6dbc3d91ff531fe8e783d90a3e46d2615c3d903520e62568c5e306dd0b86a1282e0944b11c423e857c940b0fc478049f9852631fa4f7ccd704f10b8617089d38e1a48142a1869522bd0f6e303919685c30b841ed90bb29b60ecc52a86d7218a28944f7839f13a527be50289ef279e27e24e9c6d7218a2894a6d83b314aa067c8ec86a7109a28221edc2e129b6274c1ed83df03e6276426d8159027a0fc474149d385c2533c198c4db02b20f7c0f9833113a627440a0835b1d050cc609e8e8306ce0d8456842e198560b8435381bd09b6506434286891a2a436c625839b28ba2212170c1bd09b60b8468a833124ed34562038464987304f46ab433184120054013820302ae0cc2615d4190d1a035436b91cf0d121a1431e86fd116a436a27ec19f226a13f44264c17930e2c2c4c84c01a1ee48125dbc70d210d2dce2c984a095bb0e7c5dd433da1b6223499285da81af30e4519841516e630046db8c17095e2dec85d8add0a6e0db457f8c2b17b6067c06b816311920cf407a86d10ef604dc5db8ff9102a1ed403b8343068a0af416882251a2a02ba6eec4c7136d2b761da83bb15b936de61c8c01082a2dcc60b886d03c636a64db8c3385822dea555caab186534561d68215048a34541994d798b3214dc952842d0ec61f84974858e9adb0d9c9e34c178e5a30ea600c41518092dce5558c34958f2aac60047d987b207521d0c3a1015d1dae3b587d8882b1054554449188b6197a20ac4151ada348457f4415958e35b47048c23182e10546bc89b721622f6c0b3819f1846162c61d849116f630ac6f38b729af3305c5ed819f03ce0ffc1fe839b07560ecc057917921324eaa20acd6d158e305c6bc928b1b6e19ec13481e70829305ea4c8ddc958f35b46908c3503d612bc2638aff07fe26dc6b68d210206382461180c107360eac56380e301de36a20ccc63d042a513a0b6c16d03312dce2558c16958f2b1c7798b729adb2aa45198d6d1d263a661e581e507f93a4e74c8d6d098238244db8c23182e01ec2578e929d33131c6b64e9398561d5457f4e59801e5352530c42d01ea2982729c4af1de630aa6b6caa9146638246118593186a35b41e58745239a26dc0609467101620443b387591ca62f6c8049275176d394e6bc9123218e03a49f18c169adb30d46b6853115fe058c6db889c9adb35b461a4e478e1a462a719c6fd0daa1b22706c0f1085a48aa704c4bb08c60d4461a4e039d6a0e9220ac415136d37ee0f883fe9be70f4c0f8435186a22aa26f3d24f29911c16335948a89c70eb410a90e904860634271435186a21c146f38aaa9bdf0e7c5db4de7a84a4f926f2c0f52525376e25180d48e0b308c1a88ddb0e0a377685d8d789bb75264382cd210e0a35e4945867b0d1a2bfc6db826903ce26dc1358c2a9b6f2f6c1e08b7a8e0b42c461d8d210b0a2f6c57f9235020a201c2d484b7182d0d4655483510e0a36ae6d5871327c935ee09d83671d710d4638283511af536ae85d8c3a86a342f40f089b707be49a41d58351057e2dea6bdc705146635b61e492751ad935e661d872b187135b685d83c91876161457f8bb716f60f1c93294348e0b1c1461140d782c60eec91940d181a2035a5eecaff27be2dea382c5a70e0a2f740f993e5299e2aaa6b0c3ab266d2f763828bdb155228cc8f48bb7075249f42d384bf03e12ee699b8da693c71d9c8044761a1f64312382c7610e0a21b49f247058ec21c143b08bb902b2440c4f14bb997b60f2c3828aa9146605645db813b1d0a0f0c5bd4a35817e06c23b0c761146628d4555cc390e62301251ad3e529b60ecc57f83eb15511d866b08761297e30ea3b0cc3b293a28cc6028aff17b62aa43b08bb693c728d45ee8aab13c62ee26b0c71315fe4ecc9f2928f17b62aa451992330ef61d9c8049427176d21b64368ff08e8b1c343a247af82761eba6aecff703091d160d485a507b2473c3a28ffa9aab150c8ad434d816e258a1a5c34b069a412a288c01109124d9a265c0b70af9127e2a281df02d6064a059c0710a2215f424f80b28873132c21c89c69a731bf401e4d378e5e2efa69ad3e5180134a614d829f1cb1349e31e803c9a3f347c136826f1c5d347e7aa82731bed1b9e34f86e69a37346c68b82711971) (ReplayFast.packedGroup 6 0x26444c389b3134a1b4c2a7443f858227da0d1d4571fe90686a6781a103be41044db82c116f90686a678a3d0d561254a6784bb098212bc61481a1183a162c5df839f027602f20d0c6bd20ee054c67a40bd80f62aec29a807b175a242c4848c2106ce10b40bf91550ec61d943b4855d034606843f0876f0fae469c0d8843f088203b405e85e30f891abe6148c1d1862162c060807b0a6a42da355d4cf187502ce0d485a5016512b625680fb16e5154e35e85528ab74c8c38040b38db602ca2a9c7cf02a21fec83d93230df913f684584fb89a623742c8900d292112b607d8495299e247224ad4cf137d10ae36c90fb201a468a07dc4c7085603ec3978391146d123625f846081f710ac397812d085613f456e84e30b4a12340ba912301f203ec29e84d30db6148486386130865123638987a902ca0d841dc8bbb170204ec25f8c25091a156c38a85530eda1dc43d987e10ece50dc6c982a509f614d424a8c19095a30b2246c4c51832123496644fd825a10aca7684e38e260f7c258d3e5186910ae26394cf097e04b41ef84b107223104614853d09a6169451e853109c61b6c0ba91230a4203a407d842b1862524c8c944e3988228f4a768d3723d21ea209ac135005512c69f28c36826b052409a449f873e2efa0afc589130904b60af812d1db10f862548c1a83d319d4057415f898e057a0a6c0c1230d021e07c81e902d6069c25880d5010e00ac0a6849e8467119c4d5423187e23eea0afc15f025a089e1ef8b36825b089c096823304620f8425d84c709c60efc355839f09fa1a9c14a839f033e44d43b687e1020a2c2c60b8bd323e61abc5eb84a9179d1aae27186ab11762e4a355c4c70da63fcc0b3898709822e9c29392eb095e2ec2271cad7073e050426384bb15ea2574060867709822bc21f0c233044e04b411883bd0e5e0efc56e83e10d562eea1f0cdcd177508c60968233044e08c41f088bb0b12152c59184bb098e066405784e3132220e61608b5e89c7067c7f988990ef22d2c4d643e18976130426384db12ba2bd457880c1081622ec56f83b90a962c8c25d84c1098e0f7c31e91d912d648940cc80e31c6108c60968831044e0f7c1f08ca50461087e0a6821f06550f86119815f044e04b441c84e307be07d41ef83dd07c1138e0968227046620e427183a090730ef42c4872f07be2f7c31ad09d026e20e2271c63d09c508ce096815f044e08ca1a9c37706f60d4a119c893117608cc4498b07033e31045df8525073e2774426433d81264572119c8931176224c4188ca507be08c60b786db05b60d540a3889b0a9618f47648231046618d4380905900560cf419386bb04ae403a449c893098e259249ad0fb26bd192632483b716c1224e58383df18822f947f987790c5a48448ec851f0d4e519431a4839a3a218d62a594bb03ea4342271c09318d1108636c86d510810f8e912863508410ef63978b00866304f41f1412d844e057c19884e3025a1cbc1de412d82be089c19884e30e5e057c113833109c604b40af8227066228e4271c3df021207bc26d8839135e138c6204331844e057c198872f07be169c0f984db107320e40ac8893147a3a0c1b38d36907320e449a8a3d14aa2c1a16cc3ad05b124d616d86db0c7a0ecc9ac87029073169c8ec8a3d29d61ea2198c22702be24d456483bd025b136c0ac822702be0f7c1ee8595025a13048ec86a7107244f46bd8b92825b0cc40968dcd96162f7a564c15f044e24d451c83bd91760ef49408a3711ce1fac08292a716010ef61de83bf159128e61748227025a150c26091d916461a9c0cc83a11072517489e8ade8b2b0ef42ca412d825a2f7a49ac935135f22ec620493589b647643538a3905c312ec26084c7126a0b844d74c85818219da48cc63d19091ac606289a8844f089c26d89190d6205ac0ef91130ad6074425784c717ab1e6490b46b183be528c2a586b1164647641938a0503320e825dbcc2d094e309248cc91902be25945b9c72f158726e44b3c2c1170125964df891d85822e1a48cc391044d213e614872f1849020e31592b901051c1e38c8dcc89c712ec26084e2844f1c1c42782268cef19dc0d8484f898220e626384bb23b21a9c5148933144e0304293840b245a12bc5164707844e22ec09e8227098e12ec2c491d90d4e44f447387f10fae2f4c260852b250a2f3c3c8840b2355138e2718be485c3264c17089a6844f057c41c82270e0e1c6c26d8159027a1ea439783d517762e041b383bd1d711c1e26d8159147a2f945df83d50e0d089e41c815f109e1cbc51b8bbb044e2e02427c589147a14ac0c18767101643c46204839a182057c3d4815f05d220e4397812d970204b451b4839947a4a0489e412d923a246409647a997ca1cbc5ef471b8e5e28da2f6c47101c502ce89180b30a41089e1b3839f027a0ef4369818302ca1d8c3b287b3109e1dbca1b8553257d04b61de86d303060d8489e81650ec61d943b38eb70f66213c31685ed286e0d0c113812c8e0f0fa46bd46ab93ba13f2324c3bb076a2b822cac3df0772165456143e7803208da1f1ca5507c6067c2c481b50ee21d9c295884b07ce44ca16cc21512ca4144195412d8d3614ac2cd8589099a259c355870710721c6c3d4864905b204b42b048938282224a4c2d0a91fd92006119824289c730a451e82e11839060e295818285c3)) (q (ReplayFast.packedGroup 6 0x475205ec08d0e5a0fbc18c80bd03be2c1c20989bf097612bc6148ef3186105ce7f591d4817b023439683df1bc60cfc18c858d0a7202340f189bf017a1b3c5f28165097613042578c29183a1abc618807b254a10242cc91730eca13cc2ac876f298902f618c81e3137e24a419f80bd05ba1afc0b98cf50812106425786ae867f023418c835885bb06a42c685390b3e134c16d817507aa51c419f870f05b90d663968a3c817b0f7c6f181e309760c6426d808d0dd22a0439684c1073e28f44df8c29095e307409d858b01790cfe21986e506b10c662c68539097612bc26080d5067e0c6427a81510d7e1adca4486cb002a434c837942a867f131c26084af09760c640ef90bb011a1234220939f121a0cfc3f6839f0efa2e9c5d88bab0fce340219fc08d067e1b444f38ff302ce307c6f08c0e867f2b7c19f8bd2891b25744c889ad136626949cf890d0da2059c21685330abe340218cc4af0976023437483df0632378a1ebc72d01190c66269859f0b1a0f5c0d4870d0afa0f6405b831925b630aa234d1811f2d0f5e0d4870d224612841eb439582ce43fc7f943198b1a134c2cf857d016e0e6418c839488cb2dd456580f315f10d463a28de286330c6418d907682e71afc9d0408d803a2e1404682c1098e05ca0d3c67f24a505ce00e89bc811b00741ef808d025b42ec01e40fb8d0e0954248408d811a0074599408d811a00741ef8464811b05cc096801d06a2023407d81a7003a067c2c283df28f63bac77041a7803a16145f18c2709723fcc9278c1a81f70074582408d8a7e16940b581a903b6526c0d380fb27061cfc0468925223d04b600e812d07be2aaa232cbd1137905ce0b9801d044d05ce85d8173003a0d44586846482e711a40ea83df003a2c340b941d590da047c63f417383f21c341ec81a903aa15447f88fa70d1a05cc77385f705363bc2234c01d07be51ea232cb0507d628ea1dbd4ad048e18dc5814393a2224dda1a8c01d1879065620284071bb503ee0b581db032901c636b85530d660d4200ec12d00e203ec2a1801d072636cc1db8465077e12bc263854307be18f44b58103121a0fc47364465898e2574220c2c115990ef63308468876f0edc25781a1098e12ec1ef9425093e192408183dd077a11044f38ef317b111061608b70877b264c4c4897f136a0d6c07a8e6c876f12bc0d084c702060f7ca128ae112be2b6457e83dd159e0ed41ad80f31cd90e4e2638da8803b150c6d9801d0e260f7c2a191410ad615a46f1859515fe0f745ed8a3327662f7436983610ef61ed41a182d1076e0e6c1c943b7833e12ec61187b71bb900761ef8543228215ac2b48de3091a0edc6d9801c876f0e6c6f78c9d1876245435d86b506a3434ca0c401d87be378c61d848d08820f7c2a191410ad2159c6f183b70976308c257835108ca481433d86850d120074260819f077a284451189f514c228aa00ed0db003a0814011820711b621fc48788c7020e0d8407a8d291cb912362a183df1bc644dc61d444187be378c57f4433a01a066c2ed44138b1a51a21dec19f229a50d43be8ba512e22eba1dbc57f0b1616bc8a78c2286a30ecca6d40fb825a03ec288835107be36aa1a8c511186905fe39789be81f703ec038812d077a10cc561858502fe0e7c6f788d311a22e4c7f98105100e16a45d38d370dae5064209873682ff2b0c2c2843302fe0f7ca1286350f5105fe1a8843302fe1614397844117ca127c69b8a3d076e50d2220d4db091a0ecc4688441110905fe4dc817f0f52237c246417f95ba3fcc3bc877b0ede1d9c51b8361177604ec0d8811102fd123629e85a30dae506489b92a3082510ce1a88b010a7a1cbc5838ed1116a459a209c55316610d466f7835115fd0ef603883df01f607d409683bd06ce36a21dec3bd08661c4c20984e30a7a1af439793b3033e0efc0e0877b0f6a1d9c389839b07be26e451b8bdf06c21b4c887834318320b442788c25163a04dc85690ea886710cc9d98da9212a28f45f28c410a620edc44e43bd877a53b41a843bd877a10cc1a8848d0b0a12b45f289bf213a279c09b94d9185112b635e853d09a620c436b92a30aa6232c00e802702ee233c34692050e4e15a41d990eb026e212c84e8874891b42546204351936e30d41a889e717b510ce57f8b070d7a14f441886d72546154c45a88ca86cf152c35e81510f9e1fec0c890630ab503ee07d85110a9e01c407d84ad06ce10cc3e2851f091e04dc355848c8f8b01c407d84ad24220d9a39ec2250e7912363d4848d21391aae1cf8d3715b9197e32f941d0ace44e487545538a7a1ae4992454f80e203ec2198b010e5e01c458343678866153c2a9872f0aa6127c51e85311a6e04ec1b393b91aa1154e6208a37077e2b745dd94351ada118429a84b71831153e21984128a2314f46d9441388262c020d0c6bd034112b6a7680fa886742eca1294190d121a3446b86d70b4614f426991370d661ae4869801d004e05dc29090c5086512560a7841c88830e7ca1a443f876650d2209c72f160d0686896855281f701c409683df186a16149f2835128322bfc5bd80fb0825040686d91d881f7067c7754071825a03ec2568da90b1a444c6d481a109fe12ec26084af087e1b6c0ba9123202a01c42888100887f110441c8495087e1b4c2cd82c116ee153c5b6449585822d5a220c59b1266) (q (ReplayFast.packedGroup 6 0x23266a48d4b1192258c7e740fd81fa222a019c25b05a600cc463cce519c63d447a686450bd2199441587a71106258c7a5403384b60b4c0198a0b0f161e0c415879f110616d46a28d4712c63f3204dc43b0135221634c88851115226e7ed82711ea5084e10988c7015e09c44654899815e0b4c44c8fdb1062190c12c489984e23d4c3c7c6451061084e227825b119e22641098e771ea60a9444d8033208a282a109c09d0f1e410c3c1879d10ba084c72b48cf9fb63d4404e803320d6282a44cc25b11323d347a985e90c8a02743c788210cc5226612d82d30066282c3c0878320861e7c04e88c91f9e226478a48c987d20a8c16348b991723c7a442c8851192232e67980e2919322140578271118f038c461c1251e2523061388e74917309c47b7489b821e0b2244cc11901560734836488580ee090412d844f05a602ac07e887f90fe3d347a98f411cae043c01a821300b61e843a4807d02fa3a5476b804b024a037a43fc25b110a00cc7e98fbd1ce217ac1f8887e910b096c4428897821e08443c1879f0be200cc109919511270fc47e0488584b639dc58d8e7490ff043c8ca460f895e183a07ec63d05a602ac08c806f20ae4b4c07e90bb095e508401e449d8c36196424e81bb21761a3a43cc28d0246038a43ad02b00611126224902c909700c40018fe4813700d42f1809b2572177241cc11925e920c604e93cd0b1d084e08782128ffb410c06547cf814200c23e2c5fd23c51dfe5368a9d01ea2922307c5ab0699018e307806304591d16534894101e62a3239fc73f118203bc07a89988e7f255c57380f315891cf639b894701ea24ea39bc0ef01e229ba37bca71138a0d9453346ed95e2102c57f46e5817e374a36fc9d727791b3e2a2816b22a51b2e00e895701822b9202ac0551e25115e22b82588d0709bc76b467f808647ba059c54302ea53a4059455784de23fa2a4c5c329e913f629f9181163e106a271d271147513567798bf8895b04cc98043f5803a02fc0628996876b426c8d043a188ce3f420b9c4d302e50e561d583f486c7267c6428bf0867b3bcc5fe4333a8723762189c13d08290b8626984fc85b304f46424227875649a20dac6df05ca4582046c6a91885021e1378f40803b02340578087003a0f7c15e947a830b1b9426a41838da205940da408d85c20234043801d07be089c398947d28f60b641d68183010e2f7c0b2808d0da20ed41b682150cfe2c040cf8ff3072a23243bd82d1026e20543b387b5066606141a286a700ee0894357824485b3021c5ef83b51236060c0468537177635b458083d90f56070610c896c836b0ed41a14183895a02343968313036a060c16c81c1036a1a0c0c1808716ba021c0468add074226e45ef821501261b441b181671fe61cf412042d9810e427c56e41b5836a089c16c909f03050b660da86830306021c04681c116ba26e45c08bdf057a1b441b181671fe602bc3bd821501261ed49618240836b1a0c04382d9038226e40cf8183010e2eec5c084e3186a14fc19e8137097e11840da876d096604142a48c2c85b3060c0e0808d010e0b6400e83df16ba2f7c36881671fe61deca3d89b90f6a0d1411282a7096630b42ab86b18126091a2abc77b102a18fc3578c190dda155a357c6230c7e1bdc2998c188383021c0e08b008d07021c4b346818c96017430682b30b3308b49e6868088834c5c714441989ea029c3ff824087af02fc358436981c616445a741c1895a0702198c21504850c4e0438c4085c3021c00e83df02590b661b48363171d07060c182d9010e526c0e042d9810e2b0a113c087038300741134183810e02343988a3682bf16242c58c22817b04f40af4087811a1cb4263808d0882060c04386af017a16242948313130e25f484f83bb13221b441b18ff3072a1de4168862d057a0b6405740878626060c2208087131e1b3a043c9bf160e249c5df808710a5060e04680bd0a5213340c1859d033e0cc451e90bb095e4e7c9d98a15145a0704368877f0ffa10b42608a268307110405e84cd011a1a0c17084af07ae078c4ec8adf15f6060c2cc8763083210b42628af087af0f5c4ae42e188820b8405e46838d0642eca748b0683c7078c4364087828e021a220c44105820fbc2578b7709763bcc5b74441923a0f5c220467f8e1a473c6db8c7f21760f640d48e090dba1a140dd8611076d0f5e43684bb0b561d121cfc3ad108208541298292817b02f46ee80bd18650c4e05e831309c6131c4db80bd0626138c1cf84bb1ca6308a189c3d70cfe0c4c365867f0d9f131c4ae46cb931e1abe26389be8d5705649414683a17626fa33fc08d0e5a12ec189839f011a19fca0580c11852263c57a467f817a2bfc05e898f18750c4e0468369073e02f400e80d70a5216240a086a90f620c4c168820b05d205643628b2a8c9347944b04635a2ca23e22d7c5390b1a4b5406f8489118516560cf91da8b1f1834341455b84ee33522acc5e3120d154e3868c2a8aa30a0c49e454f8e1e2d6a27ac115112d0a16142887889e70c7c99044e98b1223ea271d0ab011912e620a8a8e892b14fc24a44ad8e62023200ec6e90039127e34486850d1a03542ed43d587aa22e2246c0b114bd120e1529482883314dc2c744138c0613a21acc28909050cfe2fd8dde817b02f482043199ae2043c52d42998b1a14e414c82930156) (ReplayFast.packedGroup 6 0xfdc1ff81eb0b3e013434a84af098212ec55c85ad249640b406f94d70b5e00642448247082a1b148c688370695183e4b884c7005a25ac4b38685135e226c34688ff14e603544b889850cc613042d689b50c1e327c1528cf88c1f12ec2cf860e936b080c4848219120d26be4b884c7005a25ac34680d512e2259c4c28663005a1c743468b4d009a080c34a84c109762ae42d68989042a086448394310e6d26262cf85ab09764bb24c2c2030f5608c410c8a6911aa25024b5c9711526261416084c712d5259e4c491ff12cd109e2c88426931300b44b38c6105a6222c1b880ab097612bc06f9039008609024c2ca710e5a29d24b3c97111160b4c055802d12ce12ec26384af01be003c02182450c3640e485d823692e32a4c5588731155925ae4a5894f0e5a25024b3c6950059259612383f714ba0ffa4b0c8b10df9251e7888ee5267a3932470c8e11cea119c6d743e987d2102c69a49459fa239c499e8f6a927b080c37e86f50c0643ea24bc88b205a226c32c860d09924bcc3458203122a1bf430185db0d66125c1f48d35133e102c492ce27021a39c20bfc99f02fe26e248ec73f1c99245648b891e921f09fc80f417182e20762485c67f22ea214202ac11700a9232e465899e921342ec41949078d1a035434486850b46127c88890f709ae48c247fc0d50406146495788fba39e040a46fc8df1cbe0a6c72d48f99a8e098c68548e1821a0a946fc48df853e2ed2467cd77053e363a461cd4504c6000217cce571cca0be472048518486186ca27484f919e393239bcd4319f2327c66c8d4c8cff19fc124460d909e2fda2ccca3f0e6e24ea036c60d0b3100b634c863d005a1a6403684bf094e12ec42883f7047631841e981030b1e29ca428c06d097612fc4288bd1152522be582872b160d01b6036869880ff00bc03f482f9c5a0a9c6fc47518c42492237bc0b1274901b6016823f00d90fa6a098bec85ab2a4c066caad0e5e2aca03cce271faa3f4c738827705a901b631f802d047601b40848079205a03341f483ff0c7a079c0f6811f18c20f4437b858f91863dc41528e7687d301e40368109005a08ec81688df019b366c70d8be11f8233ec7b3802f013a1d4406641af87d235a46d08da3106236746c586450bd2163c41781ae90a3252c4a08731129101b631e806c8f1f35a46d084671b39125e1f88cfa80db00b403c889b11f20fdc03683fe87d304447168e2b0f1e37e2036c06d095e2d344a680cb90a235a40868d7680db18fc81688af07e218c411d85f90406132424583e909e601b410a894d015e0afc1e68c5c80db4e1c9ab88e10d8a50c4a35806d18de214441880ca80db1684058849b092e01b4273852087d30fa43778ab091f301e4016863f205a22bc46fc3f1152522be70d8d9b19f604444a2489b852e2f2a418d4bd1ad1032e41882c70f421ce40658851821e04446d7483190a2230c384c1111b45125e2d0849712c50fa67ee8fdf0c8a36947ef88311ee508c61f4823080f301e434c450b8e06142c31042bb8dfa481436b8709115d01e603c823f005901e603c802d1a82049408c82ba8cc7281454942bb8dc20ffc5028a6880f300b402693991136038c06f825b014e1b8449d86990c7e29ac3318793058e043c03c87a11cee396c39c82ba91bb07340fb48379a9a34fc26f8cb28f27363c6d18d8b05360b1c3d0879d0e7240ac41b40cb9b46366c6c580cb1b29198e1f88fc11f7e3d9c7c18645054e18343c9882b0cc617a48c48fbc91b70274153903c919f043c6c248cb937a1cc44dc48c79fa639c40528f8c913700b411d86989127363c6d080a51aed221615088989107366c7358fbf0b7a3e0a370ccc105420a7c73b40fd9f1e367c7eb85bd1ce503864418f68805b03f4445802d08c611e40708fdb1ea6226c6d18fd50bd602bc108878b1056201499c85b51cee013c7ec86250de63f022dac88b05a6129c37040e1911603f416980e104b616d44448d888b6b096c44582d304e222246d040e1911600b423e847108f2118c16988c7005a03f407042bb854e314a070c463111611e407080af05a61a64253823d0dc2220444285eb0b6a196c411821120860aec73846e181b23ad2070cda11b3a1b842da402d81fa0b4c44580ab005a368c021812301bd013e227823d1faa3dc410882a50f061e7c44982c6805b03f4445802d024a048c6c2402d81fa0b4c44580ab01c2096c06f802d0086013c6c48da1141619142f58d1081c302bc0708043119336241388da091870a9c1568e5a918318243068f6c9133182437983f120b9221673a8fd3057641ac10848819ed6396c10882ad0f061e7c16383f11ecd2176227823d1b3a35dc10882ad0f061e7c16383f11b35196e3228d1084cf10146ed40fd910a222c23e847108f203f432d80af04ce226c42e8f4f1e9a026c72b485d84e223047eb809b1fa5196e445847d08e211e4231825b00663f647a98fd50876220207ec885111611f423880fd015e226c133865b1cae043c72b82ad097e24ea32dc0af1182222c057827111860ab4087893a84cf02bc13382d3111602ac08c889919c6196c42e8f1e913302bc13382d3111602ac1388d450cb63dbc42ec8990916159232dd34b274a06a432d40fd910a222c23e847108f2118c169825b00663f6c7a98fd510ba1e0c3cf88c91ee203f444bc8971ced)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4a03fc277128d0026084801d0b6e002408f851904b60b3c3d0881b0f921d243a2807f011e20bc7e8860b0bbe1892417d4291e211d166cf8d9d0d83182c09cc5e30c490276036810900aa222c016809d047e12fc093811d06de251c00e8be104ee03143a28fd6813b027412340098b6e00740048945059e00ec3d0879f0e921d3c09c807f08763f5ca1f8e728273367c09c8d76801320c413b80c51fae39d47e982a5001116de7148e2b1ad22844713409d80da12fc0368695013a047c360947a874309dc1d08fdb20860a9c96c4089905e413c044409d80aa01b4262888b205a1a54084802d003a01e42c782cd0f421ce40448bf70f1e119c04e43a1811220c413b809d813a3f6a044cd69013a38b2036c0551116226c1b8802d00da1a6432c85b70c220e848ec86a70c06022425380d521f61c0c908853d03f20dbc41c810d1c9920e600e899b125e30e44db408991160e848ec86030d32226c3088659005a00741b8836f011243ec43080c111d50226862808887431a6444d86110cf600b400e83a1096e129c465836f021a39cc73586f3180e2fbc7018bfc86df38a47158daf262e177c1b743a1911600b400e93430742249432d810d018239cc73587458de62fd232dce291b5e4c5c56843a1932e267467d86f31fae0e8471445b780da091a24bc01d1336260449791e91315022634c921d092d01b602a888b0c7a08fc34a88cb28f620bc153870880bb01740364055805a00742db8109098a015412d80d9011209fc32d88390246237c07e89f5267a35da32dc5b700aa022413f863d0427046452e40898b6e1d142db805504b6048c34a82131b42196c6c440558b6e0154091824680ab02242db8055119312fc6a040558c7a02bc2db805514b902262db87450b6e0b4c46b80ab06e212fc4f4901f011202bc10988c88b6f00b400e8a5b048628e412d827f1446027c116d2f328c5027e46f82c70f421e7439c902b013e16dc73a8e7318ca182c003822c813f3e3c04f8e5e94470134016801d14c2297c05380df08c629bc151829b144529be02e82c70f421e7c39c882103fa08b499c8fd694bf013453088df13eb27d407e4a3994b6090c02680e301ba488425b80190156237c1238a390131296e1b886370c7a296c0268a5f04fe299c05380df28fa00f48ac869514d71c84a0e911094cf013452f827f0c7a2972530cda11b1e0a6c16387a10f3a1e7c39c902b1042224c63280a7000e037c11684632671297e31e841901ba02ac52ec8df28f5296e16980ab0482010c95b80dd0b6b1a5431e85b50b1e51ea32dc5eb0d2a113c6d18d9d0cb608422b2c63d01c6232c01e84a70aca213c5dc81f494ab10ec9f593ac94730ad4a12947a9467043c9a94a2b80ce402a511c8df1dde27ec7c54a118bbe10ec01a8ce893f74bcc5a649f5a07a07f24f3c0df112f129c06a4213911612fc109403384b6118c1ff83f71116113c238847d094e00cc5a68f53112e3f524eec25b01b9271609383fe80ff017403f475f8a7a151c3af49af887227ea4c4cc5b1a5d0d1e1018346930b144c381405f80be01b24b5cfd9056e39ca15cc2b91b450f6e2f286e905d20f6c86d4967927a3ccc1778e94927b0bb41828eae856738b46fc82b31c010d1e36b92050dfa458c3108346921f431c8b184a30991242e4868acc91ff2c8c11b42b99b1e0adc6bb42b596ce2e043978b86839f134c0e742af85720ad47b882af1f250ae67c58fcf05663da215ac2b9056a3d8247dc40b09611f369aa87cd0d1d0c361868ab091c3267c4de872d137d16662cc83f69153431425580d521f52256a098c189107242c8638850906f1a3406a8685222242ba3a2c88b0246091239bc8a90e5e2252331c0fd0de6220a30bc3cb03e1183e0c7818b0a410dc6101820705a50d2e25f8593069909ae3599090805b09ac1a584b3005a0dc41ff8125024e226c66690b120710dc6135834b098e0b54016868909660354342863d098a12fc1b882030202536c81685a314e6476403886032862164c1a6889b024a04640918a05119e32c407e843b15110dc636b85a305a6222c05b81250246536c38682451a9e332c4b1904b0a7a164a135c34b005a18f41b883f70b32183c1a5837107ee0ffc13583e7a84a37ca135c34b0c7a0dc41ff8655005a0fdc2cc91d9129a29cc15f80af042e08544b0826b1136196434784a709564bcc551902d0196249411c88e084d7180c1d983ff0c7a19ec48783e7096e129c23c847d0d1e2d342e788df1962510411c823701fa233c28a843b03ba2a5c523826b15310f9e06f83e70c2d1956a10917503e116661e4885086e30dc41a5802d0c1e166230bc04d121e037c05388de8c1f18f425780d509761bd48ec893d0a261b5430186590caa226c02680e31312085482086c88b330dc4101834b005a0b54342868d0d120354080942503f2476450286a700e22a444e38a77282a12e21b8c2d3111602ac016834b0c7a0dc425d88bb01be003c021918d04890dc616a86d7284a1a34a6788fb03de39342cc8745058225321a5c60f069647fc1b88c608697183c8ff86630c1e0ffc0f281eb0696226c4b3802d0b3e196434a84af098216b488b90390d1e091c30b8619008e026400c806704b2405429082150d8a1cda331cc6123fe183a1a5c60f1926183c1a591ff18c10d2e01689670c1e) (ReplayFast.packedGroup 6 0x2e04e809f097e1314084807f01ca1a3406a86850012186c016801d040a0b4c44d8239009a40b448280fd0cc6002c08091d92532096c03582cf0f421e7440d902b0c5610ec463400ba8f632c407e86630016233a04fc07f01ca1a34004802d003a072424e8c7f013d072603f80e50d1a0354004861b005a007410282d3113608e40268905013e3d6c11b8019008239641628215096e11c423e90f70f56241c67b81c9109e232ca12849681cb002403f80e5096640e444d8905024a0ad4726829f1ddd039604e807f005a007400480e5093a00f44cf822d04720914065422d9106222a072c09d00fe00b400e8009040a0b4c44d8239120a00f448a899f23b2213c30181f903ea013c2a5934d0b4a39644c290fb08fa06a432b409f83ea247204ec69500ff002434c807f0476222a03fc0090d320814227823d00fe02ac04f88d7097e04646a0809d22b24e344e180e501c3096c43f80d9847a362442e8da2813f01fc0048699047a091404e809f21764e0204fc0090d3201fc11e85650c6e0274102819522b21c8412a9110813b349c34c407f80121a6411d82d280d7233c165889280ab42ec0dd404fa2ea22cc11b4041801e47f2004c02d003a00247b780410dd201fc0278f6d048e090c02a889b1bf2123413b8e5b00d62de202ac243048e01541ff407f80821ba40048f6f005a007403f889b111637e413b804f1eda01ac5bc82cf1cb604446c58ee50c2208ac0708f7080d7177c035407f80fe013c0048f6f005a007404f407f848e013e31e804180123dbc016801d0082013c44d888b1bf209dc03f8f6d0bbe02747b3848d0de6396c5bc806b8f421e7c40d88210c56189421a806b26710276004804f048e01fe7b78df904ee222c016801d047e362c088807e80ab0484122809d014e2592027c04100123dbc016801d00aa013c04fc12304860914116809d9ec2098c72d88df0f2a0292027c009047e0b4c78f88b9091a396c22786951102013a02ac2470012362c020824107fe049402680091ede00b400e82451ec2098c2de8e5b014e037c231844f0d2a3dac7b885e90b760a84824404180123dbc016801d00aa010444d888b1bf208fc7b686991ece18443798e5b021a267426284bf00d62fd2020c05500123dbc016801d00823db40918243013a3d9c7b086f304c602bc10a8ee5173e07e49fa8e9d06120bbc7b984f31ec9010602a804300123dbc016801d047e18dc31f8f1f117217ac057809f021203648ca842500823daa04fc00900aa08fc45c80af05a602ac02185b501bd015602a8246813b350425f824480ab00246c58f6f005a007402a888b1bf2044413b807f8c7e0b3c3cf882100f201ae2318467205a3daa02ac6370012362c1b88241009a015405386950232091406f84a701aa00f43868a6a80ab00247b78e5b14ce16f44648f60801301ac00489c500aa091a03cc6670b6619a202ac00900aa222c1ff806b005a007408f8109097e1a5422480890b1e01e41d082cd0f3e1d3c03f8d7711b639da03fc03b090650f42338fda80d7002403580551116226c1b8807f047e123437e860306de0ffc32a848d07ee00b41f386990cb222a41e581f1031e48441c28b2321f61a3c46684a7013a0a940608e6b1cca0cec46c409d90be219c42d8f2910c501fe666806b80fe015444d8699046601fc04f84a708c6015434c8009005a09fc1ff83f706de027462f897d0b461a241e9871f054a01ac0f88c9f0c1d09fe03f8246813f015444d807f0d32027c119c611048d027e03f805511160024016824726860dbc04f80c1013b043405f8e731cea39ac30586f30bbe027204fc3f707fe06bc15283cb013e07c404b921c835f39cc73a8e6b1ce21bcc119409f92f625e4395897e813b189440c88210cd101fe00483f707fe01fc5a684a700aa01fc004888b07fe0fdc0e68b4d091603a431f83b3047e00b481681af013a0a9c34a802d003a02247ed8fd508ce027a0d7c695035d02764bb897b12f2254c2c5852f0139027e4d589a912b214bc2c2809d8eee43c203fc00900aa222c2fc823f06e2032c62f897d106e163a02ac09d04fe08fc00483ff02420fdc4fd802d003a027413f823f001201fc1ff812100aa129c06a847d0d321bf4301824507ee0dc404f825b11f20f2c3ff81f101521cd4908427f80fe034e31e8242813b333403fc00900fe337403f809d0486034c13f888881a7002403f802d003a027412180550832096c0698965013d106623e8043015e13d43ff88df0152230c47c896f07ee1a6438e8c5c813b010c004802d003a08fc16983ff07ee02ac24680dd04b61a54227858f07960b1c0f887a1031a1e14a3c8a0b1cae120c7a9407f848e01fc25f8241013a0916055827f0ffd0276120804d00fe118c016801d013a096c530844f04b600b400e869511b63f6c7ea8f930bd20a6c32382c7208e199204ec3710ffe106401288df0d2a18dc62e915914d501fe016801d00fe09146a0809d0212046446f82cd01fa1e843ce8739205607f4449409d9a82013407180df04b6029c52f407f80120ffc092807e811f14b444e407f84823504026863f06e2037c01280a711be1a54264845d259e3172036d1590e4101560718d4125ee096c04f4009805a015444d888b00da0424262809d0dd218f434c84bf205a0024093811d06de01fc7eb8e7515a2)) (q (ReplayFast.packedGroup 6 0x19d412d81090d2e0924140806107e20abe7e08e1b19163e0a030c109064608ec262902d059e1e843ce881b0e9240ac03082b9055e0acc2f1843b0bba511473b42b39faa322c7c642af92d63e3a152c0350ab109fe01c92bc84cf004401086bd02ad095604e8c00845b153459241fd822a518a0e4c60f03e1017602e81af8d26002209ccf4f04223f42080cded0422389a07ec0c12295039e62f80b1857e3172031cf8f04c238a202ec0632516017400480b10bfe028c03140b180c6017400480e70162028c339818681cf002402e8063040e194c0ca824301cb17cc03640a381465064a3e40a38ca6081c15240638012017432980fd0bfe0a0491c80e100ba002407e82810bfe194c1038679094e035405180e10012017432980fd050217fc073867908fe507c0578c5f048e123403180e481cf038402e800901fa0a042ff8653040e00f448a80a3a1f6091c02380a3044503966fc865b1c4d028e2858100813f0064936408999c609bc63d4067a69a431404c405d81c203f4004809f008e022402e85ff04060ffc1fb9163024e028c33a866d042a22a426485a100ce185c90890a70842101c5a2826680cf4fd404c801f00ce45ac21081ce8147027c07e800900ba03848ec80af16261af412a80a308ee0122051c31f01ca09840738f611f263e0c0518f7881cb38b46fc8e1b02723844051c7fd102d027e666805c811303f4162805d0406022404f88d7291e0d1a04fd2050aee011c11f9425068e1f048e98266811303f4162805d0012022404f811d122a011c10180a30842431490891d28147011c31e86fd015e0ca4115921713ca474a04fc2af0569022646f82b480bf1c24716405d80ba017c4e282c480c338b470082b71b5d017e00480fd00ba01843898089013e1a5c1ff83f707a6345402f80e901ca2d3405784a7045a0b2c4be405f91be25f402f810d1ce639dc72f80a104c2028a02fce2d1bf238046d7864b00bd027e044805d00c21c4c1ef827f013e04446c782610f25027e030805d001203f404480e1035e0f7c4be809f055e02bc1e98d1501c906be46f80cb12f9022600480fd04aa0b12030c05d07be018408481af01c2046408e8089013e0b3c3c987a10e7207247b88f931fb20a6c0fe42139b86389c26f8e2e8393322c64b409f845a0b343d08739192a098464d406180ba0f7c07e800904260384162804707fe0fdc62f81af039a018412d82150cea4d0c15982d3013e040c2d084ab0936474c307818d031e010463081c909ee0304611814117550b4e16387a10f3a206c81582d31ee23f047ec8fd50de61b02169c2d70f9e3e341698f8285af3e3c7b6864b1ab50ace71682b31c4e38a470d82d38bc62262030c00901fa017410980e1058a06bc0748c5f008e01dc1ef85ff015e088c11682e90596507c0738817103a410c3dd881318c202fc03042cb81fa011c00485ff04460ba4057822d00ba01dc1ef934301ce205c40e90430f76204c030826101863e3c7c186f3184d032662f8063817e3182030cc7d1c5a37e463c81131c52386c629806301921d5c98b82d700c20d0439985310a09039e09c82611f263e347c78f831182178c07341399c5a389c71488c1262e04e2162c0e1048d095623f88788427002407e828d009a48840d7405d801203f42ff8203007a1c4c52e825511ae084c08e84bf00ba19b4152d1112855017613f80af0cf208b413086431ec23e4c02e8d8e84ff38b46fc8e010d0235a2109c21304ab297401e800901fa17fc101823328fa232c3d5869701ca02bc4b8822b165d03962ff82030cea19b488880e50e42126c87b842f099108ce026828d014e470a116c2b304c208b2044c0891bf108b67b082a71f25072674e82a71d8d06be46f8c5c81fb038412140e5a2221d42070c697001101b6888806c813f33e41538d48813b17eca42400b822e002a03cc2a1058e1e843ce87852056212a02dc0030061010634f90d880770ab417c40338c2a1874459802da18a19fa005c06f039a4db2004c009001600cc016803b113612cc8ff90388077002c649802d801200cc0058205013a0fdc020889b00d6086401684a7106e40e2016c09d0012002c01983f70082226c035821900f200b49a284ab079a40e2016c009001600cc04e83f70082226c035825b047201e41ff89fb019600b400e82cf0f3e1d3c02d8d691aee36743c7803b2879016e016801d013a002411c807900160fdc01983ff13f60104065889b00d6096c16787a10e92186c04f805b046e016403e80d9879605e40f8405b813e0ffca10865503e205e403e805b035e36ba04fc035005e389a035c3c9106501060059269013a091403c800b00120fdc01983ff13f608e430d802d003a08dc0208e5904b6118c2538479079a03f4347864300d61ba404f8a551ce228cc7c6409f9b42224c6ce85e9203901ae62e8cb100d603f43318a5480f301e404ec03300161a542cc40338d3200cc03cc23b001101ae6d08893203601e2019c00b1116324c169800b00120ffc1fb8033039a1bda019c6990c2a222c1fb809d006601aa04ec04100ff0f2411b403391161a6412d803280d71a64169888b0156113c07080e2806700cc06c400b8012081403f80e50b461a3406a809f098a12fc0058909016e01ac4da82190a0e1eac1c2896327b6139c1a5406b813a027c44581230491) (ReplayFast.packedGroup 6 0x2b02119cbf1183a1cb460d4231a3e21c648c8422d817e1f2a0fecad726ea017208ec19f02c60472030c6c502b201820e4c01d061906be6028bf117fe27ac5fb419587ba0e620c7c95d15fe2bc457a8afb0a52030c024417f9462248209cca21152604f433b84c117e104762958b91027a438a08ccae9003a293208ac957003a24da086cae3003a291a080c995003a250a065d375019503860ac8428819b2e84a088a20819728241af8a14814f2e24509408194fe020455840a394820d7c521408186be2a1a03fd47f1dfe0c4476940799b0604446eb406f888e1aaa030ca7f0852273202fc179017e375c36f8e8280bb058c0cf8589027a43948854055827a4c3c885404f8706132a01dc1df007501262c390ce807715148fc402d81ae12e2004c05d005a002401d80490472018402a832303fa129c97b404980760174016806f040a0024024805f009e0154191936d25a600f4a3e868d0956129c55e87c5046e16fc2e492fb0cf2002c12d8971003a3b5c7778f151e1e17c403c404f8092013c016405f809200ec016805d0012013c02a81190645015658b8673007a0154051404fa4d24e02024c02d0012012414680a702321ffa024c0090bfe00ec02e802d00de012401e947d0d260acc38685c901010126027800900ba00b409c823b007601bc1ff83f7169a1a4c25584a7205a017c92f82370c3a012202fcc5d18be0afc02f80ca809f017400485ff007600b4037807f007a51f40d784bf009e19e42e4864f01034e3411b404f840a17fc33682ae80931c349bb403b80ba00b4037863d007608e402780e10a8e012408a867e8093002402e802d0076476403780e10a7a151c28686a70c7a013c11c8061040a0c8c3298b1704b619d4024808123a646cc37b8017239e183444a84b100da2cfc7e88fbd1e9a3b0c31683f107b60c144048a2128ce2e72040c11d005901b6066860c8077020431e805d005a01bc0048249027203843af806d035e0404119803a80db00b408c806c81c336cc47f403b8c7a01b48ec86a700ba00b4037804f0102237401d80e08203470402e802d00de013c39382b5112a3644118899f00f62882036c00900ba00b431e824902720274040806f040a04240d788d7097e131408f9345140a01b4080810d0cf214f42e48db3046d04e61408b16821b027408086790b9209541f4860c8203027431e821505760ada070c333140a20e44a040818c7a0174016806f07fe013c1fb81cd00fe07c202fc05f022238047148e270102386a065cd9f1b1e368c6cd8d9d0103178c442407f805a047c1ff406187ee12341ff800b064500ee37e853d0d7a45244b08236806700f4a3e87aa805b032c02e81af005a00cca3d803d0dc242ec0048653032a08e44b682b2806700b402e80cb047a06bc11c806100120fdc1ff803319421b8462e83cb0b46020492f944f0c3e18740e44033a3fe032c02e83f704720c8c1c2800907fe0f7c016823d035e018462e8c5f00fe096c019833728420ae40f8818d01c20ab401d8e570f7239aa070ce77021a38b2019c675070a08e411e8069289e25b42e586070c3e187401980970316063c26485a1094615c4845407f81ce02ba019c25b0cea00cc21a844b057224942f1862710321e0c0808211058900ce04c91b323ae1324009832b0b42128c36183cb0ace15c427c822c805b06bc0ca80cb00ba08e411e8061001200cc03f86e106460ad436b802c80ff002402e8061019606bc0ca803300d208f4027809d040a194c09c90fb23ae027c38181870a7a50ac33a84b1056a2254306840b1ce20ab47ea4033847208f403483f700fe0c8c01990e1005901fe034823d009e08e41028653070a04e48d9832b12c201fa04ac5bf0129032e030805d0012032c65081af0dc2038462e947b07a21a5c23f8249051a05fc55b88aa81c3002406581af00c2017431e847f04920a340bf8ab70b92194448782368197018406581af01c2232c9458c5e81c306bca0c81af032a032c030805d040a00244be863d0dc20384329809d07ee092487d82810e06197433c85070a1211ec4b142c5821a395a15cce29021a39ca159c205055f1c341c9417f8bfe0a3433c4139813a1d82070c0cb02fd00b6908802c819b23ec44a40958b9219e2031c01d01990186031812300c200240708249097e17fc39d800900ba081446b81af00c2018c05d80e1049212fc2629291024a0ffc04a81090bfe4d1450286e1059a1e74401803d0cf21c4c32181391e2a3934788809b1b0904e67ea936f1fa102562ff866123b21af433c86a70b920954306889508da12c2031c061015e06bc02e80090272018c11c929f0ca612fc33c809d007a42ec4b64063801206bc03080af021212fc34b84c5049240b42ff873b0dc2018c03682af0de60fc4657809482730ffc09383df015e042425f8697098a092481685ff0cf2194c3708063059a1e8440d806d012a4c5c379881e812b178c3158625087618246d1406d8566389a030c1af11ae042402e82050012096c339866d0cea018411c823d012a3be4091812707fe281403682b722221c8487b860717ee2fc4036840d02721e8416741398f0a206c0808139268e18943798f40856f19d401e860d08424a5c1f4406d9c4e3d3413f8fd080c300243368673035e235c02e820500c20a34143824900da18f43708c5c80c3))) (q (q (ReplayFast.packedGroup 6 0xec16c8163082a35d427f813b095e2d4a12ac05f03d604044ec805f07e607ac119819d023a030408484c1020200ec2a184bb073601ec16c841509fe18d42d784af1ad6359c38c8d6f0d2a1c0c36d825515aa0d7456d4255a9ba06ba119c11d033a13041cd8233033e3bcc7f0876d020a53242578b6a846713040808af0823b0674118805f007608cc8208415023a149c25d8255033e12bc60f8a290c02528c5e942558976040457a423380be12ec0f58a2900be00ec1188233082a12bc27f819d020212ec60f8af50f5e2eaa119c05f03d6067425d8a29023b040425d839b00f6047457a4231898212ec607419d809e08c402f803b033a410420a84c1020212ec11984af099a166c54d89cd14a62a9429394a3085a48bc5438e6f0fc908ce25789c9152a292454e94a30a4e03c42168a830da6059c1e286010abe15748d34231846612ec02f84c1033a410420a852b095e2a6c9d88aa500f608c2119c10114a50676260803b1536040452983110a8608cc53f819d04aa394436d835d150d08ce01d805f153614d425d8aa3075e13fc0578415018608ca188c05f03d62732186c19f0769040674c805e81fb0ea402f40cd803a2e647798ad280bf0c3400e8c0d00be0c3401d84c709760e6c1a088bb06e102ce26a89b680bf017c01d84c70166214c88981df095e16345ea40b380be02cc263830d09760e6c2608341062212ec1a083b104b600741cd84af01fa267c00e8a21018201ec00e8ba1019a452a07ec0fd003a040450b8b9517822fa4060813b06ba06c423587710ee61a9c3d687df062a23f4a6840fd803a2f1c5cd8a1d136e2fac1ae807b01f90c460708346816702cc01d405f861a0c441b1805f09760e6c263834106e30dc40cf801d133e1edc5e64371803a2bba02fc05f00750dbe1e28efa86c712ec186801d0076131c27f84c106c6285c50e892f1432102c29380c123b21a9c91684af14350d8e27f84c7003a301425d91d90d4e239c3fa8775027a00741cd81b107ea0d2e1d68b26868f00741b14341803a2fda19bc23d06a90cce00e945d15dd0c4645d803a861b131c16042f9a72a059c6d98a8685af14d43b593c2846308c43e893c28583253454982c114e502ce36d854322c21c0c37f837f0c7249bca18858d0165017e367832723b100ee263805f007626f2070c4db003a04f44d7405f898e017a030c7db1ff9017e01d89bf00760b5c02f84bb073626b42c58061136e410469281e51266257429b83a9130e04ec1b58b3a80c3017c01d84bb135a162c2cd82d7099a136c26089a507521b148a2939d0fde038425780611366257422984e1033e1c542b040e1930e136c070893285af00ec26388e085970564362842880bf00ec027c4c7129900ee25d803b00be41040f283f3009e0b2c1d5858d0a7204240718469015e18a416b8b0518860f1c5c242dd895e2eca087c53702760dac724404f809e0b2c01d805f20820fcc0f2858d0a723494269810909760eac0718469015e02fc16b839b015e02fc25d82dd021e3bcc2578bb1105a28b2087c0bf073612ec2cf8ad713b22c1c1b58719229624846f58e23021e0e0c1c0827109421a4c6da42dd94522eac4168af485af2c6441493bf0e75013e558803b00be0b2c69289cd14fe0dac02740858ef61d9c260910f1535013e25d858d09a604242cf83ab01c611a40578921070212bc027405f80be00ec25d839b156210540428c2707522ef416b8d2116090b5e0608ef3033e461c1f08c2e810b00ec02f8ab109760e6c16584151476309c5de813d0a5603040d88c850ee2306c3b387ef1b26239c5f18085295e07941e790cb0a81021609e8c8518363bcc2548c2e80c3214c0b587992665017e030839b059600ec02f8415010a0424166885302d64ccc2578798859b030429484c1095e074c779940b1761074ea5786ed245a2bea042d4610ad612ec61483a9175644c425787eb183e074c1188af480c300ec02f841528c215fc25d8aa300c229fc35484c1095e2a6c9d88aa5273a114c04284e10fe2188c33d87df077a1a62030c4bb154607ac20a852902120ebc07180af0186130425793b108462a9470e86ef2459017e02f80610182035c1cd82cb02b20b34169c0d728162822166c0c1073604f40d8940b190a1dc45d387ef11ce1bac377863f1d790b2e1d4803a80c300ec20a805f0076018429483af139a02bc06184c104672a6c03d8049033b12bc552405f859612ec611803b0736017c0cf908907522eaa02fc4bb0596308c01d83df02120e6c5148af5027a07942608c0f00f608cc0ce90cd17a60eac1b2805f015d0b2e25d8aa2835f03043b687db03624e44a68413998462e5c3a68ae48077072409c84bb073600ec82081df152606bc5fb403b8982072409c84bb07362a4c5fb803b035f2bbc77984af17fd00ee25d8853007612bc0748077035d08ce016815f027a212437791548273072460581c91442072425d839b02722a4c5fb8ba101820dac119914a827304e4162c4af051904e60e48c0d0b3612ec5fb8a93018204241d680e311ea0e6c7798281027200b423584c10d7e2fc416e842d00f631d45e641399526030409c423380f6130411942b9834e47148dd42b7885a14cc2ce81670da214ec8d642b381ae2a9a157cab1055b0074605428d954a00745ff428195de00745294255a1ba) (ReplayFast.packedGroup 6 0x33460440e180763022066c01d155901be03783a9003a02ca037c3a911ea23cc01d825b0e1a03341ea83d9035201bc12d899f11aa51ea066c3a9152600ec6048aef0a5e42ec5b380bda79e2f32059c03b12e101be7d381a907b21c3443691cf18fe36dc36e811b0d0a0eda02ec4bf15e90126024805c80ab15a4706403b807601543e54049a28607f201dc049007602f4257839b00de131c07080e3029a03340598115284a0b0a066c0cd098e12bc00e80fd0586536c1d9873f023b067c89a90990fd903f600e942515d9038e03780e10076131c02484af09760e6c07180fd0166130408a84af003a42ec39f8139133226544c589750a6610b468081670da2047209cc19f003a3bcc7f08bc516c64a6c3b64115898212bc00e8ae7022a04340d787e10e7e340207ec70d095e00745f9899715ca03c40cf84c117ce383415b86e31785038e05e806f01c2131c02484bb0736136c07180cd028244c43fa87750e9a1b2c0d840e3803a04e2070c98f007501be05e8049003a00ec1cd814d0b1603840378de301c60acc50e8119173610fca6d40e3809201bc6f180e1029a02f401d84af003a0e6c071854329b60ecc85d91370d4e0ccc4ea80cd143628344f9819f02ce03d442181c681c700745768a1f088e5172037c0e1029a012400e803b017a1c3425d859f210e038c50f806f014e0acc29c858d0982131c0b98bef133a18d488640e3a99e00ea070c049003a00ec25d86e901c2067401640e18dd2053402480bd00760e6c03780e1033e422406640e18076012405e801d0dd201bc56980e313a901be26d80e10e1a007484380a700dd038e3748190817b015458a8049003a0d2c02ac03b031e42c40c78055007612bc02484bb073608c405e80e301f9017602e8efb17c60f041ae8b5481c7067c0628d3101c63494263841503721054166898681c7067c062870d231634c40718415037207f416940e3a5161a1485785130e1a096c2cf82ca817b00ec0c78d31160a012411880c50076063c6988055095e12ec1cd90af079a4a2c2868513017a038c6928415098214a40e940e38d0a03143868d3104b612bc06a859f10e227443d5940b082a16348908469098216bc9df82c0817b1a14386825b0b3e05e416c8179018a34c412d84db017a04f436294af02b2130c0718dce846312ec1188c270076012402a870d031e462c25784bb073642bc94585130cf608cc5148d25098e10542608c1f033e0b740dc8b511716260c5d180f5056d0b760cf80bf131a25dc95589a284671a14386825b0b3e05e411982d9882a0b2e2c6912108d213042d7869305831d7466b4233a2862eaa118c03b031e34c425d8af4832305e426d82ca831f015412d83b0819b12bc00e80cd098e260207ec4c7185e3bcc4de40bd8b1612bc09e80fd017a0c3460880f516d901561d4805481fb34c425784c709b605e437480fc80ab0154024819100760e6c160818f131e08c411942c3803a0cf44ce418f8092007443b818f143d0b0602a8049003a00ec25d8179033a0b0415988ed031d0b0601d8055032212bc024801d073604f40df8233033e517490686a70eda34f40828bfd231e2d92119c049003a22b40c78aec837f533c15740b38166046202ac04903220e6c118805481670074059405580aa00ec024801d037d08c6257801d051a3bcc263899e837f0a044c78a2080ab05e437481910092007401d84bb0736067401680c5217600745e6816506ca01520cec58d06a106461d4814c831f00ec25780d51aa90536024801d09762fda024c4c70091040685d8a8680930b043e58049007605348588ab0814746341234049929a00ec0a684af079a42ec1fe8101018600ec69881030976096c071804903d6028c39e8dad057e27c2051ca4b147e028c0798dac829b096c02483b0823b0f042af41018976096c024803b02022a84a6d83cd0761040601d84af0976012453c870d02022a2c698918b14922a0c536877f02060d7c1e083cd1cd90406024825b07be0ec207ec9d912ba2bc4582807b031d017e061894c8093131c1d683a9129a02bc1618a928077131c08e84bb00be012401d819101fa30a482084150202067c4df814d177d04060808049160d064602481910986307201dc11d0092040401d805f09760e6c0f6819d01fa26fc0f58c29037e3bcc11884af145d08c6060858b033e06dc3b887671de6058c6ba813b05b906fe06081eb0a86276c56c807b22960d746d98ae0833b017c0f68191823a0124080839b0462130457989a71de612bc609411d956601260ce811d00be06448208415037e08cc0cf80fd0092131c4c381411fda1fd43ba93e10f9508ce02484c1046506460ce819100be07b40f580fd023a162c024839b1266261ca1a8255878e25f20c8c05f03da064205ec19f017908ce26389a4837f131c0c8c1010092257208ec0490976131c4d6404982120674260803b00be0e6c08e80c10466095482084af082a102c16c8049033e3bcc3db9187037e2e34a518a0080930e6c0ce811d0466017c12a9041082a0b642058527095e030408484c10202321409b8141037e274456a819100ee01220dfd0410076017c25d83af07c606fa12ac19d023a00ec02f8543073607ac12a819f1de61edc18884af1b66283a188c19d04aa067c08e839b1fc21db408294c90ee21d9c779805f0466)) (q (ReplayFast.packedGroup 6 0xcd2024c0ff00ae2b5c03290bb0092079c1348b9307822d5a024d0b12176015c07f8ad7082a47fc1cd80491411019603280ff177d019607f84150e26035c0c08a0900ca074e68e854b07562c8c1a841818e26035c02b8ad70b2e06045c9836f07364a04557418182c6067c1e490c7174e0fdc1cd8efb0e2e060207fc5a700de074c07f91ff18bd0ab61e383ea84fb015c56f41d3882a42c407f89bf00ae257429285a703a626440b3822d878a22720e9c3c928e221ac1fc40ff80de49d41e481d3082a34741d9852501fd074e02b806f1a3a10540e984bf098a34cc3768af4833b0f240ce41a597264f3c5ab4139a7664b4450a4113a4a2400c59f40ffa766227202ec11b00b901962a5905480af169c00e805701fe044c032822d021206a40d2813907b21f6438690bb239e36dc67f8fa70f5603a436e867b0d1a068c1a382e70cde154c16e827d06962fdc156852f27ce2ffc95a8806869714fc213824280cb015c0b580ff0b4e08b408481a507b21f6485d91cf1b6e143436e868d03460d1c3cc82e70aa617dc0328196868f06946db868d01fe169c11681090fb242ec38681a907b23e9c0378da70bee4cdc03290e8855b03fc08982ac845b044c07f80570b4e0694a4d88ca8433210407d8218822708b407f801d299e23dc08942df9232430a116c713034b03fc00e88f30225046e0a0883c8227169c07f803d01fe0074116899f0b4e046c16f84b1068e03fc2d381a5122e06a4253860d0182134c02b816b0b4a0e9440887590c7a476419b916304d61ae480685db0d0e116ca2c857d01d213b4a61811285bf00740d280ff1742169c0a082df068f12ac44a42df8b4e20f416f411b81fe007402b822d133e046c1a0c63b096e430c80291d88237169c00e8895023620341d2422d8722015a0d2c0ff2182015c2d3854b1646069415a819904590b7e253860c845b03fc46a41b5964606620d2c01d00ae03fc4cf854b11ae06920bac1a10079046e6068bf117fe069c5b340ff9a42015a07cc00f003603fa02bc17500ae03e40da8585023506d600e8175144103e62d380f902ea07e485e417581f2015c0ba870d07a60d2a0bac3470a6203e42d383cb045a04ec0ba82df18be03f40da8d9281fb03f45f242df82ea0f2c02b8362836b1d943b782de82eb0d1c116813b01f2015c1d08175068227820bac175068e04ec1e58057036a1b6c4b4851102b247641fb8a6328060e4a1d0c1750796169c62f81b50a22169c62f86db218e26944b4886b10d210540ac883d135a06148ec83f70e0a298c1c9c3ab06a620d4057422d87960d1c07c8057130e035c1168363a3b207f41fb83ab06a108b62c29123218e03a45d3807b0b5220443ac9421045a044a1a8d1d90c7a513c30182231626003c7a442198432176a128c647203a094216fc2df074628d21a5d18b25521c9436e868d03460b9c2a98d610cdd0d1e07c893313ee0d061e582bf05bf2154057422189a611520a5c53d04d62c8c27d411ba05e14c400e8ba11b262f3207cc01d00ae47345d08a21104a14c42c2801d24f62f3207bc3a30011035e6ac8bbc80af451c02b85a703f221b42d3803d003a0d2c510405786c60d441a083470b4e451c1c980d711ae01bc1ec866f1b4e473c63f886d04a604e416f851f01f2045c08d87ab01ee052c110841f00ad0e4e00e84bf17ee04f441e84c506e10d461a091470b4e00f21a0c347228e0d4436b84bf06820e4c849801d18090e4e36b813d107a43141b8c01d17e10d461a3914706a2169c09e84bf0c1a20f4262889486c701bc5dc91470b4e00f48a3834706970d2c1a8d4ed27c90d2e09e8450868f00748a38a20867f46cc4e1433d88b2115a19bc63312c10cd626d84e2857b09dc15e433380de41fa053d38b014d0bfe17f893c81f71c4407d421f80de087a197c06f26e10cb60378c4a841b09dc106432b80de0cfa193c03b07fd046620a811884d71b54135432580de435a18dc06f065d0c560378334862301bc196430d80de0caa16ec06f07610b6624287c485a701bc624422f80de08ba126c06f049903fe07f8154859b144c21542cb8b82197a0cdc71103350b0e28b873485830c1c46242bd99ce156a159c6d90c2508ce0378d1884634a7450141fd9162489a0d7c06f2841060629a8b910eda1dc43b387ef099a04f427487f7086e0602037c03b00de0ea406640e3807600f2037c06f01c60ea40b9cc0d003a2aca0adc4bf1851038e39783a900de00ec01e83a91526056c5778b6701c606840b98c05179a14949e7415b80de00ec0ad80e3075a0ea447a88f3227602bc4cf82bf16cd038e39780e281fb1cac5f140e381c60ea4549858500de00ec01e8a21179a059431e91d90d4e1af419280fd180904ae01d8c6081c7038c39583a9055d038e095839b21820ea45108b6715262bbc0cf80e3078e06ba0e9ca53027a27620e3c89f003a23c20dccbc9003a2a120d8c03b05a906be84c914c82e705bc0b9419d82de42fa0c7caeb003a293a0b9c29522ea1b6c193831b066e41ea037c06f003a0eb405782bd14e5053600e83df016504e610482070aa503de423802b01ee07e4847406f875201ba08ac3f3164101be03786d70c7a476435a86bb29e2127ca1540fd849204f403b879080df01bc60540e3833e354488293ab026e3014a6c8bf680df1ba4037812a819b) (q (ReplayFast.packedGroup 6 0x16002808511760214002813501190216002808d010a150c0da4085812e028c002c227010a001404682150382130419f85390b1a0a640079027138502160468191000b0234002811d000a02340a383c905b60c941c7947122da087c94a4005812e023415883b319da0774042821505d209f462f939b03820014032822d046630f45ef8c411832067c0b38137182a180458e8bb6800b01bc0e98215000a134c29f8151065e0c3435b838505260a4433a8e591386062c95b938325ae0e7c3188330832307ac676411d99da06bc0f84085811a021408e8543044e06d208ec085011a047409ac19d072904760428097014702342a581b4810b089c08e89cd01463a645298163156225345438365010a29ca08ec255014709f4630408d811a00ec8ff8e99034e089c0518b93177e261c56b92350efa1f9c25d84c1095e2eac5d3922f1761028e046813500760fdc113832703d63a642cf811d116e22d48ec84bb09821bd431e81c1095e50c421085ab01450476046803b026a0fdc1d98227064e07ac0d391ff0b3e0474481841509a6163425d84c103a618f419a84af01470d34051411d833e047209ac227034e023474c803b23fe04d410c8225032228245c98bbd15ae357403d84c1174d0646046803b23fe3a640d38135043206445f18b0514764a340b3835d02764f1c58e8535184e12d460d41918432032c13489d90322105425d84c10b5e2bd431a910d15e109a6065803b033e0fdc1d98c63023b1304257811c844b2f946218bbf147a2c1c1af853704d24f1a10cc9bd126626fc4ae8991130e032c29b83c5278d069e0468e99129a29fc529832703d6089c4e693b3150e29cc1ae8085810a354a09ac255011b089c046809787560d2c6fd408d84fa34840468337026a025c48d89b9123e31045808b81033e48448ec81c1084243ec16f80fb18320ae46164097826a0eac1fb83b31a4201242c2826b012e18f40e9944f034e067c11283471321069e45b895d160e2b345788219074a2bec40387e1034d08960b39233020a201c1d28b6d183a240410c85031821025e32090c3012e3fbc37e851f09de41ea09acd211146229c5598aad14a629cc908863d0daa513c10c8503154902361d583f707660ffc690827d18c202345dd8bdf123626e448f8c3d16020024943835f02ce067c8bc87790ef618b440a87b522620d0c1a2841505ea0bdc112853f163a07043578c25048e090c9fa8495011604d4876408d9a4209f463083ab07ee0ecc4578c5f01fa035c0cf9179020a201c1d2808d1886306c5a484b7184d0236297808c87432ab44818a368727172c31986d9292d0a6610a803b0976130414c869724950e467198702867f08cc98c833e81471a6414b94d71cb2028a09ad2270d8a13cc09a416d811605b209ad059201e094c09a425580762ca20cec19d218207c20ccc25512a60f0c0cc436f9326257c1e0897e86c7090c394824886970eac93e434797ca2d7c6f38bce866b150c5918b3d056f09ac420427d875647fa134c3c1078a2e1a12ac3c5033108b6580804914a5074e01180150406081c9ae80df0cea0a4a0d9c3c7189903c607882b6834b44448e3419992e60f1c4aa4181878e4f1a0adcc811561047651e89f71266289c15c8a2c823714c4724408d8f1a03f202eced305de3b52024c057082a012402e82e9028202340ad86c50212047408d83cd251619ec346913f020624346178b7717ae1aa473d411b8a4a169c08d80fc823b015c20a804900ba0ba40a0808d02b6067c2d383c9217631740779265211204741e38c4282b752bc6ab40ff8d1a2bea046c41500ba0504228405d882a149402b805d011a2b5c0d290bb2932035a046c06f23fe019602e8049082a161493f8065033e03fc046411ba79e317207fc4150a4a03fc9e78b8681ff059c20a8525045902365f28b5f078e379c9b18bcf09562f5a032c04900ae22bc566854b16460afc0cc80ae80bb012420a852500ca0174504917d10161d9c404876f100e04140cf813d02c64684a5b81b280cb015c56b805d809201bc2d38057021237ea024c065009203fc20a85a7228a01740cf808d028248dc62f87eb217604144c8880f12f9023607f8049130d019603290b1009203fc20a8525130e05044df808d293206044c8408d937e24cc12a890280cb012402ec05712b9012620a804900ba046c0cf815b00ca079ca36808d079a09a41fd839b21122f8c1e08b84811b067c292808d01fa21340b3839b25923222032c4150092017408d815b033e074c85d83cd00ca2f8c8a18a1483a7310c8a193ec82b70504292871302b64fb40f3946d01fa060691a83c50da6059c3bd8c890696496a0adc713120604e62d383c718b9046e02e8057115e508c20a80490282015c02e9289246e1fd43a188af217603fc362815904fa40242d88ec080bb105402481412162017409c811b17ca059c0ad8a3d1a3a51541cd83b324b5056e0b381808237105402481392162431c60e811b02b504e602e819f082a012407f8525066a074c0a0852527660d1c09c9235078a1b4c3bd8c8906971ed418192c682730e6c09c8a1506062aba1a3cc551aa10cd620a83c907ee0e6c940884c80bb012407f841500ae017456f81d300ae27640b2818186ba4b4202ec4150092015c863805d15e1019620a92650a4a44d4426877113c6) (ReplayFast.packedGroup 6 0xddc037803b01aa001405783fd024a318406b83d302fe04e49f6887b06ba03f21eac12707f90d0e002834287a700140b383438c7a06d45c1416780de00ec06a80d702ce28da0cdc37700de0054723896d074d059e00280af01aa01bc09d810f06f605fc1c1838106ee00ec1fe812504f60d0c0b3886f03ba066c3ae410f99ae43d441a4017802e043a10fc017043d036e00b80da8297005c0a540e5802e03921e8c01714d50f3e00b92fa82e3005c0b843c3802e24d21dec017086501c600b8070876f005c21042cd802e0b321dac01709f5034600b80d08763005c9ed43af802e1c121d6c01721f50eae00b86c68753005c3c342c3802e0b0a1d3c0170f550e9600b88408743005c37d439f802e491a1cec0172211033e00b80ce872b005c82c438f802e436a1b7c01721450d9e00b911086af005c87b4355802e40321a6c017201d0d2e00b85da8057005c01541e7985206643958c2481ab024ca2981e707fe01bc06a434786ee0dd4686434399ae0dec68d887a867f0ddc1fe433b800a2ea219ac39d15250cc6002867880bb0cc43fc805c86633a0474182ed1cf90cbe2fd93ba864b0c944988cee864b0bb41838d2a85eb098463642e18a961c0216fcb0f05ea0b82042c06f0076021214cc9210462009c18483071fce0a6416f4317862e389417d8e0e862f0bb41838e1885ff16448dc92e309f10bde687892105da0bbc47742f586120bf498942e184c2219216fcfe705ce3a847558013060e4c7474742db8a123d0a15ec2bd1f120bb47c042bd860e0bec7bb42b9802e2c8c42040d781ae2eea15bcc7304de336a158c23105820c24477429984c236ea14bc26305260bbc15e429384ee37f2143c2771b81069600b8015079a536c9ab81a484fb0a1c6544265995209f41778264841308241498fa505fa3f2a149c20906120bbc7dc428784fa0bc471d82611f3d09f670b82611efd09a61778e1684cb295c75442099d9e3acc1788ebe840b345c1378e1681ab51b406a41dd89da164a0e3c8351eba0c244fe419199b6098c675417f939e154413789ec82cf330c63540dd9a362ce42ab8e2505f637aa051c005015e2cac87a80279a12343a00ac027002a23ca013c01d1145008e0518966803f081c101935d062d00564688167003e00141018027002a008c1028209048605fc06e879b02aa18f40c8417f840608141218005015e175c10380150b8e0824687817f05da0cec178863d0d863c820b3c4110792238a00fc8d1003e001405780090746228a00fc005015e174c1038203002a008c2e3929f18e2007c33c40d583ce001468980930052009406a89c281f32e8400e8a7e81ab501c2df82368053005c00c80f8804b091ca048240802f09a400b401f897a037200bc01728fa175400b85c50bb2248c633849f2515005e46b886b002e110c47a4017800a005c01280dd01aa101c2e8840504b2007c5a280290945007e1e58005003e005c2e685c524ea088c31e8351218e47ba014c693000a02bc00b85c51136335c0378222803f09a40ee8005015e071c13280d50b42329400b85d50052009400f88a7123e21ac472804900ae42c405f8367206624a46eb82e711a6059c1e28dd507460bbc92d41df8e1a52a20eec8f5003a229a0e3c27d19a6077c0ee81c700ae1cda13ecd15050e07ac13280d50b423294149889704f90a4e20187fb123e0124453427d8b8a00142e88679015e005c111827d07e6229c42c882911ca24a400b8029004a007c1e2903285230fbc004428784d207d213ecfc3015d09a625780d484cb005c01289e684670a1c8c2422782ca49820a9c4e50d7a054a112c445089a148207fc0ff0d1a242a07fc22512ba03cc07f42258d1a243210fc2070fe5074e1ab837506a9069e1328c988303097c6de84df1c0904e685d85a7027206040e981a718bd074e00290bb030202bc15f89e08303528c09cc18100ae0f241fb806f073642ec2c280490a2222bc06b93ed286a14c409d8b3b06d604e462141818b4e06041e483fd1c8e318436d921103a606d40f841818b4e511c0c081dd139a0f3c1fb8db323b201bc29e86a714fe505420a421985f63b5210ac26d04ea3b720e9cdb323b214f45319358836b0f2408d83fc835f37641368dd0834f079ca36419d9f861e5c638410f8b4a14f40d482e0800b0674002810f00de0ba4084825b07be00241d387bf0f460b3a0c0ce4718c1046e31e8938821f046c0ce8bbb023606740da82270236067413e8c41123e246c5568bdf078a043c19b81810742074c15b8c34830339e4002410f823606740028c41078a30f408781a7146d046e0d7811b14fe28241d591ff177e06041138b928303015c56b815b878a0faa08dc1af075647fc93e815b0c7a476419b885503a6089ca7886a707660604024826b1082221c472811b116d06064e68ab3114e294c5438841216a09ac20a415b875649f48ff815b115e0eac8ff927d042a4fb4395822701fa14c45c2835d030108566218b07147a0dac92a8c6282b70eac8ff815a83a70eac00283ff0c7a47fc0928699024e12cc14b9039199906d61d5927d160106be00281a7875634720cec005033307b4193411b82760d7408d419184064e24595418b8b22106a09ac19f23da4a9a08ec6b31119028e75682ff06020bac748409783320dba046c94f009226ea042d3971879))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0378015007605640fc81f3021206a42a981cf018e14740e5839906aa1a4c34b8620839f01bc00a803b000a0edc01e40c783f6154c2d2807f0062014c147806f0076001401e83ef07f200540e780c7074a1acc25e40c78c5e18646f88f2b19163d6203fc62300fd016e08183188063016c01885e503f6014c1478025062e0af401c934701421e243a981e90212465400e80c683d3016c018806f002a00ec002917103d2181c1d290f3007907a603680530062188c1248045051e016c01283170bca4d1c3c588050c4a189c21a91ef031a080202dc4cb00da07a43a080310bca07ec147806f042209fc30392270c361ba43128817103240ac3c193471fca381402d8e3684ff01bc1f18015074a09fc359849f80da01bc908815884ff01bc00a83a50d420f8c01d800504fd0846265806f07c601b41f780150076001410886e924461b1426d84eb11fa127c21a84cc842308443c58805099601bc1f1806d006217941f7801500760014312862b0c0e10d41d286a109721b14275849f099b241c01e449f8076127a25cc06f07c6484425c44cb80a600c4311824289731ba403780150c4a181c1d286b302b100c605780250062132c25c82fb1f9112e601880af03f60a3c7da8e151efa17bc01c80a109723f92265c2ed060e3ed2018c0af00da07a40fd828f004a1d0401882ed1c2a3eb47be80a1042212e6349878110ea3eca018cfc51c3e3e1410880a10f0240ac34980311f8d0f8e00a83b7097103fe0348248815f0fe400280e480ff014c121406d81fe132ca67806f00fe005426583b703d2014c00280250076431403683e305aa12c40a08ebb1d2e0bb4758407f899601bc00a807f0d6602ba265c0ff03f6001401d84c38aa600f207fc03b000a03fc03f806f25c61a7c1f7922304ff4ddc01e40ff80de005401d8005076e03fc90881f281ff1a4c0378015076e506434b921103d2014c14780250076001416a80630c1a2884832813b1cfa3a2413f8db881c703fc347407f80de00541f783f9000a01fc0718367076250aa03fc07f0a9601bc00a83b7225612f203fc00500fe1276a67849c897b0fbc1d283550d49127601d849c80ff014c012803b000a07cc03f8b091d19086678582191df912e634f92e2844f45dc87e82268933168424c44b588f641e2254c6a32881128e1f7801527761a8c81a80af8a7a02ba250c01506ce1c8415d9222893f1c8401e40e58d2201bc00a803b0c7a039401e43d5951a053452543a180762bdc5fd814d829a00741ef803b05aa0074080414d829a0d0e00e83df036106de31e86b082b70524015414d829a1c3400e83df240a19ec0ad94a914e60a346f2922882b7007401d8aac81fb194c1fa4025807600940378bba817f01c41d0402580de128c5d0806f14fe02fc254849f00de4a2c33d868d004a261c89f8bb0804b02fc857928b0d120f3402490b102721a4c28684bf01aa001403780fd0866010427b83d50a2a08dc01240bf827201bc5c9806f177e12a424f84a100de02fc06a815b141102fe0378a7f068601bc4c384a9093e067c2c2800500de0e6c05f81b70eda04149ef923516b10d0e09c8342895301bc02b8a7e866f0cdc1a844a3803a12860378a7e893f01bc56b41db83b647e20e7c3ad039d127603182d50937015c60444978c624e12246c25f1a5d0fae01d806300de0e6c16a8c091742015c0a08aef246e3ffc6a8425b84b60faa14cc25b05310ae612d8548815f0ae4057402584b6009210fc21f015d067612d819c8383070405740db81b602ba002c005015d025612d80948917096c8ee435184b60d42035c25b00d50cf612d833c8907096c484448184b617b223bc25b280d11b612d84fc88d7096c8de436984b60da207dc0fb015d11a612d8468876f0edc057418784b6061a233c25b27b1117612d89e888b7096c5c1412984b604a222cc25b2621115e12d8f9688ab096c45e445184b620fa227c25b0ffd113612d875c8897096c589444584b6275a1d2c3a5015d110e12d8ab8887f096ca77441384b6104a195c25b065510de12d907c8867096c8c0442f84b64912215c25b0cb910a612d931c884f096c9b940cf819e02ba212c25b2695108e12d85188843096c933432984b60ca220fc25b21e9106612d84808823096c841440784b620ca202c25b206d100e12d901087f7096c7f44217842e02ba111c25b04450a3e14780ae85130a240574283850602ba1fcc66d015d0fd612d867884b3096c12c43ef8ce602ba16ec25b05b9094e12980ae84af095c01543eba37a08bc4a885911fd50fa618f831d03010f9e000825f04ba338a1f0c27304be37f210ac21507b709cc12f8d62842b09cc12f8dff02fa36f2109c21504e609d471a8e3b09be372a0c0cc470302084c1308ea309be3e320c0c27303010af615e8f231e5e0bc47924215842609dc7628fd309be3f720b3c2151e2609c476b40fd81fa00140578115000a02bc07e803b00de335c4f4816707b6035c1fe812128010f6e00280af1c8e0f34857888f202e27f498383391725059e00280af01fa335c4f4810f00de059c85790171a0a4c1a1e9c415027e05044e64167800a02bc07e8cd713d2043c03789fd05de0c249838f5d265e04e401d81b502ce31821a1c06f1725066e630813b02ff4fb451b410f800a02bc06a806f021e03f60cd834306f6) (ReplayFast.packedGroup 6 0x3c6c0038045286600c409b8325002a09ac15983b5021e028c04e80fc8063009c0018b2b00160ba48b49164804f002c0038b2b1e3603540c68b2b05d200c419f80268007002c0018b2b007e0634769403f8016001c0018f3f1e3600ec59582e91da60fcc244803f012607c40908027030e345a049c2e91656011478d9433091205641f9892d002a07840b8844523a601c42788628807f0ba406586f1069e08f479c403986ba3142018c46b29e6254424480ab09e2062c16c930680170ba478d83251656001c00580030d3a345a014c093000d002e00a800b024a00a40188551083e4c1c06a8332806311f4238847f01a24c1c09883830af9002e23594f312a2122423c818a800f00e403880031e360a0c15e8f3f00623cec2f38b2b000e3c7401f829f053a002c72a403f80623cec01f8823105640ac3d380a5058e39541f2800b9da6002c79a400780623cec323829b007e208c415904320561e9c12782c7000e0d6c114403f80623cec01f810905921f0c3ce403f80623cec3238005007619942318d811caa16f405740399e3600c405d827900063c6c0188f3b000a3cfc01d8b2b00723cf401f8f3907e202b441587a7059e042408880af9da6073c6c340ad8c8a3cfc2f38b2b0cca083423187d31e6d00fe01f88050f4e02b41f283771e6902b616382cf16f20aac15381091caa3cd478e86f7039a3b4a01cc0030d2a3cfc79c86f1000a1bf41f88c0a8007000c0388f1b015a00c465c82ed060e2cac01c85eb000a4d1c3c48753015e034c8ca80cf003a417c73440d38076044477f81cf1b31033e2f58039000a00ec8ca83e51dfe08ac7d540af8bd64d1c3c48753007204248ca801d20be3bfc08f8e6880073c6c056803119720014176830700762cac1748283166a0af400180af0212033c73481171dfd033e14f85b9049502be6c08fe3296602bc734848902d616f40e8818d1b31000e0568f1b08c600c465c8283057a191c2f5866504a2209c001878510f902be0fa8efe815b0bb418383251e36010c59a827104ba3ee47c0823307020e0c23a409385ba3c6a041c083060e0bb4696408399e20bc466f4071862e03fa034cd3b05f63382021c26f062d00d608288070efa1f9c9b0402f8086085c30182890286001401a863d005e1a9c03f802500de01a46d9853d02b2020c01d8025003a05340c789c1282a0462034c043042e180c1448143000a00d431e802f00fe01bc00a802500d201c40ac8093010710e40418e7e812700740a68a5281073a247458db90bbe02840ff82511d0e118c826406980de010c3019431000a01fc01780350c7a1a6410b814300761a9c01283dd05aa018c15a8083144214f409d8069012639fa034c53d0c0601bc00a88bf286613b41618068812701bc14d829d1d0a334477388bf0a2a04bc96b4083804a00ec03184b10872355c604406989b2004c010801b00760014037801502660564a19812f0d6601c435c8499020e3ba48c680690c3214846678cbf05460ad2034c355043e0e62021c0350c7a00bc012806f049201a4488805d265e1b6c02140698c7a01fc34c82430042004c04184c50f8212dc25580df207209e2021c0050492090c034807f00de0054012891100ba4cbc1bd837506fe0d2413c88e9019e036c021867f01be12ac0568093195a0c146644093804a02bc21a803b044a3fac04984db0b2502be6638305195502b672289130e7d024e47e8e87060a3c12041c63d006a004c8f780930486092403f87030d32048c287861b0105024e36d86d9289d00d601786a700760014a12803502d243440a483eb0961020e03f827906a6513a02cccbd19920bb46624035805e18f40418093006a152c0b6807f00de005402c409380de005425985a10a9605b403f803b0512036c069824925ee024495b94b3015a10c407d90a1219220040ee86b90739020e017854b02da01bc00a803b01060a2406780db13be1322041c02f0a9605b431e807f00de005401a8059849209e40488253005500d6017854b042e00d436d816f243e08e40e9403580de4cbc017854b02da01bc00a802b000a094c1ca942503820f741cc81fd06a900be31e8005007607cc8ba8005007607cc8e8806f000a00ec0f981f5012618f4124821720f6512492c8289028606dca1281090a9605e403f80af200e057426d80e50d3206ec1ee92d700b200d401782b480fb10ec041402f800a0f7401d8d73005e01f43a587a500c60b3a01ac2b51ae6065401a807d0e8e1f1c15282a8832b38d46d885bd1c0903962b6856f032902be03780930c7a092483d8603036e152c00d8149072608da03fc03100fe01bc251407f80de00541f7807f074e02bc01d80051a71031e7b182a71f4101fe1ba803080db00ec029c005007900c61f783f900de005403f806d06ce00c4348861506ae1c82018c06d000a014c0fd803107de0fe406380e481ff37a41788df681cb0094037803b0576128415e947b05423cf47a382f11ebd031e036805300fe03fc85d918c80db1a4c037802500a607ec06382bd07c601b41fc803b000a0392063c03100da0fe4029802500de00ec00280c71e7a3d1c1788f5f07c6039601e80e50e0613ac24f40c78076001406341cf831a07e2063c2a1056901fe03f803100a6031c34b8eda83970d9ca1540c780a601b4063818d0481031e002806d07de)) (q (ReplayFast.packedGroup 6 0x2e406f935704ba3a841768e9f036a0b9a05cc25d1d5502de2fd92e3244611d415c40b5862a0c2c06b409987120e1c23a4075817624344ae405f8dca017a039c42b12c5003e0078326805b00b471c86ef1c3d00b63758abe805737fc12f8e1a803700ac139801a8057110413093151f1d003e01d81ed09760014a7981eb07ee1ba405a85ab098212bc34b80b706460f2400785730aea00041cb848d080a05ea007c03b07ee0f248ff81eb0dd20f7c0f684bb000a53cc05a85ab098212bc34b80b7064640b422b802d169a16b40f2859f001e011c04c8a2b263229640c0401b8036097c6ff401b84be0462007c59f000a12eca79803b06460fdc1e480b923fe0f7c8168457005a006c007801302ee4b5c123401b848e00ac00d8095046d00ae01d832308ae007c2cf802b02ae01d4039823503021b9c29040b9803200840d6809f02ee02e4123857125ad02dea79803b0b3e02dc0c3809f12c6134c98d811f04e631dc3798c82823f53cc63d8989125502d601d81ed09760014a7981eb07be226c44584af016a1a6432c84c100f640b4008802123fe115c0ab87cd042600b205ac1eb07be07b425d800529e600ec445844908ae00b444d84af016e0fdc00f859f0b5602d49aa821326324c6c028802b09b2258a05ac5f900f602d4318839c82331bcc70341158ca601ea088c4770b863f9a07cc1870022449a06bc0f9000a035c15f8b5681af03e44c3819901ae00948ff40d7800a035c5dd8139066d043e01283fe814f42ec053410b897653ca01ac453077603d401a81c525fa14049fd410787da002203ec5d700f902fe29e80be820b08b4140406585d2019207fc115000903f61d1833481f70cf400240ed87f203ea035c06b000903ae196801481cb0cac03f40df886e01fa03dc2590009011628b82cc801b130438981c90976007406f8a9b095e14e42c6804f0b360f7c02288a1114a2a9421680e50502444c4e6853500f603f454383b90da605941b082d7221e103420787630ed21ecc3f087f70fae0d148bf8d01099e1344897860b0cfa03b4075800c81fb037c29c8db281cb10b400e83bf05f1037e00e8a9b0976011438981c9003a2aa41ef82c50a4e102c02791d90d4e2cfc3f88b470fe21f7c3f587e10816161c7fe810b1a01036e23289b112b603d44bd40d386aa117c1a540d181a20cd453f40d1803a0e8c5d040cf86e22a6a05dc1090176242a065c89b084e4a7a05dc90d1945013e00e804e815f001415740ad871e1bf204dc01d129901f61c7854e808b0074551403f835e09cc3414031892a1b12014c395072d009e194860300de10fc2288047006250c402280af281a1a8401480271afe313c06880ba804f00a403780af281a173c53180390dd200c4013843308a20094194863d00fa118c15c803f04ca3b2c7668111084a1d6c721407d807218f401486e9006201bc219832900fa3b2c52a8ecc80fb00e431e802900de02bca0686a1008a180ca1886e908661144194807d14aa32d46e3826101a23a9203ec02900de02bca0686a1008a180ca188451065202b465b80d080530ca40378433006200e40578a63281a009401382ef01a605f437484510c7a00a415c803f1f623ebc088807c805310fc0238027007218f40378433006202bc531940d004a0bbc06986a10b9e0114374801108a2180c23180cf04c2032c1c08421084a026c0148cf70721034e06980af807201bc2198329194e00a429e8031087e011c0088451004a18f41238db3080a02bc13240d3808a01bc3019431006210fc023845114c650346cb8c591aca1a841308d8d01a30e04014857c808b159c209804508de0ae2067ce1514aa384a065cf7d14aa3dea05dcd7d04c2357a056cea704c23722022c5670c060ca40378433095200e4018843f008e00442288025008a099204dcfb11b2e3ebc7db809b1ccd01160578ccc807300c4013806f08a210fc19484f30d8a01049ab82dd008a0cac24a841d215e00e41e49358808b0044012825904c900e6012803b007100fe1348dca806300c43018027004a01bc2288297080a13cc28893ba806310fc0238031199a10fc0088661015d00c621f801100de00c201cc03902fd009e16e806f0c0606940378451004e0ca4022843f002232a401f80ad015f08ec2108698815b02940238ccc814b009401d819a807f01bc01f854b0a7e1b12022c2871d7d00fe0378451004e10fc0088ca9008e0ca40cb851f242200c69ab8258804f009c0188029887e011c007803e804f009c014804508260ae4350806f086602943018329095210fc0088187073200ec1f984c3097e07da052c0270052011420986a105a60ae434f80938c7a1c0c28484b4808b00ec2b482dd07e611ec19582850b260e642888404805310fc023800f005200fe23d806f06560ae404a8ccd2806144411b402980de1144013832905ba10fc0238413057212fc35085cb0c0610cc254803b034a00a41cc83c900f20d4462f4029867e0b72013c43f008e004c008806f08a20ca42b5857b004e0e04209869f05724ddc25f8031007e0b740378433040600a41fe403f80764b7a018c4130d3e01bc23692110d8900a6012803b07e601e41d4893318be329c4db813f1b8209847504027870201bc2288ca880171b6c170400784b653ca001c02916560ba40058027122204bc00181590a7a) (ReplayFast.packedGroup 6 0x2143548049156104fe654827d04c629f4149413d827a38641778e24827b0c2417e8e0e8017009c012800b027e295c131813d1c7504fe013800b004a29ec6de813d861232a2005c02504c209dc1748f9f027a3aa423b85c308aa3e7465490d505e23dfc7f3813308aa014421988bf02ba002c0c5862901aa0b7209ec3091f0d0006000825d04c231aa09dcb23069504c67fd87230c9a0d9a097c58b01823984a2f81370fb61922094c023061a035a091c5670ad242941ab870b06ce1c8208cc54b0785043e18880d681bf33f46e5405f80be268206dc03b00be26ea044c19909760014a798d31095e040c4e9800f01b612ec0098005007618a40028db504ea36ba011c0231d59011e02382730111025e4ce801d1295017e032805f003a1cbc4a44065809e017e4cf871300ca017c06f8c5e80cb032c499405f812e019402f81e5021d017e0328097129a261c4ae805f23321af44c88cf50dfa48d42048153082e188c3bd84a5134a1f544d985350879017e25d894d136e04f4295819f000a017c42284c1275d019604b8713129a035c4dc94ed00c9025e04b8119012e00ec4ae81e507fd04664a6895d00ae26e204bc00502c6046404b91eb129a0e8c09d812313220f1492d89b8824704e44dc40978232032c00287130246253423083a3286a0f1c04b412385d200ec82089b702b253cc4a6805f1a0d046606581bd03e2001445d84bb002653cc01d82e9000a0fdc4458be1076611a41ae89b7120624fa06cc6590d31032e06c80cb0a7e36cc08c411f802653cc4f7411981960364072c4dd000a06841a840d98196349406c40df801e26f206cc71318bd032e06582551371032e024894c81870e141fb40b5841e31ec13a8c8681470004130825f18f5027620a8a1d003a272a023c11f0111010e587826105be03647124037856e097417a40138026001402f809d0026010c01b80a3000a03540f680b5018a030c19185ff0446011c00280cb001203dc10a89fe8187004c00280b5018a00dc04e801507e6030c2ff8117074e037a061c0370186046c07240c3800a028c02180370572009400980b5018a07b404e82990272309205ac03703da027402180a3000a030c15c92e301ae02d414c90bb18c102d601b80b507e6027406181ed002a17fc1d38c60816b00dc05a8012818700dc04e804301460014061811b022f009c8ec40c383da035400283230196112c0048215139902d60f680b4813b00dc009809d03da01bc05ac00504e6002204ec05f000900ae1eb8a9f0186252200dc06f07d20c8a009c005013a004c32683f4802702d404e8043006e028c002801b00760fcc013811723b2004c6ff8e2305423172009c0b5000a027400d806f0446004c01b802723b20ae41f981170516009401d8043014600ac01680d905ce04e461f8b7f1f360c243838dc481b30b7c43282ef1c3100ae05a8005013a006c0378223002600dc01391d905720fcc08b828b004a00ec02180a3047600ac17382df1f363172015c0370036001405a802723b202741fa806f08660a2c1f9803b014604e4812834f09ee0df40428593191a323c81f401ba4d200140518043023200dc05a802b07be0fdc09781290d2e006c0918609027e0f6c0239343024e10a409882e90bc6189440e87bb01b20dca09fc00500560f7c03b813f07c20bac0a28c47065208541b987bd100a18ac21a843b205a04c20a2c2eb0bc2421434d8605103104fe00283df080a311c8428303103a035c3dd831d042a0dca094c00f0b4e04bc0518043000a046405a83df0d2e1304091902d0c1204c42f181288263097c70241198232382a094c1290c4904be0518043000a02d41ef8e2d0012169c00786970982048c8168e270bc64064094c81d10261cca091ce0704be38a208cc25f1c59025e49d89790272015c04b4117879e174c1fa40b58146010c04e80050646025415c80b501ca0c8c03786c90a7a18f4a0082431b66513205ac09d000a00dc051804306460fd4326806f002a0fcc1d38b190572009401d8921046201c414c83070dde0df409c8c6b18da37d481f87190b26144461f409d8bf617cc2ff85c3008600dc051800512420c8c118806f004a0c240388299060e0b8c6dd892d049101c603883171bd5017e02f86e51545010e0218005006e07ac32983f50bf617f467a85ff007602d498d81148087194c0518005022e0464012828506f60fd42ff85f3013a2994021862900e237aa08cc653000a051408c4121857e2dfa08cc0050ca610dc08c411f84da31aa08cc3f7000a028c00480871a3e0c0c06b83850621045e32981170661021e08c8273010d046670d826d1bd5045e01b85f30bfe24e201fcf3119be000a01bc037067e00dc329800507ea17fc051803e806f0ffc01b80a3067500de03780050852045c01b812909662ad208bc00500de10a400985ff05720fd432783cb035242f489240a3800a028c22183fe81bf079c61340bb800a00241d18c60814701bc948807f004a53cc06a841f01460dec1428b2a814701bc03f94f301aa107c22e82b92522009401d80df01462d0417383fd2176045c0da80a518ba02ec71f829f1d1d037e03f82b929e601bc06a841f2522009406f85fb0c9e131416c94410ad604641cc83f300b9046603f837508860ff205dc07f004a0ae4a79845d00de035420f92910582))) (q (q (ReplayFast.packedGroup 6 0x922003c0010056009416e80d5006227f46818f5d06fe0c1c0c8800680630b740008017000600ac012806f007619c40558c6100620a641e4806f002a000c16e8001012205bc0c2403185ba035400b802b004a01bc2428445090e106c20a80852602050405c8e9a80070b7438785cf09ae170c0008017005600ec06a80ab000615ac2b7837d06f206b41fe803100d200dc0c4883b18a100c600b802500de11644ee8031165500de4908d0f06722c62001c5c30002005c0558d210e1e135c015803b00060dd435182e518a201644f78037046211cc0494059802e00ec63080d5004a01642b180a5090a106c0bb8415010a050465d40a5805600944fe888f06be4a3202cc02b08ea001a001c001002e1c3c26b802b004a01bc1cc83f301fe10040018059016d0006052800100de107c83384bf0889029616e8001014a029e23f8012814b0b74000802b004a01bc4fe8347106a0ff41779307014e02948578125088a405a053c2dd004a0f4c16e802b13fa0094177930706fe0ff4000803b0a7a029c08d81f0814f16940f0836880e301bc01d80a7007901a6015892113de009417b80690561000616e802b13de004c338866b006e0004012807105ee0dfc1be806908e608c48ec92e1010901c616e802b13de004c33880ab0cd62484012806f00760564038817f06d60d7462881391879037600e80e0819305540c5815c815701bc00a83cd074d024e0c5808480d301bc9728071277500ae0158005025900ae01582dc8073288438d8a3c805700ac650802b00de03e4015801300de01a4049837b004a2cac362867102b600e41c183810d2e08842c882432072507c9ad84b4812700ac009867106f60e0c1c0865300de00540128117075a2cac169809280e301bc00a807080d300ac009865300de00540348671002e0564038c26b0a7a04ea034c02b0706004c329806909a6164403885a5089901c6015806f00e20354244818680e300ac1bb83fd00de109c01d81f1031a1a72034c37b005601bc2138039004a00ec0ac86c501aa032403840398706004c037801506ee19c4098402b8056009c0348039002e01bc00a802506f60ddc1c08171028a0564269826b09da14f435c8b23077901a61bb8039002e0e041fe863d070600ec092869929e607c4211848108fa169442b81d8807f22bc5804039804a01bc1bd838300561b149ab803909a600fc0a2827b09da113201fc0ab005601bc362838307020ddc1fe812509a62774a79846b083a1424512402b80560dec01280dd00560dec0128b2b01561044037846b01aa05642c8804b02aa08bc015837b004a00fc0a7402b80de04b4002843302860dec1bb802500760ff40a5806908aa1a6421181a703564fd42108483080e05e409c80db005600b60168120835700ec45f8ff503e1069e00280d5091210820a5c1250489050e0968143029600141bd80250dfa1154034414b800a01bc06386fc8287005c096800507020dec0378015004a0b6c59580dd02b2052c2a8412d86ee06a409682dd028504b601d812d05ba069a019c06f002a00ec01941a9a9b603920d3c1a7000a00ec041837707060d8c01e41a7800a03941bb94da834b1ea45e640e580760d0c072849b0361039601d801701c9019603289be81b3036444d410b821600120a7c0210856100c0d5857c8293001408a821281cb018c0a48a2081a7018c57740cb8d2a50aa048c3af00250236065808c81170e7c8af4017a3b2005c2a5802500de484431e8db30a3e1b54247808b000a009c072940308b627bc4fe8835088a0bbc17393068117005c908851f091e1b5428b854b1b660d0490b84dd00de005401d81f505ba06a404581c10759022e0378015007621cc07683b50991005e90886d500de1b6c28b851309ba005400b818d0122022c1ca91d90df2513ca06860309da034c0a74017a3b248448fd86d50a36145c289851f09ba152c037801500761be49fa824905161b34a0683290c0613bc276802f075a0d5444881a903b6005c32b84910991066e02b8a92832f4fcc13a825f1f3d006e0028197003610520cbc5910b0505e6244818b12a105b60bc82088017009c012806906f6002a0a7c14f0a7e05b20becdb91d1607fc743417984c62c3a0bbc06f095a106c8344171804a09ec1bd81a682b7134c9f84083800a00ec041803c829f053c0ad408380de005404185f502e1020e0bb806f0e1a05f4852807f002a43cc0bc86370c7e0ec4041834b0e421434165419586ee01bc00a83b102460f448c4841a82f300ec002817700de1c340be947b02a6429485d8015168608dc223817906ee18dc1d880a082f301bc00a817882fb01bc0998375202e1c8a0bdc03b02a62b1a0bbc17700da00940378015168205e631b83a682ef001401d803d0bea01bc00a8171a6ae1a540e540c7809a17e411140a1818e0a8414d8f74800f009403781c7000e27ba041c21f06f643ca03cc1f31e12375c77680791dc6191c0508082827b00ec00e814d14a21cc40c7408385364cfa034c20904ee04f4432403f810601a2001c219007e3b7c1768083000505ae553801d180501a60348d2282d300741ef82d5001a2aca0a9c03b003a05344b894cf14a505266048a9302e60a041568b66828b05149a0887b1a2e09dc1779060828b09bc1388e2105da081201fc30705e200fa042c025082a) (ReplayFast.packedGroup 6 0x1460128005057e2e02014c31b028e137490d8355071e095c0144043809e185c01540258012013c01583cb079a07c462f81a101190066009800304060094004821d0032317c8ec863d0d6a021c34c834b00f60464454809f092d006601280050056000c00c80b1199a18f40358698803300940028009043608740018203047e021c03d801901620eb40334025800a000c020802b0b3e01cc2d5804e8037006c01583850005006e0048013000a00ac1c28387071202140408473003500260028009082a035c029800b004a04e4021827500d2014418182eb06523ee2000c001032d021e00080d8810b00040514083800204a2023c001008d02060008c4480ff00040834029800200a203cc00107cd01c6000829080df00040ce406d800203da034c00117c101960008c5680bf0004337405d80020c8a02dc00106990166000839680a7000420a926900a5010e02980050866109c21480110086500c36285cb06a1010e00080050292010a029c001000a10cc5318111030203e4109400980a6002406b40538002014c061889a8013000400280530012009409c82750746080c02c805b07f611dc2e183ab01022f8202dc27301bd0166000800500a60024194805117c100960128bba80a7000400284330026109c17f8591194e13e434f80d7215e02ea028c30105d609cc6df404f80020ffa020c001016900de12f803680772f7c51b83651879008e0008023003e0bca01bc2751f0d00ce00f830c806315140c9400f801e00c40448064806300c44e980968063013c02f400f8136003c4cf402f97e6265c5fa8ae517ce124c50c402d800227e200fc0010bf60ca401683231922011c32983f5006203ec00f89630055007e0008033005e007c88d402f86420cba00fc001065200b401883230ca617ec1fa80330976007c03d83cd12a24c6c01780d501cd00ce0008329005a0c8c32985fb07ea00c423784ed008e32444b183f680630004194802d0646194c2fd83f50976002400f80fd01ae021c0c3802f007a0abc0e586f30d224c7a017c11904cd00b6000804b065217ec016802f08fe32841fa8b110c9e119ca7984c703b900be00084d707ce081c329834a805b11fc04a402b80020fda013c00105e6043a012c3a31559005e00081668017000400440078002222a001c89b0003001c000800300fe009c0378429084e4a4401580250016004c8ec86ad0256021420a81411d5609846e7400b800e00ec072803c800f000400185ff00de00541d3807f004e109c948802b004a0dd40214003800e002c00b8003024e21b200bc0310066002e01d800b000a005c0c7814d1811005e0058005007600b400b813d005e00dca3d82af050242ec29780bc806f0014059402f801600ec016801700a500b60058005007600b401e803b00160014016813d0002001c11f869900ee1a344b8947b055e0a041468a2100e214bc0cf80f51ff100b601d800b000a07cc0378001000e08fc34c802501ca077c3448685005a12fc25b810322ca038c0a9802f27ee10e471e402d801600140d480e5007607cc0378001000e0a240158015004a4d0c1ba8153017e10e40ac817d1cfd001e0058005005a053414080070067002c002849c805b001c005800501ca06a41ec80070016001407281df0dae005c01680dd001600140008289000e005c07286d703be06a41d9870d240a19ec016803b03e600cc01b81030632255a01bc00b000a001c07281df002e06a41d9870d240a19ec36b802d00662b9c26284bf021a528457240338b0a0014012839b033e50d44f98a1b01ea070a016c03b0e1a2a445228a6907aa271c07a85310aa9001e018800703aa000a003c02d0016001401d8031217651ec0a989710d321a3400082890066131425f800717ed00ce01d81f500b6267a018c03b0016014a016c0010476002c002803b007a0004037802d0082032a016c00b000a00ec0168033007a00c403840338016001401d803d000217e40378015074e002c002802b0076054c223837507620284a3d402d8002002c002820b004a00ec1cd802d00da25c40bd87b1015d00b60058005005a04f40008289005600ec03c803d006301bc00080310d5a17e400a870d074e0dd40ca4031800217e40058005005601bc00a803b007a00cc1ba83b12856048c2248a06805b00042fc800b000a00ec01e83d90065002e0008027005600940378031006e00b4005816d018e1a640378001085e17042df805129e6129c3474051824a0dd41fe402d806e00c40378001086600b41ac80d5097e107a016c001004e115437e84190b86014403784330056009401d813f02663f9c0aa80c90272318406a83d7005a036a01bc0310002009c01d91d9007900c616e8001004e00ac012806f006210642e18037027e42ec7f34037800200c4037843306b20494a4e40318002009c0158025001605b4723806f000210bc2e185a327fe0df4173870d144a1172001c02b00de473c6db80030aa5001e15780070a5e2f349e78aee800f00ec0c781b907422fb436883c103ad000e1ec90170d1a068a000c0070002000c041800100fe1a6485d8850800f000c000806c800701bc000800501ca06a400b8015004a00ec1ba83d903e6017405f81588003000c000802b05ba035408f40038002005c015806f0006001c97186c50d864b742fa8b21031a)) (q (ReplayFast.packedGroup 5 0x1c00f8c0300362fd200fc007085a004c007819f0976057c00880f10926007c3aa85951cc2006c03b8161026e00c404e401f8002003c25784bb13a6001c0178bc322321b8c02a401b8182517c2058060802f00040664011803e006c008801d000e2ab40f1894d020200744c789cd00be0b4400b87630f6629cc1b68182803f006c39880108037000400d899f03c6007a00dc0070036263c00fc0010336302200dc00102123a4c000801b217612bc63f80e914422f346bc828c803700040df401980022882008c01d0032004455840198b4e01c200bc1652045005600180628027000454940078002033a001c0150116000c0038011803a274c556400383be533c3868003000e14f400e8aa880070004003854b13a6000c25f81f7020601d403f8e4a8007481433d80070a8e152c29180d713a642ec00580110006303c5b68c11006a2bc2001c5810006089c514401197ae2f4ca508bce800f152c29e852313a6035c85d8006801300046044007800228846048c05179a1604113400580020342001c113061e20f2000c02b0022000c1c6838b0036006400983cd000e005c00480050082000463094ed0b26258c67b8517241d000600080190026004401583c907960ecc003801700120354002846100d2007c6128b01146e00ec06294ed062604d200fc0050002005c00c8013005600441e5800700d20f241e683b30012035402494ed02fe00fc628816306ca13140478c1a8007006400980170005006e0088007002e006c00285770af210ac02c4019897e000200bc001024a013a003c007002306640004007802e001c002802b003209340098ca100f202640198310800f00ac00c824d00020354002805d008e001c1c2811500e6004c00880210b22055c186401980020354002802b0792035c03689cd150e0d7400b8065000a0e140114017800200140038125002d000600f8001005a000400280190055007e0538001000a00ac02e8019870a020c013801f000e012c0374001809e006400280010152113a000c019048a00ac01283c9079a00140008059080a47640734001804a080c002802b0052002c01b800106aa0f2c00c804300890006005821d0c06035c1818000808b001400586310d321a2c12f827500ea398a021c04d169a129c24540298032004c243802b194217fc948802507960f34101800503e2113c05480e7008a13742a586ff063e016a012c10b003300ac1e68019097600ac1e6801900120f2c012804300a200a408281a1007d00a6004801b00a600a40cf80490b0a06840a88b85188642346f38c1a8053086c10e8203000a2ac4014832923b1014e00286e90161) (q (ReplayFast.packedGroup 4 0x2b2002d4250003005c0008007004a007c020806300ae01340028033006e03bc86380230956040a002c001098a001a000c52d005a00e401d803f009a012400a802b004a007c0058041000a4f3c000804b052a45d408e85030d7218bc1a580ed006100fe02b8040807700b401c803f003e476490886a70a3e355c09b9217091e00de0208057006d00b62968025003e0104031805722fa008440493cf0c5a00046d991d90a7a1a9c473803e805700ec397892680470084000802d1c9e0f040d9802a802b00540114033813600ca000c0010349013600080d2809700040b94049800205d2023c001051901160008b2c808700044b8404180020b5201fc001096100e60008038807b0004a3d403b800223ca01bc00103e900d60008bcc806700044cf403180022ffa017c00116cd00b600083dc805700045b4402980022fda013c0010501009600082b48047000400e8970803f000401e401b80020aba007c00100222bbc000801b098e003c25d801313a6001c011812f17ea03c485d8bc28037000425780130022001c00f84c703de008414680010a8a003c25d815f13a6006c0b58c2301e21d5473093e9178d006e000800f0976006c5fb402380020b1200fc4c7003d00860008aee803f00040088aef000212bc1468001001e004c25d815f13a6) (ReplayFast.packedGroup 3 0x6007400080050012012c2578047005e007425d8029098e00cc06080f325661f8c3f487dd0eb253442608007008a163488993e30031002600680330006007400584c700110036001801d0016002425d8029095e011c013945f025e1f6ca6884c1008900160008003003a13040074003800a009c001804b002213040004005802605a40068a8700162ab44e984af0982006c023800701e20012001c0030025003600990bb02d1002e2d38000800b131c0194003801a000600180710036010c00b8057004214bc001803d000242ec9e78034800700040028003212a03aca0c86890dae000c342807d06de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32052 : (runProg 6 (evenMask 217) (s32052,get4 s32052 0) p32052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4984,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5774,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z6962,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4100,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1128,(R Z5126 u78 78),Z1128,Z1128⟩,⟨Z1986,Z6076,Z1986,Z1986⟩,⟨(R Z2809 u56 56),(R Z7177 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4616 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1319,(R (R Z5305 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u43 Z2223 43),Z6392,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3102 u92 92),(R (R Z7353 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z587 u16 16),Z4828,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1500 93),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2330 45),(R Z6766 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R (R Z5019 u62 62) u126 126),Z927,Z927⟩,⟨Z1778,Z5822,Z1778,Z1778⟩,⟨Z2626,(R Z6997 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1152 24),(R Z5169 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2038,Z6136,Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z7217 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z390,Z4708,Z390,Z390⟩,⟨Z1343,Z5448,Z1343,Z1343⟩,⟨(R u107 Z2241 107),Z6444,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),Z7409,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4867,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1533,(R (R Z5615 u62 62) u126 126),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6852,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3547,Z7630,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R Z5060 u78 78),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R Z1862 u40 40),(R (R Z5868 u62 62) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u84 Z2674 84),Z7044,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z262,(R Z4384 u87 87),Z262,Z262⟩,⟨(R u24 Z1209 24),Z5221,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R Z6242 u16 16),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R Z2993 u126 126),(R Z7255 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z478,(R Z4758 u78 78),Z478,Z478⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R u107 Z2273 107),Z6576,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R Z7444 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4904 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1589,Z5663,Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z6907 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,(R Z7738 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1098 24),(R Z5099 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1939,Z6020,Z1939,Z1939⟩,⟨Z2734,Z7102,Z2734,Z2734⟩⟩,⟨⟨Z296,Z4496,Z296,Z296⟩,⟨(R u93 Z1287 93),Z5257,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R Z6312 u92 92),Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7307 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,(R Z4799 u87 87),Z512,Z512⟩,⟨Z1419,(R Z5531 u87 87),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z6715 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3420,Z7492,Z3420,Z3420⟩⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨(R u24 Z1627 24),Z5701,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2524 49),(R Z6928 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,Z7815,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4989 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R (R Z5781 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6967,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4120,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1138,(R Z5148 u78 78),Z1138,Z1138⟩,⟨Z1994,Z6088,Z1994,Z1994⟩,⟨(R u120 Z2818 120),(R Z7183 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z353,Z4645,Z353,Z353⟩,⟨Z1323,(R Z5419 u87 87),Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z6414,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z592,Z4837,Z592,Z592⟩,⟨(R u93 Z1505 93),Z5588,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2336 45),Z6784,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3495,(R Z7595 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R (R Z5034 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,(R (R Z5837 u62 62) u126 126),Z1782,Z1782⟩,⟨(R Z2652 u20 20),Z7004,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4188 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1156 24),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u104 Z2080 104),Z6160,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2962,Z7223,Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4732 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1353,Z5473,Z1353,Z1353⟩,⟨(R u43 Z2245 43),Z6520,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3263,Z7415,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4878,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1546 93),Z5629,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6885 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3553,Z7703,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R Z5065 u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u104 Z1875 104),Z5953,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2693 49),(R Z7055 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z270,(R Z4404 u87 87),Z270,Z270⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5230 u87 87),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u104 Z2097 104),(R (R Z6256 u16 16) u92 92),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2997 u126 126),Z7263,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z489,(R Z4763 u78 78),Z489,Z489⟩,⟨Z1400,(R (R Z5501 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u107 Z2277 107),Z6590,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3353,(R Z7451 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z753,(R Z4913 u78 78),Z753,Z753⟩,⟨(R u93 Z1599 93),Z5667,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2511 113),Z6912,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,(R Z7761 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4042 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,(R (R Z5105 u78 78) u87 87),Z1103,Z1103⟩,⟨(R Z1964 u40 40),(R Z6040 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7126,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z300,Z4556,Z300,Z300⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨Z2195,Z6334,Z2195,Z2195⟩,⟨Z3052,(R Z7317 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z542 107),Z4806,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1426,(R Z5550 u87 87),Z1426,Z1426⟩,⟨(R u109 Z2316 109),Z6722,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3436,Z7531,Z3436,Z3436⟩⟩,⟨⟨Z821,Z4963,Z821,Z821⟩,⟨(R u64 (R u24 Z1634 24) 64),Z5754,(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨(R u49 Z2528 49),Z6935,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4996,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,(R (R Z5800 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6983,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4142 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1142 u88 88),(R Z5152 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2020 u40 40),(R Z6108 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2867 120),Z7191,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4668 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,(R Z5430 u87 87),Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z6424,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7365 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4847 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1514 93),Z5595,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2360 109),Z6810,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z5044,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1827 107),(R (R Z5852 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7009,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨(R u104 Z2084 104),Z6184,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R Z2972 u62 62),Z7241,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4743,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u92 92),Z5481,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6536 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3283 64),(R Z7434 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4886,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5636 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2490 49),Z6894,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u29 29),(R Z5070 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1887,(R Z5968 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7061 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,(R (R Z4462 u62 62) u126 126),Z277,Z277⟩,⟨Z1254,Z5235,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3009 43),(R Z7294 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z501,Z4769,Z501,Z501⟩,⟨(R Z1408 u92 92),(R Z5513 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z6640,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,Z7457,Z3375,Z3375⟩⟩,⟨⟨Z772,Z4924,Z772,Z772⟩,⟨Z1605,Z5684,Z1605,Z1605⟩,⟨(R u113 Z2516 113),(R Z6917 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3652,Z7777,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),(R (R Z5112 u78 78) u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1973 104),Z6050,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2772 120),Z7138,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z309,Z4572,Z309,Z309⟩,⟨Z1311,(R (R Z5283 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨Z3067,(R Z7324 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z551 107),Z4812,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1435 u20 20),(R Z5565 u87 87),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2322 109),(R Z6732 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩,⟨⟨(R Z825 u78 78),(R Z4967 u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 (R u24 Z1643 24) 64),(R (R Z5759 u62 62) u126 126),(R u64 (R u24 Z1643 24) 64),(R u64 (R u24 Z1643 24) 64)⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),Z5013,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1771,(R (R Z5809 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z6990,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,(R Z4160 u78 78),Z189,Z189⟩,⟨(R Z1147 u88 88),(R Z5160 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2028 104),Z6120,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7198,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4701 u62 62) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1339,(R (R Z5441 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u107 Z2237 107),Z6436,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3220 64),(R Z7374 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4861,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1518 93),Z5610,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6837,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3521,Z7608,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),Z5050,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1852,(R (R Z5860 u62 62) u126 126),Z1852,Z1852⟩,⟨(R u84 Z2669 84),Z7029,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z244,(R (R Z4362 u62 62) u126 126),Z244,Z244⟩,⟨Z1166,Z5214,Z1166,Z1166⟩,⟨(R u104 Z2088 104),Z6220,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2986,(R Z7249 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z463,(R Z4753 u78 78),Z463,Z463⟩,⟨Z1361,Z5487,Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z6560 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,Z7439,Z3322,Z3322⟩⟩,⟨⟨Z696,(R (R Z4896 u62 62) u126 126),Z696,Z696⟩,⟨Z1579,Z5642,Z1579,Z1579⟩,⟨(R u49 Z2496 49),(R Z6901 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3582,Z7728,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u78 78),Z88,Z88⟩,⟨(R Z1091 u87 87),(R Z5093 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),Z5988,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7085 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4484,Z289,Z289⟩,⟨(R Z1279 u29 29),Z5246,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6298,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7299 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4776,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1412,(R Z5520 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z6682,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3399,Z7480,Z3399,Z3399⟩⟩,⟨⟨Z776,(R (R Z4935 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1614 93),Z5692,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2520 113),(R Z6923 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3660,Z7788,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z148,Z4084,Z148,Z148⟩,⟨Z1112,(R Z5119 u78 78),Z1112,Z1112⟩,⟨(R u104 Z1982 104),Z6065,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2785 u126 126),Z7147,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z331,Z4588,Z331,Z331⟩,⟨Z1315,Z5295,Z1315,Z1315⟩,⟨Z2206,Z6366,Z2206,Z2206⟩,⟨Z3080,(R Z7329 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z565,(R Z4821 u87 87),Z565,Z565⟩,⟨(R u93 Z1495 93),(R Z5571 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6740,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7579,Z3462,Z3462⟩⟩,⟨⟨(R Z829 u78 78),Z4979,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5768,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5776,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6963,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4104,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1129,(R Z5130 u78 78),Z1129,Z1129⟩,⟨Z1987,Z6082,Z1987,Z1987⟩,⟨(R Z2810 u56 56),(R (R Z7178 u16 16) u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),Z4620,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1320,Z5306,Z1320,Z1320⟩,⟨(R u43 Z2224 43),Z6406,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7354 u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4830,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1501 93),(R Z5580 u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2331 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7588 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z5023,Z934,Z934⟩,⟨Z1779,(R (R Z5826 u62 62) u126 126),Z1779,Z1779⟩,⟨Z2628,(R Z6998 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1153 24),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z7218,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4724 u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1350,(R (R Z5452 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2242,(R Z6496 u92 92),Z2242,Z2242⟩,⟨(R Z3260 u128 128),Z7412,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4868,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1536,Z5617,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6853,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3548,(R Z7688 u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R Z5061 u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R Z1863 u40 40),(R (R Z5872 u62 62) u126 126),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,Z7049,Z2681,Z2681⟩⟩,⟨⟨Z263,(R Z4388 u87 87),Z263,Z263⟩,⟨(R u24 Z1215 24),(R Z5223 u87 87),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2093 104),(R Z6244 u16 16),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2994 u126 126),Z7258,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z483,(R Z4759 u78 78),Z483,Z483⟩,⟨Z1383,Z5496,Z1383,Z1383⟩,⟨(R u107 Z2274 107),Z6582,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,(R Z7448 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(R Z4906 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1590,Z5664,Z1590,Z1590⟩,⟨(R u113 Z2508 113),Z6908,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7739 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1099 24),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),Z7103,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4506 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z6314,Z2177,Z2177⟩,⟨(R u107 Z3044 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4801,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1420,(R Z5544 u87 87),Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z6718,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,Z7499,Z3432,Z3432⟩⟩,⟨⟨Z812,Z4959,Z812,Z812⟩,⟨(R u64 Z1629 64),(R (R Z5705 u62 62) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2525 49),(R Z6929 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z4990,Z883,Z883⟩,⟨Z1742,(R (R Z5786 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z6968,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4124 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1139,(R Z5149 u78 78),Z1139,Z1139⟩,⟨Z1996,Z6092,Z1996,Z1996⟩,⟨(R u120 Z2819 120),(R Z7184 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z354,Z4647,Z354,Z354⟩,⟨Z1324,(R Z5424 u87 87),Z1324,Z1324⟩,⟨(R u107 Z2228 107),Z6416,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),(R (R Z7360 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z596,Z4839,Z596,Z596⟩,⟨(R u93 Z1506 93),Z5590,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2338 45),Z6797,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,Z7597,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),Z5036,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1784,(R (R Z5841 u62 62) u126 126),Z1784,Z1784⟩,⟨(R (R Z2653 u20 20) u56 56),Z7005,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4200 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1157 24),(R Z5182 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z6170 u16 16),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R Z2968 u62 62),Z7225,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4733 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u92 92),Z5474,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2246 43),Z6526,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3270 64),Z7418,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4880,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1547 93),(R (R Z5630 u62 62) u126 126),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u104 Z2476 104),Z6887,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3557,Z7710,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1063 u29 29),(R Z5066 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u104 Z1876 104),Z5956,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2694 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z272,(R (R (R Z4414 u62 62) u87 87) u126 126),Z272,Z272⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5232 u87 87),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2102,(R Z6258 u16 16),Z2102,Z2102⟩,⟨(R Z2998 u126 126),Z7274,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z495,(R Z4765 u78 78),Z495,Z495⟩,⟨Z1403,(R (R Z5506 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2278 107),Z6592,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩,⟨⟨Z756,(R Z4915 u78 78),Z756,Z756⟩,⟨(R u93 Z1601 93),Z5669,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2512 113),Z6913,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3637,(R Z7764 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4044 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R (R Z5106 u78 78) u87 87),Z1105,Z1105⟩,⟨(R Z1965 u40 40),Z6042,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2763 120),(R Z7128 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z304,Z4560,Z304,Z304⟩,⟨Z1308,Z5272,Z1308,Z1308⟩,⟨Z2197,Z6336,Z2197,Z2197⟩,⟨(R u64 Z3063 64),(R Z7321 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4808,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1429,(R Z5552 u87 87),Z1429,Z1429⟩,⟨(R u109 Z2317 109),Z6723,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3439,Z7532,Z3439,Z3439⟩⟩,⟨⟨Z822,(R (R Z4964 u62 62) u126 126),Z822,Z822⟩,⟨(R u24 Z1636 24),Z5755,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2529 49),(R Z6936 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z4999,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,Z5801,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6985,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4144 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1143 u88 88),(R (R (R Z5155 u62 62) u78 78) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2021 u40 40),Z6112,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7192 u92 92),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4676,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1330,Z5435,Z1330,Z1330⟩,⟨(R u107 Z2233 107),Z6430,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,(R Z7366 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z613,Z4848,Z613,Z613⟩,⟨(R u93 Z1515 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6815,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3506,Z7602,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),(R (R Z5045 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R u84 Z2663 84),Z7012,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6198,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2975,Z7244,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4749 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨(R u43 Z2250 43),(R Z6540 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7435,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4887 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1572,Z5637,Z1572,Z1572⟩,⟨(R u49 Z2491 49),Z6896,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1892 45),Z5972,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7065 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,(R (R Z4464 u62 62) u126 126),Z283,Z283⟩,⟨(R Z1275 u29 29),Z5237,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7296 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z505,(R Z4770 u87 87),Z505,Z505⟩,⟨(R Z1409 u92 92),(R Z5514 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z6648,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩,⟨⟨Z773,Z4925,Z773,Z773⟩,⟨Z1608,(R (R Z5685 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z6919 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3653,Z7778,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4068 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1109 24),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z7140,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z310,(R (R Z4582 u62 62) u126 126),Z310,Z310⟩,⟨Z1312,Z5284,Z1312,Z1312⟩,⟨Z2203,Z6350,Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R Z7325 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4814 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1439 u20 20),(R Z5566 u87 87),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2323 109),Z6735,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩,⟨⟨(R Z826 u78 78),(R Z4969 u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,Z5761,Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),Z5014,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1774,(R (R Z5814 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2614 113),(R Z6992 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,(R Z4166 u78 78),Z194,Z194⟩,⟨(R u24 Z1149 24),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z2029 104),Z6128,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u49 Z2902 49),Z7200,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z384,(R (R Z4702 u62 62) u126 126),Z384,Z384⟩,⟨Z1340,Z5445,Z1340,Z1340⟩,⟨(R u107 Z2238 107),Z6438,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3237,(R Z7390 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z617 u92 92),Z4863,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1519,Z5611,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6839 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3525,Z7610,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),(R (R Z5054 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1853,(R (R Z5862 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u120 Z2671 120),Z7032,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z247,(R (R Z4364 u62 62) u126 126),Z247,Z247⟩,⟨Z1167,Z5215,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2089 104) 120),Z6228,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2987,(R Z7250 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z471,(R (R Z4754 u78 78) u87 87),Z471,Z471⟩,⟨Z1362,Z5488,Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R Z6564 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3324,Z7440,Z3324,Z3324⟩⟩,⟨⟨(R Z697 u16 16),Z4897,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1580,(R (R Z5645 u62 62) u126 126),Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z6902,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3585,(R Z7733 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5094 u78 78),Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z5994,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z7086,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,Z4490,Z292,Z292⟩,⟨(R u93 Z1281 93),Z5251,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2155,Z6300,Z2155,Z2155⟩,⟨(R u107 Z3035 107),(R Z7302 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z509,Z4781,Z509,Z509⟩,⟨Z1414,(R Z5522 u87 87),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z6684,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩,⟨⟨Z808,Z4936,Z808,Z808⟩,⟨Z1617,(R (R Z5696 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z6924 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3671,Z7791,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,⟨Z1114,(R Z5120 u78 78),Z1114,Z1114⟩,⟨(R u104 Z1983 104),Z6066,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2787,Z7150,Z2787,Z2787⟩⟩,⟨⟨Z335,Z4592,Z335,Z335⟩,⟨Z1316,(R (R Z5296 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2212 43),Z6368,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3099 u128 128),(R Z7330 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z573,(R Z4823 u87 87),Z573,Z573⟩,⟨(R u93 Z1497 93),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2327 109),(R Z6748 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3463,Z7581,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4981,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5769,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5777 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z6964,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4114 u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1130,(R Z5133 u78 78),Z1130,Z1130⟩,⟨Z1988,Z6084,Z1988,Z1988⟩,⟨(R u120 Z2815 120),(R Z7180 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4628,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1321,(R (R Z5310 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u43 Z2225 43),(R Z6410 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7355 u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4835,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1503 93),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),(R Z6770 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,(R Z7592 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z5024,Z936,Z936⟩,⟨Z1780,(R (R Z5830 u62 62) u126 126),Z1780,Z1780⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6999 u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1154 24),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z2077 104),Z6152,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2942,Z7220,Z2942,Z2942⟩⟩,⟨⟨(R u104 Z394 104),Z4726,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1351,Z5453,Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z6500,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3261 u128 128),(R Z7413 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4874 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1540 u29 29),Z5619,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6854,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3550,(R Z7693 u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5063 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1867,Z5903,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z7053 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4392 u87 87),Z267,Z267⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5225 u87 87),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z6252 u16 16),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R Z2995 u126 126),Z7261,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z484,(R Z4760 u78 78),Z484,Z484⟩,⟨Z1385,(R (R Z5497 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2275 107),Z6586,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,(R Z7449 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4907 u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,Z5665,Z1591,Z1591⟩,⟨(R u113 Z2509 113),Z6909,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,(R Z7749 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5101 u78 78),Z1101,Z1101⟩,⟨Z1950,Z6032,Z1950,Z1950⟩,⟨(R Z2757 u56 56),Z7119,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4508 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),Z5269,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z6316,Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7311 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4804,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1423,(R Z5548 u87 87),Z1423,Z1423⟩,⟨(R u109 Z2314 109),Z6720,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,Z7513,Z3433,Z3433⟩⟩,⟨⟨Z813,Z4960,Z813,Z813⟩,⟨(R u24 Z1630 24),(R (R Z5707 u62 62) u126 126),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2526 49),(R Z6930 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),Z4992,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1743,(R (R Z5788 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u49 Z2588 49),Z6969,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,(R (R Z4136 u78 78) u87 87),Z178,Z178⟩,⟨Z1140,(R Z5150 u78 78),Z1140,Z1140⟩,⟨(R Z2017 u40 40),Z6094,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2821 120),(R Z7186 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4648,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1325,(R Z5428 u87 87),Z1325,Z1325⟩,⟨(R u107 Z2229 107),Z6418,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7362 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z602,Z4841,Z602,Z602⟩,⟨(R u93 Z1507 93),Z5591,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2356 109),Z6807,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,Z7598,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R Z959 u20 20),(R (R Z5040 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u43 Z1789 43),(R (R Z5845 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7006,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4214,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z2082 104),(R Z6172 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2970,(R Z7238 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z423 1),Z4736,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1355 u92 92),Z5478,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2247 43),Z6528,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3271 64),Z7419,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4881 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1550 93),Z5631,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u104 Z2479 104),(R Z6891 u92 92),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3566,Z7713,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1064 u29 29),(R Z5067 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1878,Z5960,Z1878,Z1878⟩,⟨(R u113 Z2708 113),(R Z7059 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z273,(R (R (R Z4416 u62 62) u87 87) u126 126),Z273,Z273⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R (R Z5233 u62 62) u87 87) u126 126),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,Z7283,Z2999,Z2999⟩⟩,⟨⟨Z499,(R (R (R Z4766 u62 62) u78 78) u126 126),Z499,Z499⟩,⟨Z1404,(R (R Z5508 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2294,Z6594,Z2294,Z2294⟩,⟨Z3359,Z7454,Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R (R Z4919 u62 62) u78 78) u126 126),Z758,Z758⟩,⟨(R u93 Z1602 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2513 113),Z6914,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3639,Z7772,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1106 24),(R (R Z5107 u78 78) u87 87),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1969 u40 40),Z6044,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2764 120),(R Z7129 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z307,Z4566,Z307,Z307⟩,⟨Z1309,Z5274,Z1309,Z1309⟩,⟨Z2200,Z6340,Z2200,Z2200⟩,⟨(R u64 Z3064 64),(R (R Z7322 u16 16) u92 92),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4810,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1432,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1432,Z1432⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,Z7534,Z3451,Z3451⟩⟩,⟨⟨Z823,Z4965,Z823,Z823⟩,⟨(R u64 Z1638 64),Z5756,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2530 49),Z6937,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z920 84),(R (R Z5000 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z5802,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6987,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4152 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1144 u88 88),(R Z5157 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2022,Z6116,Z2022,Z2022⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7193,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z380,(R (R Z4688 u62 62) u126 126),Z380,Z380⟩,⟨Z1333,Z5436,Z1333,Z1333⟩,⟨(R u107 Z2234 107),Z6432,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3213 64),(R Z7367 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4859,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1516 93),Z5608,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2382,Z6830,Z2382,Z2382⟩,⟨Z3517,Z7603,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),Z5046,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,(R (R Z5855 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u120 Z2665 120),Z7018,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4246 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1163,(R Z5208 u87 87),Z1163,Z1163⟩,⟨(R u104 Z2086 104),Z6208,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2976,Z7246,Z2976,Z2976⟩⟩,⟨⟨Z455,Z4750,Z455,Z455⟩,⟨(R Z1359 u92 92),Z5485,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6550 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3317,Z7436,Z3317,Z3317⟩⟩,⟨⟨(R Z694 u16 16),Z4888,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1577,Z5640,Z1577,Z1577⟩,⟨(R u49 Z2492 49),Z6897,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3575,Z7725,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3890,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z5089 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1918 109),Z5976,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7071,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z4468,Z285,Z285⟩,⟨(R Z1276 u29 29),Z5240,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4772,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1410 u92 92),(R Z5518 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z6676,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,Z7459,Z3392,Z3392⟩⟩,⟨⟨Z774,Z4927,Z774,Z774⟩,⟨(R u93 Z1610 93),Z5690,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2518 113),(R Z6921 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3654,Z7779,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1110 24),(R (R Z5114 u78 78) u87 87),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1979,(R Z6061 u92 92),Z1979,Z1979⟩,⟨(R u120 Z2776 120),Z7141,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z320,(R (R Z4584 u62 62) u126 126),Z320,Z320⟩,⟨Z1313,(R (R Z5290 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2204,Z6352,Z2204,Z2204⟩,⟨(R u64 Z3071 64),(R Z7327 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4816 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1493 93),(R Z5569 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6738 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7564,Z3458,Z3458⟩⟩,⟨⟨(R Z827 u78 78),(R Z4973 u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5765,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),Z6943,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z924 84),Z5015,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1775,(R (R Z5816 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2616 113),(R Z6994 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4168 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1150 24),(R Z5165 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u104 Z2032 104),(R Z6132 u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u49 Z2911 49),Z7206,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4703 u62 62) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,Z5446,Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6440,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3252,Z7400,Z3252,Z3252⟩⟩,⟨⟨Z618,Z4865,Z618,Z618⟩,⟨Z1530,Z5612,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6849,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3545,Z7623,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R (R Z5056 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1858 u40 40),(R (R Z5866 u62 62) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z7037 u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z258,(R Z4372 u87 87),Z258,Z258⟩,⟨(R u24 Z1203 24),Z5219,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2090 104),(R Z6236 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2988,(R Z7252 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z472,(R Z4755 u78 78),Z472,Z472⟩,⟨Z1364,Z5491,Z1364,Z1364⟩,⟨(R u107 Z2271 107),Z6572,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3325,Z7441,Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R Z4901 u62 62) u126 126),Z724,Z724⟩,⟨Z1581,(R (R Z5650 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3587,(R Z7734 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3996 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),(R Z5095 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1931 109),Z5996,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7097 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4492,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,Z5252,Z1284,Z1284⟩,⟨Z2172,Z6306,Z2172,Z2172⟩,⟨(R u107 Z3037 107),(R Z7303 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4782 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1416,(R Z5527 u87 87),Z1416,Z1416⟩,⟨(R u45 Z2310 45),Z6696,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3417,Z7484,Z3417,Z3417⟩⟩,⟨⟨Z809,Z4953,Z809,Z809⟩,⟨(R Z1623 u87 87),Z5697,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2522,(R Z6925 u16 16),Z2522,Z2522⟩,⟨Z3672,Z7792,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4092,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R Z5124 u78 78),Z1126,Z1126⟩,⟨(R u104 Z1984 104),Z6067,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2801,(R Z7173 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z347 u87 87),Z4600,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,Z5297,Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z6372,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7343 u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z579,(R (R (R Z4824 u62 62) u87 87) u126 126),Z579,Z579⟩,⟨(R u93 Z1498 93),(R Z5576 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6751,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7583,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4982,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5771,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z6960,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4988,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5780,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6966,Z2575,Z2575⟩⟩,⟨⟨Z172,(R (R Z4116 u62 62) u126 126),Z172,Z172⟩,⟨Z1131,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1131,Z1131⟩,⟨Z1989,Z6086,Z1989,Z1989⟩,⟨(R u120 Z2816 120),(R Z7181 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4644 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1322,(R (R Z5312 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R Z6412 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3119 45),(R (R Z7357 u16 16) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4836 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1504 93),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2334 45),Z6782,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3493,(R Z7593 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5027 u62 62) u126 126),Z954,Z954⟩,⟨Z1781,(R (R Z5835 u62 62) u126 126),Z1781,Z1781⟩,⟨(R (R Z2651 u20 20) u56 56),Z7002,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),(R Z5180 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z6156,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2946,Z7222,Z2946,Z2946⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4730 u62 62) u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1352,(R (R Z5471 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u43 Z2244 43),Z6508,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3262 u128 128),Z7414,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4875,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R Z5623 u62 62) u126 126),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,⟨Z3551,(R Z7695 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R Z5064 u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u104 Z1870 104),Z5918,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2688 49),(R Z7054 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,(R Z4398 u87 87),Z268,Z268⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z5229 u87 87),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R Z6254 u16 16) u92 92),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨Z2996,Z7262,Z2996,Z2996⟩⟩,⟨⟨Z488,(R Z4761 u78 78),Z488,Z488⟩,⟨Z1397,Z5498,Z1397,Z1397⟩,⟨(R u107 Z2276 107),Z6588,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3352,(R Z7450 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z750,(R Z4911 u78 78),Z750,Z750⟩,⟨Z1592,Z5666,Z1592,Z1592⟩,⟨(R u113 Z2510 113),Z6910,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R Z7760 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z5103 u78 78) u87 87),Z1102,Z1102⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨(R (R Z2758 u56 56) u62 62),Z7124,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z299 u78 78),Z4512,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1304,Z5270,Z1304,Z1304⟩,⟨Z2193,Z6332,Z2193,Z2193⟩,⟨Z3047,(R Z7312 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z531 43),Z4805,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1425,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6721 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,(R Z7522 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z820,Z4961,Z820,Z820⟩,⟨(R u64 Z1632 64),Z5753,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2527 49),Z6933,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),Z4995,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1744,(R (R Z5794 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u49 Z2591 49),(R Z6982 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4139 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1141,(R Z5151 u78 78),Z1141,Z1141⟩,⟨(R Z2018 u40 40),Z6096,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2839 u87 87),Z7189,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u24 Z359 24),Z4650,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1326,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1326,Z1326⟩,⟨(R u107 Z2230 107),Z6422,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7363 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z609,Z4846,Z609,Z609⟩,⟨(R u93 Z1513 93),Z5593,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2357 109),Z6809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,Z7600,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z5041,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1818 107),(R (R Z5850 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2659 120),Z7007,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4220,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,(R Z5186 u78 78),Z1159,Z1159⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6182,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2971 u62 62),Z7239,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),(R (R Z5479 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6534 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3274 64),Z7421,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z688,Z4882,Z688,Z688⟩,⟨Z1556,Z5632,Z1556,Z1556⟩,⟨(R Z2484 u128 128),Z6892,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3569,Z7714,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R Z5068 u78 78),Z1065,Z1065⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7060 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,(R Z4420 u87 87),Z276,Z276⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R Z5234 u87 87),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6262 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3005 43),Z7288,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z500,(R Z4767 u78 78),Z500,Z500⟩,⟨(R Z1407 u92 92),(R Z5509 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2298 45),Z6620,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,Z7456,Z3373,Z3373⟩⟩,⟨⟨Z767,Z4922,Z767,Z767⟩,⟨Z1604,(R (R Z5678 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z6915,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,Z7773,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),(R (R Z5108 u78 78) u87 87),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1972 104),Z6048,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2770,(R Z7133 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z308,Z4568,Z308,Z308⟩,⟨Z1310,(R (R Z5275 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨(R u64 Z3065 64),(R Z7323 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4811 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1434 u20 20),(R (R (R Z5564 u62 62) u87 87) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2321 109),Z6728,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩,⟨⟨(R Z824 u78 78),(R Z4966 u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u64 (R u24 Z1640 24) 64),Z5758,(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨(R u49 Z2531 49),Z6938,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z921 84),Z5012,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1768,(R (R Z5805 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z6988,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4156 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1145 u88 88),(R Z5158 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2026 104),Z6118,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7195,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z381,Z4692,Z381,Z381⟩,⟨Z1338,Z5437,Z1338,Z1338⟩,⟨(R u107 Z2236 107),Z6434,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3218 64),(R Z7373 u16 16),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4860,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1517 93),Z5609,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6835,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3519,Z7607,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z988 u87 87),(R (R Z5049 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1841,Z5856,Z1841,Z1841⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7019,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4248 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1164,Z5210,Z1164,Z1164⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6216,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2982,(R Z7248 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨Z1360,(R (R Z5486 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R Z6556 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3318,Z7437,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4892 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1578,(R (R Z5641 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u49 Z2495 49),Z6898,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3581,Z7727,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,⟨(R u93 Z1088 93),(R Z5090 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1924 109),Z5978,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z7073,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,Z4480,Z286,Z286⟩,⟨Z1278,(R (R Z5245 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6296,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7298 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4774,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),(R (R (R Z5519 u62 62) u87 87) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z6680,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,Z7464,Z3395,Z3395⟩⟩,⟨⟨Z775,Z4934,Z775,Z775⟩,⟨(R u93 Z1611 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2519 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3656,Z7787,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨(R u24 Z1111 24),(R Z5117 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1981 104),(R Z6062 u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2779,Z7142,Z2779,Z2779⟩⟩,⟨⟨Z328,Z4586,Z328,Z328⟩,⟨Z1314,Z5293,Z1314,Z1314⟩,⟨Z2205,Z6360,Z2205,Z2205⟩,⟨Z3076,(R Z7328 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z559,(R Z4818 u87 87),Z559,Z559⟩,⟨(R u93 Z1494 93),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6739,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R Z7578 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z828,(R (R (R Z4977 u62 62) u87 87) u126 126),Z828,Z828⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5766 u62 62) u126 126),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6944,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5018,Z926,Z926⟩,⟨Z1777,(R (R Z5821 u62 62) u126 126),Z1777,Z1777⟩,⟨(R u113 Z2617 113),(R Z6996 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4172 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1151 24),(R Z5167 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2035,Z6134,Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z7216,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4704 u62 62) u126 126),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1342,Z5447,Z1342,Z1342⟩,⟨(R u107 Z2240 107),Z6442,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,Z7402,Z3255,Z3255⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4866 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1531,Z5614,Z1531,Z1531⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6851,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3546,Z7628,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R (R Z5059 u78 78) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1859 u40 40),Z5867,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7038,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z261,(R Z4376 u87 87),Z261,Z261⟩,⟨(R u24 Z1204 24),(R (R Z5220 u62 62) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R Z6240 u16 16),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2992,(R Z7253 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z475,(R Z4756 u78 78),Z475,Z475⟩,⟨Z1365,(R (R Z5492 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z6574,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4903 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R (R Z5652 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z6906,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3602,(R Z7737 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1097 24),(R Z5096 u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u109 Z1936 109),Z6016,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,Z7098,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z4494,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z6308,Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R Z7305 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4783,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1417,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1417,Z1417⟩,⟨(R u45 Z2311 45),Z6714,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3418,Z7486,Z3418,Z3418⟩⟩,⟨⟨Z810,Z4954,Z810,Z810⟩,⟨Z1625,(R (R Z5700 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R Z6927 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,Z7794,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4098,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1127,Z1127⟩,⟨(R u104 Z1985 104),Z6068,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2807,(R Z7175 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z348,Z4604,Z348,Z348⟩,⟨Z1318,(R (R Z5301 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u43 Z2216 43),Z6388,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7351 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4825 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5578 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6760,Z2329,Z2329⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4983,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5772 u62 62) u126 126),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6961 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32052 ok32052)
