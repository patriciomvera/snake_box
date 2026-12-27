import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124227833896) (lf 57349) (lf 57349)) (node (lf 1071961176731336846) (lf 1144027563506122796) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726246480931749908) (lf 1098975076840013872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 134706416615636)) (node (node (lf 1712265) (lf 1144019869408149568) (lf 1712265) (lf 1712265)) (node (lf 4362543159) (lf 8855365006862502707272) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 882795691481989156) (lf 1728715) (lf 1728715)) (lf 17249067249)) (node (node (lf 1810593) (lf 8265006119719660945432) (lf 1810593) (lf 1810593)) (node (lf 12819325111) (lf 1062965522348212272) (lf 12819325111) (lf 12819325111)) (node (lf 16443580645) (lf 8707800049377184710706) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 57728185999399) (lf 954855485616783400) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 87970862825492) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 3408255))) (node (node (node (lf 9597689991) (lf 116559171977260) (lf 9597689991) (lf 9597689991)) (node (lf 16174817457) (lf 7822320307239519846454) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038938879508502) (lf 114359947362364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577896633)) (node (node (lf 10268876947) (lf 116561319460940) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 1144046255204073548) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 1153055656032239652) (lf 1810645) (lf 1810645)) (lf 3178761)) (node (node (lf 15100813471) (lf 7600815249972386922526) (lf 15100813471) (lf 15100813471)) (node (lf 11806208975238779568176) (lf 720657313366704136) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 140750239547452) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 101716168335497) (lf 7822320299542938452008) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802504266) (lf 1153018271562596372) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 17114718443) (lf 878301993096364056))) (node (node (node (lf 11342520455) (lf 927848737836482614) (lf 11342520455) (lf 11342520455)) (node (lf 7852236851) (lf 8855301948771138011194) (lf 7852236851) (lf 7852236851)) (node (lf 6510288981) (lf 1062977066146562152) (lf 6510288981) (lf 6510288981)) (lf 1153055660596461752)) (node (node (lf 12282159239) (lf 1080987063388209219) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 116011228725310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746397716005191888) (lf 1062942977796046890) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178789)) (node (node (lf 352291) (lf 8264961087021922041886) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8707601867903835865096) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 8781713133058793504830) (lf 132506789388457) (lf 132506789388457)) (lf 3514795)) (node (node (lf 10994736873683535806474) (lf 927841584031383596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523156041) (lf 801730904363253796) (lf 44535523156041) (lf 44535523156041)) (lf 13577312605488510992464) (lf 878294296917508126))) (node (node (node (lf 10671480967) (lf 1080966176089964602) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 954868679756578880) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 792723698397610020) (lf 761931) (lf 761931)) (lf 14020074998952721350716)) (node (node (lf 7969822190145161576596) (lf 837753097467297816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956087) (lf 950352991003951142) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 7674728336952530599984) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 12282306727) (lf 8855337962174994251806) (lf 12282306727) (lf 12282306727)) (node (lf 15503843527) (lf 140746615652360) (lf 15503843527) (lf 15503843527)) (lf 16040943819) (lf 3457393)) (node (node (lf 16040468651) (lf 1080969471201902636) (lf 16040468651) (lf 16040468651)) (node (lf 16174948559) (lf 93469226270762) (lf 16174948559) (lf 16174948559)) (lf 9445818464107210014928) (lf 1008913529518686238)))) (node (node (node (node (lf 1597575) (lf 102258474057763) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 1080987063388209196) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117540287063797563540) (lf 1098976176351641650) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800631)) (node (node (lf 14027071625) (lf 927851487487967304) (lf 14027071625) (lf 14027071625)) (node (lf 31339772715033) (lf 9371900862525073948744) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 1098968476816998436) (lf 1663131) (lf 1663131)) (lf 17248952545)) (node (node (lf 10551960965571011592206) (lf 7822320290746845429784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325179) (lf 1004417078461595704) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 1044936275599523896) (lf 15906676933) (lf 15906676933)) (lf 3375433)) (node (node (lf 57727649128485) (lf 8264961092519480180776) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 1098966279941685268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13503584177088541573222) (lf 3539327))) (node (node (node (lf 13355835527) (lf 131952334995500) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 954863182198439990) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023641) (lf 134151156957244) (lf 2023641) (lf 2023641)) (lf 17248985321)) (node (node (lf 1237015) (lf 139651063988300) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 9372026969911710318676) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 7010591501604692099110) (lf 778271) (lf 778271)) (lf 3326217)) (node (node (lf 12953329823) (lf 837756396002181150) (lf 12953329823) (lf 12953329823)) (node (lf 1441187618913452080) (lf 828750301493657608) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1908841) (lf 140750642249788) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 97318121808009) (lf 954855485617045544) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 1153019371074240532) (lf 61028197523471) (lf 61028197523471)) (lf 9372026984762366017742) (lf 878307490654584856))) (node (node (node (lf 11342651529) (lf 1080963977066709046) (lf 11342651529) (lf 11342651529)) (node (lf 4094107685) (lf 8265042167208377647162) (lf 4094107685) (lf 4094107685)) (node (lf 6510288921) (lf 140753864228980) (lf 6510288921) (lf 6510288921)) (lf 8523833403)) (node (node (lf 31337759301653) (lf 1144046257687216240) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575931) (lf 17181597856) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397715736690848) (lf 828759092486406192) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162407)) (node (node (lf 1466531) (lf 7379535385880762466334) (lf 1466531) (lf 1466531)) (node (lf 55530505183301) (lf 765686707470549000) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145129) (lf 9003056057440805912656) (lf 16175145129) (lf 16175145129)) (lf 3342691)) (node (node (lf 33538393350187) (lf 1144014369366392876) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434569) (lf 882795697656070180) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107241) (lf 878301993499017246))) (node (node (node (lf 1695887) (lf 900825489529700416) (lf 1695887) (lf 1695887)) (node (lf 105015777091763) (lf 8265096213702441074752) (lf 105015777091763) (lf 105015777091763)) (node (lf 679963) (lf 8707655926492527198244) (lf 679963) (lf 679963)) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 927825091356885016) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 950360687853895722) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 8707908134668730171440) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 12282290311) (lf 1080950779504328734) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 8707800026287440527368) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3449251)) (node (node (lf 16040583345) (lf 954873077803057196) (lf 16040583345) (lf 16040583345)) (node (lf 16175079633) (lf 1062942981286101034) (lf 16175079633) (lf 16175079633)) (lf 9445818464106941382832) (lf 1144021518340046878)))) (node (node (node (node (lf 1409359877) (lf 105557411594275) (lf 1409359877) (lf 1409359877)) (node (lf 12953460905) (lf 7379535399074901999670) (lf 12953460905) (lf 12953460905)) (node (lf 974937) (lf 882806692772347960) (lf 974937) (lf 974937)) (lf 2023655)) (node (node (lf 10134659219) (lf 1080973869248479267) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 954876376337989708) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 7674728330355460833316) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 1080947480969445400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 129749620514876) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 1153049060304551992) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 31339370061833) (lf 8264979106917989695528) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 738671706776043540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735787) (lf 107214866432035))) (node (node (node (lf 1122313) (lf 837769597188259894) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 8855446061760190873654) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728663) (lf 1071961175657136190) (lf 1728663) (lf 1728663)) (lf 17248887001)) (node (node (lf 10268893331) (lf 1144027568137027662) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1004399483054063624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826975) (lf 140748628918310) (lf 1826975) (lf 1826975)) (lf 3408153)) (node (node (lf 15100813465) (lf 927828389891768350) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231119024) (lf 1062937482117349384) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282128667113555558440) (lf 1062977062656868412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835)) (node (node (lf 128104447385737) (lf 8855364989270316662824) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 855765297222090772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946225) (lf 954870333587488792))) (node (node (node (lf 900812294652502150) (lf 864793393975787578) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7852204069) (lf 8855446063959214129210) (lf 7852204069) (lf 7852204069)) (node (lf 1777877) (lf 8560036937906308562980) (lf 1777877) (lf 1777877)) (lf 16846315707)) (node (node (lf 10330573011789929414664) (lf 8264852997332330070040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532541) (lf 1004399484933111844) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 882802288551755824) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 11275640994) (lf 7379562407478526738462) (lf 11275640994) (lf 11275640994)) (node (lf 116561655931074) (lf 8707655911099364409352) (lf 116561655931074) (lf 116561655931074)) (lf 7449976939) (lf 3309929)) (node (node (lf 59927477723179) (lf 1008908577555300396) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192781) (lf 1098968479770247204) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074449) (lf 878307491057238046))) (node (node (node (lf 1319055) (lf 927847087293972544) (lf 1319055) (lf 1319055)) (node (lf 105015642841255) (lf 9372026958916594040896) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608356753915930) (lf 9002812838871671652388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358985967)) (node (node (lf 1302683) (lf 1143997876691894296) (lf 1302683) (lf 1302683)) (node (lf 106115691405471) (lf 1044951123436044330) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852597349) (lf 9002839868166017318962) (lf 7852597349) (lf 7852597349)) (lf 3506491)) (node (node (lf 1384489) (lf 9371954882630858309662) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 87970460172302) (lf 57729796874249) (lf 57729796874249)) (lf 7315497005) (lf 3391869)) (node (node (lf 16040419495) (lf 113254932774956) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 828759099197292592) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 864783498371137576)))) (node (node (node (node (lf 4630814725) (lf 109964249595948) (lf 4630814725) (lf 4630814725)) (node (lf 16174817457) (lf 8265006136212335362102) (lf 16174817457) (lf 16174817457)) (node (lf 778263) (lf 1098979474886524984) (lf 778263) (lf 778263)) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 113262784528460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 1080980466318344268) (lf 101717107875993) (lf 101717107875993)) (node (lf 761941) (lf 8707800041680603316260) (lf 761941) (lf 761941)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 9372026936926361485336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 17181597756) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 882809985133166652) (lf 7449927719) (lf 7449927719)) (lf 3408207)) (node (node (lf 97318121824421) (lf 8265006128515753967656) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 765693304540315668) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735759) (lf 878294296514854936))) (node (node (node (lf 79791760605869319544422404) (lf 900819985864507427) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825623061) (lf 864793388137316410) (lf 3825623061) (lf 3825623061)) (node (lf 1630359) (lf 1062957274937262148) (lf 1630359) (lf 1630359)) (lf 1153056760913526968)) (node (node (lf 10671546515) (lf 1144030864524427348) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 122607895838776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 8707655929791062081578) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)) (node (node (lf 12953329817) (lf 1144001175226777630) (lf 12953329817) (lf 12953329817)) (node (lf 1153027619828400288) (lf 7010501413119470108680) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638257865) (lf 140753326932028) (lf 15638257865) (lf 15638257865)) (lf 3408225)) (node (node (lf 8560118005452542083208) (lf 837769590141796396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297806) (lf 9002893894868871446548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695761) (lf 1080971123154092056))) (node (node (node (lf 43432789794823) (lf 927848738104918074) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852236821) (lf 7822320312737077985344) (lf 7852236821) (lf 7852236821)) (node (lf 15101272217) (lf 765702100633337892) (lf 15101272217) (lf 15101272217)) (lf 1711434936395595868)) (node (node (lf 101715094462613) (lf 7600815246673852039192) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244535) (lf 1044957720103157796) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876131) (lf 140749300006960) (lf 1876131) (lf 1876131)) (lf 3244337)) (node (node (lf 15302172834) (lf 900806791993557022) (lf 15302172834) (lf 15302172834)) (node (lf 5302198343) (lf 882780298319200264) (lf 5302198343) (lf 5302198343)) (lf 16846266603) (lf 3211631)) (node (node (lf 59927477723173) (lf 105558217064492) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595529) (lf 1062940782262845478) (lf 132505178595529) (lf 132505178595529)) (lf 141303419347153) (lf 927848736225869854))) (node (node (node (lf 14026924169) (lf 1008911880586788928) (lf 14026924169) (lf 14026924169)) (node (lf 9076626847213796245654) (lf 1080973869248512072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 8707691955289546227748) (lf 2056413) (lf 2056413)) (lf 9445881521099733975230)) (node (node (lf 12550660251) (lf 7379535382582227583000) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 1004403883784994864) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 1098976173398392882) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 57727112241189) (lf 864783491727196200) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 738678309751390228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 131957302051044) (lf 3506557)) (node (node (lf 16040386703) (lf 139646433067052) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 936845490254381104) (lf 64327135043605) (lf 64327135043605)) (lf 958565) (lf 927848736896958504))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519011135528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1008922871206674476) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 828760198708920370) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 1450145) (lf 1144021520621748288) (lf 1450145) (lf 1450145)) (node (lf 3825655833) (lf 9371873840927309676616) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 936838887815741476) (lf 2056403) (lf 2056403)) (lf 17249067233)) (node (node (lf 1810581) (lf 8855301930079440338968) (lf 1810581) (lf 1810581)) (node (lf 105015911309471) (lf 1062972119417978928) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 1153055656971763762) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 57727112241161) (lf 1008898681950535720) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 855771900063236116) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 3441023))) (node (node (node (lf 10134560903) (lf 116561319460908) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 127554087092284) (lf 1777875) (lf 1777875)) (lf 17249001705)) (node (node (lf 14295408787) (lf 123156241842252) (lf 14295408787) (lf 14295408787)) (node (lf 12416524441) (lf 8855392031758801862734) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 6789194543922755797030) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 10805829785) (lf 8264898036627138740254) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047702584) (lf 7674512142180183867400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 936856480001851452) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 128105521160359) (lf 8265042157312772997160) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504260) (lf 6789203541226405904404) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 140203773452495) (lf 837759151089598488))) (node (node (node (lf 13490004103) (lf 954870335600754742) (lf 13490004103) (lf 13490004103)) (node (lf 3422855189) (lf 9371810782835944980538) (lf 3422855189) (lf 3422855189)) (node (lf 5973385289) (lf 1071986464424575084) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 1080987068958376032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227823600260169882) (lf 122608298491966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 140748897353770) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195173)) (node (node (lf 1351843) (lf 8855256897381701435422) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1153011673687425032) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 1153052359242137662) (lf 15638241481) (lf 15638241481)) (lf 3539297)) (node (node (lf 15772115115) (lf 954863182198259756) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 828752502127525924) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510795824) (lf 89620801224734))) (node (node (node (lf 1171591) (lf 1080971125435793466) (lf 1171591) (lf 1171591)) (node (lf 93694038668630720082395158) (lf 1008911876090331200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 7010555471708161441828) (lf 1007709) (lf 1007709)) (lf 1711431637323710524)) (node (node (lf 7969822186296669536392) (lf 864774695634173976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 950356289807319082) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 8560172052492199690288) (lf 1925315) (lf 1925315)) (lf 3506485)) (node (node (lf 11342766215) (lf 9371846796239801221150) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 8560145008904202862600) (lf 13893165191) (lf 13893165191)) (lf 16040943787) (lf 3482023)) (node (node (lf 12819243175) (lf 1144019866924613676) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353737) (lf 882798996190953514) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464107210014896) (lf 1080953531370700830)))) (node (node (node (node (lf 1335443) (lf 102265520603180) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333661736) (lf 1144037459110920236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002018649834406036) (lf 140749435043890) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986798647)) (node (node (lf 14027202697) (lf 954873085252239432) (lf 14027202697) (lf 14027202697)) (node (lf 4362543145) (lf 8855446071655795523656) (lf 4362543145) (lf 4362543145)) (node (lf 2056347) (lf 140748494700580) (lf 2056347) (lf 2056347)) (lf 17248952513)) (node (node (lf 10551960982613777399830) (lf 8265042148516679974936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 1044957721445335096) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 1062950674377441336) (lf 15906676901) (lf 15906676901)) (lf 3408201)) (node (node (lf 31338833158153) (lf 8855256902879259574312) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 140748226986004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13503521126143666995278) (lf 107212987195422))) (node (node (node (lf 11208417415) (lf 131954482479148) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 1008906378532192310) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777815) (lf 17181179964) (lf 1777815) (lf 1777815)) (lf 17248985273)) (node (node (lf 2080579607) (lf 954876383787122766) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399019) (lf 9372026976508780085344) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843423) (lf 8560118003799113007142) (lf 1843423) (lf 1843423)) (lf 3162383)) (node (node (lf 15100813471) (lf 864777994169057310) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744825) (lf 87970057519112) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129453998121) (lf 1044949469739221052) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)) (node (node (lf 128104984289445) (lf 1080956277062467624) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 828743699323617300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 900827138058944536))) (node (node (node (lf 13490135177) (lf 1080971125167358006) (lf 13490135177) (lf 13490135177)) (node (lf 4094107669) (lf 9371846811632964010042) (lf 4094107669) (lf 4094107669)) (node (lf 5973286937) (lf 6494001601647080685604) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 31337759301641) (lf 1144046259834699888) (lf 31337759301641) (lf 31337759301641)) (node (lf 499771) (lf 950352990869733412) (lf 499771) (lf 499771)) (node (lf 843877) (lf 8560118009296671146032) (lf 843877) (lf 843877)) (lf 3211559)) (node (node (lf 1351717) (lf 8264979101420431556638) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 792708305234821128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 1153049061915164752) (lf 132506789159081) (lf 132506789159081)) (lf 3178857)) (node (node (lf 59926672416811) (lf 864793387331960876) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 936838893184614436) (lf 62128917192783) (lf 62128917192783)) (lf 141303419363565) (lf 837759151492251678))) (node (node (node (lf 10671480967) (lf 900827140743299136) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957927) (lf 8855392024062220468288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 1153018272636338212) (lf 1007691) (lf 1007691)) (lf 14093884496544365527102)) (node (node (lf 2080595987) (lf 954846689523761176) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672799) (lf 116009885728810) (lf 69823216672799) (lf 69823216672799)) (node (lf 1597603) (lf 1153051258790969392) (lf 1597603) (lf 1597603)) (lf 3506487)) (node (node (lf 15503646887) (lf 8855364983772758523934) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 9002947931467330224136) (lf 57729796874309) (lf 57729796874309)) (lf 7584194637) (lf 3187075)) (node (node (lf 16040468623) (lf 1008916274136809516) (lf 16040468623) (lf 16040468623)) (node (lf 1080987069898670280) (lf 1098971778305130538) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 9445818463007429755056) (lf 92369915838504)))) (node (node (node (node (lf 2483101701) (lf 105564055535660) (lf 2483101701) (lf 2483101701)) (node (lf 1450153) (lf 8855274924974350483510) (lf 1450153) (lf 1450153)) (node (lf 729111) (lf 936849888300892216) (lf 729111) (lf 729111)) (lf 2023607)) (node (node (lf 10403094675) (lf 1080973869248479299) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719529) (lf 1008919572671742028) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 8560172045895129923620) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 8855364980474223640600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 129756532932668) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 9003074058645175894072) (lf 7449944167) (lf 7449944167)) (lf 3457357)) (node (node (lf 57728186064937) (lf 9371783751342576058408) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 9002749779680795328532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175194347) (lf 139651063988259))) (node (node (node (lf 40133852209157) (lf 878304194132918326) (lf 40133852209157) (lf 40133852209157)) (node (lf 8929061901273685835922) (lf 9371954895824997842998) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 1098982773421408318) (lf 1827015) (lf 1827015)) (lf 17248886969)) (node (node (lf 10671562903) (lf 1008922875703066708) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550600218) (lf 1004403881100640264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8560226090190170095654) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 1581217) (lf 954849988058644510) (lf 1581217) (lf 1581217)) (node (lf 1153027620231119008) (lf 6125057697579801018376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960348811304) (lf 140753058463804) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490139)) (node (node (lf 6789194545579406164104) (lf 8855392010868080934952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858300615) (lf 1062930883168141332) (lf 114912858300615) (lf 114912858300615)) (lf 62129856913489) (lf 1008895936929988632))) (node (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 7852204053) (lf 9371954898024021098554) (lf 7852204053) (lf 7852204053)) (node (lf 14564368537) (lf 1153012775078117412) (lf 14564368537) (lf 14564368537)) (lf 16846250171)) (node (node (lf 10330573028832560988180) (lf 8855148807692109463576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 1004403882979688484) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 936845484885508144) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 125355601207458) (lf 8265006123018195828766) (lf 125355601207458) (lf 125355601207458)) (node (lf 125357748953282) (lf 1153018270757289992) (lf 125357748953282) (lf 125357748953282)) (lf 7315742763) (lf 3342697)) (node (node (lf 33538393350181) (lf 1080966172666970156) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 140748495519780) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363537) (lf 900809546275553310))) (node (node (node (lf 1450127) (lf 927848738507571264) (lf 1450127) (lf 1450127)) (node (lf 7010591510958326464662) (lf 927851479636213832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1153019372147982372) (lf 1827037) (lf 1827037)) (lf 141304358887615)) (node (node (lf 1269907) (lf 7379517368183718068248) (lf 1269907) (lf 1269907)) (node (lf 140200686117051) (lf 1062965521945559082) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258181) (lf 1153022671622438962) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 26940786663461) (lf 9372026940224896368670) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 1062937482520002574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 110016382146554406048989228) (lf 3416479)) (node (node (lf 16040583339) (lf 116553870311468) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 96767761154096) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138) (lf 878307491728326696)))) (node (node (node (node (lf 1006706695) (lf 10939367468) (lf 1006706695) (lf 1006706695)) (node (lf 1974449) (lf 8855301946572114755638) (lf 1974449) (lf 1974449)) (node (lf 974919) (lf 140749837697080) (lf 974919) (lf 974919)) (lf 17114783927)) (node (node (lf 1220629) (lf 116553870311459) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 1144030862041055308) (lf 12416639145) (lf 12416639145)) (node (lf 761933) (lf 8707908128071660404772) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 10805829785) (lf 756691601769955358) (lf 10805829785) (lf 10805829785)) (node (lf 35738356260913) (lf 17180647484) (lf 35738356260913) (lf 35738356260913)) (node (lf 7986798631) (lf 936853181466918972) (lf 7986798631) (lf 7986798631)) (lf 3457359)) (node (node (lf 101716168335525) (lf 8855301938875533361192) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 8707628896098669903892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114734831) (lf 89620398571544))) (node (node (node (lf 9740205152083657170950) (lf 900819985864613942) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7852204083) (lf 7600923351756606799930) (lf 7852204083) (lf 7852204083)) (node (lf 2023575) (lf 1062963872007028816) (lf 2023575) (lf 2023575)) (lf 1153056760913395896)) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 10738098236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348688) (lf 1153018273038991402) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)) (node (node (lf 15100813465) (lf 6863008537417445982238) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 7231862342004387381256) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 140753461166140) (lf 15638257833) (lf 15638257833)) (lf 3440993)) (node (node (lf 8560118009301034123400) (lf 864791188308672556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8781650092566125265038) (lf 1153055654958497812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695729) (lf 1144003925751349272))) (node (node (node (lf 1215988393071165446) (lf 954865386523361338) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7852040213) (lf 8265042170506912530496) (lf 7852040213) (lf 7852040213)) (node (lf 1777865) (lf 8707628904894762926116) (lf 1777865) (lf 1777865)) (lf 1711434936395595836)) (node (node (lf 101715094446217) (lf 8264898033328603856920) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244511) (lf 1062965521542905892) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 7674701315354766327856) (lf 1925351) (lf 1925351)) (lf 3309873)) (node (node (lf 10847144912192706764834) (lf 7600959365160463040542) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893181639) (lf 936823494652952584) (lf 13893181639) (lf 13893181639)) (lf 15906726091) (lf 3342703)) (node (node (lf 11879669927) (lf 927847081589604396) (lf 11879669927) (lf 11879669927)) (node (lf 14027448521) (lf 1071947981517602854) (lf 14027448521) (lf 14027448521)) (lf 141303419314385) (lf 954852741804097566))) (node (node (node (lf 14027071631) (lf 1008913531800387648) (lf 14027071631) (lf 14027071631)) (node (lf 9076653869361651826838) (lf 1144024264971223112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 9002839860469435924516) (lf 1810587) (lf 1810587)) (lf 9445881521099197104318)) (node (node (lf 1319067) (lf 8855274908481676066840) (lf 1319067) (lf 1319067)) (node (lf 12953575583) (lf 116010288382000) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 140749434224690) (lf 7315693605) (lf 7315693605)) (lf 3440961)) (node (node (lf 31339370061863) (lf 900812289283031080) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 792721505279934484) (lf 114912455614661) (lf 114912455614661)) (lf 16108069098) (lf 3539325)) (node (node (lf 855780697633505422) (lf 954876376337989676) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632900) (lf 1044931881311469616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958549) (lf 954870334661230632))))) (node (node (node (node (node (lf 1204359) (lf 100066497314860) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 1080980466318344236) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 97867272781874) (lf 134704470204565) (lf 134704470204565)) (lf 8523800691)) (node (node (lf 1712289) (lf 109964249628744) (lf 1712289) (lf 1712289)) (node (lf 35737953558569) (lf 8265096218100487585864) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1044925280483246116) (lf 1728667) (lf 1728667)) (lf 17249067201)) (node (node (lf 120957017735316) (lf 900803493458673688) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866551) (lf 140752455073840) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241445) (lf 855785088431390776) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 31339370061861) (lf 1080956277062205480) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 936836693356052500) (lf 128107668906181) (lf 128107668906181)) (lf 69826438324303) (lf 3473791))) (node (node (node (lf 11208302727) (lf 123156241842220) (lf 11208302727) (lf 11208302727)) (node (lf 3959873587) (lf 8855337975369133785142) (lf 3959873587) (lf 3959873587)) (node (lf 1827033) (lf 129753110380604) (lf 1827033) (lf 1827033)) (lf 17249001657)) (node (node (lf 14295441557) (lf 123158389325900) (lf 14295441557) (lf 14295441557)) (node (lf 864792845495894168) (lf 8855446074954330406990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 8560081975002093977638) (lf 778319) (lf 778319)) (lf 3227913)) (node (node (lf 106113677910169) (lf 8855193846986918133790) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047702576) (lf 765699906710355976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 1044942872669356092) (lf 16577781927) (lf 16577781927)) (lf 3473749)) (node (node (lf 128104447402121) (lf 8855337967672552390696) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 801722101559345172) (lf 61028331806735) (lf 61028331806735)) (lf 17114718439) (lf 878304192119652376))) (node (node (node (lf 92919001325703) (lf 1008906383028650038) (lf 92919001325703) (lf 92919001325703)) (node (lf 7852154917) (lf 7600959380553625829434) (lf 7852154917) (lf 7852154917)) (node (lf 5973385241) (lf 1099008062188847212) (lf 5973385241) (lf 5973385241)) (lf 1040507)) (node (node (lf 1253401) (lf 1144037461594194016) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 129756533358700) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005191840) (lf 8707718980185845383210) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309861)) (node (node (lf 1368227) (lf 9371765731446508404766) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 6494001586253917896712) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1153035866970128452) (lf 15638241449) (lf 15638241449)) (lf 3195235)) (node (node (lf 128655344099490) (lf 1008906378532012076) (lf 128655344099490) (lf 128655344099490)) (node (lf 62127843434573) (lf 90170691387428) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488242360368) (lf 107212987269150))) (node (node (node (lf 1302671) (lf 1144016570873266234) (lf 1302671) (lf 1302671)) (node (lf 93696104730989123407855654) (lf 1080969471202000960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 7674638258362913259556) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 7969822190145161576584) (lf 900803493190008856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576148511) (lf 1004399485335765034) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 8560226095687728234544) (lf 1925283) (lf 1925283)) (lf 3522869)) (node (node (lf 15503532199) (lf 954849988058906654) (lf 15503532199) (lf 15503532199)) (node (lf 15503777927) (lf 7674728314962298044424) (lf 15503777927) (lf 15503777927)) (lf 16846250155) (lf 3506545)) (node (node (lf 11879637135) (lf 109956263641132) (lf 11879637135) (lf 11879637135)) (node (lf 15101206729) (lf 936842191719497770) (lf 15101206729) (lf 15101206729)) (lf 8892402629997261095088) (lf 1080971123556745246)))) (node (node (node (node (lf 1597587) (lf 102259078152236) (lf 1597587) (lf 1597587)) (node (lf 1369155862660481064) (lf 1144046255204073516) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 9002984002601856041108) (lf 101165807665208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023667)) (node (node (lf 14027202721) (lf 1008916278633300040) (lf 14027202721) (lf 14027202721)) (node (lf 4362543129) (lf 9371954905720602493000) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 8560145024297365651492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17248821441)) (node (node (lf 10551960982613777399822) (lf 9371846792941266337816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1099000916973879352) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 1098979471933276216) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 57728185999397) (lf 7084387486198430908456) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 6567779561946705330196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13503584177088541573198) (lf 107213658325027))) (node (node (node (lf 13356032135) (lf 139648916504620) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 1080963973643862070) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728711) (lf 1044939577892864062) (lf 1728711) (lf 1728711)) (lf 16443580601)) (node (node (lf 3691192343) (lf 1008919579315667022) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 1004392885984198664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1153022670817132582) (lf 1827023) (lf 1827023)) (lf 3244303)) (node (node (lf 1319065) (lf 900806791724892190) (lf 1319065) (lf 1319065)) (node (lf 141300197695649) (lf 855771899257929736) (lf 141300197695649) (lf 141300197695649)) (node (lf 13282160193960349040680) (lf 1062963868517138492) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490135)) (node (node (lf 101716168319113) (lf 7822347321140702724136) (lf 101716168319113) (lf 101716168319113)) (node (lf 100948774286038799349235726) (lf 9002839851673342902292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946281) (lf 107212584878104))) (node (node (node (lf 13490266249) (lf 1144014371850010678) (lf 13490266249) (lf 13490266249)) (node (lf 7852236857) (lf 954865381221695546) (lf 7852236857) (lf 7852236857)) (node (lf 15101272277) (lf 6789149506826970382372) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 31337759285257) (lf 711652306961285144) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124077) (lf 1004396186398179364) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 1153022671488221232) (lf 876647) (lf 876647)) (lf 3227943)) (node (node (lf 3020234789) (lf 8855274911780210950174) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115941660810297348) (lf 7231916385199915925512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638012073) (lf 1153051260938453072) (lf 15638012073) (lf 15638012073)) (lf 3211625)) (node (node (lf 33538124898341) (lf 900822184887795756) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395977) (lf 1044925284241702948) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107217) (lf 878304192522305566))) (node (node (node (lf 13892837519) (lf 105564055633984) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091751) (lf 8855446067257749012544) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 6789203550022498926628) (lf 614427) (lf 614427)) (lf 14093884494345342271550)) (node (node (lf 2080595979) (lf 1008889885857513496) (lf 2080595979) (lf 2080595979)) (node (lf 106115691405495) (lf 122606955495466) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 1153055656837546032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 127005875298439) (lf 8855392005370522796062) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 1153035862943596552) (lf 44535120437257) (lf 44535120437257)) (lf 7584194605) (lf 3219847)) (node (node (lf 12819194023) (lf 1080973869248479276) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 140748898172970) (lf 696403) (lf 696403)) (lf 16846332147) (lf 107213658357800)))) (node (node (node (node (lf 4630585349) (lf 105557613084716) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 9371783759039157452854) (lf 16174686377) (lf 16174686377)) (node (lf 974931) (lf 1044936279357980728) (lf 974931) (lf 974931)) (lf 17114783987)) (node (node (lf 12013707411) (lf 1080973874818842696) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 1080977167783411788) (lf 106115288719513) (lf 106115288719513)) (node (lf 794717) (lf 8707745998485074772004) (lf 794717) (lf 794717)) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 8855392002071987912728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751548574) (lf 129757338239036) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274567) (lf 1153051259327840312) (lf 7047274567) (lf 7047274567)) (lf 3490125)) (node (node (lf 57727649128457) (lf 7379562412976084877352) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 1153011674492731412) (lf 5302231115) (lf 5302231115)) (lf 132507192058063) (lf 734173610880778264))) (node (node (node (lf 40134926082057) (lf 864791194952532022) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094107699) (lf 9372026953419035902006) (lf 4094107699) (lf 4094107699)) (node (lf 1826967) (lf 140750240350270) (lf 1826967) (lf 1826967)) (lf 17248755897)) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 950352989795991572) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 6789194546121779052586) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 1843361) (lf 1008893184392396830) (lf 1843361) (lf 1843361)) (node (lf 1153027620231053472) (lf 6493992579054663139336) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13282160193960214593576) (lf 1071986461069115452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 8855446054063609479208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297862) (lf 1098959680723976212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913457) (lf 1008913529116033048))) (node (node (node (lf 1171471) (lf 900827140340645946) (lf 1171471) (lf 1171471)) (node (lf 4093943829) (lf 900825483691229248) (lf 4093943829) (lf 4093943829)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 1144052310303654074)) (node (node (lf 10330573028832560988168) (lf 756688303235072024) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499757) (lf 116009483075620) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 1044931877553012784) (lf 1990885) (lf 1990885)) (lf 3178801)) (node (node (lf 125355601207458) (lf 8855301933377975222302) (lf 125355601207458) (lf 125355601207458)) (node (lf 125358554259650) (lf 7010591485112017682440) (lf 125358554259650) (lf 125358554259650)) (lf 7449960491) (lf 3309933)) (node (node (lf 59926672416805) (lf 1144016568389681196) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396716473473078771784) (lf 792724804620124198) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 141303419347177) (lf 900827138461597726))) (node (node (node (lf 1712271) (lf 954868685058244672) (lf 1712271) (lf 1712271)) (node (lf 9076653869361651925158) (lf 954873077803089992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 828752495416639524) (lf 1810643) (lf 1810643)) (lf 140204310388927)) (node (node (lf 1532059) (lf 8264961083723387158552) (lf 1532059) (lf 1532059)) (node (lf 12953575607) (lf 1098994318964588586) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 855781789896507442) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 31338833174565) (lf 819747494782402600) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 1062927584633257998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 131957302051044) (lf 3441021)) (node (node (lf 16040419471) (lf 123151745384492) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 855780696961564720) (lf 1728659) (lf 1728659)) (lf 2007157) (lf 900827139132686376)))) (node (node (node (node (lf 2617319431) (lf 13086851116) (lf 2617319431) (lf 2617319431)) (node (lf 12953460905) (lf 9371810780636921724982) (lf 12953460905) (lf 12953460905)) (node (lf 581655) (lf 104464342564924) (lf 581655) (lf 581655)) (lf 16577781943)) (node (node (lf 46730922074131) (lf 116559171977292) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639129) (lf 1080987063388209228) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 9003074047650059616292) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 1319071) (lf 6862945487022662680606) (lf 1319071) (lf 1319071)) (node (lf 35738356228145) (lf 17181696060) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 1062953972912341052) (lf 16040927463) (lf 16040927463)) (lf 3490127)) (node (node (lf 92919941079177) (lf 9371810772940340330536) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458500) (lf 792714902304587796) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16175194319) (lf 107212584615960))) (node (node (node (lf 9740205152083657170948) (lf 900827140072210486) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094058533) (lf 7822284280641524072506) (lf 4094058533) (lf 4094058533)) (node (lf 9076798002143725928598) (lf 1098992669026058320) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1108019664322756792)) (node (node (lf 10671546503) (lf 1080987063388209187) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 14161281084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 8707664936990316838954) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 565315) (lf 7674584199774221926408) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 140753863868476) (lf 16175145189) (lf 16175145189)) (lf 3473761)) (node (node (lf 8560118009301034107016) (lf 900819985864507436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092016033906830) (lf 765702107344224292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722499121) (lf 1144021517937393688))) (node (node (node (lf 1216014781350232070) (lf 1008908582051905594) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11363716799950966112292) (lf 8855337980866691924032) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14564270233) (lf 1153014974101405732) (lf 14564270233) (lf 14564270233)) (lf 1711434936395464764)) (node (node (lf 6789122479188201341064) (lf 8855193843688383250456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 1062972118612672548) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 8707718983484380266544) (lf 1990887) (lf 1990887)) (lf 3326257)) (node (node (lf 10847144904496058220550) (lf 7822320294045380313118) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 1044909887320457224) (lf 15503794375) (lf 15503794375)) (lf 15906726059) (lf 3375473)) (node (node (lf 12819243179) (lf 954868679756480556) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353743) (lf 792727003643379754) (lf 132506252353743) (lf 132506252353743)) (lf 141303419314353) (lf 954870333990141982))) (node (node (node (lf 1319049) (lf 1080969474624847936) (lf 1319049) (lf 1319049)) (node (lf 9076653868811560468630) (lf 7822347338732888768584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1153022670682914852) (lf 2056415) (lf 2056415)) (lf 9445881518900173848766)) (node (node (lf 1269909) (lf 7379562404179991855128) (lf 1269909) (lf 1269909)) (node (lf 17114341567) (lf 122607358148656) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 8707718984583891894322) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 26940786663433) (lf 92364077367336) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 801728704534691860) (lf 128106595147973) (lf 128106595147973)) (lf 15906717924) (lf 3359103)) (node (node (lf 1071961176731369638) (lf 1008919572671741996) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762089264516544363790356) (lf 1062946279820984368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662549) (lf 1008898686447255592))))) (node (node (node (node (node (lf 1335431) (lf 107214597963820) (lf 1335431) (lf 1335431)) (node (lf 62126769446957) (lf 1144030862041055276) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 1062947379332612146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800679)) (node (node (lf 1712305) (lf 927851485340483656) (lf 1712305) (lf 1712305)) (node (lf 35737953558553) (lf 8855392028460266979400) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 1062939679261163556) (lf 2056395) (lf 2056395)) (lf 141304358904001)) (node (node (lf 1302559) (lf 7600959361861928157208) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1004407182856798264) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 936849882932019256) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 26940786647049) (lf 1144006672784916520) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 1062937482922655764) (lf 128106595131529) (lf 128106595131529)) (lf 69826438291535) (lf 3506559))) (node (node (node (lf 13355786375) (lf 123158389325868) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 9371846809433940754486) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 130852622024764) (lf 1777863) (lf 1777863)) (lf 16577798329)) (node (node (lf 116558434312338) (lf 131954482479180) (lf 116558434312338) (lf 116558434312338)) (node (lf 1531963) (lf 8855446078252865290324) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 1153018272770555942) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 123705863954585) (lf 819741997224263710) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047669808) (lf 792721504474628104) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15503777959) (lf 1062957271447273532) (lf 15503777959) (lf 15503777959)) (lf 3490133)) (node (node (lf 101716705222821) (lf 9371846801737359360040) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028197556239) (lf 9002812830075578630164) (lf 61028197556239) (lf 61028197556239)) (lf 17114718415) (lf 864780748853870616))) (node (node (node (lf 110511187370119) (lf 1008913531129298998) (lf 110511187370119) (lf 110511187370119)) (node (lf 7852154901) (lf 7822320309438543102010) (lf 7852154901) (lf 7852154901)) (node (lf 6510288969) (lf 140753327358060) (lf 6510288969) (lf 6510288969)) (lf 1007675)) (node (node (lf 13745439023113) (lf 1144037463741677664) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026797) (lf 134155385176180) (lf 35738222026797) (lf 35738222026797)) (node (lf 9445746397716005126304) (lf 1153051258388316202) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326245)) (node (node (lf 1400995) (lf 7084387480700872769566) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 8560036922513145774088) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145161) (lf 1153051260133146692) (lf 16175145161) (lf 16175145161)) (lf 3309923)) (node (node (lf 26941055131685) (lf 1080963973643681836) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 855774099891798052) (lf 53331750412361) (lf 53331750412361)) (lf 13577312604388730732592) (lf 819744752982736926))) (node (node (node (lf 13892837519) (lf 1144021520219095098) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 8855365002464456196160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 8560081973902582349860) (lf 680011) (lf 680011)) (lf 14093884496544902529118)) (node (node (lf 7969822190145161560200) (lf 83567984345112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823216705591) (lf 950357389318963242) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 8707800048277673082928) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 100616656707719) (lf 1008893184392658974) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 8560226073697495678984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 3252619)) (node (node (lf 16040468647) (lf 927851479636181036) (lf 16040468647) (lf 16040468647)) (node (lf 16174948553) (lf 1044928582776586282) (lf 16174948553) (lf 16174948553)) (lf 9445818464107209818288) (lf 1144003926154002462)))) (node (node (node (node (lf 106663500726406) (lf 107214866432044) (lf 106663500726406) (lf 106663500726406)) (node (lf 1369155863667154984) (lf 7084387493895012302902) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 729159) (lf 855785095008075832) (lf 729159) (lf 729159)) (lf 2089207)) (node (node (lf 936845490254889096) (lf 1008916280780783688) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 3825541145) (lf 9372026963314640552008) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 8707718976887310499876) (lf 1810525) (lf 1810525)) (lf 1157564758318907584)) (node (node (lf 10551960982613777367054) (lf 954846689524023320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 122609505796156) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 140749836877880) (lf 16443547813) (lf 16443547813)) (lf 3375437)) (node (node (lf 57727112224777) (lf 7379535391378320605224) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 6789140490831622602772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503584177088541540430) (lf 107214597963811))) (node (node (node (lf 7305658333200028598407) (lf 139651063988268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 8855392018564662329398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023635) (lf 1062953976402378814) (lf 2023635) (lf 2023635)) (lf 16443449529)) (node (node (lf 3691241495) (lf 1080977173353726030) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 950352988990685192) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 1062940778772791334) (lf 2089183) (lf 2089183)) (lf 3375385)) (node (node (lf 12953329817) (lf 86866519228446) (lf 12953329817) (lf 12953329817)) (node (lf 869299194036617376) (lf 936836692550746120) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108807456308923179341512744) (lf 140751447654460) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359067)) (node (node (lf 128105521160357) (lf 8265069178910537269288) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465358) (lf 1153022669609173012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946257) (lf 927848735823216664))) (node (node (node (lf 110512261243017) (lf 1144021519950659638) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825508373) (lf 1008908577555447866) (lf 3825508373) (lf 3825508373)) (node (lf 14564368585) (lf 7674593222366639472676) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 10330428896601853558792) (lf 7379409281792660979736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575917) (lf 950356289404665892) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 855780690384879664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 9371783745845017919518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 8560081958509419560968) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 1153055660864077932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3228009)) (node (node (lf 59926403964965) (lf 954865381221548076) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 1062939682751217700) (lf 62127843418185) (lf 62127843418185)) (lf 141303419363561) (lf 864780749256523806))) (node (node (node (lf 1171593) (lf 107215269232704) (lf 1171593) (lf 1171593)) (node (lf 101717107859607) (lf 9371954901322555981888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007643) (lf 801730897652367396) (lf 1007643) (lf 1007643)) (lf 115457101795695841518534718)) (node (node (lf 3959676955) (lf 1080947480969183256) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 950367284923760682) (lf 12953575611) (lf 12953575611)) (node (lf 7315726437) (lf 828760191998033970) (lf 7315726437) (lf 7315726437)) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 8855446048566051340318) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 792721504877281294) (lf 57729259970569) (lf 57729259970569)) (lf 62129722466349) (lf 3375485)) (node (node (lf 11476983951) (lf 1144024264971190316) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 801737501433020464) (lf 1745107) (lf 1745107)) (lf 16443662515) (lf 878304193193394216)))) (node (node (node (node (lf 2483200005) (lf 107215269134380) (lf 2483200005) (lf 2483200005)) (node (lf 1581233) (lf 7379562420672666271798) (lf 1581233) (lf 1581233)) (node (lf 679959) (lf 1062950677867495480) (lf 679959) (lf 679959)) (lf 16577880247)) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1008922871206674508) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 8560226089090658467876) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 8855446045267516456984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 17180549180) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1153055657374416952) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 57728185999369) (lf 7822284270745919422504) (lf 57728185999369) (lf 57728185999369)) (node (lf 128656686538946) (lf 6494019607249497178132) (lf 128656686538946) (lf 128656686538946)) (lf 16175194343) (lf 878288798956634136))) (node (node (node (lf 9740205152082650513412) (lf 878307492667850806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825623077) (lf 7379562422871689527354) (lf 3825623077) (lf 3825623077)) (node (lf 2023623) (lf 936856485370658884) (lf 2023623) (lf 2023623)) (lf 1153056760913527000)) (node (node (lf 12282175639) (lf 1080980471888609364) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 1099000914557960212) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 792726996932493354) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 15101075617) (lf 1080950779504066590) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933327044768) (lf 738665109706276872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175145191) (lf 1099008059235991612) (lf 16175145191) (lf 16175145191)) (lf 3375457)) (node (node (lf 8560081976655523119240) (lf 9371954888128416448552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8191291231262545068174) (lf 140747420958740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856716849) (lf 1080953530968047640))) (node (node (node (lf 43432789794827) (lf 107214866579514) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852236837) (lf 7600959383852160712768) (lf 7852236837) (lf 7852236837)) (node (lf 1843417) (lf 6789167521225479897124) (lf 1843417) (lf 1843417)) (lf 7852630077)) (node (node (lf 10330573028832560971784) (lf 7379454317788934766616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 122606552842276) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1062946276330930224) (lf 1876163) (lf 1876163)) (lf 3211569)) (node (node (lf 125355601207458) (lf 9371810767442782191646) (lf 125355601207458) (lf 125355601207458)) (node (lf 1630279) (lf 1153022668803866632) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3162479)) (node (node (lf 59927477755949) (lf 900825483422728236) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085573321) (lf 91270203015206) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856721) (lf 107212987531294))) (node (node (node (lf 11879440521) (lf 954870336271843392) (lf 11879440521) (lf 11879440521)) (node (lf 9076653869361651925142) (lf 1008916274136842312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 8560118002699601379364) (lf 1810635) (lf 1810635)) (lf 9445881521099734106334)) (node (node (lf 10671579283) (lf 8855256894083166552088) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 140751649718314) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 1062947375842558002) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 22542605918217) (lf 837761893560320040) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 140747018305550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 131957302051044) (lf 3473789)) (node (node (lf 16040583335) (lf 131948912148524) (lf 16040583335) (lf 16040583335)) (node (lf 1744981) (lf 882802294725836848) (lf 1744981) (lf 1744981)) (lf 958579) (lf 107213658619944)))) (node (node (node (node (lf 2617368583) (lf 113262784528428) (lf 2617368583) (lf 2617368583)) (node (lf 16174686377) (lf 7600959378354602573878) (lf 16174686377) (lf 16174686377)) (node (lf 974871) (lf 107762877497404) (lf 974871) (lf 974871)) (lf 17249001717)) (node (node (lf 5704458261) (lf 116553870311491) (lf 5704458261) (lf 5704458261)) (node (lf 12953526441) (lf 1144037459110920268) (lf 12953526441) (lf 12953526441)) (node (lf 1843421) (lf 1153051257985663012) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 12953329823) (lf 7379454321087469649950) (lf 12953329823) (lf 12953329823)) (node (lf 35738222010417) (lf 140753326932051) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257863) (lf 1098982770468175932) (lf 15638257863) (lf 15638257863)) (lf 3342673)) (node (node (lf 128104447402149) (lf 900812289551695912) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124497688531386436) (lf 8707655917696434176020) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 140203773485263) (lf 819744752580083736))) (node (node (node (lf 10268778631) (lf 107214598144054) (lf 10268778631) (lf 10268778631)) (node (lf 4094058517) (lf 8265006138411358617658) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 140751448309840) (lf 1777753) (lf 1777753)) (lf 1153056760108089528)) (node (node (lf 12282224791) (lf 1080987066810892384) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998013082) (lf 14966587452) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345375905) (lf 828755793951522858) (lf 141302345375905) (lf 141302345375905)) (lf 3522847)) (node (node (lf 319523) (lf 7379517371482252951582) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8560027915313891016712) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 8781587032269226901566) (lf 132506789388489) (lf 132506789388489)) (lf 3490145)) (node (node (lf 1400875) (lf 100060658843692) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 792723705108496420) (lf 1712209) (lf 1712209)) (lf 62129454063665) (lf 756694358199435294))) (node (node (node (lf 1216014782356905990) (lf 1008913531397734458) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716799950966112276) (lf 9371846814931498893376) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777817) (lf 6789194542823244169252) (lf 1777817) (lf 1777817)) (lf 1711434935858593852)) (node (node (lf 7969714099905612644488) (lf 819738698689380376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 140752454975524) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 1153025970023153712) (lf 1892547) (lf 1892547)) (lf 3375413)) (node (node (lf 88859811120682653817520134) (lf 8265042151815214858270) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 1062924286098374664) (lf 13490512007) (lf 13490512007)) (lf 16846282987) (lf 3408241)) (node (node (lf 11879669903) (lf 1008911876090232876) (lf 11879669903) (lf 11879669903)) (node (lf 15101206735) (lf 828755800662409258) (lf 15101206735) (lf 15101206735)) (lf 141303419117745) (lf 1008895937332641822))) (node (node (node (lf 1450121) (lf 1080971125838446656) (lf 1450121) (lf 1450121)) (node (lf 1515577) (lf 8265069196502723313736) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 855774093315112996) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 1319061) (lf 7600923333064909127704) (lf 1319061) (lf 1319061)) (node (lf 140200686117023) (lf 1044957720908464176) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 1153025970157371442) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 57727649128487) (lf 927833887449907240) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 828750302298963988) (lf 110514274869385) (lf 110514274869385)) (lf 16108069092) (lf 3383707)) (node (node (lf 1071953479747289230) (lf 1080977167783411756) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726248130400632852) (lf 1071953479075741744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p25297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x389405282a101e6038405a800e9b0b02f46c24ddf8262127c08240e79c6a23546ef897901ce246c70b89810bea0b447048983026237fa358c28d0d6138d66ef8979051a385c4c08ddf12f2039c48d82e3094e17d43584dd9888a0fb46ec4e339aba38c61918e2f8e7e38b63a086fc9be30b446dd46b187da1114055809f01a61abc358877f0ee61adc390810b08ca0ffa6efcdf1025e235470b8981026e260c2fa8dde9c57116c2a3863e9be3385c4c08499026e260c22080e712360fb42fa8e2b04fe0a8446a80ab1be104de2558457026d38ae70b8981093217d4715868b1aba261439c86450ee61dc471086589c570bbc1994e238c8a357470e8e1f8e6e1a363bf877c81cf039c346812113051a360738e17130217d43464dad894e182417086688d1b1244346811b11a91a3604f8de081cf385c4c084990bea387c2588db911aa359405f89751c4625e430480b901f204543228e17130201b44bf80e7066a36b40ef82b881cf129c346868b130626146ae85830e7e039c3334e298e6e3572711c28705c230d43158c0e9c3f0c0c178897512f20b447014e17894203d42fe87eb1c2e387c711891b09620bc408a8d65017202fc11782b903be389e19a862b065d388e70f8e231c4b02940824e239c3e385c6f58983092a191425385f511aa112425c87370e721dfc3b9877d0ee2387432c897505da0a5c199868b130a38862b5897c9c3f04cc70b4e1d894e182417586689c37070c2764e19892a19743b887730e7212e4224812f11a9385e6f58983092a17fc2fe845107de129c2fa87eb0fda25e41688dbb1c0638243b8897512361dcc30984b1060602fc39c843d0972111c4bd835d072613b42468567057d385618180bf1ac9375e1718dd69bd712ac2288e1512f204de09b8dea9c2b12ac22885f505a2385426281050c56029446a828d181938561688645094e04c409088d512360a3405582e306461bdc37c877f0ee61adc3b8810b1c27119432e4e11889212e2707c6691c1b1df43bf86f70645382e24d897c9c130b8c2548e07892a36ec6ee877108221dcc39c84b89c0b03bc32384a9015e089417282b10dde1dcc35c810a9c0718241708ddc9c0302840074dff893212ac24f84570986131434189871bfe0b5c17082e312ea246c05f8d5a9bff1a0c4c38dbb0ef21d0439387710ee61e0425383ed1bba1b24208897f07f60f5c4bd8dfd868e25f26fdc4ab1bf3127c2624df786b60e426fac71d0cb937ce3b987709be3027c6ec4ddf888a0fb42488dde9bdf12a416d80ef0215377e04f8dde9bdb089412f4deb893e1a342624de98e4e1d043bc865c9bcf0de4390870b8ee61c2a6f2c65d1bc71c746ae4dd188be0a846e847238ed21c8a6f0c3ed0882377e1ff85351ab9377625386451b7619a46edc7710ee61e026ecc3ff01a61c843b986b09baf129c3228dbb0ee21dcc35c87811bab042c20f86689ba70c2433c42f38c9e183c257868505e619e26e8c1251b9f02cc070471d8e3a1dc22c8c60f095e14dc276864d0b2219da6e6c0b701c1372e1f785ff0abe13b26e3c4950bea0b7c6e38dc985020c8a6e3c4a90dee1be43bf87730d6e1dc46af846f0cb937163a086bc9b870c8c6e0c6b71b7f1dfc37b4dbd816e186c13b4dbb8c8a19726dcc0b31ac915fe255857e9b6f114431d414f8032053a6dac44f09421022364c6890d0626144c385830c8a19aa293c0370d921dac35045258a4e149421e4db38c9e36c630d867896d305142938b689b5f15740e246cd82921b322aac55500a607026cec61308b6153431e4b2382b236745914dad829217bc11747058e6a1c126c6c35f001d2dae227843c96d300b40b746418bde08b231cc639085219023a7c6d90d6b1d9c3a746938d26000a34fc0d50d3e1ad21aac33f06a9054e0a181528e93050c6c646cd812a365a34dc76b0d91055e0a1850f02ad1a5e34b86cc8caf133c34d874882b3050c0ac850b0a1e2da45b5865716b536ae2ba86d58ab2156c246461d8d921dac36a416d89da003c0b684ed001e1874369c0c104f51a4636986910daa08326d4c0f50579369e2878da5828605626d1c33f0a220d4a0adc13f02b536860a1850502a5367e3b586d29b3b03fc5974d9b889e3666250840a9b2f17bc1184d95834e364e0a1815082ab050c28881549b23159c0e24d8f8aba15f26c6c22d09aa05622bfc49d089a130a2bdc57b09a615fa6c5c77f0d6d2c8e59e8b5b04aa2c8a6c4c14901e603d41184d87803a145c0ae459589da16542bc4455895611541f284c29b0b01846bf4d8382fe05cc59f4d818956115c34484c49aff03c40884d73895a35ca6bec55f0b510e4e329865109d903de07b800e871b0e4c213838c9af70cfc202850d06a935e60a1851102b1157e2b0855f091935de079800e9aeb117407245358e7214ce3b98720899714d426585328e3b1dcc39c439d872a0e7234ec5830f0e0eac34e871c8833107c20c86689ae70d6c1dd4d718c9e19ea6b7c1f5057d35b632785f1046135ae35b877f0d5d35a614e845f01c9359e33482bb8d7a039e3a0878681bb039c21580dc85730aec24582b881ef02e407b81189acb03e40894d63844a0b1412f4d618236356a6afc2df1ab135762518441092212e26adc0f102253566057810a9aaf112425a4d5589ca134c0ac4d53812a08ba6a8c13d029d) (q (ReplayFast.packedGroup 6 0x1dc37b86fd0efe1d043be873f1b5a118c7104df9896239646fc89829cb303c44bc827f03d6261c72c88d51cae0c1c4bb86491cb60c344ba4e5b889207ac4c38077015a36b43be877f0d5e1cdc0698e210136123c0824e578962395c6ad4e5992f207ac4c384b104fe129c059829d1ac225d416b86091cb225dc32482c51c1d396625880b3060e358272bcc35017e0b844ba4e55896236e61838db89ca317ec4c041eb83d625f2727c4af05fe356a6ebc3d1079a26142a3897a880f375c35b41eb83d625e409b898309261a1430784af00ee1fac3f682fd080e19e433e897b0b4a116c72485430c6d3926326864b09d939161f9864b0be5101e0f589790d0a183c257807705fa19e433e8479090616042cd85a7130a25fc2b583cf094a0e541ac83ab0e2e1dfc387839b068a0d1c4c08451080d351e35e8e2d064916c6257864f061619fa0f5cd470d06260c340898503d60f444be41eb8c1e16c409688d51a8e1a0c4c1811d123602ac03b84951c421cdc3bf86b71bde25dc3278681130a0c24257867f0e721dcc388897d03d615ac616c395074117161f7840a8b63351c34189830d02183c2e28c2d0b6138862518d5d0972260421f844907de12847274c2d985a0b247224c2d9c8a0b5c4c28647061e25d4562877f0d6e39245fac0af1bdd2b1624a84a30dee1cdc3b78325097616f432f45b1930a12bc33f86430c9e19344bb82c91ca212542518c310b620c9437c86fd0ee61d043b8873f0cbe16bc25d45b18b6216d46178c2d09fe15da2e2c2d10b8919ce607831f17e917166a386831306128c24a8681130a19cc2d3897f079612ec39f87410eca1ce43b987710e6e1dfc38b8ac50b02183c03b85c51caa0c74710863d185a116c2dd897b0cbe0d6423583aa9c4326142948e210b8139564c28e211ca917166a386831306128c24a84bb0e7e1d043b286fd0d022614307807706521714294863d08be0a3446a4e558af6305a728c2db05b2246c4ba8e43817e38fa562cd470d06260c2518495095e19cc72188d5089212e439d87690d661ce43b987710e6e1dfc38b863504fe1604340898500ee0b442d3897f079615ec56284a1130225f42fd856b0cc52b167108ac50cbe311423585fb0756260420e840b0136034a723c3ef080d390e14e897505a2390c6dc891b05be3072721c2d112ee0b6460e4d478c1e12bc03b8e430c7609fc72386790cee39446a38983130a125425182d70612169c4bb897f05920f2c1918e2f0975394e3a0873e9a8f390c09a8d469ca3183c2578e191c8f12bc72184791c9a260c24a84a30c9e25dc164848300ee183c31d827f1c8e25d416c83230dfa1d0439f84b91aba11244c08e4f91aa02942054e4d826a1312723c0770c1e18dc3f587ed1a7a0c3c2fd8e471301392e04a822a9c8f0fbc25786790cfa11e4326864b0a3a101c28184ec9ad735ac0694e4388be2354307842b08a2260422b89831aba1cdc3bf86b71c86391c724c3131235391e0558def1c8b0c244bb4e43895e19e432789771c7e246c720c0ab1bdd38fe08e8d5a9a8f183c03b8637095e131426483e508f212741f4897b12fa15ec33b8981130a15ac1a3851d0a9e140c6a34e3d85a20ca271dc4af0626166c33e45918a7a164271cc4130971039e111829d061e36f203bc0e711aa04b403b4e37844a33ea6e3c5fd0bfe34262d085a509d9039e0738983026a01da073c4950892128c25c87390e7e1dcc3a087710dfa38dc0734333813e0ffa073c5f501ce261c19989791b8e12bc30789851c6a25dc18486790c5618a414682d10cc60ca42dd8d089c6f0ccc4bc80e7130e183c25785f50d02371c70cc59b0ced371e321864f0cba19061648976866704cc03b41eb8b4e25fa03bc0e7130e12bc03b898308ae1a0c6fc407781ce261c30784af0bea128c32082d700ee246c0f5897905b60b7c4bb89750c9e36cc33f86810b4e26144bf8495079612ec39c87730ee20b44710866283d701dc48d864105ae039c4c3868505e60ccc4bb829705ca25d203bc64105ae039c4c3860f095e01dc4bc86850cf219f419a848b03d6045203bc64105a230ac16b80e7130e12bc3158c0d05020a3418e897511aa2fcc05f8d6900ee045a320c0e7130e371c48d8e1912f219041688c1c8c831fac188830b12ea25dc11282c50c8138d632382c90cb9386607389870c1e12bc3f5868505e60bfc4bb8679066617b414b8975045a0b2c1128cf49b8f039c4c38dc712f20bcc4bb87eb0596307417c8975044a19063208c049b8f0b4470c864712ee039c4c38c1d1b8e0c144ba4e1981ce261c2fa82d1092a19746158c1d0ee218a434086730ee6308c4c28c270df216d41924e1788be03826f2c2d11bc937fe14182669bd7129c6ff4dd78efe1cda6eac4a71ba90bde25882f7017e044a073c0e712ee375c4c084990bea19246f58e0b859619726ffc4b90e6e1dfc6eac6b70efa37526f5c5f501ce25dc6eb89811bd625e409b8de31305373622f8dcc9bd7126425382dd059236ec6ee8771083e10443b986b90e7237ac25c8def1306048448d4deb893236ec3b887730e7237fc6ae89829baf039c4bb85f509420b2c70b897905ba381c4c18deb01d203c448d8e0b1bad381e2538e069c2f039c4bb82cb0942114432484a70bea1fac3f681371306125470c865d0ee21dcc39c8e1111aa) (ReplayFast.packedGroup 6 0x361403c8e0101bd25ee1f78d9a8ddf1dcc377497987da0d1c1fd46e78efe1b9a4bbc4a11c4925d62d086148e531dfc39484208c2b185430c84ec92370fbc6cc48d588de38723f5c7690e7612e238dc23d17851bfe38086fe8d931cfc16486c88d7b1e1434ec7630e35131e25482eb1c7110963348e1f097107ae1f484c680ef019408a40218042260c09a8021130604dc4bc81eb130e01dc48d82e308ae37e4212407780ee25d40108983096b12ac090897e80ef00844c1813712f201dc48d86bd03d6261c0108983026e25e421282e1093e115c255869c80ef07ac4c38021130604dc4bc82e1084a127c22b84ab02421a72010c021026601da0a8c09f01a101de01081eb130e01dc24a8e210e6e1dfc3be8645096a246c70e89750fd625dc0a882170d611fb612980d08fd70ba40778dd48d630bb419744b580ee109401084951c421cdc3bf877d03d6261c322868b130a047c730897505ef03c417b4407888e0f4c25a402183d6261c25389790042117c22888d5130225ec48d82e30bf61ac2010c40712ea184c4bc84b3084a05440f5898700ee1fac3f6863d12f6246c171802111aa11243478645092a14f429b8deb01d203bc4bb897d872625f26b2c28d064530d61f9848c92fb0c0415e82bf0452386a010c12d004125ee08e8020880f38b44bc402192f207ac4c3802112360b8c2038975186a2354055897b08a226046ae87370efe1adc6f78977060201dc2fd8c3292f7008448d8c3511aa02ac224842512f207ac4c382e3080e25d430984b302a2129c03b863d0d1e191424a85db0a8e1774710897b0e6e1cec3bf87690d6e1df4386810f0cd2015420d8529011e00c44be8dd706ed30d6010891b12f207ac4c382e3080e25d40a88dcd013602944c08ac9892217ec6f04021896200844bfc0bf061a356a010c0f112f205440f5898712ea0b8401088d5050e396c60786491591008625881510fd61fb422f80b301c203946bf80a10042003a212c4250266054403b8c4912fe25d4309863b08a239424bfc97f1236109409b898303d639bc4c3497f884a054407882f712ea25fc46a8283183525fe21280f105ee25d40a880770fd6117c059863b01c2359430680a512ee354c4c082250bf6340a212c15100ee25e421289830956115c24f863b098a184c7328974884b25e403b81510c7214a40f58987094e30d43228e2d092a25d471086130e6e1cec31d877f0ed21094213843f08be114422d86b70efa1c3446a898112f6047448d82e3015619a4335810f083625fc4c283d31bf925fe02a85811cae25fc1d28dfd9bfa0dca72bc3e1077530d603b815103d6261c60d8e7711aa0a1c4ba86130c7611444c08d5d0e6e1dfc35b8e5712360b8c0558def186a0c044bb4e5783d6261c0a88c1b1cee23541438975061a395a73bc15100ee117c31d8613050225d273ac6130c7539ce3228e1c9cc312c425386090cd2199c16b82e70b0625dc4bf80f900da045261bc347186d35962588d649c7319147308d589acb0bc46b24e118dee1bf43bf87410d6e1cfc71c810a8d7f3844055874302161c0435f4e71981a30a41288bc495930c1c4bb415183d6261c253807702a20a5c4ba8609026e260c564832d0d160cac4c28645092a388439b877f0efa3874333891b0b0612c4078811500da25fa564c151026e260c14b897503d6261c564811f123639be17584069593054415088d5026e260c224829712ea02b413f807718922b2424a85fb1c42260439d84510942102c3b4809b0d66034a736c25718e51ba63b486e89cd7034c731c73b1cbf1da435946bd83d6261c1718e63080f07ac4c384a700ee101c70e877d0f0e1dfc3a087370d7a38842328d5882a325e40f589871cbe246c171815104fe129c03b8e6512ea0a7446a80ab0c8a0b4419186f70df21bec37e877f0ee61da43a0877d1baa1dc4359873f0cd2119432e84111c4217ec06989831302026c734c457093e1712733c77f1ba939967168e63826a260a5fac64917ea398615d8e1c9cbf05444bc827f0242260c7168975017e07ac4c380f1096201dc3f587ed0c8a12541688e210e721cfc3b987410ee21bf432e83230bf60b5c4c0811907de1144250840b00d63966051800e9c5b07ac4c380770c8a12546d68e1f1c41370e6e1810a8d9338b419146418ee61dc432f415192f207ac4c3864112360b8c0a886350d92260c6fcc4ab093e1a7634e84c28d9307ac4c382e304fe129c36488d50156112472e8d618dee1bf43bf87410d6e1cfc08584650971101e0f58987094e01dc23784631ab2101c71046c983d6261c171827f053a39644ba415192f2190448d81eb130e0b8c61a86c900ee31243f58269181609140a846c9854a25e403b8c4903d6261c13f87eb053a25d436486451c191b2612b815182a22f4a320c97903d6261c25886411bf235844c1849f09861b246ad80bf12ea0b8434e46c985ae1a761df8689130a07ac4c384a707be11544bf897b12fa1b241ac83950d391906258827f03d6261c253842b087e114422b8d5b1302260c16b849109721cfc3a086fd060e19041914e0d85c238346d64dbf9b7e1df26b0c4b112f2358472f8d5b017e0a9272fc27f00ee0b5c1838977058a0c8c37e87410e7e3884249897c9ac325e4258827f01660a746b0897505ae396672c8e5d85a20c8a72cc1eb130e))) (q (ReplayFast.packedGroup 6 0xa746e64d5b8292392a2aac1410aa9354e14d8d9c9a2b12c46c24d11896235fa59ec1491b2d1fae2578d708ee305246b645f387e617ca04cc3f5013105be0a2816e898b12ac26244c38956130a260c4ab098110261f78408881b0fbc206439786860e5a1a8c33f06a10d4e19f8352876f12b41db44c9895613221b3c34106cd07160a381c4877312b41dc43b5895a0ed21ddc4ad07750ef625683bc8cff12bc33f4677895e19da33dc4af0cf505660ac8b3c846305241184233829208ca117c149045d08ae0a4822a845b0524116473f8292354a390c0b71ad1045e25881168e1b12c46ad411189620442089c4b10225045625881148cf312bc33c467d895e19f235bc3030d6d0bde08f82f68d67051c6d744b9828e364220ec12d06ff003c70080b101bd09d66dc89e080ef09d403b41eb893e12ac09a81ea84eb127c255845704ea1a24726427591c600844f08457093e12ac09a8e4d1d2a129c25584c3077e11541ef89d913ae276c22580350a563a6203bc37f00ee238a08cc4b1023101de4ef84490946008403b89d7006a09d44f0828f0e1a107435987690e76125425c470d8892128c34089e3092a0ddc3f5441d9836035408e80ab1255102e25880bf061a38fa1bbc4490152107c055842512560b5c199c4b11c7d09d601a844909460f4c29584bd0e761da438686b306ee107414780d480ef0084409845b0e7e151c1f380770c7e10dc309861107220e244dd804302aa0a240b78c7d1a2205e4656407787ce151c22d89df0892128c0108813102e1a044f184950c8a12e439c873b0ee61da43b886b300ee27741f784a1051e3af420585f50bfa196432e85690596272c07a810500fa020c1c885e508660d746e5407793be008414783ed0892128c24a84b90e721dcc39b877f0c8a116c13a892b01e2047403b89bb0c263a74199427587da112425184b90e721dcc39087370efe116c05582751d5626ec0188613071a18f41a285f507f51cfe010873f051e27844ec857b0ad6345274bce9701a536d60558ea88e7f27844ef80210e7e2774147868f0efa1124251849509721ce439d87730ed21c44359849509420fbc22d844901aa3af4018840b1b6a18a4758473f80421cfc49589e1023a1a3c72189bb05122764752c57b0ad6305a13ac60905d609d239fc9e113be36e405580210e7e0a3c755473f9aba1cec3b486b313c2112475c80211aba1cfc3a087651d4a065c0c885c70ad6276275cc021015626ec1448ea9813e034a3bec0ab015a24ac72189ba80ef1df425886090cd20b5c03b437f93be3aa424a827f11c61124251802109721cec3b4870d0d660a943098ea513ba0fbc250837f13ae00d406780d501361074204834506ea3a7e1e689d886ff277c4718449092a128c25c873b0ed21acc39c87730e223aa475c84a107de09fc2248ebd081636d431589d9068a3afc018837f01aa02a40558e9f08793afe2fe83e70a8e128440988171d6e0e444ed843306be0d741ca83c31aee372c1cd85690bc13ae64ef89e109420fbc2248495094612e439d87690d661ce43b9871104fe3af42058db51d7218ac4ec857b070635361e8856b1a993af640988170136028c06980ab12563aee258811d1b0a003a75cc4a107de12542058db50c5a3ac64ec83451d6e0f447584109821211b41d64eaf9d6e276c1c783451d5e276275bc35b07b60e4275ac56b188d3ace4ec8eb193b63abe2b5839507353ab60568d578892128c06a8e631aad3aae224869f1ab93aa622889dd11c609fc75282a48d3f1a7c3a14ea58892128c6ae809f0e6e1cec3bf87690efa1acc069841f015624ac08e8e431b7e3a944f14ea780ca03e418384b1023a0452721c4af0622390a752cea313950cce39083329d4719247308669137602fc7284ea1894239640824e9f896224aa3f5c0d50fd61aca74ec5f50c790de607080dd087600c431e852906f13a6e129825b18e9374e257860f1ba53a661ac83950b060ddc38483aa9d2f02b44dd4e958d06278a749c7790e2b1d0438a4e918e2e1de2747c359073a0dd4385c70b0e213a3630786811d1712bc6e9c64f1ba50186030800e9d13128c25c4e8787ce012c06f843907213a1625480ab02153a0e1e38e449d031bdc1924e7f8ed21c3273ece63019d39ee1528d0e9cf31acc3b486fb064539de05981230096037a737c3c113e939963bf84a70efa19a270cc4af1c31398632484a705ce18243344deb9bd6104c2088d669cb7184c14e863e9b6312c41888db08e13035c38443fd87da0ff2728c4b105ae356a4c3c4a9130d1206240843c9c8b0d641bb4e3982761152716c60f0c7536e61e889d88d33000c39a86988d7f12a435f4d998156034a6acc4a905d63562393c4af1b311c5e3a0872681af1dfc38b40cf81ae104c06741278956049c6dc4e258c6e39142c84e218dce1bda70fc0d31cbe1bea70dc7430dfe0ca23b0c7630ec1385637b83269b8712a46e14dc185b602ac1918dc11bdd383e6f986f89bfb0ba46b3c4a71acd37e62538e0e8d6f12c405f80f90231109625184950c8a109213ac6b70efa042c237866884e709cc21d82749acf359c0854dd7814a02dc22980e09bab11e423d82bc9b7f12c470a4db385920c8a6cdc063011d36661828db2930f042c6e08326930b36fc1924983809635d24c0c03f001d25fe25880f10222) (q (ReplayFast.packedGroup 6 0x3ad44f0471986b20e5434189e30b060eac38c80d70e221d741cd836f0b811df604e80c706f60fa4471877d12fe033404083768efb026c22b88e3013e277424f8dfd0e010d5e68881598172003a064c6450cd1031e4ef80c711c60dec3be873b1cbe112404e80c9006201e460980d0819303244718449013a204c40b835713ba028c3be873b1cbe2054590892b02b202ac0684159813a238c224837b09421df439d8e5f1d7a0a0c4dd80770c261dfc0658c3713ae27644f084510af605642b58c47068a0dbc7238629188130de2a68d530bfe369404381bc96433454007477d889207021abc8e3089201dc2488c3f06ad05462158d1081930dec040809d11c62c840648b7f01961df40a889dc8efb0324471844900ee12441abc4b70e7214cc1ff83fd0bea0d141ab89d7068e27621abc45b0a9a361c1c740c991c601dc61f829b13ba26ec0568150818f277c04d807706ae277422880c7009a2cba063c0c70136238c064815086ef27644f0857b0ad62cc2063c8e3092a031c6ab877d06ee278a063c8e301360d5c4ee8031018e054622884a108120dec0438150982702a40558d11125530461b78c1092ff276475289e086f702741bd845709922764344897f13c10dee04e837b13ba304c47184a1050626ec3098c370bfe36945e58249184130de228827f187a391c31e82510a0636945e5477f88a2152410f877f0c792e162288b2f8942272e20485c5094714341a9437b93be0dec61b849111c61124251809d00ee204c40b8b2f096e2e1402087370e761a3472f80d10152107c05680ab137624ac6df89cb001e024c75181130622278a1bdc9df0922238c22484b700ee00c41bd8c3787ee304c04e807711c60334597804d186e275a726c05506b20ec2609c09d1c96304a61bc9d906a230da725c4571c7f127c2614e118c920b946b34c139826277a6fec62b0b890dee39c853307fa0dec4ec4c3f91c61124248809f096e398c40a4c1391c601dc04e8c13053626ec0568449092a12dc39d8e5f01a6026c04f89dd094211442e2862b187d133e34c84ce9bcb140c1a94de18b0237360b082009b97058413d46d382ce1b4a6dcc563038936be1ca83aa9b0f10dc31e4d8381ae0eaa40ac07711c609fc14d8e969023019435b477f8bfe36940de476b82c209ca1bdc345068e0dec4eb45958b060eaa1bdc54d07190276042809c82a3238c4ec84931b221cec72f87390e221cdc06b84510942112403b834502a2275c6d1815913c215241f081bd13b609fc1ac83951d7a0eac1cd85c50b0215a431585e282b3124c6c8873b1cbe1ce46f98711089215ac1cd846b0cb2197c12c824d01a50546228807707ce15341bd8eaf13c10276471813513be112408e892b015601dc04e8151094211444ec84931b22355c39d8e5f01a2026c12785c5081205642ff804d06a50546471813513be112408e892b015627742488d910e76397c0a8409d91c604d44ef8449023a24ac03b80310ed6152410f809d13ba128422889d90926364439b87390e76035c3888e5f0efe165472384090bfe3af46d2827f037916564ec8451094201dc10f854911c6204c40b83451b460e740de89db04fe3af42e2850d0bfa18ac2f585950bd11dfe228877e813b238c224809c8ed700c4471813513be112408e892b13c2204425084510ed6070439c873b0e2237cc72f89d9102a391c20485ff1d7a15ec6d2856b1a5a092464c481593b2124c4f083451b4615ac2bd839b193211ac32c82570cbd1dae228807711c615344ec84931b221ce4388876a9023238c22489dd013b12446c887370e72362c06b8533013a275c4ec8347013e0ff21abc09f11c5027601888e3015601dc0b8881510220da422d854d1d6e0e441c689db06ae0d1408483fd00ae0164008809d006e1a4c3514d6385123ab26b0c0c1004f009c21e497f8af615ac61d44c1893a13023bfc391071a3adc1ab834513b627641ca83c307360eac2b48581043617923b9c0bb001d1db61e2856b07360eac06b870e8ed70e3475b83451d651da62fe8dca821312940844767824625fa2cac5570b291d8e24a8de48eb7128c6b047578946384207bc4b101ed1d4e22e8e868b231a042c84747892237823a2c2811ac51d0612c8e9a8e6b12b472b414f89fa053a380c4ab1c9912f60be8d828697060c6c3410d895204320e0c4a30979057609f815c828305040e0433d867a0d2a1a6c33d06990eb625283ac87ff0fb41ff43fb87da0fea200c3ed080112ee25184ba8cd3129c334410f8952043a335c4a70cd5199e25386668cdf129c33743b1894a0ec21d5c4a507550ebe25283ae8de71c0437946e58e021b92238c74108e11a563a0869480071d9c00146a58ece1a92397c76d0e5d1a4e3b686928e071db438146c38eda1b0a389c7630e2510863b484208dc31da4370472b8ee61caa388c7730e211cb63bf872c8ddb1dfc37646f58dea1d6a399c6f50ea51c7e37a871e8e0f1bd438346a78e6a1a9a398c76b0ead1aae3b586aa899f1d1c267472f8e8a133a238c73308e11cb639784708e571cc423844218e56108234ac72d0841000e34a80029b3b19240778dfc82bf04fc0af44078946101a6cbc0af021712a40854d91889212de25184b69b0b03c408d80b3022519b6253866c9abf12a46af4d7f88be396a6b8c45d1ced35b608f8e4e9ad3) (ReplayFast.packedGroup 6 0x18242124e05859638121bdc49106f53ca612082668803100419e4f2781721c32792c0f102093c8e09983349e4304cc7844f1f8a5e3c7601b8f1b8d4e1d4278cc395075d376604f8dd882b302f40ac4595879e0e541ac85949e2f019408a4f1585de0cd2789c2fb0e19395e23d847905fe395c17f86789e23166c2f14f0f8ad6191c32f4edb813e3b6a708c6091c213c3617e867c9e1703cc0824f0981ea0412783cb81047a2de2238c4710ef1376624c8dd89ad702bc6b58d969bd337a41ff46e3838a07d4326867e84bf0ffc371825e9e0b111424c85fb1b061c8e39187750e493c0e2b8865e9e03152c1f3838c9dff071c0ea81d319813bf60e681cf19ad3bee04880c29dcf3b9c0694ef9815635ac7424ef788c63a22337c3a90cdd3bc62d481fe9cdb12441ff4d3d839a074c65d47178e2e34f47368cfa9a7b09041228c8a8e2f328438b8d3c9ddb3bb47784eef8c12399673284b69ddb3bb41208eee9deb142c6d24ef3815a034a778cc291de23022748ce911b753b6e24c8eda9de308f45e84eef84ae2f02776cc05048a2f1238bc23d1a051c0624f87008dc71c5c3714ded859637b2775c2df015e1d6c1914d75809e0a6405b8d748e2b03d438a4ee9852e184c7434e659cca1cda773ce5f0e763572772c45b0a8e0e2276dc0ad0bf63b6a6f0c0551bc13b8e6f986b89ceb0a5c73a437788860dda770cdf30cb93b7e01a80209dbb186c74e4edb8506376276cc09f1daf0a0c0694ed58efe1cda769c34309193a762cd867c8fd7166c3f54e95925626e2743c68b1c55382e10c82ef066137ee24884b6986f16641da49e38bf61c924f0c2fd0b4e19f24eec51d1c91276e0b086d304e6089c00749d9852e19e433e88130c7e1934325851d0a0213b24ebce490ced26ee14780208dd71bac3748dc50efb1e0c3be492b81de0ba43248dea902f05840da48138d0a38b2392c6471c151c5632782bc8387070c15f45a3826601da2cfc0ef1d2911ae0c38ccc88031c1c36343fb8a9218e21abc5a30b3e13b213ac50906a501de03b8357014a3a7403b827506ae127422c84090b8a1434262857f1d0e0e0c31580dc87bb0d9c21e43579d3a01dc13a845906ae37ea1ebc0af186d0d5e03b835712563a7413a84591026205c24f876709850d5e4ec89dd06ae026c24b8e9d00ee09d422c849f098617ec1df83fb13b60f5c1ee89d713c2110c2b583ff06ee1c8c23587750cb10fee13a849f0bf6125c38a8401068e0fea38ac3951d3a01dc13a8459093e130c38a856b07d2278238ac7250e263a7403b827508b2127c26183bf07410d5e4ee8275093e0d5c22183fb9376275a1abce9d00ee09d422c849f09860efc4ee85fb13b2125c38a89db07ae0f744eb89e1068e15ac1fd835707451c5613a849f13ba276424b83950e2926ee13a8e3900ed1c5674e807704ea116426183bf1b0235a434189e11376278c2b58e7307421c543c34ed18c8e1cb2379c2b10de61dea767c6831c593b367298e8884eb3b3413a8077165f02942298b2e9d9b01dc025827500ee114c0528e9d1026205c06f80b51aee25da765c64f0cfd3b2621b83909d8f0d6c1da4ec58ef2394c25d4ec3825a012c06e4ec18876038275fc3591b5d3ab622f8549054618fa04ec49108820f341a3809c86f70dec1ff49df80c2046213ac27513ae277c4ee8491088227641e68347096e1ce42998eac9d7b1a04307863e8e6b167439a4eb985463ad602480dc9d6734547004eb18c1e19da757c04901c93ab62fd83fa8be708a42f94ea98c120322752c54509d930fe288835484eb01dc4ef8275009630fa751c43b01c93a7e34e873c9d370f0c6d74c3f93ba12442208e9d1d3630fc29987391d3e0efc25b4e9f93b201dc22e89dd092211042a3839106b6276c1e184b69d370f9c03b845d01be10e474d4e9d825a01da74dc54707213a6617280ef1b2d0dfe05a837e84eb277413a89de9d2f11ac1d0476781661d9a6a7c5570af109d613a89e100ee012c096845d0922110425b87390e2214cc61f80df01ba27642bd84390ad63abc31686330bf6353a61fc09b187d044e18881129bcf1a743c2866c87fb0d1c24b8de707f93a561748e849d0f0d4c20446959d221962253c4a7015a182434a87870ccd39de24f8d809cb716741da4e578876044a6fec0f1017e0c340894d879cfe0dd26c1c499013e30fe2fd83fe987b015408c4c3781de3842609c3131643193c33c497f8c8a199a471c30d1b9523562358666902b11bc334477f9b161a343bec8d51ab1130622684c08e5f0d641d644c98a5a1cbc3a640798a0e15da03bc079077e1df43bf807708ae1a24264477f80ee01e43be89d913c20f3c4eb849f08a91dce06087728efb04d403b470b80d20ee235ec069011d14d629a83fa80ef277c03b80790efa27842a486bd0e16276a3bec3d30796275c4ed8719809a116c2a68eb68e171c2c74f89d68e17013422d8eb68d7b01e41e189d886f714cc39c8e8886ef0d1c1fe839b06af1c4c39240cb9a2a01d41ab40c78d7a19aa04ec3fd0a661ce425b409386e61c2c1cd407986f6031c1ef89db07d227844ec83e5013a01dc4718813102e15ec2b5877d170e1c6405480ad015626ec495829b12fe032c1bb804100f2003c04981108e3327842b5849b13ae0d6422583950efe1a0c38c89e301a2160c6c186ae8eff)))) (q (q (ReplayFast.packedGroup 6 0x32e2156c4e1028e139477842a98552331467e82ad1a390aa61578cc1055232f2157c2af055633da7e5cd5503893f261a083f10879170e2b785c286ff10ac1bf4fc786c60faa7e2c06302d23efa7e1c0b101313b062148ec08d7b086c1f086bc9f8305240a282789f7f0d7c017494585b625127dec3910716140c1aa403d8f021bbc158403b87da125c39540018076000401e4ed181de3b427ddc0b700920a640724dcb861e186c05b82991b951f263e387c9001d011e05a804701bd3ee6052891a9f6f0c1c7974fb58b3a35ca7cfc56b0ae224da244c0690b4e0eea05ec3df0986109c21583b709120442048c0bd0122003a4a2c2d905ba25127a9c12d1ea53d9e0bf8f669bb317ec6ec40cb810a032a759c11d1d650ff622183fc8ec717ec3b1494785c2251a54acf5f15293d861e58f609ed315747b44f6b830e3daa56cc25315b13bf60e38efc9e1f12bc7874ecf8c8a36b26c1c4571d9d044e05f8112829f11146c1413d827a053a22ac49f08a92bf62268afc95cb04c45724d15823a34526f5c64505c637aa378c2b10de21bbc6e287811f3d3d96078811b0209171e20383d30e7a1d842e34b6b87de2daa22ac13508a9373e08d8dce8edb0e5424d876c9eab0e547b24f0f87e20d0422f860f08792fc63248f548ce70b24787431b8ce60c6418d8bf09e2f04740788f169f6703c47b14fb1842e0cba7d5c449088a22d2689c33f19ba139c26b86011f5604cc7d68fb1067e337426b815309ce180427185751f4e31e66898fb3049a095c63c4fb39a1634dc1288c869f6304cc10e8faf85de0cba689cd13193a092469b4fad84421a2c19c4de98bf637a2391c491088217ec39183fe9f573eac26b8da49f57139c0068231025e3bb27d4c4511e8d3e9e7d3856b0ae220aa7d3c8a70ada20727d2cdf30cb133762508cdc893b113424e8e469f470d0c1a083df00d20eda7c6c2a10c1e1a1457f4b478caa1232409c2a108be204a599c4e309ae15e225ecb331f1a12f46288187168d3e8619f834108ba0e3a7cfc0ef1f3b0ba47cdc6691f33107c0854f978a9206ea7cacb0306693df630d8f7c9f273e4c1e183cd11113e4e44c83c7110933762298cdc9f230cfc1a0804b08ba0e2a7c7c3e11f1d1d4e22e87529f1f0d0c1a08c369f1b2ccc5a78c6702ee3292772c33f06823b927c5c1ab1b413e262288f87894210227c2c45108113e0e22f83f10682184c7bec0b708793a964548897068e22ea59cc6811d6115666a785750ab219da34ac4990d2a0ffa57ec49d0811198e0b0830104f514ee29d8ea48cb7196c231866295db15b42e14ae5893e2ce256bc46308de1afa568c2eb05d226e2566cad115ae2bb40e98acc95af072456b4ad195fa2b440e68ae496070bbc3594add9efa2b740e981d916052b7656881d715b92c16284835495bf2b7c58e81d31609164e2cb859309d93e060b08278869705240a382c0827f04fc1a54f7f828e0714271800e95af071c56b4f7d962a2bf40ea8ad69b3f124c4954af981de3a12569c5490d1d06c628281b102a506960d28f7c95671a9c3624ab18a4605ba556c3950c8a3d52507ca0f155a2b440c58ab0955b06440c28aac941f2be45698187156510d6219843502d2018c01749579486255a360c2e9141d15563608d9f0aa93df62908f7b804a05ba2b9c5510ae53de600d803687af18241eb4f77888e29627bac495125524ee17182e105ba24ea4a3c2eb05ce251a7b9c01d1edd290e1728a428283014c0a04f718b6a264e289852e931b007c7b7491d931a2474171899282bb007c0ae4f6f8a3205726fdc01f0a2e0572646c4411bf51a9635286d896c70574585c52f0e661b42132c26516162be40c48ad2967311642624aff88be18fa56cc24b049e3222132c26515fe06345684265830a064c56c4197832e06340c58b62832f32340cb8b3884c7099420f82629edb116c22f80509ed7071c6a8c0131aa13da6285857c9ecf007c28b820d0c3a0572383c0370e0e1aa25d1cf67174609546364f67847e08f45c74f6385f63d8a7b2c359078e0eb27b1c1291e2d3d7603686b6952b3d7453c83c715293d7e1e88f5e9ec30f141e48a769ebf0f2c1e98a729ebb0f0c1e68a808ea7012c3a980df0a7e10e41aa838a9eb713fc28386369eb3111c1e384b69eaf111c0e04f558796160c6f386670822106c25b8e9f0755379e3c287870d3a394c1d5840f096d16562c185950c12379a7a9c0a50942114c20485c50a1a0d4c0258f2386fe037a718ce311d1115162a2863c870f140c1c3835299bb02942044b4584423c8a599cb45031205fc0ca8b32968b33740c78179168933767a98b34991f01cc04383b698c7318c66e8c8f03ae31fa66ec1d303aa3472631cc6319ba07646674f538306312a7a8c1a91b253d3e28581529e9b127422684c48cf703e415c81df0229186633d867d0c3239227a5c493096d3d2624983d1096d3d1e2508e469dab3b547444f4589420412784c4a11e113d0e2ad83969e83113c1c84ea19aee3a8279dc0611e4e3cec08b46158c2a19f279fc063001d3cf63868f271e7702f40074f398c8e19724bac67912ea19ea79bc4491d113cd61e58e649e2704a47894f3382520bc419a4f31811e0f9c1a84f2f81f20452796c42b08720e3a780c04d1e013c1e7968f07048608fc5e24f2d96fa301412a8bc09e57) (q (ReplayFast.packedGroup 6 0x323229cc5430a723922086c68d1b16043286acd7f0c76140486a50dd8e6e416624a84ba9fab125482c4e6d82663f524a2c28d1de124ee4a2893a817b04ac05e4617888239b22f9c6170be5011e22e804693b70c044ed4deb892a37aa747c3c11d1d19ce24d8672a1b7079c05d4fef8c1e1a147f750d99aba124486bc7391be6278a7dac4951f6a413a86ac5ef0c01434e24a84490e76397c39c8df30cb2197c85482591b313e76077868d1b1619247ce50d18e7214cc0a750cf85c6160c85b50cd8c1e42fa6e4c7430dfe3722865c5a7217d43266ae87371b16357c2378762a18f1dfc8574e6785c6399a086c10d021e11bc20c50c581362b22861c2811dd54306228843ca17f0c2476550bd87962bb2770cdc3064611bc77086f8a177166c59c50b98a9218fa85bcd8b0d1a19ac336846f1f313bde17186f70dfa1d6c3468e531dee106285ac64505a242ce1408e0c8b8f14ac2e3509785aa425a819c5fb206542c624a84411bd142be39b84baa15b0034053416582ca06ea731ce6301a142ae2838600a1531964126865ea14f191432f47ed8fda0352852c3f507e608ba839c2d320e538b6340860f1c5a18dc2a482a4a14717d43a350a19ca6413a84fc5f51c11426e22482871dd51abe3578e5f1b161cec84d509d9ca6371484dcf3708ca3a1284cc44901560bac3048ed515ae11946b350978ada197a84ac5470719424e2248fd2a12318a40de4d63806a358a847c68b052e382a846c0ab021d1226224904e87b70f6c244508b80ae161c2675089886e0eea13bc27f04ed3b4e1f88ed2853302dc14c8f80a10f12546dd50858532198a82cc6470ada4162371c52f067a1c0c3a641fd8dc607f261ac4ed072630d2841c61b05f219f2840c0d70e6e364261bc3e1186d3c4610d8f1086b70d6c39a507f89223cda83ec2270131361e1e38d871eb132ce74f8f5896cf2d9c64b81771965366e1098d9a9d4710a4751507b9cbe366283cc21302c206ca1a5c0f50695290e3608a43143941de0e78be0a03f058480f5075806206ea839c20706493be637e8e531ead30563ab83249823304460a4d9d9df236642328d9ca0e30b3c19146f58dea1b42837c3591eae1cdc06b8e9a9ae73b3437e435786ae35ca836c0af05be043a835c149028a09f24a2c2e312893dce0be8f72a0d33f3410289b486330c6418e8bf292f739644bd506786363072244c35b09113f1602180c11f8941960a4814705711cd60348734a0c70d641e08374a0c314242838e46a0bf0b9435f4aa3a0be0f4c1e38aa2a0bf2a1c1e58a7ca0bb12646f4505b806a27aa819c2d520654166166865ea063126481846bf892a1afa7e9c4951fa540e63279038a07b40f439c500d8ad6403282bc5710ad6271a819c56d0cb5351e1cd90330cb1042e6a3810a9d7f0f0475f505582c2186c187827aa0a7126471a505186121c527e7c2c90c8e3f3c32e4d879b0e1cea80dd01b1cb1413e24a8e88a073166c81c4aed840e2bb2826c3e70bd5412e10483288d830bac3605041a082123210ac30102c2085410050498c360c14765504799ba0cfc7a9504586b60f6c7de4f0389360b4c7815043893637c22e1c2070b85410632782bf0acf159c1cb503f806206da3f5c3090fd536361a08d8ca07b37cc32d503b840e0b3c1944fe585a63f9281cc61b061e19fa81bc61b061e3a7281ac72b0d7140ce1a285f5093940c604f8de8a05f186c187867ca05b071c645502b815e408a76ec49b1db940a617182df14651a660088698a04f0814194502582fa0c9a811c49b05a615c4810c3231b861b3e37c846f0c811a6634c86cea03f0c04100501d87b635ca529d01d147e0b8c529501d85b60ba45374bbb99422eec1218d02a0371dcc8084c7b9a1a095463d5019974631d4677824317551bce3798724855b05141564b4789ce138c1a18b46a02f121405b8fc11f9235847005015816e09ea375c6eb05d6099a809c09504610e0e1c183529f5f085c0998faea0230d7c5b54c9f83a6327a0b3c04102ce06ca1d1c23d18f50e7e1cf846107450e061c08de484230a7c108500f81ea193c15f421184220cba806c5711419402e214842b04ed40260b080bb84e609ec05d8230a00f14341aa50058c3619f2801c4af0972123432681c49da312a4768500186be0e427ffc3c31e9535ae1758d6a9ffb15c416a865a8efb0bbc5a246bb8d761df262eccc31976074c62e4ffb894212327fcc22102660cba385c3e10b3a1c2a7fbc4ad06b62daa7fac3c307393fce3bf876e9fe309545e94fb58e3a1c921ecc3d91f693b763238edc9fdf0bf474e4edd859a3c0a343c2f90d0e3b727f6c57107411c367598d70812302443864feb9092212c0074535879a0d1c29a84b69fd334e41958d1c9fcf193c7658fe3891a157c7f14fe58ae2196a7f1c5a7072d3f862fa8fb988a63ee27efc2f51fb53f761af8fbc9fb704cc7d84fd995ae19a27ebc4931e6d3f56149821d0d613f4e6cc8d9d9cc63cda50ac4290856198a4a7c0ab1b39251616f82db142924ee49d8945129d3f461908e0f0cb53f3e70783249a37307425f8d1a9f9b082410380209c4338841334ef1858a370274bc2e31b8611bc6fc4d6b815a034c6b586af08de1a3470e4cfd858e370265eccbd184933de2318e96998b15ac32d4cbd9a7212fc6964cb9814e0412157cc691dfa) (ReplayFast.packedGroup 6 0x443c50d8c9511ee158451889c70cb6250c0558471146a0b8c51686f1851a408a32dc6f1142615845188135171115868878a1b192a23dc224904f0e7237cc29982d1051a053c5178561023a250c7e9809b145a114482b891b0bea196a2b0cc9511ee443c50d8449209e1ce4299814f145e12841f787430dfe0b44146832305ae28944c586f1142603d4424884b1e7a250c8728fd3146a026c22884af0c9e183c4e5848d1d961c642b08396992b212c4248a25131604b45c1c2a316cd28968878a1b1092212c5c188f71ea628bc5128a311aba1d0c37f82d105160ca410289c6944b212c4248b8311ee3d4c5178171093e38e45128351138e15ec5168d93068e15c40a68c9497071bc45098b831d4e250a5c4c0651f6d2e0e8878a1b05222e0c1718a3508e2271c51882d3040a125470d8f36970702ac8878a1b0522271c8118a2c88e3127c09a90e681bb3ee431580dc87db191c1f6847113c51bc68878a1b0592191c424884b0de2250c0788b83146212543b18a2f08a2444c8298b890e4a046c2fa88f71236112404d80a3209e1cec3a18e5f0dfe034c19180a905ae277a889d10f143609fc14688f7014a373a5c4d10f14360b245c18a310c8e1d8c5178451092a1bc44a190530e4a17d47dc891b11ee026c224904f0e761d0c72f86ff01a62e241915053a21e286c3bc877b1ca61bfc827832308920b5c6c288f697071bc44a18121093e2e0c8738a349707443c50d82c90de2250c5c188f7051a048424f80f10c8e0b741918df90df6107c2088e5f01a6026c0824b83824221244258d3f08b21d9a378d10f14360b2432382a7020e03bc16d894511ee444c51881311b0e28d418a8f9d0de21bdc3b78323047608e48298b83014a28ba889d10f1436251447b8647092a1d8c5178fb90bea4446392876f0ef2362c7298def0826413a887c133145a15ec4e3905705aa309270bc2170669313e07786be96cf117c1bf803f130238040588e1686ff0dfc072439188b60e42139c149028a09ca0a5c14b189e060c5b3414b8296063c5b3510d82363442885cbdd17e607345df51099ca2178286ac31300da19fc243848b077a10e408c4fed9b6e2b4c31e4ec18c260a7422f90d487fb3b04751809b00620ff273ece7d1d11044e07881129c1b0b947064fe3929a08944a14fbb89363fb27bec4af1ef93bf605a80268ce312bc3388fe2996f116409d8fba98b3316477f8efd196d31666308c870396316263dc4430d292e3e1658e368e832e3c3a08c7a98db095c636510784820e8a882d10504760944637510598ea09146774aff95fe1404409510381ae1a346d7841b0ccd440624f8135098543fe2b8856b140943f60488104a1f7112421250f9a1421de27a5c447079a3b7438e8f4aa1ef192407782e90de100f6112803d1cc141566b983249d9b10447664d75892a0b8c40a90e487670a6c82a42778e6e362c07782db1bde02a413b4045816e0a646ba8045046213741f985f1087a12341d98366a1eb183c3418e8aa1e70c1c04850678d123a6277bc4571d33127c09084c49ca316443258b389b6712542248d731b6538fe145904a8de7191c3794e0d8c8e089416586f2958b3a6432382c91b162b126c3c68315c9350e1898d849a7f116471f48158dee3bdc3ab868d0822205267cc3031b0932261678e9687070c341c14c7185f63612618c2871c192e260548e508637111c1ac8d868633419c18d831918192b0e17781c48cfb183c33e45538aa62e0461482531819154e2a98b7f049a2e222a9c24b04b230620a0c55302810cf61cc836d067909be215826f18612b065618ac1087930c65b4816f005610f25d3cc71186233e412b823d174d31c669f8c711912091c6374c71847e09646384d3f971a2e441208b9299f330c45d28245176930c612d8255048633e22b9c5af0ae52ace00a8ab3006d12fe69f8c31097e350a6d9c2871b653bce1438ef28b2b0bac2ca50f1823a34421c1c0bf00da03c408c40bd87be02f206ecfb919ba1434052813101ba0e0c2bf4baf861a3612375c6090dd52ea65d4824f048633ca5d4cbaf046e2ea25dbcbb721e22e5411f8c72a1e3095411e8ba8976f322c5db824319f543be5b0836f1a5142c616590b097e30e545f84ab3956604f2727c15502a614141c74125824a02cc72750ed85f60cda875c5ef0459024607f80909baf13bc28b83710b7214ba381c4f3027e0cf438186ca869b13f4381834c9adf2f140e38be09a1b193c257904099e303e43278d6f0b6131de2b281c487470e8c6388cf9049233c21d1c3a3191208dc68643a3846a0e8a4ecc4b101e23b4a13bc7370e861bb437f82b10646088c13b46638c260a6c331411181ae1a3408842bb85c6191433582bb1d0923561468dd88ecb04bc14a8dd68ebb0be430d868508a2276231dc45f0c7511ee7c2860088c3014415286130c6a3582012c025033a01421d7cc5f18ee05fc626412b8eba1d9406b8e5309760704230840f075504461d883af0836235205ec067017a04ac23b847b076e10e40884983852a260a5d5c64f0ced0d3604f834c971f2eac5d68257171d2bfe1508afea1d31bfc6d9c2d91b65439e22b8683098937a630786811d59377624c85fb1bd210446ee50e585a20b8c6b250e382723eea870c2e30219435e05b861321ad437e2fa8724a1af0a747e04543a1ae))) (q (q (ReplayFast.packedGroup 6 0x183c3408683116e22d47d582c91b66413c42187431a261bfc31a88e30ff61b7e148904a8b6311442d887d90d06183c2288d13095e3f24054833f06860fc404d86de8fb312bc30784511f9202a468985b10136114419f834307e23a6436fc0f11f52128424685f50c861b7c4238449051a1ebe735904e8dbf0b2414382d91bda089436f86e10dda1dd470982b08b630cfc7c342f19112210445885b10d0612ac22b860f158e21643d782f110e63a643ec48ad8956127c07a8ed28fb325143ec48ab8c260dea420c2f110e622243d78645108222ac44cc44505a240c2420c6450b620bc4439833f093a17d416888410cba126c44c48418b62113444487af05e221cc3b7877b0d1a1bfc76788410c26344c87287d8903f11443098fc88b6316c445882f110e622243d788ad0892413c39b868d1d9e21043a186ff0e7214cc0a790e511561f642288e368ff3047408245b1915a16c444487af0fb202ac58688590c9e12bc178887301ea3b4c25088d5115516c64568b0d10b2193c30787f9182616c43408581115e22243d7844905e221cc2478e890e7a1d8440f889907a22bb2586c60f11121ebc178887308922c343ec8647059236cc4208d1308a240c44554b0d91121ebc178894510e52b1e3938c1319552ade07a8314911322244208ab711620bc485a88729113222445684ab1f052ade4448d871159222619f8cdd11560bc443983f10682117c44488b11e1e3df4059884121921f62444c33f19ba22ac1788873102719143b147f9896203e4769437b8956115c7e442f186f6210417888ab09ce135c30085fb0ff242b47c1812f158d1fe617888ab0bf6135c273860106f6210430982970ff21ebc22f8f83016e18f455b8b0d01c606c456c47f986f6210426b84e705e2180445585fb052e0cfc04f8bad17720a3c3fc8d5311120d1c44c437b86f604dc456437b85e222ac1bd8edb0f5d0dee1bd88b105e2139c26b860110250dee17888ab08822fa43d785fb1c460dec3ec809b1ba12fa645584410cf7027c05682831dcd0cc65f490b685e30cfc66e800d09ce448c1178841026e22b419f833110b21ebc141844909423ea47c2809b1fa61f64178811f0cf6389a381c33f19b90cc609b88ad08a20cc44588f750fb21c0c4208e378c26344a381c33f05ce44c466e87ae8663003427382a704620b2c34283311c6e2102198c68509ce0a5c17c87030661344e25880bf1f91163e1508d1288fb120c23e843c8b1b111c74144cd8b1a13342c743778ad6126c1ca83c5013e0dda88cc359068e1db22a1c4950a85418e0568ed68e5b12941ca872d22310ff615083fc8e130d641a3839520c61c241d646178bf6185a12fc5fb04bd44e68278411019144de2248f2a994f06146535135816628c201ec649058a00f2899c583220537fe73087830dd20b9c6ff51319cc21e0c3748dff8c1237fa897c2df05c62722665c175199542e6309829b217144b63098549053618fa29cc2f90c360a5c34285390cf144ae17c8217052e1a1419b512986263c5a6ffc0ad044a37fa714cd671c51449e34090369c2b0b843bf82871c2942e622b8689217138862088e20a24b0a5c19b5123852e3f7a890c451123543a622a90e8a23f04dc03b511b878a15ac32290a70b06440c3b7510d81664432874d0e915ca1a244f68d8713de191420b83bf07be27944f3849b0ad60e542c19103223143a622a90e91cee27b2874c45513ca115488d892d11ca04dc03b8b89096a27344de8673050e43a43bd511b88aa15ac24d85ab0af604dc03b8c470d0627bc88e83bf07be279c1ca911aa23b115c880511ba19e446638783a0930b261433548e3817e184c4714db5851a36d288bc145028606d288ac60d0c75436e24c90da8c23184429b863ea227088419cc133067143b610c90ec8e37300c38d8c0ca21f0a0c6014eaf82723aba655c009001a030c7e445398c1e116c29c863e994732ac0c48ca2a1b7110c1ff49dd8c1e19f44ee86789d1f0d1c747508187ea0fbc2428cb8a0ef0c3c17e82a49e2b04ec73b4e6f8166046c688806f01bd365610c8f1497d7237c05788cc97c32f841e38e6e97c327ac1e189e497bf420475f4b0b9eb615f20d4c56920ee06a485b4703a00a186c86d41a983522f7c0e88d79183d15be2298e46827f060c09f41a997be072c0e890770ad242dc5f98be102e206a40d581991656308c5eb813f8a2e0dbc00a84f90e0604fc2b78b0a97c315a483b8d93216d2f7e83b8bbd17d62f7c5f081d71b2a2f725f5d077177a369c5f0824d17d5442e2828da496c705e428b801f16c542de5de8bcf03a22f125f4cbe920ef076483b4be997d2073461250858d421a6c09f5053a0a635be842910b039235ba842d05317ba2ef40e98be0a0a73bd47dbcfb720a62fa40e48c24a0a7075c0e58be09f6f2f745fe81d117e528c60248a309ecb11442e24ef98c8e0b24740c4452061389605b90849acf0b8c85b4d3f965e0d4220bc1311a7d105620b84151acd10663c086b90c9210646f74c9582b210f2590c2e31f3a0b247404a3581de0b240854a3188be0a8c0724a2f8c1e3892516c45f0c1e1a047288636944b02cc08d80651a21286e2508a13814a3d924e3cef9064d262e30982789287183c59048f79d26197a425c54d0721212620f80c887fb18e431d852907f9196e03290f08ac3) (ReplayFast.packedGroup 6 0x9de6ed90a68467330c66c81cb1a71030e2208534807b22dc2c6888a807700ec263803d09c604cc26b857d105e0a9c27181c509ae3694198403d8d0a04cc17e8e168077131c01e8883018600f443d886f09260bc41ca859f10d60f1c13b87a9094a0cfc32382330fa203bc6c887391be600ec43b90df1f5108ce2cf860f1c8616c401e8837054e0034273823310de0bc4061887b10d60f1c27184d710fe15d41f5856b044a34022cfc277007a1ea4061887b08920bc42c6887f0796125425b87391be63f5403b44c784ee030c01e8649098e21ec3d484490b3e1f4420588370c120b9c43d82f110de124c79a887f0b1a3e4c35c46578e6e3ffa2cfc277007a131c3d480c309ee21ea263c2f1001a00242cf8657098e1b940998fb30f92085c14b83370d1612543f28bf10fad1b96006800905f60bd43e444c79bfe131a35cc4931cc9195e2cf80c31f661f822cfc4c701de02ac8918e110186211c27bc2e9189d131e13b91230f420f5c7d98796897f183c3428f0c88e70e8c2398c6d220911ce1d1824d2209013e027854d1f4109de061803d05e2163c13b43ed88be438c1f685608813093c60143ed8d160a8422f8ead08763aba0f4c1e90cf109de437887b067e337443b83c30a85030e01e82a705e2138c26f84d70956030c7c181371e2a21bc43f85750ad6361c1d688830b521f4418a82e90b063502061c03d018604dc15383ad0fa1030e01e82f1018604dc13b431b8b06446213bc4a501de0e543d482770d72115c2cf88830d061c0213bc49b0c8e0cfc6f9803b10ee437c24e40c3807a04dc437403d84ee115c2558409063603bc06182f1007a0fb43d08cab0c1e131c3de43ed8f5a0b2427184d7072a126c1f687b90aea446c339856b0f7a1dbc3418b1f1da10fb616d80ef115602a416480090d12046485c83e90f561e6402883c1146a370c0c88b6c807b09dc178803d059212ac7c1833f15ca33746c38689108615844278499223620fa01ec27708120c6c17883ed01de0b6c6c3803d11510fb632380ef094a0e541f6803b0d72357a212c6830d12232a1f6c2c9067e2b94341868919ba126c45d911b116d09de204831b04ee030c17884a50f6a10941ca849b01de0cfc66e83ed1169109613b88a4882b0a2c3ff440984ee030c5128408882717ec7014409854e1ed41d6c45709620fc424f80f11d321a0c5a34123824644d21bdc28504120c8218dc2f104ee1f8406187971e2a1f94004800d09563e0c3e482d9062e0a9c27184df082e361c1df87e90b520c542c184be84ef0bc418d82770c8e0b2424a840905b603bc3ab83ad0646104c82787370e721bb41bd4409882a0b24323845f067e003400484090fd21cdc16e8e070d1a17d473087c91f0611cc72387630fb9105678780a906820fc422f8f7d0592003400483ad0f920b646e48409892a3d6425d87d5077e3e421d6c4950592191c16d80ef1b8637bc35c86ef06f737cc158823b1c6909de18d80c305e21e5c0778647059212546f587bd0c1e0dec39b82771b16357c3d0437b9eb2102425d4277861e09da18dc0c305e20dec18d84b1092a0eb43d080bf103e1ec420a87391be61f6421287b8875b125418d860f075a1ec420a87391be610942d887b8884b3f543ce44159eb23234204c7ab077e0f2c77287b8875b0cfc2288fa9094217d4204809b1c6a1d14372877a86f7030c15382f109c6139c32384950caa0dec3de82dd01e2276425087b10f5a11041e183951ffe3bbc73287370f42106c18680d707590dee24a86470962117c0598fc9082a1cdc39c868d1be60dec730870313c622ea20acd5d09623e0c19f8cdd108642d445d431b81663c3a08cc3e31dc9030e08c82f1063613dc16e8415018603bc35f87fa8187195c148827f0c8e0b2461880c305ba0cec3c587e10f82112482784251c0e1cdc39d8743083e181c30285f50d1a39fc72f86ff1aa619ac42083250faa16143f2820306ea05842a490748caf0b7416486471de20c8c6fc87e10dfa1044850441587e20a9c08c84ab05e2127c5a380e908ae0c6c27b82c90c8e129432b83950936446c20a87e50dbb1a24380441585ba106420a872a8caf0c6c4a287d68187003400480c30f92180c4a744f7928a1fa218dc4e702320a9c271865505920bc44ec848f093e128427b88c7117622a46d9884f1c6e116c43988971d4a38cc04e80cd063513de178811909ce0a9c271865513b2128424f82c90c8e0cfc16e84f7116a229461888471c6e116c4478347061a34622c6c3e71dc913de16e84e7054e138c32a89d90942127c7d5848f0592191c19d904f1b66109470387370e721d0c30386050d1a37cc37f866b1082197c19183250b0a13dc148840b0f1e20fc32b8edd0dba08321d6c3ad017e30f21bac359078e163406a837509e60a44264487385ae3c5a42cc29b11c5210632485830cd50dee3018613109e0b743344119928a183c08c833f10821f841bd849f21ce02a446a87dd01fe2bf2420c647067e112424a904f0e7237cc71a85f51f5222643ee40c3818a003400480c306f621043e48db30fc1210616482db01de370435f8287108d1fee4a287e08fb3183c2d8411985e23be408c45b18d0238ea08cc7d91dee1f642d888b51f56183c6d9904f10861cdc05f8d131b620c4406b845b0916401444581190b020f1c72647d98b62)) (q (ReplayFast.packedGroup 6 0x105458340c5a16a211a046cfa71885013e22b9066807b047401e8b89075900f608e803b00662e2442f4033806600f4753804e80b30c2c78b404f807644a4433403d85e200cc01e849300760164046804f0b06218c2c688551eb21cdc346811d1bfa3b3c419404f8786124c1ca8de7009e19b417088331c6e116c8378854811b0bc401d83c310a6199c09484b107e2137c2c0858310c60bec110868b00ca3c4c876820108760a7c13740599d4e00ca02bc055022242ba027c3c30926104420d84b71d3e36ba01ec03b1d4e215a019c2f1006600f402788a707960164454808d10de015c39b877f224620fa02bc1c10892015a046c3cb219e437202cc2f1114e0f2c01d88570c1e0bcc85f886f0b0204ac576881c809f00cc02c808d05e200f401d886305e621fc1e1849309761d0c37f87390a66183c18490bf1d1616048378895009e1ee41f880f50ce212840a788b6809f116c19f83f10682137c0048f7d0096013c2b0838f100205bc16f8633050a32a48128b54811b0bc401e803b09c6137c2d4805910c6232c046887f018a163c3dc40c5811a21fc1e18493094a11240558d910e6e362c34691230ac20bac6ac8609021e11a4237866f0e5102361e1849305c612ec40a873721c21dfc02a8561011a1ee406288010426407a062c291064e0814415408d8602184c7c1829d1c4a2c1c145880080b315ac17883c3092612ec39c8711185900f601d87cd0fae0bc401e8059219a1fa202cc5350fc900f601e84e309be1f9417887d70b0216a4257860f0d720f0c19f834120de04ac3ea85c108b614a4655804b071d00f63f282f10fae0f0c01d87cd007a1f4402c85810256170c3e24059a092132201ec7e505e200ec3e682f3099100ce01d82f1001a00242c6803d00661f5c3e687d50e06111c3f4821b1ffe1cdc39c80d70d1a37cc7aa805500b21f2418082010f8a02342cf87d0811b191478140598e061fa402c8ecf0fa1016610d82ef0b61015e437858f0f5900ce178803b0b1a3e4c01e8337094a195c14c8703011a00cc435886f110620dc1ac8447015e0bac3048fff0e6e362c39484691b2d00ce2c68f930b560bc4252833b006622a43c98897109e124c1ac8447015e0b7c25b87370e721cec6c586e701ae37cc72f81091b2e016402b846908de03ac394860b018a1ef46b182871de6035400886930d961d647b7858904c61544123823f0cc1031644b84471152124c25b87390e220cfc66e8ea5073900ce2c68f930b560bc401980c5110a20f424990c6818b16347c98f570e6e1dfc41f87a109263d5c39c871105e20cfc66e8843068e0e72019c2e30b0a161c19d84490156426456b909d0d5e070441f878f107a1e1c39b87390e760e5424983591fb2438473387111cfe181402c80eb06ea00d4019408d8e0616342d5808d089202ac062810d042a070439b819721c100ce1cd803306e60d2484542159152225c7ff83590e6e362c06b8109032f015410a410d8156043445488971006124c01a82911aad043605584490676161c2c282e315ae07043ad909d0d5e1cdc39c873b0f0e438473387111cfe3f6402c805707520e9c23280eb0c0a04343fb87f50f1a0e6c1ba8033099e0d241b9410d852203541938035040a2062062c0ab0892031426b800910d621bc1ac84931ffe1cdc39d8d8b01ae39fc10d810900aa08543f9805102a600d47228d570326063459a408d8b1a135c046886b10de1ea42238f83016e0a747ff86630e76086c3f98e7f02a6283c13280310a523912046c7030b1a135c004808d0f561ef47ab82e30e6e043410d830100aa407c3cc80510f3a054c10289c719be336c2ed8196811b1c0c2c684d71f060a7437288a9112e3d5c39b80d71eaa015410a880302a60a2c04646e585c602dc22f861306820c040968ac0811b2ae45848089011a283a14cc58d09ce003442b885510a6124c2238fff0e6e1ce439d868d1be639fc72f821b0dca219c2c385851daa20cc309872b0f4a3e0c14e823105321fbc145812d15711cae17184470f2216ac19d80ab1fb218141ba8031006a1fbc0b0829b1f2d1b9659c86431e06203a32bcfef0d16163432b877d10a9195e34584a506b2111c207885710ce3ffc39b8d8b0b1e1e940558b4505ae0bd4742883308d2182439443378b1a195c381878b0dca0884345874506b2111c83782ef066e1eb482780ab05de1cdc6c580d70e5604223a2c68b04421634442849305de0cdc3d58d910e6e035c78c872b80aa16c2372c6e5110a225c43584930e5612ea372d06f0dca1d14437478b8b1a1e2a01ec58d1f2600ec17885810cae00f43c5c7d720de1f5201ec58d007a22142c08f9300761b943a2840f10dd1d167ab872b9ace1cda01ec58d1f260bc401e840f8d161df201ec5810b1a00f419f849319ba12847c2809b081e21ac5ef87a8881f416439b873b01ae397c75f8e9b0f56103c1468d98807b16042c685ab0e561d1406b87371ffe3234223803c8e8b16042c685ab1d7e00f42cd8e29112d1cae43588771d7e3a7c646465790ae21542238ebf01ae195a333c6450ccd1c0e307868117551b9642b8e8d1151199e24983951bce440c3338737082212da35cc56b0fad132629a87e88737132427984ef073516c6100859f8d16137c0048e0b211e0a7c0b7453589262ab219bc13905420cda263c7391ffd) (ReplayFast.packedGroup 6 0x72c3488140858311b423788f707410afe325864d1a121852149d0d7108909ee63e823918e506f622881bd0bfe18da138c29320110996077905e847f1c7432c40dd852e037473a41bd8a061404723413b827202dc4c141238c1e115c6c180dd8a0218fa049c29d1b7901166c382c10126011478a813b21d22b94314862b01ba06f41388da7024506f6132827a81270b0409d809313aa2e2449c8f1513f2403402285f5139244bc0de82d105023f420decf15141a01141018fcd054601246d381bd0c522b92091c049042606f2049c04505e208fc2fa81231f9e024c16b82dd1b0a24e211fc4990936206c7a989f282470b2478a80450bea3ce43b7868d057e39847ce81231f9a158425a89368247048c11f42bf859215ec09d90e913f228342b583cf1979024e16d8fce808b105c1df8fb91e2a361c0228021026243a41ef82bf13f228345008a070ad6126c2958359072a110c1a38092857f3c547dc82bf008a09c61708ea90f121bfc010828506363f34138431b85a20c8215fc2bf0262361c874826505830a7409880b71156435c5b340c99f32032215fce6904f704c46c38f15082e35a487489c90ac2270c1ef89bf06362702022c2a3008a04ec75a404582620a8c6c18045014a42d450382810bf63062138c0c514090116874804504cb026c4e48645014a0e6c4e14045854602dc30981611c4a09e404a87210c260a8c255845f04ca127c0228416847f32dc493423185020b241128cee8357192416e83231bf23b3437e4199940a27ec2c18a0682bf05fc6fd403d885e10c40f881f304f500e6575848509060fcc1fa815f057e0b04117826104e209a4570803915c62ba418f817b07522b2c77a8af303ae06640d88af10b76145c01e419995d20fbc1fa8199014e092c55a41998862108c07180ff01c9057e1f983f504622b9c57583ef046a08fc0af8ae9156a0a8c053415f87522b2c120815715e900e61d48acb1b4e0ebc1d48acb15ea0f940b88199034e06ac5708ae915e213c46bc8af10a2e2abc00e8aef002a0dbc298874b0ea21a6c353815f050600e21f2c3a91b262b2a1d7c3a91ea22b2a1d6c5d90ae905e627a81790a2e14ba1d4c3a904ae2baa1d4caf507522ba43158af68753092457543a78a32263437a858a8747111434a439d85a2381a1cdc44305a241721c5c3ef1ff50dde221897886eb10dc33a83b486ab1d041aa8ad9172209445da437386e644141d14373a20e11ca1aac74115b209241268b92869b05344da434985c62052137c43b04dd0cf61858cf0802f005c1a6413d803204f219dc4f906790cde3078afe8187124c061414183960502178cfa300650a667c7803282db09cc0b6426588fe405a123c3e70ea5090e2248d9c842b02bc375420b8932278a0cbc4491b3101060208d9a83270b8c360418d81de12541648c14830319442f9415b89420d5209ec4fd080204f2094cb051e8209d208cc12902320ebc0bd818118cd04a60948ca3030a06346524129989a312c0c98c50823305cc0bc8cca821313ec6a8408d8486102201ec20b0c3a056a01dc5a721a900ce0198137007a00ec04687cd0066115c17887d1021a1f9409487e90b0622b43219101077e1f5c3e291030ede3c0a046c08d0212046410a812911050466019849f011a00cc178821502321a2443f84570956065c1238f831c7220dc435859510dd065e19f8341077e0f24261819710d5091e2c18645067e091c43b849d0bea21bc03b91030ede3ff2123c7a908aa21ac1bb886e823304640194215826e00ca084c08d006600ec09b8852811b00cc01d808d021211c4433411988ae1c02084c08d006612ac0848f8305e2046409488a90f7a16ac22b833f09c6135c88e83e5042a12742ba8701026a18ac2b5828d182d08562d5833f1d4a2ccc09a8fa7187104662558f83067e002421287270f7a232c08c90b91152225c4018051078200d41f484c11d4a2d92046c08d006604242558f8300760bc400482150f4a218c08c90b910ae21543f78051078200d41f48b22842b00cc08482e30602115c36e8b33026a3e9c617408d89c6199426f85ab0b520bc42c18033166604d4046419780fa0e2a084c03300760bc40068009021220cc0868feb0252213c17185830c8a19ac3c08df3100e3c0c41f4129a1ea00ca086c4570db90426019803d00760424086886705be12ac1f88ecf0f0e371424f8b4701d2365a086c4570956183c3418ae51955042601990f505be00cc22b84ab007a42d40848cab0f7a00cc22b833f1db622ec24e861f0e0104264568643067e2b9466e8425117612642fd82d1050219743bd86ff0642081c41740c589320432019c0330076217c06288c7061200cc01d885f018a231c179887b0c1e0bc44a18ecb0d021604461864f095e0d0c1f880f5091a229441384a1078a22d42e1875f1be617ec7f240c5806600f43f084e309be135c33280c510f6042409488c30b52065c7ed88a50aea0a5c2b5884705d635020e0c2971f5d065e01980c510f600ec177885e825300cc062887b0076217c1778033018a21ec088c68b1689042601980c510f600ec42f82f10b06103c46140c5806600f43f0803b10be0314171833f05a2042445a84a119ba3e143da809b01560a348728e970df6104483d41098c8a226408487b4821b0b4420941098c260c047c18e25053a))))) (q (q (q (ReplayFast.packedGroup 6 0x18b42c88a2f07e608ac00280b107b917de14088f48a47148c47a45599bea413a29cc1450286087c0da4523850a236a25ac5a700663422253c09b214511a61438e791de5102637c85690c810ec622e804b20890cf63078f5b0ab10cde1e8905885eb0bd47d8430d826644aa17cc2dd05cf0b2430542b3853a184c31d4271861e11a20dfc1bf1b963f320dfca05040a372c4d94175917622e4007413982ea0462095c3bd0065049615081391f590376307867e81770b84224832301ba30c205cc3b1024a259405c8c71121d02e605c8a9b01762934092896505ee28a41738609056643ec54b41258176293405c8a9b05663dd454b40bb8176049453081bf12ca04ac72a890e82570acc54b80bb037e25946df8a2901722a6c1709136824f1a2c6ca412581ea04947b18964824b02e454d82b3152e04944879099224628a2092c2a11f5d02ee05d813314c102ee05d80b9061903762318d72817728a405c8a9b05662a5c06e8a61023e02ec4b240dd81722a6c30482b3152e06fc1708965060e361487d890e81774264097890e817302e44b2812b14c202ec1798a4c817702e44b2812b14c2228444e86850176243c7c6833713ba0be47028a28817702e44b2812b14c21a1430782a705662a5c450889d1c0a28a417c8539052e420c33c8a750c9602ec2918e4901ba402c3b880050d0e09c44f089a91eda2a8c1f58035164502e60938a6105fe183c3428679091611e40928d6d023e02e465c4127867a29341628126867b0c2c1d88d6d023e10ec19e8f2e87630ec453042b3856604dc53043b185a2049e0df8965024e44a454d4127824e28a432290b2837f06fc514812b061b049c54d4209809610220dfc12b216a2a6a095c1bf15320acc54b820914520b7c0958ac5149904ae30782b3152e06fc54c812b217d08261598a97037e2a641048a4d209204ae2c085a715220f2c09590bd13e508261598a97037e2a6416d80ef031a1afc104830d121d06fe1d8890f1bd226a414582b3152e1254168839b037d0ec61598a9708920ec4233cd8b0e6e413a1d8ce41037d0c366e589a885670acc2388a9a8567049c85a8a28837f3a345264127824e293416e81bf0566243c4b28b21061a2a5c65b89a904123c5454c4127824e0c3454b4127896a25941718127121e0b441d880ab0bee119420cc28d1b85049e1868a97024e2594171841887630c041d8890f016e0c3454b812712ca0b8c5728131186618ac33184a7181d0ec61d88467102225947048a97026a18522fbc2d105c6226c44f8419121e133e05582e30c8a43942fb85f9051a1bdc37c86fb1bf2370c6c58d671be6397c208860701d603b484690a70fda36642a8801b0022133a20cc2d10602105c57283bf1a350c3624a830d12ca0b8c4958349149a0b44309860b0646243c71284a6861b0acc4088a4c85670c3416e81bf1b0a243a0dfc2c90c162a5c32484b512ca2c846e0841901de080c14886ef05760acc4d48581037e42e40b081ff153201a42c18a908763119c16883e5152e04d41d8446785ba0b8c526881112c90ec624f84571b02130c54c864507be2a442c183b112ca0b8c23389848c2b182c54b8e771532081c4f9460b8892413c3a186ff1ac9129e14589a88763228444e84a70f0e394c1d88a970c16413c48784470e1a29d21d8c8a1113a0ec448784590ece105a1d8c0bd1522115453a8359094e1e1434e864508960ec41df911c8c17129c3c38e530911129e3228ecf0cd628a416b8333817e0cca233c2d313e50ec61d583b108ce015425390f1017e28a2302c6450c1202bc1758e1d0f021e0c6f986e90cb2197c8548f288be7160c322849b0ad60e54881870f0ede351a2e1c14902862e9a2e0cb611916063c69945b1889239f21d4c033095a3b4a128c3a919e631cc1288d028b53012c22e841d208e3f722cfcbd3181643ac6ad85959892096c5c543a9875231f41228d168b27007428b8f1e88d71d3c10741758b2611ac0d28175199a05cc656417582ea329a2c9cc7d18d606440bd8b43034a314a2c7c46b18fa31ac0c88b4288d711ac5ab818516a511ae0c5846a8b1b31742c6902d19b1163669e81c918d5162e1a08343076a00ca157cc59055e162c0e481d718b5162e63481d118a90abe62c8eff03b20aba2c4c1af1b41161e1a0834300660f8472d4585844a443a27cc4f90bd10dde24b83768a6314c463a8cbf038e3322298c531196a074c62b4531839a072462f451997c227f44f883cd13cd13e62ce80330b25137e10c82f522491326139884c8977369c723427b975209ec5ca44a5813e027224ec22519fd09367a68ae5014d054e126815304ae1b34239415382a6093624e84a5180a09241268bc102ae3022252c237047608d46148157178912766068c030e3609040ab8c1888ff1364274860088e709546068bc5049e2e0212ac473178609545bf44738492092c5bc42579ce211cc12b824d178511ce60c824917a1054e0a981570aa5054e80984d502a511a66828c7f08d209441278d1f0d9a2ec2234cd0518fe08dc67a44258c1e19e220dc23d1815105622b84c28827125433983d11d89103e1a9840c8813117475b4401892a425a1fcc3f90cb10fc632782c287cb0c9437b86fd075f1a347299138875308dc11d8ca0873703bc16d875706450c7e22f8e6e863702fc18689de8283) (q (ReplayFast.packedGroup 6 0x4f66c7858c821307ac084813d028205c46c941419f16050c5b08d390282020c043838d067e30fc22790011d41050604380731a5e2ddc00d8140827b04245b0802519b204f40b881951b4234ca09ec13d2216073c0f28d790719073e69c8d3309de33642dd823316c2368c69490ef002a164c65881f10bc615c453c41419b460a2469480150e0e0cea09eccd916c234e48858d330b76050469785eb027a0e3461f844f1bee062e4fb83c313fd050669c8d3309de33642dd818b06d201d45bb8f67028232c466181f11a763dc43a7820c8317336469c8d330b76368c877807516ee3d9c0a08cb1198607c42f189ec827b368c1448d2907322792084cb611a72322c09e8cd9031607540c381090d861b5c0e78d2f0b7a08320e7c01303aa061c08486c50d4e0da47bc807516ed062e5b0813d1916004c66c81871a72075408486c50d4e079469782891ef209b209ecc8b16c234e409e81cf1986062c0bb826e831734e4645813d039e330c5b0818b06d2073c66181e11a76004c0ef8b77003600dc350869b131a09be0ed8cb08317062c0f08d3b028e34e41df85af0512162c1378d2906a237942f08083134a0104750426f851234ec69c85af0732267c10f8a78827b04f40c5c0871a5d05ee2d68992827b322c5b08b1d077e04f4694817b02e217040bb818b1bca0e141be8cb11a1e3ef4290826f0c4e2daa0bdc4fb16c2004c08486c50d8e1a9c399817b0a0634cc1b885b90cf214bc658851307f505ee5b0835306d200dc00d801d02f504f664584fb16c20db41cc833b027a1c140bb8755196215cc1fdc1e71a750fce3998f711a750a261b8836d1a663794694426d96ee01c461541eb80fa30aa0f2c085185505ee5bb81e519610096380802482d715ac49741658d6a132a08bc64f208100960bd8024811307bc2c64025804a1b7437787eb0436336404481650602348408b829b02d60b8c1f9416b9246081449a4165811205ac0f5816504da343c14685f684db07ac0b287eb04da09fc19186f705120fec3bf8a2b11ea02ac81143fb953e40ac51943cf888a36d2144c9c50efe282a0f5c70903d505ae3f58971216a25020b2c12d00920a8c7518eac8113254c0448165133244b4215866282cb184c18080f504360f3c480887b10f233641fd8695196205ac135897d057a37540de86431d0229a2044c0f504360f3c48087eb14de33642d58b17163628640578609051205c42a4820f1a661b6435a869709960da4225843b02ca022435d8da30842322c28a84f50a5910ee031816316ee057c6584289943224044cc82891cf50f3e43d8879025a25dc39583ce811334a4877836b011234ba204c4cf1b76383c87243fb9a1e38ac1fd828f12010fee0968977079f0d44397426da05229bc1758a18804b05ec01241eb8a4639ea0ddd0ef1a6506167b08a7f079e2a4a0bdc11d18550596531887910f6296c75083510875009638186ef03d630ac096840902ca1944529821b1a42336429c8025030a05ec4c841858c26086c2a4829b225a0fec0b09117102e10ac0dd850f1f0202242f784f882f7251446d40258c2609b46878e2b032205ec0c280248a73240429c829b0e820fea29cca531a422664136828f1a1d0596615812d0e3a40dc14c860f081238642cd8e9d0c860b5c0b283230e521be442e8a4f1be6394424d865f0ad23c420b2c21b0b360a6413f85230a920fec29c8f110bd2141c04481651c911ca60778dc31b8202bc47a471da06e30ac09687290813254c4a588d1081219444b8821b05ba3364690871d052209b4687440992ce40dc307894b0fbe1f844a989411c32166c16c82870c863944191849b08123c423a0c5f514c628fc5378f9d0ede126c6dd4729947e381450c46518ca21ca44a9472f94c610ec52d426d84da1a54658472b87ce16a234ac17f02e605f4699869519151ca618a8a431a4110ee21d8a688e3b248c14d871b851a343a384c12d185519ce3398ee31c811c0e36e8701826a30aa37ac49b214d00965b08c8b004a32c2377c13318551bae07790348dbb15ec69c86558dba28242b589f48acb159432a46e9878a440a372c083185506a60d48c248dbb15b42b88a9c8d9735e46d3856e8d8315b42b889108d7315b42b88a648be70f142f9469583622d82348c7731fed1a261f790111f8e10f2343c3511a890f261e483590e5e37841d5418d85b6063233fc49b223519d6340867488eb11d4840426f886209ba33cc1831bad02c632780b082471a0c091433b802a0cea33ac58b221119be0968b668cdb1a04517466789ea2d8a1d3c3a5074d052e0a58b228cc31c9c33890488c1732cc1ca860a857f0afc4ba4659851a065a20cc0ab0831182e1e0872e8a47182c2914657a16a1582328c31512763482324c5fd0bfe12d485f46418b322ce231dc61308a20a6c7f6461f9bf20c8c20f84111c3d187614890268c2b0fbc8308daa876f0edc019460b850e0a444c4446985b211a2303c5f51f6917e622183c10e1116460198f3e88770d1c69443ff8516268a000c4cb1e3600021f9ca0b040a26da072c0b5007e039205dc28701750f763098e24862718ac614430b9d220ffa161cd0b063a347208bcd21063a343a07cc28d1c3500ee189803b1e4e00cc79d403b862600ec036843b022d02c618580f90585001614e803308be1a0430784af0a8e) (ReplayFast.packedGroup 6 0x195463c8c871a1610141278bb285632824114c68b004907f60e0829708a212843098de50c7a101479041c193a21144250848121ee3e74111876f038217d46dd849b13e9070614b8372837f17cc2c19119018d06661438d6a831b1254164839a824b119423182b0824734547504113824224e2063c125140604d40918113024a280c24f818d1266360420a90e9140e0b8c32283df017227ec0cc80c71d7d06360928a030242127c411882101961052091c125223e280a089c1251406447c0928a03093e361c475818d139e0b240918933024203c487481050226112c04d84691385048e0928a03031a273c6c388eb10423bc413f828702461a0c15f89c2831b049487a8a02824b0494499811d031a04945c48932831b049449989cf225206344758a07037e0be403b41bf940e0634475812512660bdc6ff89c2831b0494499910d00aa208c410870d00ce27a405c85930c1627ea092c18d140e06fc4e1909911d6070403b84950c0a02e409290fe8383063450381bf216a270a0dfc1bf03fa070403b41fd83fa23ac224904f0e861bfc0c690e5140d07f60c68a07096612540fe807706920b8c1d78077053a117c30982d11be20c8c2fa828b056618f4569802083fb0a747ef41bf831a281c7ba89ce831b063403b81bf061a270a0dfc18d00ee0bcc4e7868504c208942d18c0b0e92167a0c6c18d1386125416f80af1046208416882811dd60c8c6e19021087e104437b86f908de1b9c6f982670cba088c2fa866d21fe02e20c6c1fd139e0b6c0c68c4f11d6449c0df41fd85a2125481c8a0520920c1430788231042169c2d089fb079641643a186ff1c7e008414d83dd142a1dac0b0821311d608a40fe828d0ab614ec2a2850f207d12ee150866e896b08cc0e481d7198d129e25381d303b22ff2253cbbf03ae2f3a239c473094e095a0fec4b503f912066bc84ba84a7112424a85370ab6092c129852280d301a42c843bd89020ef21d3d019074e092c11a8b8c8adf05540ab856e81d3026c07481048b73114407f891a874717ec04f83a2808f011c4bb45ad8bf63e9211fc56b047e3d22254c4a90dd62be22d4c5b919a9164e24984910171011e05280468b1f1a1472b4047808e35da115cd5b1e1608aa2c5cc210b7e308a20dcc2b0ae62f4c39f841a8ae730ac7f88b8a845f08bc1b9455b889202ac34f8f368a6f11240558e631e6d04ae0198069025508e65e08239178504ae26b812a86070c0c83244ef8a8e41321e2c62b176d097e220825e83fb41240fe43b7878a44ca0c2c185076d0e9e12483a6827b065409e417b89de05ea1c2c60d0709001629b8004899f0b4426745598306164a160cf910b5101b623282c080c301b401980608387194c0e1432585c60c921a4c2e30691155608e806502b107fe35e870b0e6a01a42ce804909722da40ff413982723dec2c743af8ede0ebc3bc44df8d16137a192c32506931bdc1a48d8b0d1a11942318f9a8a7301a480e452d88823dda058c149028e02c44284523892a1562222c4950a450afe15f84450065148e87c8f3883fb0c3c30d816103fa3732222c5a7205d0e8674983a08887110c2224521818a158215fc30f057d064e49d819287af29041eb856084ef09dc76743c9861e0f22156c0870559064e0c989571439064e0c989471279145627385830dd21dba281c2df015e4082085c56d040e41cc08584650d9d13ee2fd8fd089f324bc33f893088130b8c20444e78ad61bd2246c1310e411026204846508310fc618483f0888b125c747443b964e2fdc1b78bfa861712641854151893e04840a884c287e73e542c643b587e60ed2217c4d109b615f21e0c427086e3d6a1dbca9515162a741e08aa4876b34ac5ad836f1a4506167af818486eb03c455b434186820d0c1db4361876a0dd41b089d68843002c053426f84de31845a5818f19a90bf617e82be87f7020c61240278046009a0f4c07d1849079e30781e91d61078e0f381e30cf904ae2738343096a04aa1f9c3f31a4a0dc45ac43f386d60db45ae43c3874e31bc11c8b90874f08dc1278ba4872f0fbc860417782ee0e9a1c9c0fb0abe0d421c2c5fd1b6d0df605588d486bb12c464a415982b234421a8c397039d0cee21784830ced0a260ea8d3084df09bc59b8195190909be0c4818716b904ae1a0812a84db0da41a9413d86de04f20f2c36906da379469341df8ace073e08080fb0919062e0a3839318ed05060428c248213006c02e4089833e3682012c025021207ac3728ef5011104f600a84f301333de478d8f70811333645b08b19163a322c0098187039e34bc09e8d330b7e0dc427a859319620514044838d067e2c14284812902b610e41ae835f1b1a35dc72c897b0daa02642f784ec811304f46998b611916004c0e78d2f06e233640c384f50b7e164c65882751a52077c0f2808916ed04f60e78c8b19b22d8427f826d027a13fc69781410af2353c2ad8d3b1d8e16dc0c5426d89fe073c6458b611bca34a409e81e59a5e0a2466c81871566006c13641cf96c233646458187002601d45bb81cf1a6613d40ef850904ea0da41f38f791a9e0fcc35441df991613d45b0801b19b2061c0098d2921de3de455986a10d52163434d873302be3dc465881f11a75073e6458cd909fe175c1c085791a9e34a42ae8d3b09fa330c2c685551ed505060c3854b0041))) (q (ReplayFast.packedGroup 6 0x19c08a87c5014a233416b80f3022624a46ff8927042e3a840b481fb1b72080208ac2e305d20bac03b8115045226e208ac055018e029408a804501363ebc13f9092822b448c46f40f380ce05240a387c301e60ba416b81268227019c08a82d7022605240a387c305d2049e15c880a822b015406380a301e601a2089c055018e028c03440f380aa031c052809b00ce01143cd87c321321abc0cb880504fe184c7e040678cb6015406381130146026c022811d01e61124827873b1cbe03c405480bf01a6019c08a82d71e5620144038eba80cf02fc68a80670066396414188048227047407880551e8a031a088c5230bea3d92079c055018e03cc0888d71165d04463ce879b0aa903ce02a80c71a2a0294051879d0f36003a070c11d01e2128450981050f3a1e6c0518eba819f01540638cdd067e033c3e18f52819f015450d80c6816b0254776405580aa01dc4098044813b0b8c170892680c711042488e890e76397c1e74055862e168c04e805500c602d40228491125627341768211052e364c2394063813a033c14a80b708ba018c07040cf813a184c14b8e87016623bc02286450bf6239c2208491047d02d6322809d05ee0154496813b119a02d4089816b074502d626f809d813a182405a87370d1a033c7398ea912fe0b5c2c0853901e6160c08881139f6624da079cfb31261033e05a87370d1a027402a8fb31ce624b205acd5d00890276403880500aa26f404e85610e56237c059d0d120fe011204ec09d137e01544de804508823d2439b868d008a14d44bf89c10b0214e204ec9bf00aa26f402284410922180c322809d0ac2415c7a485ad0e71027622d822107ce1a2c2a384ef0bd2155c5854055845201142488055080e1ce429987370d1a3ecc04e8e731cc224a47d782a1029e233204ec0450922249c05e80451f5e26fc150809d013e237a02ac0cf00aa088405a80450d1602cc799892f094a2332059c0b51f6602cc46640cf80aa0114248868b09be365471180bd9d2a011205ac2a100aa191411080b506d20114220849109663ebc05e826105d618240ff85191cc902f6110868b08be0fb426f86111b2604e401040b598e2011449783cd018617d434583fc80ab0154031d0c5008901560228441092227dc04e83cd068e030c25b85f50e7639fc04f88ef08be0a841bc404580aa447c05a806305c601543228457021a04d488082f121d215ec1df83df008a03cc05e89f713fe126c1ca80cf13a60b2455d84a8819f043409a857b08ae44041df83df21d2011407980bd1052112c171849f01ea0414040809b019e06642b040cf86021dcc59686631dbd02f687480bd019e27c205ec2e30c8a02f2079c8ef11d206fc47340cf8ad60b4465e40bd8b060d6433582bb0f0a11b434e83aa80c7015409a82d100aa02d424f8063019e115c26183df09f1018e02a8063017a0194019815102b20fa415640cf893e360449b40b580c6015405a804511e102d602a806308ae20b441780b513aa04d473b910113f2283433980cb127102d602a8063105a20bc24f80f5016a24e408990f3020902d607a805500c6115c24f84ab06fa031c16881351cee27e430a900d184902ce782892880c711c402ac063126a015406780770166282c17989d10d0a183c4768825104e3c1406384a1037a0bf2059c05511da02cc4e28063126a033c03b81331bfe27444fa849b0c0a049c32a40b380aa018c49a80cf056201da031c05511da2094413811d00c636fc4e88f050246031a031c11d104a209c79e89c5225201544768a0b1bfe0c1c4e84055904a209c09680630e1a3acc88680b31ea627d44f5805500ce031c4fe85f90062117c06f4063926a03cc05280c7014204b44128827130212ec3908077138a018c0628a0a80c703cc0508825104e003c031860f095e209c41284bb00ee04b407980a113021c844e282df001e02d4518866f1b26117c05280c703020d8c2d383bc830304b4518802104fe20944138981030228247e6865505a213ea0c0ce8d04360b44002826e81e704b4412882708be3c8c4128827025a27d4337827f1ad2271482380c70062012c4c0806f010227ac0798fc30886041411189fd08ee0ee410a85a71415041e0778e0c819f23b408380cf128a2742083c317020e0bd44e240cf81ea070425788ed0156041c412882720920a3481c8a090b4a2354168830d018e00841f784a108a21da471f855f0b8a060472386fb013613b472f80cf069e416a0e0c317020e0704505430d91da24d44a289d101560c5c412882703820bd446a8a0b138a031c307829b060a412422886d31cb2371c48d42f58382282c4768935015601dc130828705be376416880c70646370c22886f908ca11bc6f990210cba17d47168654838301dc0e090b513890706322893500ee23b444c81c1018d0ac618b85a304530a5c17a41c183820b4403b829705963ebc4e841c188a223b405581c100ee0b8c1468dc30646119423786f90c3e37cc04d891b03fb17d46f841c191da07040fe8f89056208a407a84ad052e114425086150caa342c1478e6d00410ac60e082ed052e184c412882705623ba432a857b162a406a158cff90caa15ec28c83eb1a5907f61a281fd13fa0c344f582b106b2160c3b689f4861b19147748a090a2a27d20fec1c101ea0a5c22884a1090212b40fe8ee90c2a) (q (ReplayFast.packedGroup 6 0xbcc81c8077126e0b4482787430dfe38fc010829b13b5017609982f7008a1124011893913f23f5c39c873b0a66397c6cc809b1e12033a001c00300ee04cc11480668007000c05e82e700890046364904e800702f403380450892008c4ea80b301561d6c001802105220c9c7e6912713a5000e02280b3017a019c224846702e2011405584490eb61abc406880900462754742810f08ca11b407680eb1d121cdc06b828d01a6035419380110036080c00186930d5a1b643518f7900ba0f2410640bd817a0b6c0558067008a112482787390a6603cc21580cf008a112482787430dfe1cec72f802313aa449c4e984a109020b441468e3f01aa0084018829b20f103ce02284490046275482787430dfe449c4e982d11c7e0ecc01040bd85ae019c1998067004624e489380b3126e0114209892e8167019c01189d51c8624a2056c6ff1c79019e05e8067015a02cc4dc80f32252249a079c94500ed02ce0568805100e02f4257806700ee011422480f500b2249c05980c707de1284228828d209e0b44849874301361bfc0828f8512360c8c0428071094617fc2fe82d706ae045a056c045089219ec05640d18292051c1f8880a815b019c03b8287015a011422480c709420344078811d020a026c3d740d1808a11240338077018e034449784931d121cec72f8ef301361d0c37f8287017a36cc49484a101ea0fbc25782d10646114416b89cb07b6045a068c06700ee0114168909a817b019c03b802313920114224802313f2124c744873b1cbe3bcc04d80bd01a22e1406340d1808a112401189f9092603cc74440bd808a112401189f909263a2439d8e5f1de61ce46f9845b017903061f39094817b026c14380450892008c04f80c70942246c2fa8e3505a2275477580f50ff224e2033c1330046030403389c9124e201c40280f105fe163c87e40678266019c0688111094202f2088c04508920442068c04508920344088c67b018d03ce39d8e5f015a3b62068c02300ce275409984a108a208ac24082251dda1614315859e8183019c01180450182034413289d481a302cc06384a10266019c05ec68508a202f461540c18266019c0118045139226e43428c2b0182031c6ae87371b162be416b82ab097e0cd40f08bec8183008c4e486850942114405ec48117a608f42cf4067804602f4033811f05e624e2033c0450892019c82787390e7614cc72f80c1019f053c06340c1815a01142248f0901363b5a05ec0450892413c39c873b0a66397c0a780c702663c2404d8d990506019a04ec045092a008c506900d07a20e7c67b83f880cf008c17989c880ab0d241718322804701140338449017a01dc0118055018e128416886450221019e033809d019e233205ec067013a1f0c02a80c7017a411c46640bd80ce02740118055018e12847908929008a112422886070b8902760118045013a03042249099092a02f406881330c8a015406384a1008a114414b85c5090217d412a852281a301140608449209e1d0c37f80f2818302740118055018e12840228f85067e125449588e110163d4a04ec02300aa031c25080451e4201dc1718495075e11440fe85c4804703fc01140358bea18ea011c055018e029404d8067008a00d4054809d0892008c3e287c31d420304493828301a6397c39d8e89092624ba011c055018e029401a809d013601140688115024e3a84060802315a2044c1214127808a203c6cf881c822b011427b880a81a3015406380a5006a02740229099089202a4068880520ca0b5c176875b01e7439403b40d180aa031c0528035013a011484c80d1092626fc40e877281a3015406380a5006a027421c809b008a3cdc39d8e5f032e09fc0688773068600cc64786590d6201da068c09b008a015406380a5006a027479b873b1cbe065c13f853700621284215848100ce3bec32c828f005601dc010821d0365027621c806700aa031c02288cd0f3a1e6c75080c10046237c47384931daa431c22383bf07a223944778547072100d604e803500aa031c05284a101a203cc13f811511be0854111845109023bb431585fd0835045613f8045052e01dc1a48e5c81e7015406380f3014a03443ce8ea1013a0454606812711be306c55c8055018e029425083ef08a2184c2408d612022095c59488e5080a18a4608412780aa031c2508215047a11442408bc2822b015406380a501a20274022811511be1dfc140873700ee3eb4473833711dd0456068803500aa031c05284a1008a114424082570bea12541d78df10e4a421c03b88e104920bb45e340d1813a00d404d8045089202ac12186af01a200c4089c27f00aa031c250828d051e01dc010821d0672044c22884808227424412b409d806a03cc02a80c7014a019c02288cd0f8a1124750809d1d121cdc39d868d1cbe1914022806700aa031c05288cd0892026c2508669083e182422880d3124e120413f828d051e01dc010821d02cd027624a8044806b019c08a812700ee027402a80c7014a233414687c505ae03cc089809b094201142598ea102d23f14497892d092616c40188035086a00bc0108427086e084c0208dcd09021a242e881b6824f01140338055018e029408a88cd08921f14079809b024e3a8449784931d121cec72f813920c6249a09cc04500ce24bc2498e6d00420a3c2d880351f8a24b2093c055018e) (ReplayFast.packedGroup 6 0x1f2c323803d0f2a112417c85230fce17d43408716822b050c0a48117025500f6323809b014a42c43ed400781c2001c83282d7028e050c008c2d10021001e1a5864308f204ec83282d7000e1f9c181884d0502001c3f382d10ec60c8c45c86fd1426394c24487ba800f0b44003876304fe0a3408a88b9014a1eea008c3af092a429c1f28569040603ca005c2d101c21254008800b02ce04bc41881390f4628943e582df015e38cc01e8fe110b504e684d80bb0f9644a4432412f8022002c0708861092a435c3d184491d121d0c37f81388017038407a816b025e002c13f828109920c04426400b81ea05ac0058ea70fcd002e16881470292001c16b82b8800f12540058007064638cc37c86fd0eae05d46f9909d08de19747f087ba825f035c07084b301ea05ac34782d1025e01540cc82d1092a002c003906506021f2405d80c51c061e547f087da8333051c0a48307057104be16880e109d2050c26c814904fe0a34140825104f617d430084051c123374097879482d7051c0a483f0802305ac89480d701c212cc0a4868f171e05ac07080110332102c3cf4199944a05aa0cbc2d705b20b740cb8d850f75065e0a88d430f3d0046224828d10e600420b5c0e1028605240b58181831a09fc164910500cd05ae07082d10fc605ac3ca828d089236cc82780110f8e1d0c16b82730dfe0a6c71f87be82d705ac0a2814903020b5c16c87c70c3602dc13e41818fc60b440058149000e060486b87c90462001c00590d70f9218ac1518fb90f7e1f6c1bd8e0f041506060058149000e435c5c787c882d70a9c07084b301ae002c0a480070d1e06040b587e705f21e5486b87c9062a12720b5c0d701c212cc3478945032e1eec03385f5025a05aa0cbc0ef1bd5060616d82dd0fcd05ae0a1814917a6302c1228c48827304e40b3c28d0f46435c1408830827340ec001412f828a05243cf80bf1315038609780e10272059c89487de82cf051c0a4816710ba03d41f84167928a1ecc702829282a3186c0a28149062202fc13e413b8c9e0d2a095c143029204aa09cc0d710f204be23880e08257045480c410f81fe3bb2070c10f01c2115c092c0872201043e06b8879118a043c16b82e305c21f7c42280bf0223184c835410f918a038410180d710f2043c168864506421bdc37c868d1be636b414987b30c3e026c09288a30bea410a087c28102222112070c10f118a035c43c82d101c209fc0a38143029203cc2b488a30dea1dec37f8e5d05ae0b7415c885c824f050c0a48116824b0a4c3d98e81224222ca08bcbb70c562e9a087c0e1028e050c24f80f3021e03fc2e184e909ca1364300847b0c5609d426083e30ae9043e24f84e909b2043c22c844d0c02045a08fc4e509b215e2070c147028603842988002822f10842e1410f89ca136426183ad098903860708143028e03cc0a48373022a03fc07e810e822b050c0a48113874e0f0a088c28d21ae1eca070c0d710f20b44274814309b20524070825104f61804052871b0f6503860a38143028a038434781190baa03ca087c49f09ca002c26c8105049a11fc1d6857e81e70abc00140e1828605143fe868f0a9206d206bc2170006051c0a1858d028e050c00182af09b21394345857681a3127c0908f24813b00245c14033801219ba006c2cd088900262c384e309ae15d400482f10b0e13ac0958fa70d1e311c04280710681002610b8009001a00cc7bf858709c6135c2bc809d000500ce7d98133006612b47d782ef05420a5c19a86350c4a32aa056c743051a02b2067cceb19b2031e0ec8c6a817b18041b940b380060b54012409d9b4a0aba03bc4990bf600f202ec4b5046632ec0e88cea808b011460682411831011611a823b185100f616f8ee080470b6411283230dee1bf43768e53024a3a22010c11d1e79000e01e80c70006008407a812d12ed0086010807705a200f406384a100061b2c7dc80a5025a411c6158b81178a0524315808c804300f40638003014a12843b2812f04560082001c003007a031c07088cd0046011402e88df17d63814470905105e6088c03b82d105020b7c8618e210645017601e80c70942114424080030046183c07088cd0f361e741f780450eba01dc168805d11c2063416d827f04e1019e24a911080bb12bc07a83051fcd00f60118003008a11046ae87391be600f42fd8fb511c2016446688e705e601dc16890c3198a237c81c88ee807b01146ae87390a660fdc011805d007a136427480670c02170a033c0450136185a02ec12d07ee135c271833f00660a647d385770762207461c8347103100f62fd80450e8e026c0968eb9097619bc03b8d9305a20c4c2b940238006008c41688f1208e031c2fd8023000623c4096804507ee35743a3873901361c442998df313f20ddc04e824713dd00863658f068007000c0338023008a00844fc8fd70e76397c02e80c70046204449c83cf007a01da02ec02300ce000c4088939008a27e47eb873b1cbe1ce438884930c2620b44178451007a01dc32c809b1f12246c1a284a30d223fd4500403d9cda26ec02e402180ce000c40880f5054e011422480d1004200f424784a11d124344063403d8006193c07a83a9008a02ac0339049060a403c0fa8715044e0a9c06887270ce207c4218842d07de00f4063827f1d5600c4017800e8043186c02284490f8a)))) (q (q (ReplayFast.packedGroup 6 0x299453383950c8a299424d80030d723eec389877705aa197a036c45722020f7c1df80d1123224444898645093615ec00182d30d8201b2068c13501a22a842bd8003201a0b4c61240d181aa115c880864507be0efc043800301a2032c4b589691f3e126c78183950741035609a849f051a0b8c32282d1083203a430f40d3803e01de03b8ae481a3050c0a3811f055d027609b801f803e0274057d1230ac1027600182d50caa02744b78a9d003e15ec69c868515563fcc37a409d9f66007e00f800280c301840ac409385a2009200fc09312de007c53688bf013a245c4a28a51015e04ec33140af803e024c4b78a6d059e027448b894514a20c0407a89b5069a187437d8e5f079e2a9c1f784a11b2631fc17186611555027653682cf003e22fc096809d053a26d41a68d93051631d2049c40b003f007c4b780931d4e2942049c01f12de158453688bf058e44a408e8aab0246398454e8aa70f02125c6f98655214d007e2b0809314da245c143801f19fa294200fca6d122e0a1c057801f15561824644401f94da034410280f5050e0b7c45e88c10c9e0c2415e822320e20a1c05782df0dee1bec6c586e71cbe41b4742826304ce03b4075851b003e10440ae80d30d320352068ca6d05be38545558309201e183c85f82d303c2333a049c8bf0126411c55340938ac229b409688bf013a26d4142906905be0b3c32a84fa811b001c823810f14d617ec03b8a6d088229940618a5d011a026c30b83b10a66131c533408d821e29ac2fd807714da04b453280c314ba012c22f8eb91d86037c4cd862b0c66000c2bd8f2d0d72053461f8c9c80ef043c003808d093e04c46c3804700ee29c453585fb012615841eb82eb1d5203d43c081050a66026c86d845514b9024e09880e080ef04c402384ab08be01dc2b08613091a35a41688abd1dfa04aa03bcd8705a20a0405790b500ee2aa2046c08d1b0a0bec04680931a861a3a049c1fd011b02340878954811b04b40688d430fc602740688d43124a361c04981c712de1f8c307817312da12847dc856f030218ac2fe90bf045a02320b9c2d10ac20a142fd844103fe25347f182d904161dbc3ba877b0dce1b8437f826304ba05cc19041ffa19625ac00182051c363ffc4b441c79b0e25bc04d80a5038d024e6c3896f092a0c3c6e58d690126249404d80a504460a2c168825f12d9071e564896c81a3071c18b89731192443434780d1014201820e3c3170cca1a3c0e381fda21a034403580070255071e0e387e3008e25b40fe82e10ac2038614e80e0808f3ee466e8047094507f629081c71ad2026c0fdc64505a237720e3c665062e04c434741c192a20b1c4a44039807207040e481c715a9070657d81cd159d06fe6968c8303aa334a010c4a7184a2f140ea8bf28013002401041238012048a023c009008d06f60048554837300241b041b5801218620c5c009031506ce004835c82b300240ac41a580120c6a0ccc00913b9065e004837e830300246e34175801228b20b6c0090cd905ae0048e5082cf002461a4091801202420a8c0091cb104ee00487728273002475040cb8012032a097c0091d6504ae0048e00824f00243b44117801235da07bc00901ed045600484ec801f0024007411185aa421a087c2a101cb0024003866e81c3002422c910101ca020420e40d781ae32141448cd481af035c0e981d919d1035e64d81d718cd02f60478f7b034a10bc2f240b18012137480984db012a0c140b6408d8162023411c40b196fa2dfc11b8b788117117c31e401180123cf2003c0d7000e022c3e780e100221e9c224849502860524087904f017a1ce404f8df310ea114448d85f51f6a02c44408dbb0496045c5d1410f800e035c04587cf01c200443d3809b017b112482787370e761a3472f80bd20c620d205ec1450292184c0a880bf110209e4835827f05ae2124069408b800e035c00887a701c212540a181450116026c79b90930a6e1ce413f8283051e00c46f988350fe209cc0dc82d70a922b5c43e80a98802000a045c0a90156376443a8451123617d422484951f6a214404588351daa04ec440408b8bea050c0a483c50892050c0a48ba3011502a613f812a811709cc16b8ad70a450046008812b002213a40a184d90292029405e40118022086c0544011800e035c07080110136029456488748023038406b800710fa117c27284d9011618cc31680110bf621d4206886d0aea0e046a6408b81ae038400382a30152022c087887d0fe2050c0a2820910e20f2c043814a821f21f410187f1092a21a42e3856d0005022e07080d7000e21f405482a30fe2117c27084d9021e012c434854f081e0f4c295808b10ea17ec6a4410f81c2035c003887d01520a8c315862d00961fc443483d30a56022c6a540a98286052405486330c5a1c5a054c0d7000e05140a182a30fe212f406d8126807b09fc6db4011828605245dd400b88920a347184007822a001c00580e109d2050c26c8149025e00f4008811b014a1804776401181c2002c0038115025e00f404d8011015101b6588806d0e5900460a381430292043c0cb80110f761a040a88b8f0f3d043e16881430292112422285f5021d02a616881670f461124827873b0e86397c37f80d31de60c8c054883105ae0442097c09b028605240c08ac902ce216c84980a50f4500f616881430292) (q (ReplayFast.packedGroup 6 0x75469c40fd8a92368407f8020814f15240038da106aa02f405386230c62177456e81d903fa03f408180ff02ba32e20fec5471bca3ea2053c5491b42029c6db83850c2608ba053c5491b420d5405e81fd0566029a0fec5491b4202f41aa822f222a029a0f3c07d023d078e26c84e50aea011a0eec4291d9107461658a40834f051c111419397b2075c5ea414d83ae07445cb414b973607245cf4137826e16f42d441379a5616ec669413199ae34c42da8d3480d3085c001822d00d20084118832f1aaa2b0a095cd89020a025465c41258c9e31da08cc25904b6321a04fca59013e23f2072c09b063d008e224802281b700741b78015210a00da06cc1e101b9029625c8c77039d01e6052862b1ba601e415180ff01fa040c23a80032006414a03cc0a50436069c3158dd303ce193403c80ff038a0842052c62f000e055c23886210c5618b46e980e50436079c0f1811901b6036405280a1004a11f40958d8d06c6021c0c2814b16460874343836f1a95046631580e503c6374c3668621000e0a9483b813b04f903963158dd30d9a055c00380e5054a41dc15f902f0a0e03cc0f8811881cb02943158dd302ae039423c8483091617b4855900301e5039685d80e5029a03ca08cc13b026d0396315842503e63ac203bcc1f184e2cac6118bf3027a2dc2023c143028e03ca013c19303fa361c20b80e515ca189407a8ddf093e04c403a8125000e009c3198d8100ee011c09581190546364c2bd808701e5046606c809b053a0a8c0ee800303da364c2b68fbf023208f20fecd8708b2105c072829d15ca189407a8ddf093e04c403a80d9000e3604255823e8327039414e81fd1b0e0c540c982a3093e04c46c08417000615ec0438d9318c5049624f81311b0201dc22c8003024a15ec103856d05a6335a11fc12b047e120c8528da8847f10f41b1802d06ca35f40438200847b26744cb89950c8a17ec63d40278262116424f84ab01b6009c08242118662000a0dfc1bf0422075c0e98c98834b03c40d242398612403a11bc1010daa0d42117c0bd045d08d669c8d331a5232c409f8b6084670b540014231853e364a089c113203108ae16882cb146d08662b1855701e5038e2fd80e2804f12140138116839b3ee42fa839c834306841f78c3e834310b421181a1071e153472741a1885a108c0d88081071102f61aa809506e502d61c68b0502520d7c09c406980d208642bd40699dea000c11980ff07e608cc118806901fe3bd419580b50aba01bc040857b0b9615f41008507034202f41358eec816b3bd41154069846603fc0018069066a009458181cc80d308cc07f8ef504561574003857b0afa1764283808f016a01a2119c2330d663c84119857b16060404345833484673bd4001823304620cb42c642338462000c14f8f4f1add08c62bd868b222508ae345857b045508b610b9053000508ae10b80f2838f16cc0e3402f886210b41fa802e839b07340e981c91dea2ef20e6cbdd039a3bd45df405d80ba1632114c4510139017677a805c844b07c407941598ace3d0c0794065800e01940ac42158aba15e20dac641090e1a042cc83e1186e19d41e081b481a316cc06840b1802a02c2091c11d024505262f88214807f04b401f81170256041208ac1490bde0452097c12f1cdd06e60808392800b001c002410b85a6042a0dac1b90369088e26c814309ca15f4157422185a21022023c131008d08261048b4c805f00bc007421d931e0b244ca4215856e15920ecc1d9159e2b6c0eb8ad483b308540e981d91601085658981d515f5032616884cf01924392108c21119cd083610a821d041a2cd210ec1d503ae2cda10acb511682074c5af421183b23192106c1d91695082e0e98c928413074c59d41ff83a632420e3c01501a106f600e85271ee506b60d68d9280470b1401141b385a618720cbc613011506363078648823305c408c84bd01b60a920c0cc6b1742096c676417388be373a0aec12b1dfa065a0a6c62b0c5e0cf209bc61b04f9047e2ca8bd2821f28fc5348f05120103b678288fe81931bdc37c8d8b0d1a37cc70980c881d71b54284857c81d31a0421240e3893236ea070c4891c5e1b7a06fc3ef02a2056401481b281a313cc1b585130dc502c6279836f0ab102be00381bc813b41842be403d807a246404e912911a5027604e890301aa0274481803d123202bc00f80df122a128422880030902034447d86c101ea12bc30a84950f6e4144643814d11ba038413f8281049e31e42b08bb30bfe4124058812681c3342c14d85030ac1037e00180af003e1b0406940d585a6000a069cd5d0bf640f2068c03d123202bc00f809d1206063413f86470c1e019c7028763051617d42b0891511ba11447d48d530a8a0d4a057c03d08e2246204ec137003e125405788fb013a448c2b0803d1232041c2fa85fb0d0a183c6db8914815f00f41798918813b448c2b08003059a0b942bd86c11fd100f604e89030cae00f404e89030cca204c036409d815e027400186c101a23ecc46940d1892a181201ec66500da00f448a80d1175e25b2068c10f09661994535868f05a2427c159403d807a199425987650d1e114c0528cdd016e35fc14e838701c500f625986652246240c34782d10c2600f420588d2807b38241a482e30bea00f4191406d813a007c22b80d322020efc1ef806d14e2) (ReplayFast.packedGroup 6 0x28f47a580b8813f01142fd80c3013e0f1c0768a3a813f01142a18a388133011404f8a59146e1c8c52d4097823a032c7254095859e0c92044c45f025d01a678e817a808b04cc034402d805a033c0ae8045193d01ee7a78fb680bf03cc0ec8add01f9014e02980011732072c5ce405b997e072c6644053829a052a022c1d7018d00de07f8015174d00be1f38274805b16340178d8e80570a7480a401d804e00f200ac1cf056e0292000c3fb003a34d466b802d000203cc00e8d3519ae036c5ba8015005607a45af8037028234b404783a50266014c0228a67203a079452e4053800200ac01b81411a5a321c0f48b5f002605c400e8d3519ae32bc0f281bc808b07b40d182c2806f0004643802b03d22d7c0098171003a34d466b80db16ea34c427a8165013100ae0008c87003a34d466b80db16ea00540158d310312050469683a5136240741dd83b9134a109c23b89ab06e20f345af801f00fa130a015c01d005607a45af81411a6a036c5ba80151a5a0e944d8901d03ca2692015c001190e335c0c3813e800300040158cae805b16dc095400199ae02246988001032a04fa000c01d011204c469880db16ea335c69a8001005a2d7c09e8da31a4d00b600a8081033a34b44d2815506d6349a000c01d011204c46988d3519ae036c5ba8015203a00040aa89b11a4e0e9409e8d2d01022d7a000c369003a04c46988cd7002a01340cd816116be342c2b0800109960a1c235401d803a32bc01680891a62335c00e8caf005a309403e8b5f032a00540fb8d1d010a34b42df8371006e0c74685819b0422269201bcd31184a01f45af80851a5a0dc466b85bf032a04cc00a8149133500b600e8225195d0076612801d0a3a00ac0798219038a07cc01680f5022900b669b811901fe2eca015d10b003b3094698801d00fa2d7a00eccd7184a036c5ba815f0da21ccc0bf8517010a34b42df83710cce14bc64384f11b4e34da00ac1fd03d22d7c0158d27005a34b41b68015003a047c06d8b75008a00dc69c404596be006c1018d271a5a0db400a85ab1a620e342f281951ef207dc0f8859b0d42347466089a70d56014c08182e300b500de00d85ab0b9e34d41d280371ef21a8435486a70d561cc438f86db00be042426683d5041e014c02a831d012a3302016c02b1a4e07a45af81431a7234c42ef85d319ae34d409e8b7500f63092015c21b016234c40f48b5f003a051408f8cd7032a025c01581410bd617940c081f9156207dc0f8859b04d6347407b82b905522472015c09703d202c400e811f005a00ac02283e7010a01a469f8169054901165af8b150089025e0f48b5f0162007408f8b13162a025c016802b0282011605e8c87008a03ca05ecda3187e07745b54097812e2ac40b785e509a20f9c1a94097828a0554007813b017a35ec251900702260f9c2278403012e179429281268163151c6f240378322061c6858589190d0076657813f003a05f40c18cd702c634c200ec11f006e00741b480b11a4e3794698816586e204ae0a08d2c816316ac058836d1a62050c6964037802a004c0b2401d803a047c2d580370d521ccc0958d31016205e40b2cd2702aa321a095c12b02c7177469c412b99ae06f4095411f823e1524698411f83d214a406d8b75043e047c0798c8719ae011c5af81b7008a07c40428d35027a349c79881630271050e2ed8d38823f047c09fc1e916bd047e09f8d310b56050c69380b1023e32ba0a1c143027e087c2d58da306d205266988cd702e2083c0b286d8823f04fc698821f19ae052403a8d3916ea174c08f4149802a04fc698836f0286087c66b81710b56179408181f916e9050e09f821f19ae16ac0a18caf0336342c18e8c251a3a02140fb85e4828734c40588d791a4d04fe10f8cd702e2152c0d8819f1bca2d7c6578d27003a005469c85cf0bb634d46968f7306da149a095cd350b9e34e208fc13d1a69040e10786a51ef1036e0388c24812b07b468e4045802634b42d58d310bca0dc427a855903e232ba01fc433095a2c3c4258184805f086c02280db09a6071404a850709fe00bc2e68075010a1c5c15a82010e2e135431c826b0e7e047a017c007012a134c00181c50fd603d428384ff09aa17a40f881f50b3a00bc03e8f4315be1c5c0a4838b027e040c01f812a827f134c0e280f509fe17a42ce80950fd6141c00381f103ea079c017c003011e00bc56f8717029208da06dc0db0a7a17aa06dc0950006021401040958006142c28285110bd6178c04081f105aa08d2022c05d000501066c981711af2442c6d38ef50286414c09f8c23183e30940c98c2100820e6400780db035a154c02280951809036e610808f165607d40f780db038e2f6a0c9cc1f184601d40408077165607c406d8bd6827f36948298fcb1dea369c10b84d51b2605c46bc910b0286064c5fb8bfb17fa087403a808116de2c9c21d801b002a04fc01b8bd50d5207c4399817b17fd0876020800f048209645f7821d16f5064e6d290531f963bd46d3821709aa364c0b88d792216050c0eb8c391882064c020800f048209646038b87043b089c39f419383ae01d40408b731662036c09e819303e2310a10bcc29188a075c600421182aa0e3208ac5010316045415e41fd8436335a0c0c32d00d1029e10d80a681fb029401040a78a92368407e80a70c660b540c0815d9916))) (q (q (ReplayFast.packedGroup 6 0x4b4006813500760a0433280c711e500ee0068135018a0b4402a401d826a003400e80c5012a0c9200ec03b003a02b400680ab0cca02fc0628495019200ac01185830796015c35b40c9818a00347ae88cf05a2033a05fc01d015a00340558121119e0a3416883290df237cc273895880770074056800d007602a2056c045001a009c014403b801a42d405688391076031401d8121127d02ae00680ab021a04844b08893112200ec00740ab801a007406280ab015b02b424440ab801a00a401e8051015342d4479401d801a007409080c5012a02a416e83e481530254006801d0242031408d88f90176122450887430dfe21641948291131d0256168800c803b0114006801d004e031404a82d106490256022800d003a009c062894905ba02544ae844109220b1482a4095808a00344a482dd004e0734062401d803a000a01dc0ab05c60a340648465130d0076022800d026a031400e81c1119e252422482dd20aa124c4ac401d801a04d404a80c4801f0114086801c801b011405f80c5001a128452c8d5d0e7214cc054814f1592039447e400d808a02fc062803b14be02a4065811b11fa1124827873b1cbe1ce46f98533029e29640068a1720c6026c89080030bea0442006c045017e031405480cb023623f4224904f0e7214cc0a78a5910d2036c890800f000617d40068a3681b7011405f80c50152046c47e8449209e1ce4299814f14b221a405181a48197011405f80c50076297c05480f110d2041404d809105ae2b2452c8a1b08a223f487d860301bd00ee02280cb015221a401d40cb823a02a602289510152297c0658045017e031452c84910a5a3a2439c8df30466038a065c045017e0314434904711fa112452f8a550c8a413c8698571000502a60228951017e0314434860f000a297424a80cb07de128482388fd1e6e1ce46f980a90d7e0b5c06a8a371faa000a06ac0f521963432054c0bf018a11bc05440cb808a02fc0628a591bc6011452c9033000502fe022847114be115c52a80bf00560e5409a91011cee0efc52e8645076e000c3878fba817f115c045c3df220100a606288130052286c67c808a80532cbc014808ba16a2882014c04512ba0b8c33280c500a21a3c01482d1073a3b0411d8cfa80a30314028829d19f2184c16886450ec600a414580bf1c1217d47dc808b0a92268205fcb2f12b900a6597802880a300140628051051a20441688055019d00a632282d10ec601544ae400f8d6e02fc2588613072e00a407a907d001d01ae224864505a2148c2fa85b880a3184c0028007018a191416880c7119e12c405f86b70ec624241cb821b0706198c035805106ce147c46b815104de055c89040c7808a0b4432280c51c1201543b185f50516242431d88d6818b011452d80c51492032c0638ea712bd032e0228a5b018a292432780032176007c05ec2d30ada02f2062c04514b60b24065895f01de0b6c0628a8d111a25144859047150a12642fd81070de6039c51140cb818a44a454640c5808a296c44680cb12be048c54282dd03f60314782809b1446242c14e81728197011452d80cb008a296c4468bf514460a7401940cb928a242a063c0cb018e242a064c64505c60322063ca8d0006031c53b40cb951a42d4511829d05c60b4418083dd07fe3412063c0ab05c61bc2011c02b0046257c2388963021a031a011c0cb12c2008c49f82d101aa036614e829b119e038448f40d581960b440158961079612cc1f58d07051a308409688ce8197008c00282d1127e032c46780cf808a258c24a84890e7237cc6dd85f50e861bfc25985fb12ba18ec48f81b30005032e3e99047025a00144ae8d6912c6110416885fb01360c2a011c02b004604b409a88cf12be12241438db30e6e1d0c39e89490d1a1bfc3b08ecf12c6193c06a832305ae0374074858112c242f400140238056008c4af84711cee258c063c95912c2035433f40238fa600ac24a80c712ba0fbc2509047119e0b44146802301762524005896305ae030a063c95908823ffc39c8df30bf63f9400140c381ea3432044c571000100ae0158a7f110e022404b895a8113011452b802b14fe11c4541810d1502009c483805981560b8c08580028057000c0448a45092a00ac4ad804514ae0b4c408805914e6287c541857104ed0226015895b110e048c53e8f050112241a015c02b01862912015c04514ae00ac54180c71aea241a063c0c700562a0a063c04514ae2cbc4098a7c80573a3454080c7120e00ac022864f14ae08e4001830901b2081c1698cce80570114307864f14ae0b5c16f900f01ba287c0f8802a818f01147468a8114ae000c24482d5040e03e2061c04514e6124c52b892b1506104c0028a80817b15ec00040b18baa175c02e40a599a62d2c1b68cd0813f2e9c315811280f317642bd405d9a522d841b68d2e800b0114307868100ba086c00285490c6e18fc2cd90bb00f217a423c848b010a0412002c045013e001489382a4800b027c10d805d0d02183c00380a502ea18dc0b685990a7a17240028198814b027c10d8681095e18b42cd8b390676178c23c848b0c9642ac0758cdc813f001c02e8ebd0b3605aa002c005056a364c079409985a230aa02ec0990d0242ec327864d05a230ac00181c50106017204cc6811ba6011422d845f08a211c40038003013206d40878045013e) (ReplayFast.packedGroup 6 0xbe18784a107de183c06a40299c0a003a00dc01b1845005e00b8c20800b152c0024027809a0012006c01908e200a401e801f092a00440068031004e000a014c0070125008e23880188023008c0088968804f0b4c0044019803212cc0364019804e02ca006c28d0ab5001e0468007025a411c00c801101720b44006862b18190066003827f0065004e1c680050012004c00c802906da2d3c0e98b3e8053082c6714013871a00140048029005e0dc40ff8012805f0824004402986d60dbc591402583a62f2200dcbcd03a62fea00ccc9703a6339200bcbcb03a62fe2009cce106de3392004c0090426004a004c01700122c141f782750af6069c00c801b025217542a58da10059006e00b802f00110066284815b08660d7c08b80ea8013005c2bd8017001203040024017802e00a400d8da3221600ea00bc0290032009400a8455007e1c640238029003200941608037007a005422a80390342010407f80450086005c0ef40438002010c02980cd00b501166bc81af007500e60ec80f302b2005c0e78020806f00a40008025002a153409b40198052006401b85e70bca152c00a4037807203cc56e81d9003200a40238219038a07d4047835b0b2e159c01b803b0a7e062c0dc403781ea040401b850d02cd00e600c80291af200e2021cb4b03962d2201cc03b1e02368200cc029000a006c6d1801900b9006e002820d037e006c1b88de501ad00a6042800a8037083400080550149006600a8549007601d404285d300ed005e0928026802b004c001801500fa00e40a38d93004201140098003002a01f401c801b028e364c0108bc517e60144040858b184201940378031183e013c00284550096010c00c8139002e00a201cc07b1add0056009801b0006005402c8d6f01e62b3401c80fb02021b5402b40599e9e05540d4808500750056009801b00b2364c00a4059828e157402b8079007602d413a4057810a040401d8129160a109c04e40158006017c01081d901ea04d40388085020201640138add03b217942ce80148037000c6d0801b00ae017c01080031b42015c0ec813501f601c4042810100b2009c31480a6802b03fc2b38015013d016618480c3219619c484440578baa13fc10a401b81e617542bd40138106021c610807316e201fc59580030436004c7c58bc50af600040d481e103b6309c5eb85510b5e05da009c003010601fc595807316e2006c0438c210076308c0aa857b06e20cc45e2800103c2063c0098069184d01560df81d506da3202028cbc50312308a00cc04b00863d3c0f5807f00de020403e80310006019422a8207040a30845e28d6f028e04e45828c1f002e2494834803d00c626ca00bc01909fa2dc41b485cb0baa0f646138c231ee20e94068874d11b224844d789ad092e005c29b404f9842307c1b58c22808b09d458280430271002605880088083002c001403b871a0ed400240118022000a01ac04503a100ae022887c805301144cd4027808a1a3a011c04512a900760228a6a801f0114520400d85a217ec614400b80820082004c1bb0bb20ed2002c01d000a003401180c50012002c547804f12c500360228009001a008c0628027121a003c4a28a4a80470024011800d001e292c4a2890d0c8e019c3b185f51f722a22011c009001a258c08e8023121a003c5258dfd1b66289a011c009001e292c50d90d91511003e0148023001e03140048449088224345978a888053008c00480291d4e258a014c00d001e008c062800305a603d400490c3144e0c040e1800d001e008c00182d3018a002453d85710002034c54484a10451008e002801d8006002c53c800d002315ec1698088801f002c004810d08e22a3a005c00d0b5602f400140098022127c0048457098a1054006800b0046003a005c00b003a002400680291122224c11090b512c236fc2b040298022127c0048457098a10540068023800615b4169807900010046022800b0cca1a3c00480990019002e00e800d021a0144003800b01520074014800c8017003416880c5092a002414680bb0016015416b8011127d007600e8009006a127c20a8457007600ac2598665001a022c0368059004500ae0228027001a003c47c8905059219fc1ef802a8077007401a8009093e105404b808703c500d6022822b008a0074332868f001230aa00ec21b008a003416880070012199408680c5007600d40358057003a128460e831506ea0414051806080d7003417082dd142100d601d800d021a0314168803500d6015c00e406b808a003408680c504fe015414d800908ea001c2288c2b17e62afc315863308c244847a38c23165605540ca8eed123e09a40484035808a00ec006810d018a0024332831905ae015c00e8153006a0e7202bc10d018a204c006403b801a0b44004803b1ad20a7430980b70142054c2a48197167a3e0201dc00d0012199401d8d851276307201dc045144a0c5200ec00d148e0be44844009803a0024096811d119d002600e8135018a00340038057216a1254168800b05ae00ec0288009127d00ee332801d026a003414682d1216a00ec3228899018a01ac5434057801a0b4409a80c5051a191424a8899035601ac523403b808a031400685ab0d1e343c08e80d9127d0076006803b003a35d4062401d803a00ec006810d1122224c110401d801a007410380028077)) (q (ReplayFast.packedGroup 3 0x15f42a080148013002c00b8f690a1609b400c81c9001100665f1836b06da2f9c0d88b24802f308400b81d7039230ec7b48be48013013c0d88008802b142400d804f06d60092008cd93000600842bd802d05aa0052000c2d50001003e0068002800f086c003400d85aa0022003c0af001a004400e85610052003c0038dd3003100760078007025a0064390829d0e4e01240a9400f8046007c0068495007a3cdc39c8533001e053c00e400f8046004400f800d092a00f479b873b1cbe1124015801908a21284017856104ca418c007809b031a1712017c0230022007c006803d003200bc00780350c8e094c01880090005) (ReplayFast.packedGroup 2 0xe000c0028000800f001c001400580120012003c56d000b000c0068081000e002c16a8004801701f400740098b5615ea002cbf3001600440048ef51ade00842ae857b0afa00142848027002500260088017001235bc010855d0af6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25297 : (runProg 6 (evenMask 217) (s25297,get4 s25297 0) p25297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h72 h78 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1199 87),(R Z5493 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2180,(R Z7341 u16 16),Z2180,Z2180⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4586,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u26 Z1414 26),Z5798,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2322 109),(R Z7454 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5016,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u87 Z1609 87),Z6478,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2550 113),Z7719,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z998,(R Z5321 u86 86),Z998,Z998⟩,⟨Z1875,(R (R Z7179 u16 16) u94 94),Z1875,Z1875⟩,Z2787,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4346 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u72 Z1247 72),Z5674,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2225 43),(R (R Z7364 u16 16) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z486 78),(R Z4628 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1458 124),(R Z5834 u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7488 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3351⟩,⟨⟨(R u78 Z807 78),Z5201,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1647 u64 64),(R Z6748 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨Z1023,Z5384,Z1023,Z1023⟩,⟨(R Z1967 u6 6),(R Z7237 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u87 Z2828 87),Z4076⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4488,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1314 26),Z5713,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2243 43),(R Z7388 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u107 Z558 107),Z4695,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1517 u94 94),(R Z6262 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2482,(R Z7601 u94 94),Z2482,Z2482⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5253,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2667,Z7812,Z2667,Z2667⟩,Z3763⟩,⟨⟨(R Z1065 u23 23),(R Z5447 u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2050,(R Z7296 u16 16),Z2050,Z2050⟩,(R Z2861 u64 64),Z4192⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4538,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1360,(R Z5762 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z7425 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u62 Z3183 62)⟩,⟨⟨Z614,(R Z4955 u86 86),Z614,Z614⟩,⟨Z1579,Z6350,Z1579,Z1579⟩,⟨(R u113 Z2514 113),Z7667,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨(R u87 Z967 87),Z5281,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1827 107),(R (R Z6855 u64 64) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2719 113),Z3829⟩,⟨⟨(R u87 Z1178 87),(R Z5469 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u72 Z2085 72),(R (R Z7323 u16 16) u94 94),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2887,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4325 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1219,(R Z5499 u86 86),Z1219,Z1219⟩,⟨Z2203,(R Z7351 u16 16),Z2203,Z2203⟩,(R u43 Z3018 43)⟩,⟨⟨(R u72 Z397 72),Z4596,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1421,Z5806,Z1421,Z1421⟩,⟨(R u109 Z2326 109),(R Z7459 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z746 u16 16),Z5023,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1613 87),Z6548,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2554 113),(R Z7736 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩,⟨⟨Z1002,Z5358,Z1002,Z1002⟩,⟨Z1884,(R Z7186 u16 16),Z1884,Z1884⟩,(R Z2809 u23 23),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4354 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1293,(R Z5681 u102 102),Z1293,Z1293⟩,⟨(R u107 Z2229 107),(R (R Z7368 u16 16) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3089 124)⟩,⟨⟨Z512,(R Z4648 u102 102),Z512,Z512⟩,⟨Z1467,Z5859,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7523,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3359⟩,⟨⟨(R u72 Z811 72),(R Z5211 u86 86),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6769 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2628,(R (R Z7781 u64 64) u94 94),Z2628,Z2628⟩,Z3716⟩,⟨⟨Z1027,(R Z5391 u102 102),Z1027,Z1027⟩,⟨Z2015,(R Z7247 u64 64),Z2015,Z2015⟩,Z2834,Z4084⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4498,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1318 26),Z5720,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2249 43),(R (R Z7397 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z568,Z4718,Z568,Z568⟩,⟨(R u62 Z1523 62),(R (R Z6290 u16 16) u64 64),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2486,(R Z7643 u94 94),Z2486,Z2486⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1743,(R Z6809 u94 94),Z1743,Z1743⟩,⟨(R u124 Z2672 124),Z7835,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3774⟩,⟨⟨Z1097,(R Z5453 u86 86),Z1097,Z1097⟩,⟨Z2055,(R Z7300 u16 16),Z2055,Z2055⟩,Z2867,Z4208⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),Z4554,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1387,Z5774,Z1387,Z1387⟩,⟨(R u45 Z2308 45),Z7430,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z618,(R Z4959 u86 86),Z618,Z618⟩,⟨Z1588,Z6410,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z7678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨(R u87 Z979 87),(R Z5288 u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,Z6870,Z1837,Z1837⟩,Z2734,Z3861⟩,⟨⟨(R u87 Z1183 87),(R Z5475 u86 86),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u72 Z2095 72),(R Z7328 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2891,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4329 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1232 87),Z5654,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2213 43),(R Z7355 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z434 65),Z4605,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,(R Z5817 u102 102),Z1430,Z1430⟩,⟨(R u45 Z2330 45),Z7468,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨Z772,(R Z5032 u102 102),Z772,Z772⟩,⟨Z1617,(R Z6585 u94 94),Z1617,Z1617⟩,⟨(R u113 Z2558 113),(R Z7762 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z1006,Z5368,Z1006,Z1006⟩,⟨Z1888,(R Z7193 u94 94),Z1888,Z1888⟩,Z2815,Z3930⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R Z1305 u90 90),Z5698,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2234 107),(R Z7374 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u107 Z542 107),Z4672,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1489,Z5984,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7538 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3433⟩,⟨⟨(R u78 Z816 78),(R Z5215 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1673 u94 94),(R Z6775 u16 16),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2652 u60 60),(R Z7787 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3735⟩,⟨⟨Z1031,Z5399,Z1031,Z1031⟩,⟨Z2021,(R Z7257 u94 94),Z2021,Z2021⟩,Z2844,Z4100⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4514,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u26 Z1322 26),Z5743,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7406,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z587 u16 16),Z4932,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z6304,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2506 113),(R Z7653 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z5268,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R (R Z1779 u66 66) u102 102),Z6825,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,(R u49 Z2682 49),Z3799⟩,⟨⟨Z1104,(R Z5459 u86 86),Z1104,Z1104⟩,⟨Z2063,(R Z7305 u16 16),Z2063,Z2063⟩,Z2872,Z4216⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z4562,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1397,Z5785,Z1397,Z1397⟩,⟨(R u45 Z2312 45),Z7442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3239⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4965 u86 86),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1601,Z6430,Z1601,Z1601⟩,⟨(R u49 Z2524 49),Z7695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩,⟨⟨Z989,Z5306,Z989,Z989⟩,⟨Z1856,(R (R Z7059 u16 16) u94 94),Z1856,Z1856⟩,(R u62 Z2754 62),Z3874⟩,⟨⟨(R u87 Z1187 87),(R (R Z5481 u86 86) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7333 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2937 113),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4336 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1236 87),Z5667,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2221 43),(R Z7360 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z455,(R Z4624 u102 102),Z455,Z455⟩,⟨Z1447,(R Z5824 u102 102),Z1447,Z1447⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7475,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3325⟩,⟨⟨Z776,Z5053,Z776,Z776⟩,⟨Z1626,(R (R Z6598 u64 64) u94 94),Z1626,Z1626⟩,⟨(R u49 Z2588 49),(R Z7769 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩,⟨⟨Z1016,Z5377,Z1016,Z1016⟩,⟨Z1955,(R Z7218 u94 94),Z1955,Z1955⟩,Z2821,Z4060⟩⟩,⟨⟨⟨Z165,Z4477,Z165,Z165⟩,⟨(R u26 Z1310 26),(R Z5709 u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2239 107),(R Z7379 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u107 Z551 107),Z4690,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),(R Z6256 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7574,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩,⟨⟨(R u72 Z820 72),(R Z5221 u86 86),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1677 u94 94),Z6785,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u124 Z2662 124),(R (R Z7793 u64 64) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3759⟩,⟨⟨Z1039,(R Z5443 u86 86),Z1039,Z1039⟩,⟨Z2046,Z7276,Z2046,Z2046⟩,Z2852,Z4108⟩⟩,⟨⟨⟨Z318,Z4528,Z318,Z318⟩,⟨(R u26 Z1326 26),Z5755,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2275 107),(R Z7414 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z594,Z4945,Z594,Z594⟩,⟨Z1573,Z6332,Z1573,Z1573⟩,⟨(R u113 Z2510 113),(R (R Z7659 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5277 u102 102),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u43 Z1789 43),(R Z6849 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2712 113),Z3820⟩,⟨⟨Z1113,(R (R Z5465 u86 86) u102 102),Z1113,Z1113⟩,⟨Z2081,(R Z7316 u16 16),Z2081,Z2081⟩,Z2880,Z4228⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4570,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1410,(R Z5792 u102 102),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z7449,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3260⟩,⟨⟨(R u109 Z660 109),Z5003,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1605,Z6456,Z1605,Z1605⟩,⟨(R u49 Z2528 49),(R Z7703 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z993,(R Z5317 u86 86),Z993,Z993⟩,⟨Z1863,(R Z7173 u16 16),Z1863,Z1863⟩,(R (R Z2783 u86 86) u102 102),Z3878⟩,⟨⟨(R u87 Z1193 87),(R (R Z5487 u86 86) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,(R Z7337 u16 16),Z2175,Z2175⟩,(R u62 (R u26 Z2964 26) 62),Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4312,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,(R Z5494 u86 86),Z1201,Z1201⟩,⟨Z2198,(R Z7343 u16 16),Z2198,Z2198⟩,Z2999⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z4588,(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨(R u26 Z1416 26),Z5801,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2323 109),(R Z7455 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5017,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1610,Z6480,Z1610,Z1610⟩,⟨(R u113 Z2551 113),(R Z7732 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩,⟨⟨Z999,(R Z5322 u86 86),Z999,Z999⟩,⟨Z1876,(R Z7180 u16 16),Z1876,Z1876⟩,Z2795,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4348 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5675,Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R Z7365 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z492 78),(R Z4630 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1459 124),Z5839,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7502,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3352⟩,⟨⟨(R u72 Z808 72),Z5203,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6758,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7776 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩,⟨⟨Z1024,Z5385,Z1024,Z1024⟩,⟨(R Z1969 u6 6),Z7238,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2830,Z4078⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4492,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u26 Z1315 26),Z5716,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2244 43),(R Z7392 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨Z559,Z4696,Z559,Z559⟩,⟨Z1518,(R Z6264 u16 16),Z1518,Z1518⟩,⟨Z2483,(R (R Z7604 u64 64) u94 94),Z2483,Z2483⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5254,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6792 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2668 124),(R Z7816 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3764⟩,⟨⟨(R u87 Z1083 87),(R Z5448 u86 86),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,(R Z7297 u16 16),Z2051,Z2051⟩,(R Z2864 u64 64),(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),Z4540,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1381,(R Z5763 u102 102),Z1381,Z1381⟩,⟨(R u45 Z2300 45),Z7426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z615,(R Z4956 u86 86),Z615,Z615⟩,⟨Z1582,Z6402,Z1582,Z1582⟩,⟨(R u113 Z2516 113),Z7668,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3569⟩,⟨⟨(R u87 Z968 87),Z5284,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1828 107),Z6858,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2720 113),Z3830⟩,⟨⟨(R u87 Z1179 87),(R Z5472 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2092,(R Z7325 u16 16),Z2092,Z2092⟩,Z2888,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4326 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1223 u23 23),(R Z5502 u86 86),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2204,(R (R Z7352 u16 16) u64 64),Z2204,Z2204⟩,(R u43 Z3019 43)⟩,⟨⟨(R u72 Z398 72),Z4600,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u26 Z1424 26),Z5807,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2327 109),(R (R Z7460 u64 64) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z747 u16 16),Z5024,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,Z6552,Z1614,Z1614⟩,⟨(R u113 Z2555 113),(R Z7737 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩,⟨⟨Z1003,Z5359,Z1003,Z1003⟩,⟨Z1885,(R (R Z7187 u16 16) u64 64),Z1885,Z1885⟩,(R Z2810 u23 23),Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4356 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u90 90),(R Z5682 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2230 107),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u43 Z519 43),Z4652,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1468,Z5865,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7526,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3382⟩,⟨⟨(R u72 Z812 72),(R Z5212 u86 86),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1658,(R (R Z6770 u16 16) u94 94),Z1658,Z1658⟩,⟨Z2647,(R Z7782 u94 94),Z2647,Z2647⟩,Z3719⟩,⟨⟨Z1028,(R Z5393 u102 102),Z1028,Z1028⟩,⟨Z2017,(R Z7248 u94 94),Z2017,Z2017⟩,Z2840,Z4088⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4500,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1319 26),Z5724,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2251 43),Z7399,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z573,Z4720,Z573,Z573⟩,⟨(R u62 (R u26 Z1526 26) 62),Z6298,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u49 Z2490 49),Z7647,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩,⟨⟨Z883,Z5263,Z883,Z883⟩,⟨Z1754,(R Z6820 u94 94),Z1754,Z1754⟩,⟨Z2673,(R Z7836 u64 64),Z2673,Z2673⟩,Z3793⟩,⟨⟨Z1099,(R Z5454 u86 86),Z1099,Z1099⟩,⟨Z2057,(R Z7301 u16 16),Z2057,Z2057⟩,Z2868,Z4210⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4556,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1388,Z5775,Z1388,Z1388⟩,⟨(R u45 Z2309 45),(R Z7433 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4960 u86 86),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1591,(R Z6414 u94 94),Z1591,Z1591⟩,⟨(R u113 Z2520 113),(R Z7684 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩,⟨⟨(R u87 Z980 87),Z5294,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1849,Z6872,Z1849,Z1849⟩,(R u62 Z2748 62),Z3866⟩,⟨⟨(R u87 Z1184 87),(R Z5476 u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2096 u102 102),(R Z7330 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2892,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4330 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z5659,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2214 43),(R Z7356 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u65 Z437 65),Z4607,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1444,(R Z5818 u102 102),Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z7469,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨Z773,Z5038,Z773,Z773⟩,⟨(R u87 Z1618 87),(R Z6586 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2576 49),Z7764,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩,⟨⟨Z1007,Z5372,Z1007,Z1007⟩,⟨Z1889,Z7200,Z1889,Z1889⟩,(R u87 Z2817 87),Z3970⟩⟩,⟨⟨⟨Z156,Z4472,Z156,Z156⟩,⟨Z1306,Z5701,Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R Z7375 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u107 Z545 107),Z4674,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1490,Z5992,Z1490,Z1490⟩,⟨Z2435,Z7552,Z2435,Z2435⟩,Z3434⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(R Z5216 u86 86),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨(R Z1674 u94 94),Z6779,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2653 u60 60),(R (R Z7790 u64 64) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3739⟩,⟨⟨Z1036,Z5404,Z1036,Z1036⟩,⟨Z2023,(R Z7261 u94 94),Z2023,Z2023⟩,Z2846,Z4102⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4516,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1323 26),Z5746,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2272 107),(R Z7410 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z588 u16 16),Z4933,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 Z1534 62),Z6312,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2507 113),(R Z7654 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5272,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z6828 u64 64),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,(R u49 Z2688 49),Z3800⟩,⟨⟨Z1106,(R Z5460 u86 86),Z1106,Z1106⟩,⟨Z2066,(R (R Z7306 u16 16) u64 64),Z2066,Z2066⟩,Z2874,Z4218⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4564,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1407,(R Z5789 u102 102),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z7443 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3246⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4993,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1602,Z6434,Z1602,Z1602⟩,⟨(R u49 Z2525 49),(R Z7696 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨Z990,Z5309,Z990,Z990⟩,⟨Z1858,(R Z7064 u16 16),Z1858,Z1858⟩,Z2757,Z3875⟩,⟨⟨(R u87 Z1189 87),(R (R Z5482 u86 86) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7334 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4338 u86 86) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5668,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2222 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z459,(R Z4625 u102 102),Z459,Z459⟩,⟨(R u124 Z1448 124),(R Z5827 u102 102),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7479,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3328⟩,⟨⟨(R u78 Z804 78),(R Z5193 u86 86),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1627,(R (R Z6599 u64 64) u94 94),Z1627,Z1627⟩,⟨(R u49 Z2590 49),(R Z7770 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3684⟩,⟨⟨Z1017,Z5378,Z1017,Z1017⟩,⟨Z1964,Z7223,Z1964,Z1964⟩,(R u87 Z2822 87),(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4479,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u26 Z1311 26),Z5710,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2240 107),(R Z7384 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1514 u94 94),(R (R Z6257 u16 16) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7577 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R u72 Z821 72),Z5247,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1678,Z6786,Z1678,Z1678⟩,⟨(R u124 Z2663 124),(R (R Z7795 u64 64) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3760⟩,⟨⟨Z1040,(R Z5444 u86 86),Z1040,Z1040⟩,⟨Z2047,(R Z7292 u64 64),Z2047,Z2047⟩,Z2853,Z4118⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u23 23),Z4530,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1327 26),Z5756,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7419,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z605,Z4947,Z605,Z605⟩,⟨Z1575,Z6334,Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z7661,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3550⟩,⟨⟨(R Z958 u23 23),Z5278,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1815 107),(R Z6850 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2713 113),Z3825⟩,⟨⟨(R u87 Z1175 87),(R Z5466 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u72 Z2082 72),(R Z7317 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2883,Z4230⟩⟩,⟨⟨⟨(R u72 Z388 72),Z4572,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1411,(R Z5795 u102 102),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7451,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3261⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5008,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u87 Z1606 87),(R Z6458 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2529 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3616⟩,⟨⟨Z994,(R Z5318 u86 86),Z994,Z994⟩,⟨Z1864,(R Z7176 u16 16),Z1864,Z1864⟩,(R (R (R Z2784 u86 86) u102 102) u126 126),Z3879⟩,⟨⟨(R u87 Z1195 87),(R Z5488 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2176,(R Z7338 u16 16),Z2176,Z2176⟩,(R u62 (R u26 Z2965 26) 62),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4322 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,(R Z5495 u86 86),Z1212,Z1212⟩,⟨Z2201,(R (R Z7344 u16 16) u94 94),Z2201,Z2201⟩,(R u43 Z3011 43)⟩,⟨⟨(R u72 (R u70 Z394 70) 72),(R Z4592 u102 102),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1418,Z5802,Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R Z7456 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5021 u102 102),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1611,(R Z6492 u64 64),Z1611,Z1611⟩,⟨(R u113 Z2552 113),(R Z7733 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z1000,(R Z5323 u86 86),Z1000,Z1000⟩,⟨Z1877,(R Z7182 u16 16),Z1877,Z1877⟩,Z2801,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4350 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1255 26),Z5676,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2227 107),(R (R Z7366 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 Z498 78),(R Z4632 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1460 u90 90),Z5843,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7507,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3353⟩,⟨⟨Z809,Z5204,Z809,Z809⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6766 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7777 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3712⟩,⟨⟨Z1025,Z5386,Z1025,Z1025⟩,⟨Z2006,(R Z7239 u94 94),Z2006,Z2006⟩,(R u87 Z2831 87),Z4080⟩⟩,⟨⟨⟨Z175,Z4494,Z175,Z175⟩,⟨(R u26 Z1316 26),Z5718,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2246 43),(R Z7393 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R u26 Z1520 26),(R Z6278 u16 16),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2484,Z7608,Z2484,Z2484⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5257,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z6794,Z1731,Z1731⟩,⟨(R u124 Z2669 124),(R Z7822 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3767⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5449 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2052,(R (R Z7298 u16 16) u94 94),Z2052,Z2052⟩,(R Z2865 u64 64),(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),Z4550,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1382,(R Z5764 u102 102),Z1382,Z1382⟩,⟨(R u45 Z2301 45),Z7428,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨Z616,(R Z4957 u86 86),Z616,Z616⟩,⟨Z1584,Z6404,Z1584,Z1584⟩,⟨(R u113 Z2517 113),Z7673,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3570⟩,⟨⟨(R u87 Z969 87),(R Z5286 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1830 107),Z6863,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2725 113),Z3831⟩,⟨⟨(R u87 Z1180 87),(R (R Z5473 u86 86) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u72 Z2093 72),(R Z7326 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2889,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4327 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5505 u86 86),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2205,(R (R Z7353 u16 16) u94 94),Z2205,Z2205⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u72 Z399 72),Z4602,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u26 Z1425 26),Z5810,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2328 109),Z7463,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z748 u16 16),Z5028,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1615 87),Z6564,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2556 113),(R Z7739 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨Z1004,Z5363,Z1004,Z1004⟩,⟨Z1886,Z7191,Z1886,Z1886⟩,(R Z2811 u23 23),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4366 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u90 90),(R Z5683 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2232 107),(R Z7372 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u43 Z522 43),Z4656,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,Z5972,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7530 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3385⟩,⟨⟨(R u78 (R u72 Z814 72) 78),(R Z5213 u86 86),(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1670,(R Z6771 u16 16),Z1670,Z1670⟩,⟨(R Z2650 u60 60),(R Z7783 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3722⟩,⟨⟨Z1029,Z5397,Z1029,Z1029⟩,⟨Z2018,Z7255,Z2018,Z2018⟩,Z2841,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4510,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1320 26),(R Z5726 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2269 107),Z7401,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z579,(R Z4922 u86 86),Z579,Z579⟩,⟨(R u62 Z1528 62),Z6300,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2495 49),(R Z7651 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3501⟩,⟨⟨(R u26 Z894 26),Z5264,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1755,Z6822,Z1755,Z1755⟩,⟨(R u124 Z2674 124),(R Z7839 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3794⟩,⟨⟨Z1100,(R Z5455 u86 86),Z1100,Z1100⟩,⟨Z2060,(R Z7302 u16 16),Z2060,Z2060⟩,Z2869,Z4212⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z4558 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1391,Z5779,Z1391,Z1391⟩,⟨(R u45 Z2310 45),Z7434,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z4961 u86 86),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1599,(R Z6416 u94 94),Z1599,Z1599⟩,⟨(R u113 Z2521 113),(R Z7687 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨Z982,Z5299,Z982,Z982⟩,⟨Z1850,(R Z6873 u64 64),Z1850,Z1850⟩,(R u62 Z2749 62),Z3868⟩,⟨⟨(R u87 Z1185 87),(R Z5477 u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7331 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113),(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4331 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1234 87),Z5662,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2217 43),(R Z7357 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z440 65),Z4608,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,(R Z5819 u102 102),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7470,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3321⟩,⟨⟨Z774,Z5043,Z774,Z774⟩,⟨Z1621,(R Z6588 u94 94),Z1621,Z1621⟩,⟨(R u49 Z2578 49),(R Z7765 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3677⟩,⟨⟨Z1008,Z5373,Z1008,Z1008⟩,⟨(R u45 Z1892 45),(R Z7201 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2819,Z4054⟩⟩,⟨⟨⟨Z161,Z4474,Z161,Z161⟩,⟨(R u26 Z1308 26),Z5704,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2237 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,Z6182,Z1503,Z1503⟩,⟨(R Z2456 u64 64),Z7568,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3439⟩,⟨⟨(R u78 (R u72 Z818 72) 78),(R Z5217 u86 86),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨(R Z1675 u94 94),Z6781,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2654 u60 60),(R Z7791 u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3756⟩,⟨⟨Z1037,Z5408,Z1037,Z1037⟩,⟨Z2043,(R Z7263 u94 94),Z2043,Z2043⟩,Z2847,Z4104⟩⟩,⟨⟨⟨Z300,Z4520,Z300,Z300⟩,⟨(R u26 Z1324 26),(R Z5753 u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z590 u16 16),(R Z4937 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6314 u94 94),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2508 113),(R Z7655 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5273,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1782 u66 66) u102 102),Z6840,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,(R u49 Z2694 49),Z3816⟩,⟨⟨Z1108,(R Z5463 u86 86),Z1108,Z1108⟩,⟨(R Z2074 u8 8),(R Z7308 u16 16),(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2877,Z4220⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4566,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1408,(R Z5790 u102 102),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z7444 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3255⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4997,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1603 87),Z6442,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2526 49),(R Z7697 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩,⟨⟨Z991,(R Z5315 u86 86),Z991,Z991⟩,⟨Z1859,(R Z7141 u94 94),Z1859,Z1859⟩,(R (R Z2781 u102 102) u126 126),Z3876⟩,⟨⟨(R u87 Z1190 87),(R (R Z5483 u86 86) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7335 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4340 u86 86) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1244 72),Z5671,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2223 43),(R (R Z7362 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z463,(R Z4626 u102 102),Z463,Z463⟩,⟨(R u124 Z1449 124),(R Z5828 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2356 109),Z7484,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z5197,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1630,(R (R Z6600 u64 64) u94 94),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R Z7772 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3686⟩,⟨⟨Z1018,Z5381,Z1018,Z1018⟩,⟨(R Z1965 u6 6),(R Z7229 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u87 Z2823 87),(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4480,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u26 Z1312 26),Z5711,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2241 107),(R Z7386 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u107 Z556 107),Z4693,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1515 u94 94),(R (R Z6258 u16 16) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7584,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5248,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6787,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2665 124),(R (R Z7796 u64 64) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3761⟩,⟨⟨Z1041,(R Z5445 u86 86),Z1041,Z1041⟩,⟨Z2048,(R Z7294 u16 16),Z2048,Z2048⟩,Z2856,Z4120⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4534,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1329 26),Z5757,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2277 107),(R Z7422 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z612,Z4948,Z612,Z612⟩,⟨Z1576,Z6336,Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z7663,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3551⟩,⟨⟨(R Z959 u23 23),Z5279,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),(R Z6851 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2714 113),Z3826⟩,⟨⟨(R u87 Z1176 87),(R Z5467 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2083,(R Z7320 u16 16),Z2083,Z2083⟩,Z2884,Z4232⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),Z4574,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1412,Z5796,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z7452 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3262⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5012,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u87 Z1607 87),(R Z6460 u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2532 49),Z7708,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z995,(R (R Z5319 u86 86) u102 102),Z995,Z995⟩,⟨Z1866,(R Z7177 u16 16),Z1866,Z1866⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),Z3880⟩,⟨⟨(R u87 Z1196 87),(R Z5489 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2177,(R Z7339 u16 16),Z2177,Z2177⟩,(R u124 Z2975 124),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4324 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1216,(R Z5498 u86 86),Z1216,Z1216⟩,⟨Z2202,(R Z7349 u16 16),Z2202,Z2202⟩,(R u43 Z3016 43)⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4594,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1419,Z5803,Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R Z7457 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3299⟩,⟨⟨Z724,Z5022,Z724,Z724⟩,⟨(R u87 Z1612 87),Z6540,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2553 113),(R Z7735 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨Z1001,(R Z5326 u86 86),Z1001,Z1001⟩,⟨Z1879,(R Z7184 u16 16),Z1879,Z1879⟩,Z2804,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4352 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,Z5679,Z1292,Z1292⟩,⟨(R u107 Z2228 107),(R (R Z7367 u16 16) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4636 u102 102),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1466,Z5853,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7511 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3357⟩,⟨⟨Z810,(R Z5210 u86 86),Z810,Z810⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6767 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7778 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3713⟩,⟨⟨Z1026,Z5389,Z1026,Z1026⟩,⟨Z2012,Z7246,Z2012,Z2012⟩,(R u87 Z2833 87),Z4082⟩⟩,⟨⟨⟨Z176,Z4496,Z176,Z176⟩,⟨(R u26 Z1317 26),Z5719,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2247 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z567,Z4708,Z567,Z567⟩,⟨Z1521,(R Z6288 u16 16),Z1521,Z1521⟩,⟨Z2485,(R Z7629 u64 64),Z2485,Z2485⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5258,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,Z6801,Z1742,Z1742⟩,⟨(R u124 Z2671 124),(R Z7829 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3773⟩,⟨⟨Z1096,(R Z5450 u86 86),Z1096,Z1096⟩,⟨Z2054,(R Z7299 u16 16),Z2054,Z2054⟩,(R Z2866 u64 64),Z4206⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4552,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1383,Z5770,Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z7429,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z617,(R (R Z4958 u86 86) u102 102),Z617,Z617⟩,⟨Z1585,Z6406,Z1585,Z1585⟩,⟨(R u113 Z2518 113),Z7674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨Z970,(R Z5287 u102 102),Z970,Z970⟩,⟨Z1833,Z6869,Z1833,Z1833⟩,(R u113 Z2726 113),Z3854⟩,⟨⟨(R u87 Z1181 87),(R Z5474 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u72 Z2094 72),(R Z7327 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2890,Z4250⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4328 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5653,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2212 43),(R Z7354 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u72 Z404 72),Z4604,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u26 Z1427 26),Z5813,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2329,Z7464,Z2329,Z2329⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z749 u16 16),(R Z5030 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1616 87),(R Z6580 u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2557 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩,⟨⟨Z1005,Z5364,Z1005,Z1005⟩,⟨Z1887,Z7192,Z1887,Z1887⟩,(R Z2812 u23 23),Z3926⟩⟩,⟨⟨⟨Z139,(R Z4368 u86 86),Z139,Z139⟩,⟨(R Z1304 u90 90),Z5694,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2233 107),(R Z7373 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u43 Z531 43),Z4660,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,Z5978,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7535 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3432⟩,⟨⟨(R u78 Z815 78),(R (R Z5214 u86 86) u102 102),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1672 u94 94),(R Z6773 u16 16),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2651,(R (R Z7786 u64 64) u94 94),Z2651,Z2651⟩,Z3733⟩,⟨⟨Z1030,Z5398,Z1030,Z1030⟩,⟨Z2020,(R Z7256 u64 64),Z2020,Z2020⟩,Z2843,Z4096⟩⟩,⟨⟨⟨Z187,Z4512,Z187,Z187⟩,⟨(R u26 Z1321 26),(R Z5727 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2270 107),Z7405,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z586 u16 16),Z4928,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1530 26),Z6302,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2505 49),(R Z7652 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z906,Z5267,Z906,Z906⟩,⟨Z1771,Z6824,Z1771,Z1771⟩,⟨Z2677,(R Z7851 u64 64),Z2677,Z2677⟩,Z3795⟩,⟨⟨Z1102,(R Z5458 u86 86),Z1102,Z1102⟩,⟨Z2061,(R Z7303 u16 16),Z2061,Z2061⟩,Z2871,Z4214⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4560 u102 102),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1394,Z5782,Z1394,Z1394⟩,⟨(R u45 Z2311 45),(R Z7435 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3237⟩,⟨⟨(R u45 Z634 45),(R Z4962 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1600 87),Z6422,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2523 49),(R Z7688 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩,⟨⟨Z986,Z5303,Z986,Z986⟩,⟨Z1853,(R Z7056 u16 16),Z1853,Z1853⟩,Z2750,Z3873⟩,⟨⟨(R u87 Z1186 87),(R Z5480 u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7332 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4332 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5663,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2218 43),(R Z7358 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1446 124),(R Z5823 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2334 45),Z7474,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨Z775,Z5047,Z775,Z775⟩,⟨Z1625,(R (R Z6597 u64 64) u94 94),Z1625,Z1625⟩,⟨(R u49 Z2579 49),(R Z7768 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨Z1009,Z5376,Z1009,Z1009⟩,⟨(R (R Z1939 u69 69) u102 102),Z7215,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(R u87 Z2820 87),Z4056⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4476,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u26 Z1309 26),Z5708,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2238 107),(R Z7377 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u107 Z548 107),Z4680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1510,Z6228,Z1510,Z1510⟩,⟨(R Z2457 u16 16),(R Z7569 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩,⟨⟨(R u78 Z819 78),(R Z5218 u86 86),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1676,(R Z6784 u94 94),Z1676,Z1676⟩,⟨(R u124 Z2659 124),(R Z7792 u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3758⟩,⟨⟨Z1038,Z5411,Z1038,Z1038⟩,⟨Z2044,(R (R Z7264 u64 64) u94 94),Z2044,Z2044⟩,Z2850,Z4106⟩⟩,⟨⟨⟨Z315,(R Z4524 u102 102),Z315,Z315⟩,⟨(R u26 Z1325 26),Z5754,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7413,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u62 Z3176 62)⟩,⟨⟨(R Z591 u16 16),Z4943,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R Z6316 u94 94),Z1572,Z1572⟩,⟨(R u113 Z2509 113),(R Z7656 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z5276,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1784,(R Z6847 u64 64),Z1784,Z1784⟩,(R u113 Z2708 113),Z3818⟩,⟨⟨Z1110,(R Z5464 u86 86),Z1110,Z1110⟩,⟨Z2080,(R (R Z7311 u16 16) u94 94),Z2080,Z2080⟩,Z2878,(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u72 Z385 72),Z4568,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1409,(R Z5791 u102 102),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z7448,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3258⟩,⟨⟨(R u109 Z657 109),Z4998,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1604,(R Z6446 u64 64),Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z7701 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨Z992,(R Z5316 u86 86),Z992,Z992⟩,⟨Z1862,(R (R Z7144 u64 64) u94 94),Z1862,Z1862⟩,(R (R Z2782 u86 86) u126 126),Z3877⟩,⟨⟨(R u87 Z1192 87),(R (R Z5484 u86 86) u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2155,(R Z7336 u16 16),Z2155,Z2155⟩,(R u62 (R u26 Z2953 26) 62),(R Z4284 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4344 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z1246 72),Z5673,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2224 43),(R (R Z7363 u16 16) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u26 Z475 26),(R Z4627 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u124 Z1457 124),(R Z5831 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7485 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3339⟩,⟨⟨(R u78 Z806 78),Z5199,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1636,(R Z6697 u64 64),Z1636,Z1636⟩,⟨(R u113 Z2604 113),(R Z7774 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3696⟩,⟨⟨Z1019,(R Z5382 u102 102),Z1019,Z1019⟩,⟨(R Z1966 u6 6),Z7234,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2827,Z4074⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4484 u102 102),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u26 Z1313 26),Z5712,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2242,(R (R Z7387 u16 16) u64 64),Z2242,Z2242⟩,(R u124 Z3103 124)⟩,⟨⟨(R u107 Z557 107),Z4694,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1516 u94 94),(R (R Z6260 u16 16) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2481,(R Z7588 u94 94),Z2481,Z2481⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5249,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6788,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2666,Z7805,Z2666,Z2666⟩,Z3762⟩,⟨⟨Z1042,(R (R Z5446 u86 86) u102 102),Z1042,Z1042⟩,⟨Z2049,(R Z7295 u16 16),Z2049,Z2049⟩,Z2859,Z4190⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u23 23),Z4536,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u26 Z1330 26),Z5760,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7424,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z613,(R Z4954 u86 86),Z613,Z613⟩,⟨Z1578,(R Z6348 u64 64),Z1578,Z1578⟩,⟨(R u113 Z2513 113),(R Z7666 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩,⟨⟨Z960,Z5280,Z960,Z960⟩,⟨(R u107 Z1819 107),(R Z6852 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2718 113),Z3827⟩,⟨⟨(R u87 Z1177 87),(R Z5468 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u72 Z2084 72),(R Z7322 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2886,Z4234⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),Z4576,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1413,Z5797,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z7453 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5014,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1608,Z6476,Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R Z7711 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z996,(R Z5320 u86 86),Z996,Z996⟩,⟨Z1867,(R Z7178 u16 16),Z1867,Z1867⟩,(R (R (R Z2786 u86 86) u102 102) u126 126),Z3881⟩,⟨⟨(R u87 Z1197 87),(R Z5490 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2178,(R Z7340 u16 16),Z2178,Z2178⟩,(R u124 Z2986 124),Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25297 ok25297)
