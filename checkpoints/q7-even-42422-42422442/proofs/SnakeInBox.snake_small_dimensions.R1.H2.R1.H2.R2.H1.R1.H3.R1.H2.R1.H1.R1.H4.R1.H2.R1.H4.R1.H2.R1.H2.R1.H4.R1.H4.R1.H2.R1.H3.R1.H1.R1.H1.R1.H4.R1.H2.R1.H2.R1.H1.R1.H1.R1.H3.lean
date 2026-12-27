import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s20305 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138548129792016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 107763951239216) (lf 101716705222823) (lf 101716705222823)) (lf 100344827939109294114947084) (lf 7852679221)) (node (node (lf 7379454313395251101828) (lf 112160789856286) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477613) (lf 1044949475108126800) (lf 4362477613) (lf 4362477613)) (lf 64327135043605) (lf 3440913)) (node (node (lf 114910844559501) (lf 109964048269376) (lf 114910844559501) (lf 114910844559501)) (lf 106115288719529) (lf 6510321693) (lf 3391829)) (node (node (lf 3959676955) (lf 6272631652368769122316) (lf 3959676955) (lf 3959676955)) (lf 12953526449) (lf 15638257863) (lf 10940039198))) (node (node (node (lf 1089541) (lf 7822320290746845429784) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123400) (lf 127556503011396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 100949364644900102929465358) (lf 1135041811574325428)) (node (node (lf 24740957921293) (lf 9298059825442386935848) (lf 24740957921293) (lf 24740957921293)) (lf 63225610002451) (lf 581655) (lf 3440927)) (node (node (lf 46732801187861) (lf 113263388508236) (lf 46732801187861) (lf 46732801187861)) (lf 12819325099) (lf 778271) (lf 3490145)) (node (node (lf 105014032031887) (lf 96766553096206) (lf 105014032031887) (lf 105014032031887)) (lf 125908377182341) (lf 128108541313192) (lf 900827140743299136))) (node (node (node (lf 1105927) (lf 11543085084) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8707655926492527198244) (lf 26941055082509) (lf 26941055082509)) (lf 44535523123217) (lf 16980598971)) (node (node (lf 2080514063) (lf 138550008840236) (lf 2080514063) (lf 2080514063)) (lf 11363716796102272647188) (lf 5973385241) (lf 3506487)) (node (node (lf 1677910023) (lf 15570108499) (lf 1677910023) (lf 1677910023)) (lf 138550948823212) (lf 1990885) (lf 3473785)) (node (node (lf 88255274378863047984037892) (lf 828755799856988180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 57729259970569) (lf 1135037413930598604) (lf 13825761358))) (node (node (node (lf 79791760605864921497911300) (lf 13825064988) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2886000655) (lf 1062950678538584106) (lf 2886000655) (lf 2886000655)) (lf 123709085573321) (lf 16980385985)) (node (node (lf 26939175854089) (lf 105565330604086) (lf 26939175854089) (lf 26939175854089)) (lf 11437512784544503578662) (lf 680011) (lf 3375433)) (node (node (lf 10330573011789929414664) (lf 1044936277747367944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015911309471) (lf 7852564549) (lf 13087408144)) (node (node (lf 8486322021408760414342) (lf 130852890460196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262138234951729288) (lf 7449944113) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 1134990677302804504) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 130853695766576) (lf 97318121808009) (lf 97318121808009)) (lf 130305886871693) (lf 7852564533)) (node (node (lf 10403029131) (lf 123155906297886) (lf 10403029131) (lf 10403029131)) (node (lf 4362477585) (lf 1071984267011932264) (lf 4362477585) (lf 4362477585)) (lf 134704470204565) (lf 3424537)) (node (node (lf 936845489248256136) (lf 113262583201856) (lf 936845489248256136) (lf 936845489248256136)) (lf 101716973658265) (lf 8389369933) (lf 3539285)) (node (node (lf 12550627475) (lf 6494019602851450667020) (lf 12550627475) (lf 12550627475)) (lf 1663171) (lf 16577781927) (lf 11544059948))) (node (node (node (lf 4630814725) (lf 113259898847256) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 130855843250256) (lf 837764100167843978) (lf 837764100167843978)) (lf 113813078204559) (lf 16577880247)) (node (node (lf 42334217805837) (lf 116559507521576) (lf 42334217805837) (lf 42334217805837)) (lf 102816619585683) (lf 2023641) (lf 3326245)) (node (node (lf 99516071190661) (lf 9298113889528636407886) (lf 99516071190661) (lf 99516071190661)) (lf 9224227823600260169882) (lf 1843297) (lf 3309923)) (node (node (lf 999903581552427150) (lf 90169885884436) (lf 999903581552427150) (lf 999903581552427150)) (lf 8412670170696942895236) (lf 7315742763) (lf 1135014321366990912))) (node (node (node (lf 10134560903) (lf 864791188308672540) (lf 10134560903) (lf 10134560903)) (node (lf 11068532859376786292748) (lf 8707908128071660404772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 53331750395977) (lf 2072701)) (node (node (lf 87420906365067) (lf 7527172400960118521908) (lf 87420906365067) (lf 87420906365067)) (lf 12416622757) (lf 729161) (lf 3522875)) (node (node (lf 10671562903) (lf 76974940848136) (lf 10671562903) (lf 10671562903)) (lf 4362592315) (lf 1990887) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 1062950677062189076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 99135754527527676485877768) (lf 1957999) (lf 14228676692))) (node (node (node (lf 92919001325703) (lf 16912449564) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449403407) (lf 828760199782613040) (lf 7449403407) (lf 7449403407)) (lf 114912724066449) (lf 1835200)) (node (node (lf 44533509398537) (lf 116560447045686) (lf 44533509398537) (lf 44533509398537)) (lf 105015777091751) (lf 104576584825608356753915930) (lf 3490121)) (node (node (lf 101715094462613) (lf 78074720927756) (lf 101715094462613) (lf 101715094462613)) (lf 175926223028272) (lf 15638241477) (lf 13087473688)) (node (node (lf 22542605918217) (lf 130853024677926) (lf 22542605918217) (lf 22542605918217)) (lf 5302231115) (lf 7047094321) (lf 7527136352371890192400)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 13960151120) (lf 128104447385737) (lf 128104447385737)) (lf 8707854109071898132676) (lf 139104664576213)) (node (node (lf 11476787339) (lf 7822230227550390878248) (lf 11476787339) (lf 11476787339)) (node (lf 864788446778294416) (lf 8560226106682844512324) (lf 864788446778294416) (lf 864788446778294416)) (lf 9002984002601856041108) (lf 3375389)) (node (node (lf 10403094675) (lf 7600977402648716738632) (lf 10403094675) (lf 10403094675)) (lf 864792845495894168) (lf 15101305037) (lf 3539287)) (node (node (lf 1279072873654468628) (lf 8707655913298387664908) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 97926681115941660810297348) (lf 860261) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 810734797835190300) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 134156257230956) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8781650092016033906830) (lf 206716105818216)) (node (node (lf 112709673787525) (lf 100067101294636) (lf 112709673787525) (lf 112709673787525)) (lf 8929043885775664726162) (lf 2023623) (lf 3162419)) (node (node (lf 810731505810817156) (lf 123159530176596) (lf 810731505810817156) (lf 810731505810817156)) (lf 16980074677) (lf 1585320401457348688) (lf 3482023)) (node (node (lf 352291) (lf 127553281785876) (lf 352291) (lf 352291)) (lf 15503794375) (lf 15772246187) (lf 927851487487967304))) (node (node (node (lf 13355835527) (lf 1135012667535654940) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 1062950678270148646) (lf 15906218125) (lf 15906218125)) (lf 53331750395921) (lf 1711436586065690716)) (node (node (lf 113810124955787) (lf 112162266251316) (lf 113810124955787) (lf 113810124955787)) (lf 12148056213) (lf 14564368585) (lf 3440961)) (node (node (lf 12282159251) (lf 93467615510536) (lf 12282159251) (lf 12282159251)) (lf 4362592287) (lf 1925315) (lf 3473789)) (node (node (lf 1368103) (lf 93469494558756) (lf 1368103) (lf 1368103)) (lf 128106595147913) (lf 131407344877774) (lf 16913031292))) (node (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (node (lf 401453) (lf 1062950678941237296) (lf 401453) (lf 401453)) (lf 941365585509941392) (lf 3326211)) (node (node (lf 79724190736521) (lf 109963645616186) (lf 79724190736521) (lf 79724190736521)) (lf 9076653869361651925158) (lf 1810587) (lf 3457357)) (node (node (lf 972861642219094152) (lf 96766418878476) (lf 972861642219094152) (lf 972861642219094152)) (lf 21475369008) (lf 15906676901) (lf 107215269134364)) (node (node (lf 57727112241161) (lf 104465013653546) (lf 57727112241161) (lf 57727112241161)) (lf 15772278987) (lf 1657384043480219696) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597579) (lf 7084387477402337886232) (lf 1597579) (lf 1597579)) (node (lf 6789194545579406164104) (lf 16376070260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8707854107422429315212) (lf 134705544077493)) (node (node (lf 1155085) (lf 7379562412976084877352) (lf 1155085) (lf 1155085)) (lf 864788446778294416) (lf 974937) (lf 3490077)) (node (node (lf 15944596496389) (lf 9298113886230101524552) (lf 15944596496389) (lf 15944596496389)) (lf 11584834533905444192282) (lf 16980353229) (lf 3375457)) (node (node (lf 1302559) (lf 8781587004781436207116) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 7047028777) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 10603446300) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 6494019616045590200356) (lf 59926672416811) (lf 59926672416811)) (lf 5436465229) (lf 2056315)) (node (node (lf 918828891648401546) (lf 112161729380396) (lf 918828891648401546) (lf 918828891648401546)) (lf 64324987412517) (lf 1777753) (lf 3522869)) (node (node (lf 954862087250813060) (lf 14161182740) (lf 954862087250813060) (lf 954862087250813060)) (lf 16980123821) (lf 1013431976714764496) (lf 3375481)) (node (node (lf 1400995) (lf 6272631656766815633428) (lf 1400995) (lf 1400995)) (lf 8486430125394151096454) (lf 7315497005) (lf 13690830883))) (node (node (node (lf 13745036271623) (lf 13422362652) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288653839) (lf 7010555475006696325162) (lf 3288653839) (lf 3288653839)) (lf 6510223377) (lf 2072821)) (node (node (lf 927828394254614662) (lf 123157382692916) (lf 927828394254614662) (lf 927828394254614662)) (lf 9002839869819446395028) (lf 14564270233) (lf 3547567)) (node (node (lf 1253401) (lf 8781388844198808289288) (lf 1253401) (lf 1253401)) (lf 4228309023) (lf 8929278100447367282850) (lf 878285499884830736)) (node (node (lf 100616656707719) (lf 107763145932836) (lf 100616656707719) (lf 100616656707719)) (lf 128107132035209) (lf 16040902862) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 8265006123018195828766) (lf 110511187435657) (lf 110511187435657)) (node (lf 532529) (lf 855785096216035378) (lf 532529) (lf 532529)) (lf 1728707) (lf 3293449)) (node (node (lf 114908697059465) (lf 116560715481146) (lf 114908697059465) (lf 114908697059465)) (lf 9076653868811560468630) (lf 9224371956932425629850) (lf 3457359)) (node (node (lf 972878684850651272) (lf 127552744914956) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575601) (lf 9003074085041038983332) (lf 138551552344092)) (node (node (lf 57727649128457) (lf 129753781469226) (lf 57727649128457) (lf 57727649128457)) (lf 44535388872717) (lf 16846332147) (lf 112159850332176))))) (node (node (node (node (node (lf 1106053) (lf 774702701744455704) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 114361021104176) (lf 97318121824393) (lf 97318121824393)) (lf 114912724082885) (lf 8389566549)) (node (node (lf 7379454317793767399558) (lf 113260301500446) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288702993) (lf 1062963873617641552) (lf 3288702993) (lf 3288702993)) (lf 102762974726248130400632900) (lf 3457297)) (node (node (lf 114910844559497) (lf 9298077853035035983936) (lf 114910844559497) (lf 114910844559497)) (lf 106115288719513) (lf 6241820749) (lf 3424597)) (node (node (lf 10671579283) (lf 6493992581253686394892) (lf 10671579283) (lf 10671579283)) (lf 565315) (lf 15638257831) (lf 10603749406))) (node (node (node (lf 872488965) (lf 8265042148516679974936) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034107016) (lf 129755526299716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 100949364644900102929432590) (lf 2023543)) (node (node (lf 42333143965709) (lf 109962437656616) (lf 42333143965709) (lf 42333143965709)) (lf 92487031301390908245950482) (lf 974871) (lf 3473695)) (node (node (lf 99516071190675) (lf 116561923440716) (lf 99516071190675) (lf 99516071190675)) (lf 12550824107) (lf 1843423) (lf 3514795)) (node (node (lf 999886538786652302) (lf 12349194254) (lf 999886538786652302) (lf 999886538786652302)) (lf 8412670172896167502018) (lf 128108407095464) (lf 918839888039215168))) (node (node (node (lf 1006706695) (lf 1135006070465789980) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1044936279626416164) (lf 59926672416805) (lf 59926672416805)) (lf 6510223439) (lf 16846315707)) (node (node (lf 43432789811215) (lf 100067638165556) (lf 43432789811215) (lf 43432789811215)) (lf 12148170917) (lf 6510288969) (lf 3359035)) (node (node (lf 3691192343) (lf 15973638254) (lf 3691192343) (lf 3691192343)) (lf 138551351476396) (lf 1876163) (lf 3506553)) (node (node (lf 99517413531813) (lf 8707628896098669903892) (lf 99517413531813) (lf 99517413531813)) (lf 99135754527527676485877828) (lf 1135037413930598572) (lf 13826023502))) (node (node (node (lf 79791760605869319544422404) (lf 1135023662652096540) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449436199) (lf 8781587021274110623786) (lf 7449436199) (lf 7449436199)) (lf 114912858284177) (lf 2064608)) (node (node (lf 26939175837705) (lf 109963377180726) (lf 26939175837705) (lf 26939175837705)) (lf 11437512784544503578646) (lf 1007691) (lf 3408201)) (node (node (lf 1261056275853262856) (lf 8560226073697495678984) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 105565935583414) (lf 6778560549) (lf 878301993096364056)) (node (node (lf 1035927981061849222) (lf 93469628776486) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8560262142083443769480) (lf 7315726417) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 10200776728) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 12349489202) (lf 128104984289445) (lf 128104984289445)) (lf 130306155323589) (lf 7852433461)) (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (node (lf 97318390276241) (lf 1099005864776204392) (lf 97318390276241) (lf 97318390276241)) (lf 9003002018649834406084) (lf 3473689)) (node (node (lf 936845489248239752) (lf 116561118134336) (lf 936845489248239752) (lf 936845489248239752)) (lf 106115288604825) (lf 6241755165) (lf 3359063)) (node (node (lf 837756402512576650) (lf 828755799320117260) (lf 837756402512576650) (lf 837756402512576650)) (lf 1613893) (lf 15503777959) (lf 13087637548))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204834) (lf 129757942218856) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8781650092566125297862) (lf 16577781943)) (node (node (lf 95117487743115) (lf 123156577386536) (lf 95117487743115) (lf 95117487743115)) (lf 133603213631667) (lf 1777815) (lf 3162407)) (node (node (lf 117108257235077) (lf 116562057658446) (lf 117108257235077) (lf 117108257235077)) (lf 12953542837) (lf 12986944728738600517712) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 93468420816916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8412670172895966150788) (lf 15906726059) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 12214255644) (lf 11208302727) (lf 11208302727)) (node (lf 11879686315) (lf 8781695104366632828964) (lf 11879686315) (lf 11879686315)) (lf 5436448841) (lf 14020088513050675347548)) (node (node (lf 87420906365063) (lf 7822320306140008218676) (lf 87420906365063) (lf 87420906365063)) (lf 12416622741) (lf 5973286937) (lf 3350935)) (node (node (lf 10268893319) (lf 78074452492296) (lf 10268893319) (lf 10268893319)) (lf 35738356244511) (lf 1892547) (lf 3391869)) (node (node (lf 8412490009117514285188) (lf 1098979474081218580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 99135754527527676485861384) (lf 7449960527) (lf 15033720928))) (node (node (node (lf 110511187370119) (lf 7379454321087469649950) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 855785096081817648) (lf 1450033) (lf 1450033)) (lf 123709085556881) (lf 16913268928)) (node (node (lf 10035389090457605750796) (lf 123157516910646) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 105015642742935) (lf 1827037) (lf 3375437)) (node (node (lf 101715094446217) (lf 90169349013516) (lf 101715094446217) (lf 101715094446217)) (lf 21475369022) (lf 15638241445) (lf 107212987154460)) (node (node (lf 57727112241189) (lf 96768432144426) (lf 57727112241189) (lf 57727112241189)) (lf 13893214411) (lf 1657385143260479568) (lf 8265006115321614434320)))) (node (node (node (node (lf 1597575) (lf 94568200896536) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 15570763880) (lf 101716705222793) (lf 101716705222793)) (lf 8117504253868195217548) (lf 134706483601589)) (node (node (lf 13624270987) (lf 98967321215016) (lf 13624270987) (lf 13624270987)) (node (lf 105564995944616) (lf 8707908145663846449220) (lf 105564995944616) (lf 105564995944616)) (lf 9003002017000365523092) (lf 3391773)) (node (node (lf 12013707411) (lf 9298077857433082495048) (lf 12013707411) (lf 12013707411)) (lf 864792845361676440) (lf 16980386013) (lf 3359067)) (node (node (lf 1279072873654468620) (lf 1062950676525318156) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 117111747322053) (lf 860233) (lf 13087703092))) (node (node (node (lf 10000375941) (lf 864777994168942620) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 134156391448686) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 206716105818200)) (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 8929061900174174208146) (lf 1630359) (lf 3309875)) (node (node (lf 954846693886673028) (lf 138552693194836) (lf 954846693886673028) (lf 954846693886673028)) (lf 16980074669) (lf 1585320401457315920) (lf 3506545)) (node (node (lf 417827) (lf 129752305074196) (lf 417827) (lf 417827)) (lf 13490512007) (lf 1941613) (lf 13423108168))) (node (node (node (lf 13356032135) (lf 12885426204) (lf 13356032135) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 8560226090190170095654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5436448785) (lf 1711436585663037532)) (node (node (lf 113810124955783) (lf 113261777895476) (lf 113810124955783) (lf 113810124955783)) (lf 16443154597) (lf 14564368537) (lf 3473729)) (node (node (lf 10671546503) (lf 96766150443016) (lf 10671546503) (lf 10671546503)) (lf 4228341815) (lf 1925283) (lf 3506557)) (node (node (lf 3691323431) (lf 96768029491236) (lf 3691323431) (lf 3691323431)) (lf 128107132035269) (lf 16040935654) (lf 684626310076760080))) (node (node (node (lf 92919001325701) (lf 100066161770526) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477609) (lf 1098979475960266800) (lf 4362477609) (lf 4362477609)) (lf 696403) (lf 3350935)) (node (node (lf 97316511015053) (lf 112162668904506) (lf 97316511015053) (lf 97316511015053)) (lf 9076653869361651925142) (lf 1728715) (lf 3490125)) (node (node (lf 972878684850667668) (lf 12349177868) (lf 972878684850667668) (lf 972878684850667668)) (lf 12953575601) (lf 16443547845) (lf 112161125400604)) (node (node (lf 26940786647049) (lf 107763548586026) (lf 26940786647049) (lf 26940786647049)) (lf 8634004080183119200394) (lf 7852679219) (lf 7600959357463881646096)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 130854635290686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8707854109071898083468) (lf 1135041812513980628)) (node (node (lf 15944059559947) (lf 9298023796645367906344) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 729111) (lf 3522845)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 11585104751532957909034) (lf 1135030266232471756) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 90169483231246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 117111478853765) (lf 128108541542600) (lf 13087719478))) (node (node (node (lf 13221666949) (lf 900812289282998300) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 828755800930730020) (lf 24741897609229) (lf 24741897609229)) (lf 44535523155985) (lf 8389615675)) (node (node (lf 918828891447050372) (lf 113261241024556) (lf 918828891447050372) (lf 918828891447050372)) (lf 64324987412501) (lf 6510288981) (lf 3359031)) (node (node (lf 1237015) (lf 14161362986) (lf 1237015) (lf 1237015)) (lf 16980025517) (lf 106994141370981130044981282) (lf 3408249)) (node (node (lf 1466531) (lf 6493992585651732906004) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 68726792233005) (lf 13691543628))) (node (node (node (lf 22541666230281) (lf 954875276826345500) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449485351) (lf 8707655929791062081578) (lf 7449485351) (lf 7449485351)) (lf 114912858317001) (lf 2072813)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 761931) (lf 3178821)) (node (node (lf 1261021641035644936) (lf 828753600028393480) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115691405495) (lf 7315726437) (lf 864780748316999696)) (node (node (lf 819747502366670982) (lf 114360215797796) (lf 819747502366670982) (lf 819747502366670982)) (lf 8560262142083443769540) (lf 7449976937) (lf 7084306408210998558736))) (node (node (node (lf 110512261177481) (lf 9298023791147809767454) (lf 110512261177481) (lf 110512261177481)) (node (lf 401425) (lf 1062950679075455026) (lf 401425) (lf 401425)) (lf 1990867) (lf 3326217)) (node (node (lf 114910844559503) (lf 123157785346106) (lf 114910844559503) (lf 114910844559503)) (lf 106115288719541) (lf 6510321749) (lf 3490127)) (node (node (lf 1269787) (lf 129751768203276) (lf 1269787) (lf 1269787)) (lf 12953526449) (lf 7047274535) (lf 1335324)) (node (node (lf 97318121824421) (lf 134151828045866) (lf 97318121824421) (lf 97318121824421)) (lf 59928551661581) (lf 16443662515) (lf 113259361976336))))) (node (node (node (node (node (lf 1138821) (lf 900803493189877784) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 127555160834096) (lf 128104447402121) (lf 128104447402121)) (lf 130306155323595) (lf 8389566517)) (node (node (lf 7379454317793767399556) (lf 9298113863140357341214) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362477609) (lf 1071971072872398928) (lf 4362477609) (lf 4362477609)) (lf 102762089264516544363790356) (lf 3375385)) (node (node (lf 792713258540826760) (lf 112163071557696) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107875993) (lf 8389369941) (lf 3473749)) (node (node (lf 10671579275) (lf 828752500785184780) (lf 10671579275) (lf 10671579275)) (lf 1614019) (lf 16040911047) (lf 13087522846))) (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (node (lf 3959791659) (lf 127557308317776) (lf 3959791659) (lf 3959791659)) (lf 114912858300559) (lf 974963)) (node (node (lf 42334217707533) (lf 112161460944936) (lf 42334217707533) (lf 42334217707533)) (lf 92487031319405306755432466) (lf 103367511432038938879508502) (lf 3490079)) (node (node (lf 117108257235091) (lf 123158993305676) (lf 117108257235091) (lf 117108257235091)) (lf 12550758555) (lf 1827023) (lf 3539297)) (node (node (lf 999903581552459926) (lf 104463134605326) (lf 999903581552459926) (lf 999903581552459926)) (lf 7822338331541218279556) (lf 1925227) (lf 918841539252813888))) (node (node (node (lf 2617319431) (lf 12080021532) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 1062950678135930916) (lf 59926672416781) (lf 59926672416781)) (lf 53331750412305) (lf 16846250171)) (node (node (lf 5301739535) (lf 102266661453876) (lf 5301739535) (lf 5301739535)) (lf 12148170901) (lf 794713) (lf 3391803)) (node (node (lf 3691241495) (lf 129756533555308) (lf 3691241495) (lf 3691241495)) (lf 1564735) (lf 1876131) (lf 3539321)) (node (node (lf 95119098552453) (lf 828759098391920660) (lf 95119098552453) (lf 95119098552453)) (lf 99135164195684672269221896) (lf 1135037413930401964) (lf 1135023667417153620))) (node (node (node (lf 84122371432583) (lf 14227767324) (lf 84122371432583) (lf 84122371432583)) (node (lf 4228210703) (lf 8781695107665167712298) (lf 4228210703) (lf 4228210703)) (lf 123709085573265) (lf 2064576)) (node (node (lf 44531361882121) (lf 112162400469046) (lf 44531361882121) (lf 44531361882121)) (lf 11437512784544503480342) (lf 614427) (lf 3424585)) (node (node (lf 1261056275853246472) (lf 8707908112678497615880) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 1581121) (lf 15906709733) (lf 918841536568459288)) (node (node (lf 1384489) (lf 96768163708966) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 7315726385) (lf 7084387473004291375120)))) (node (node (node (node (lf 1138823) (lf 7379409281792660979736) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 12752191550) (lf 101716168319113) (lf 101716168319113)) (lf 114912724033677) (lf 68727329169461)) (node (node (lf 13624254603) (lf 94569274638376) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766673) (lf 1071986466035187820) (lf 106114751766673) (lf 106114751766673)) (lf 8117540287063797563540) (lf 3490073)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 864792845495992488) (lf 8389369885) (lf 3424599)) (node (node (lf 1279038238836817932) (lf 8707628891700623392780) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 46734412161093) (lf 1908841) (lf 954870335466537012))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 130857453863016) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8191291231262545068174) (lf 135805928259766)) (node (node (lf 112709673787531) (lf 138549740404776) (lf 112709673787531) (lf 112709673787531)) (lf 133602945163411) (lf 1728711) (lf 3375405)) (node (node (lf 117110136316053) (lf 138552290541646) (lf 117110136316053) (lf 117110136316053)) (lf 12953542829) (lf 12986944728738600517712) (lf 3441009)) (node (node (lf 303139) (lf 96766955749396) (lf 303139) (lf 303139)) (lf 5302198343) (lf 16040943787) (lf 13087801408))) (node (node (node (lf 13355786375) (lf 864793387331960860) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 828759099599880230) (lf 11611234445) (lf 11611234445)) (lf 44535388905489) (lf 1711436586065756268)) (node (node (lf 113809185431687) (lf 9298059832039456702516) (lf 113809185431687) (lf 113809185431687)) (lf 16443187381) (lf 729113) (lf 3375425)) (node (node (lf 12282175639) (lf 90169080578056) (lf 12282175639) (lf 12282175639)) (lf 4362592311) (lf 1892515) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 9002947938064399990804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 110514274869385) (lf 7449927759) (lf 15033983072))) (node (node (node (lf 110512261111943) (lf 92369580261406) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477613) (lf 936849889374634032) (lf 4362477613) (lf 4362477613)) (lf 123709085524113) (lf 3162371)) (node (node (lf 10035389090457605750792) (lf 138550679928886) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 135802505322663) (lf 1810635) (lf 3391821)) (node (node (lf 119307280490633) (lf 91268860657676) (lf 119307280490633) (lf 119307280490633)) (lf 175926223028272) (lf 16443613413) (lf 107214597963804)) (node (node (lf 26940786663433) (lf 97867943788586) (lf 26940786663433) (lf 26940786663433)) (lf 15772262603) (lf 1657385143260282928) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 128105521225897) (lf 15839199340) (lf 128105521225897) (lf 128105521225897)) (lf 8707800064226900869260) (lf 139104664461525)) (node (node (lf 11476885643) (lf 100066832859176) (lf 11476885643) (lf 11476885643)) (lf 105564995944592) (lf 729171) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 112163608428616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 14832804045) (lf 3490139)) (node (node (lf 10478164980977407000588) (lf 7674728317161321299980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125907840344261) (lf 860201) (lf 954870335600754742))) (node (node (node (lf 11074117765) (lf 954849988058529820) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 828753601907441700) (lf 26941055131685) (lf 26941055131685)) (lf 44535523156041) (lf 206716105719896)) (node (node (lf 774698310208405636) (lf 105564659515436) (lf 774698310208405636) (lf 774698310208405636)) (lf 1482805) (lf 2023575) (lf 3326259)) (node (node (lf 954862087250813074) (lf 138553498501216) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953493677) (lf 15101305041) (lf 3359091)) (node (node (lf 1351843) (lf 130851816718356) (lf 1351843) (lf 1351843)) (lf 15503843527) (lf 8389501005) (lf 13423370312))) (node (node (node (lf 7305658333200028598407) (lf 1008916274136809500) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288686607) (lf 8781695105466144456742) (lf 3288686607) (lf 3288686607)) (lf 6510223433) (lf 2072827)) (node (node (lf 711647915559436422) (lf 8265096207105371308084) (lf 711647915559436422) (lf 711647915559436422)) (lf 16443154581) (lf 15101272265) (lf 3506497)) (node (node (lf 12282224791) (lf 12349145096) (lf 12282224791) (lf 12282224791)) (lf 34638576148511) (lf 1990851) (lf 3539325)) (node (node (lf 3691307015) (lf 12349374500) (lf 3691307015) (lf 3691307015)) (lf 114912455598217) (lf 131407344877774) (lf 83572547584016))) (node (node (node (lf 110511187370117) (lf 7822257243650597011486) (lf 110511187370117) (lf 110511187370117)) (node (lf 401449) (lf 8707908134668730171440) (lf 401449) (lf 401449)) (lf 942163) (lf 3514795)) (node (node (lf 114908697059469) (lf 113262180548666) (lf 114908697059469) (lf 114908697059469)) (lf 9076626847213796245654) (lf 1728667) (lf 3359055)) (node (node (lf 7969822186296669536392) (lf 104463000387596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1581247) (lf 16443547813) (lf 116561319460892)) (node (node (lf 57727649128485) (lf 114360618450986) (lf 57727649128485) (lf 57727649128485)) (lf 1679437) (lf 111830139851395719213236274) (lf 109960827043856)))) (node (node (node (node (lf 1597587) (lf 9298023787849274884120) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 134153170223166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 100949364644900102929465414) (lf 1135041812513980596)) (node (node (lf 42333143932939) (lf 105564391079976) (lf 42333143932939) (lf 42333143932939)) (lf 32439284441139) (lf 680007) (lf 3359007)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 11585104751532957909018) (lf 794719) (lf 3440993)) (node (node (lf 10551960982613777399830) (lf 91268994875406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 125908377247941) (lf 128108541542568) (lf 12483584058))) (node (node (node (lf 13221798021) (lf 11274616860) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 8707628904894762926116) (lf 59926403964965) (lf 59926403964965)) (lf 53331750412361) (lf 16980599027)) (node (node (lf 918828891648401540) (lf 116559775957036) (lf 918828891648401540) (lf 918828891648401540)) (lf 64324987297813) (lf 5973385289) (lf 3408183)) (node (node (lf 1677910035) (lf 14161412144) (lf 1677910035) (lf 1677910035)) (lf 105565599989932) (lf 1892581) (lf 3424633)) (node (node (lf 1351717) (lf 8707601874500905631764) (lf 1351717) (lf 1351717)) (lf 57729796874309) (lf 110016824868412175078228012) (lf 13690830915))) (node (node (node (lf 40133852274697) (lf 1135019264605519900) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485327) (lf 828760199379959850) (lf 7449485327) (lf 7449485327)) (lf 123709085573325) (lf 2072797)) (node (node (lf 9346855575561) (lf 7822257256844736544822) (lf 9346855575561) (lf 9346855575561)) (lf 34638307680295) (lf 1007709) (lf 3293509)) (node (node (lf 10330573011789929414664) (lf 8781397851398063046664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115691405471) (lf 7047258181) (lf 878307490117713936)) (node (node (lf 1035927981128999074) (lf 127554355527716) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7969930299079227113608) (lf 7449976913) (lf 92368640737296))) (node (node (node (lf 110512261243017) (lf 105563719991326) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 8781505960878864318514) (lf 3288703017) (lf 3288703017)) (lf 1728659) (lf 3375377)) (node (node (lf 97316510998665) (lf 138550948364346) (lf 97316510998665) (lf 97316510998665)) (lf 101717107974313) (lf 6510321741) (lf 3539279)) (node (node (lf 2080612379) (lf 130851279847436) (lf 2080612379) (lf 2080612379)) (lf 1581241) (lf 16040927463) (lf 1597468)) (node (node (lf 101716168335525) (lf 12349472816) (lf 101716168335525) (lf 101716168335525)) (lf 100344827939109294114947140) (lf 9224480056519836713138) (lf 116557896908816))))) (node (node (node (node (node (lf 1204357) (lf 927825091356753944) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 129754184122416) (lf 101716705222821) (lf 101716705222821)) (lf 112713566560397) (lf 7852564565)) (node (node (lf 9597722763) (lf 116558836432926) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 1062977067757174888) (lf 3288670225) (lf 3288670225)) (lf 102762974726248130400632852) (lf 3408153)) (node (node (lf 936828446616682632) (lf 9298086860234290741312) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115288703129) (lf 6241820701) (lf 3490133)) (node (node (lf 12550660251) (lf 8707601870102859120652) (lf 12550660251) (lf 12550660251)) (lf 1630403) (lf 16040911015) (lf 878300894926897196))) (node (node (node (lf 4630683653) (lf 112160387203096) (lf 4630683653) (lf 4630683653)) (node (lf 3020251147) (lf 129756331606096) (lf 3020251147) (lf 3020251147)) (lf 131405666967695) (lf 974903)) (node (node (lf 42333143932933) (lf 113260972589096) (lf 42333143932933) (lf 42333143932933)) (lf 102816619602099) (lf 1777863) (lf 3522847)) (node (node (lf 117110136283283) (lf 138552156323916) (lf 117110136283283) (lf 117110136283283)) (lf 16845856939) (lf 1826975) (lf 3162467)) (node (node (lf 999903581552459918) (lf 130851414065166) (lf 999903581552459918) (lf 999903581552459918)) (lf 8412634141899923931268) (lf 7315742795) (lf 1135012670153392192))) (node (node (node (lf 9597689991) (lf 837769590141796380) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8560226089090658467876) (lf 59926403915789) (lf 59926403915789)) (lf 5436465169) (lf 1135045111048913082)) (node (node (lf 5301854223) (lf 105565196386356) (lf 5301854223) (lf 5301854223)) (lf 134702322573461) (lf 6510288921) (lf 3440955)) (node (node (lf 10268893331) (lf 1062977062656868435) (lf 10268893331) (lf 10268893331)) (lf 35738356244535) (lf 1925351) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 8707655917696434176020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754527523827993837576) (lf 1135037413527748780) (lf 14228414548))) (node (node (node (lf 110510650499207) (lf 15033171996) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600043) (lf 9003056036550084984874) (lf 7449600043) (lf 7449600043)) (lf 123709085556937) (lf 16913268928)) (node (node (lf 44533509398541) (lf 113261912113206) (lf 44533509398541) (lf 44533509398541)) (lf 101717107957927) (lf 1007643) (lf 3457353)) (node (node (lf 84122774184073) (lf 8781695088973470040072) (lf 84122774184073) (lf 84122774184073)) (lf 175926223028272) (lf 16443580645) (lf 10939990040)) (node (node (lf 26940786663461) (lf 12349390886) (lf 26940786663461) (lf 26940786663461)) (lf 1663051) (lf 7315529777) (lf 102264245534736)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 13154844740) (lf 128105521160357) (lf 128105521160357)) (lf 130306960629901) (lf 112434676543674628493180980)) (node (node (lf 10403045515) (lf 7527082322370501181480) (lf 10403045515) (lf 10403045515)) (node (lf 106114751733905) (lf 1099008063799459948) (lf 106114751733905) (lf 106114751733905)) (lf 9003002018649834406036) (lf 3522841)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 864792845495992472) (lf 15101305045) (lf 3490135)) (node (node (lf 10478164980977407000588) (lf 828759097855049740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 97926681079912863791333380) (lf 860263) (lf 1135014320561684532))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 130857722298476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8781650092566125297806) (lf 1693418338862825560)) (node (node (lf 95117487743109) (lf 98967589650476) (lf 95117487743109) (lf 95117487743109)) (lf 6863008549520194945170) (lf 1728663) (lf 3506477)) (node (node (lf 117110136283269) (lf 9298167936022699835476) (lf 117110136283269) (lf 117110136283269)) (lf 16980123835) (lf 1585320401457348696) (lf 3457393)) (node (node (lf 319523) (lf 12349243412) (lf 319523) (lf 319523)) (lf 13893181639) (lf 16846250155) (lf 918844288233209928))) (node (node (node (lf 11208351879) (lf 12482723868) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 1044936279760633894) (lf 11611185293) (lf 11611185293)) (lf 6510223437) (lf 1711436586065756252)) (node (node (lf 113810124972175) (lf 109963242962996) (lf 113810124972175) (lf 113810124972175)) (lf 101716973625493) (lf 15101272277) (lf 3408193)) (node (node (lf 10671546515) (lf 91268592222216) (lf 10671546515) (lf 10671546515)) (lf 35738356211743) (lf 1990891) (lf 3441021)) (node (node (lf 8412526040113556504708) (lf 91270471270436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614601) (lf 909391) (lf 16912769148))) (node (node (node (lf 84122371432581) (lf 94568603549726) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288702993) (lf 1044936280431722544) (lf 3288702993) (lf 3288702993)) (lf 1008921229322191048) (lf 3293443)) (node (node (lf 10035389090457605734408) (lf 105565599039546) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7010591510958326464662) (lf 2056413) (lf 3440973)) (node (node (lf 828746454143238280) (lf 93467883945996) (lf 828746454143238280) (lf 828746454143238280)) (lf 175926223028272) (lf 15906676933) (lf 105564055535644)) (node (node (lf 57727649128487) (lf 12349423658) (lf 57727649128487) (lf 57727649128487)) (lf 13758980235) (lf 1657385142991847472) (lf 105562780467216)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 15973417070) (lf 128104984289417) (lf 128104984289417)) (lf 8707854109071898132620) (lf 139104664330421)) (node (node (lf 13624500363) (lf 102265856147496) (lf 13624500363) (lf 13624500363)) (lf 105564995911824) (lf 729159) (lf 3473693)) (node (node (lf 1220629) (lf 113263120072776) (lf 1220629) (lf 1220629)) (lf 34638576115755) (lf 16980353237) (lf 3318163)) (node (node (lf 1279072873654419468) (lf 8707745985290935238668) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 112713432342661) (lf 7047028777) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 1134993975837704220) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8781397866791225835556) (lf 26941055131661) (lf 26941055131661)) (lf 53331750412365) (lf 206715971502168)) (node (node (lf 918813498284261508) (lf 109962706092076) (lf 918813498284261508) (lf 918813498284261508)) (lf 29140480991253) (lf 9076798002143725928598) (lf 3506485)) (node (node (lf 954862087049461892) (lf 1062926485121818636) (lf 954862087049461892) (lf 954862087049461892)) (lf 16980123829) (lf 15101272273) (lf 3342709)) (node (node (lf 1368227) (lf 134150351650836) (lf 1368227) (lf 1368227)) (lf 13893165191) (lf 8389500973) (lf 927853686511222860))) (node (node (node (lf 1122313) (lf 1135017065582231580) (lf 1122313) (lf 1122313)) (node (lf 7449485355) (lf 828759099868315690) (lf 7449485355) (lf 7449485355)) (lf 5436416017) (lf 16980549869)) (node (node (lf 927820697673220230) (lf 116560312827956) (lf 927820697673220230) (lf 927820697673220230)) (lf 134702322458773) (lf 15101272217) (lf 3522881)) (node (node (lf 12282159239) (lf 114358336749576) (lf 12282159239) (lf 12282159239)) (lf 4228341791) (lf 1990819) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 104464611000356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128106595131529) (lf 16040935630) (lf 9663905808))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477585) (lf 8781695110963702595632) (lf 4362477585) (lf 4362477585)) (lf 1745107) (lf 3547567)) (node (node (lf 97316511015049) (lf 8265096210403906191418) (lf 97316511015049) (lf 97316511015049)) (lf 9076653869361651826838) (lf 1663131) (lf 3440975)) (node (node (lf 972878684850667656) (lf 107761535320076) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953575609) (lf 15369543845) (lf 138549404860444)) (node (node (lf 57727112224777) (lf 127554758180906) (lf 57727112224777) (lf 57727112224777)) (lf 59928820162629) (lf 16577896691) (lf 7600977371862391160848)))) (node (node (node (node (lf 7158066364012550996100) (lf 105563317338136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 114362363281476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 100948774286038799349235726) (lf 1135041812513849524)) (node (node (lf 15944059559941) (lf 7822320299542938452008) (lf 15944059559941) (lf 15944059559941)) (lf 63225610018867) (lf 974919) (lf 3408159)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 11585104751532957843482) (lf 778319) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 93468018163726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 117111747289221) (lf 1049465172316979368) (lf 13087752250))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 828759099465662500) (lf 59926403964941) (lf 59926403964941)) (lf 5436465225) (lf 16980599019)) (node (node (lf 1171471) (lf 123156845821996) (lf 1171471) (lf 1171471)) (lf 1387172460461703188) (lf 729173) (lf 3424567)) (node (node (lf 2080579607) (lf 13959323728) (lf 2080579607) (lf 2080579607)) (lf 138551351525548) (lf 1925349) (lf 3449251)) (node (node (lf 29140078370853) (lf 6494019607249497178132) (lf 29140078370853) (lf 29140078370853)) (lf 44535120437257) (lf 139104127393965) (lf 13691805772))) (node (node (node (lf 40134926082057) (lf 13690830876) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228210727) (lf 936849888971980842) (lf 4228210727) (lf 4228210727)) (lf 114912858316945) (lf 16980549869)) (node (node (lf 26939175854093) (lf 102266795671606) (lf 26939175854093) (lf 26939175854093)) (lf 11437260579116744491030) (lf 761883) (lf 3342661)) (node (node (lf 1261056275853262868) (lf 828759097586614280) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 106115691372703) (lf 7315693637) (lf 10939924496)) (node (node (lf 1035920284480454790) (lf 129753378816036) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8560226109437932765320) (lf 7449976881) (lf 94567664025616))) (node (node (node (lf 7379382255801213173892) (lf 109961766567966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605713) (lf 1062953978012991550) (lf 35737416605713) (lf 35737416605713)) (lf 1744981) (lf 3408145)) (node (node (lf 114908697043081) (lf 9298059838636526469184) (lf 114908697043081) (lf 114908697043081)) (lf 101717107974297) (lf 8389402717) (lf 3375445)) (node (node (lf 3959660571) (lf 134149814779916) (lf 3959660571) (lf 3959660571)) (lf 1581233) (lf 16577798375) (lf 10603487262)) (node (node (lf 92919941079177) (lf 104465416306736) (lf 92919941079177) (lf 92919941079177)) (lf 100344237589254090412032012) (lf 2007157) (lf 123154966773776))))))
set_option maxRecDepth 524288 in
private def p20305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e01580b4969722341398b4a82cb22d40c385130a46190444684d702922cac57c853903460d1421980bf052609cc0b287df13fa24f41b7830d09f21b4c04984250e62035c3418011008e03b45d8817103d20b3c4e941659656052407c817102ee0b2c186415b82ca126c0ad4bc589ce13740c84bc382be2f065ab86d0977f11cc25f81210c16141c2434b4f88ee2d3a5dec0a3087603aa57ac47715e92eee36b837097730d341b34bb78a3a2cbc5ba4bb5916a22fc44687218a3a2dd439087230daa2eba397c7310e5d2cb628e8b2c87330e642454bb389822de25b8c4770a2e2dc25d8c5270346279402781da975f09cc1b84bad8a4e2be2596cb2d16e92c7e08e819095ff148457f474b88ee2dc2178c2f10e952bf61a5813f06d62bf458f4b4d8a4209dc0608b4d06d92eae286811b16ce2ea657d815e974f13342868473023a180c2438ba5971218ca5c7c473023a2e3a093c12f024e007a0d5c52702aa061c0d54ba38c0a2c325d0c17f16cd12c625984b105e52e7e051818e973b0fac27c4b9b8242141c3058b0e85e31d3439d42ef85de12d41784b998d321c8c3a94b978c7618143274b6996d218ba5cac14d1727134c0b94b9188e62e3e30184869657149c5954b398a1a13343018b38971b1a940ce4b4986920daa599c0bf169113ae27884eb16652e2e03c8ac097132af439d406580de019400f4b878c1618ca5c2c30302ee05cc0168b62961b147426284ff16191af6171831d0d7a1b163a686c48d771d5c35d4b838e7618ca53cc29d14f11c2e3ab870b09492cb6596836e891f134c2474b818bfe18ca36bc6d90dad1be639886f896ff01740b14b7d8da22dee144837096f304740af4a9782fa148426285010a5e1c643ab869d06b22a5a5bbc0a312f52a7e3138a9e96eb1314280852e96e70d1c1b54aab853a2aaa5b8c12d091d2dbe2648b6d8b2618d2295c4c308aa14aa5b5c47b09f12da624f83c896cf046c0c84b658ad607225afc52716bd2d8e293835f16c2011c0d44b618a4e0d7c59a8af70306007a5afc35d15412ca62808b2895cf11dc5734b5d965204fc392819d0d4f1b643534b5b8a2211ac29c46bf8e7e1afa5acc501098e2ca40af871d16af1cfc3444aff95fe067259bcb370d392d5601981311447005405d46a58d4a288c1b64b5388ee14542474b5188ee123a5a7c39309152d3636a8b07033d2d2e14989fc969302640824b4784f20dc25a2c47709152d0e39187209683044c1574b3f82fe064259ec19115f71a4c3434aaf82fa04fc57d819c810b2abc0af40838106000c0424b3b84ee0db259cc11d161f11cc5874b378eae1c6259ac52706be2cce0aa81a49663061406481a2962313042398b10965f0dac596c72114471c8c36a44898912288a153c2a705e52cae1b0815515412ca6263852e964f18ec2908145053a0d5418e86c50e9a1a7c0ce4b2584f20db2591c3af07c52c863a6874a963f14841a5818103392c763a78703090d2c6e38d8a9896331c1c39187530c9d2c5e05185b512f50f2e1e587018e022c563a686e28e071cfc3814b1388e612ec2438abf15312c46243815f0e021d343434b0f890e1c0c39f869503212c36327852f156b2ad43a54b0b829a05ca584c5ff0c9d2c1e39186a4960b2adc0c846938e9a1a4a581c7210e461d0a580c34f15362bfe1b58afd8d3a1d5c3664afb83221a743ab869095f3052455045c78a46171a57bc1850349070601481c095eb14541c9848c8b1713340b145898b16162425b4af38e862bc6391868c95df15942ce4aed8372022c126822e95d703cc05a40bd812a13e205cc0b9000a02f2163c1bb058d2ba62b9861c858f044c1638adc95cf143c24746dd812208b2203c4f9011a101c05d440f8e2e1b72204c409081e13e2572c3b3003d2b8e2a485410b392b861c1848107211cde26884b6891300ec24446738ce61cda336c66d00011ac62d784f88d1f1d1c35846778cee1a3a1d5c3850755014e02984b6849f06d401a824f038d2b7e02781de8d571d1c355441b870a00f42bb83a6882b106c276841495bb17ec1594adb836a00f42bb81ca95b316c404b822e95af16b411645c78a1e133c29c45c58b8a14fc2e34ad58cfa1fde3ab869c8fe713dc20947f18fe6115c22587f08fe71fdc3f884390fe51fde229844712211fc63fb843f0fe12b4e11082190ad6166a568c36f159f1cf439f86d090d7164c2ca886a959b1d04565c7310dcd168e29184d508da14e22d0c5a30a7a1682564c52308ee133c25b4ac78a4611741f5842c8bcf2b1c2f485e7150d2b1e53785e314e1191632286430ab12b1655381ab07cb061400f43df87ca129c1ef4489870a12242b983aa958713640ba4ac189b205da55fc71b157b1d343804abb831e2ae6381873f0d292ade3498ab58e9a1c6a500c3e907fd27664ec820714011bee4b5820712e1087e0da81b7043d19d633a86fa88b714941d783eb08b610b2559c3af0a46118421645d98b5a08c22ebc5d90a8e175a558c163155f1a743ab8684955b12dc3158558955705fc18e41798b6213e20b7c179095605ba554c325012a08ba553c14f030606aa552c5670b352a8e1448453014603aa54dc52102fa2a6a550c18703492a7e14e82e2953b13343194a9b869e2a5a54cc51d097613ec2974a97828a0672046c089011a13e254ac1130561) (ReplayFast.packedGroup 6 0x1fa623c07f188b003c098463d8c7a13e2621c4c7023e1cca620c15f187f128c3194c3d8a161a4c376818f187713941ff4c39806602d261bc3ed0ab130d65df860b174930ce2ff8b5095e7309c5798bf0986300540984c2f8056104a394c6a10dee1ca2616c4a102c530ae240862e980317fc6004c2987de104a613c14302c530961d6841e984700c41d24b698c06164c5b44c2184f603b260fc56d0b85305604380ba97af2d3c1c98bd69577143408e8abb171d2f9e09f817d03351c1655e871b0a5d0ff61c68bef07fa1bc4382473389f6182c5f346e78a060e343738bee883b10742f586758cea1cca599c41f1666100258ac3c3162a0ff2607c1a3030e0d8a5f9cbc50c9d2e262da85ec970715cc1d346219712120a30fc6210a82187a588c4c10c0614142438b11157a128c5c14be78a5a2afc243466f8cde1c3a5bac569074d2d9e2ed841c96c72d5c38684cd17ce2eca5b0c50d162718ec3274ac5962618ba557c70d155e2b141c585ff09252d6601e8577039d2c4e24f83c2958b164c31b4aaf8dca1c342c98bf28eaf0fa420e474d968a2d4409783a68e8f00ec1d3473f8b66105a1d1c56907451cf6016803109191cd62e785ec8e6316d451346eb8dea1baa394c51f18291c9e2698c0e8e4705545b0471782aa2d8a28ec51d16b11c562908aae8e27149c562471189f62c4a36cc50d16cd07062b181c08a6714745ba419f8a42067a151c51d0a6506ce0d982a2854b06cc152438f87060e3a1c8c3830721107e28f841e890f11cc243448388e6120a298c51d0a61066e290819a8847147c211441d8a3e1072210c51f08411b2636c86c88d731b6435c44e98e4613a20ebc72303ad1a6639186988dd31c8c37446f18e621bc2341c7310d0519c639f86708e1b1cfc39e46ed8e9a1bb22fac7570be91b7e3ab870c8d871d5c36146cb8d961b7a33cc7170cf114ee3a3853a8cdb1d1c33645f58e6a17d229dc7270a751c3e394853a89d31c54274470d8e2613a2252c711094919c638684a483af1c3c25240018ce200020d7c1af03ad14ae28e852a983b05140cec521033914b628e852c969f134428a8b4e983705240d24b5b8c4e2a721ccc51707312d062918b5a95ef149c57b4adf83762d0236ec1b90db92b760db8ade8bfb06ec56e45d9837217620e7c1b5039d07360da81cc87470e141d143a9870a0ea223dc47b0bf92aa60dc8aa8822b11f408a41c9836a07220e5c1b50395071e0da81c683c306dc0f041e3836e078a114c1b9045114e6291853883bf06dc0ef41dd836e07720edc1b703b5124e23b8492891b11dc246449188ee12421f9c38907e50e961c283a4874f0e141d3442d8a4a10b21dcc387077108c60dc8230845706e4115422f837208ba116c1b9045910be292842e8857149421544318a4a10c2159c1bb05650ac60dd82b0855f06ec1574a9583762a520d4c5270351068e29381a29543149c55041a58a4e06920d3c527034d302e26a8c0a83570d840d54ad983722b62553c527154d30660a38170982f0ec425b4c158336139420f4c1387d6105a608c14305c90e6623b861507312f7608f8bdc8917166424546c58d8a1a7a607c17302ee04940324b318a4e2cc2380c60d0e01302e2918c0a850f0a1c2f74c058a1a2cfa5eac60d17a92ca63a986f38e461bca380c4730a1a1c0258ec7070ea52c5658a86ec8e03193c0908b1c8dcf1c041e1468d8a3a2ca2245c47700be133460284a3093e058c345868d0e621c8c3738743078e18dc1c585ff09153036398849f0dce0f22064c0c90196007a5c7c4cd0a1a2e3a605c51108ce14e25eac50d17a914be28e852e9813189c3194b0d8c762c32603cb3d02b5301623b84cd0b32301431a84a10e821d0c39887230dce1a341e3815b0716045c2464c05899a017c2cc8c0382c62bcc31a4af98a462be25fdc73b0c5d2f36294866696f3148409f819c96cb141c08e8b3e8d1306d45b24165916a05944468bcd0d121c8445988bf09aa2fea344c721117e144c40982850b2a13341b886d10e7e1cf434486350c6e128c2ff8b7902be22f4600c11716a118fe24d869c8c7b18fc31e85588dcb1cfc372448588e6047459f8ab909092ffe5e0816297fb2f7c1b3469b8db21a6a5fdc4cf102622dc45e805f17f3141c08e815b15f62cfa5fbcb030c692fd65ab815a97e70f0c24f863497e3189c31a4b7189a62dc25f7c47309092fb6051819282cb2f340b288b502fa223440984cd0b2a2fae14283510d392fa608d8bc397860dc25f2c11b0a0e2f763058b10979b19a426b88b50a26148c446828517ba0a645f28bcd0a712e362908b8c979b119c05c8bcd12e11a76290836f0d9a1b443ab873f0d3a1cf40ce8be7894618d25f2c88d0b2a2f8e2d08a0497bb22342ca82850b4616845ee4be186e206445efc6930d9d2f761498a0497b70eb41e44bd98dea19f25cfc50b173d2c3e2838b0e97af195c20a4bd582422c3a337c0010e2e19ba5aec50102fa14845ae4b718c2e2dc256bc1b915ad2f4e09f815e891f11dc28b848e97a3046c0af4bcf80b6058a5e6c7df014622e25e5c11703212f260b78171029a0c325dac4d900f2042c0848087017600dc01983dd096605c25a5c6930cfd2576565868a82cb2ed40b2886e8e0f1c8c383495992ce25640f5895c8deb1d5c37a416582ca22d459583111695)) (q (ReplayFast.packedGroup 6 0x133c18d4cc985ae33221ccc4d107312f56181814d1a3d1c0625f87008d4b1a940cf473788ee1cda1e6c04d079a0ee2380cbd509ce1c0228cc1870a4e190428c84f89a97061c0d14c2180ba3082690c14902ee2cc4032478f87d234823c6cd4b0f1a180c3c74d4d8a96150c2ce4d4b8c1618143e244878c1a121a52ac4cf0a1e2d1251bc3890aa20e1c2a5846514a9259e1c283890a2211ac2084959870a0e1c2a5854309aa11b41ed83dd00f616720fbc96712b207c40fb8a369a8711a46a14d49870a15542a184d3091a2d14096861c9a8f059c25b4a558ba610aa525c5d30861259e4b38a5503d2292a68bc4fd1a2d0f861c2838709b20f826a2cce715811ede3d88a610486295a3d8c235047a29c2224c64109f110f621e843708921ec221ec7b7087a1eba6a1c385070e01e426c83dc9a83263c4c9823913152ff65fe8b649a7f1efc3da838d0f910ff61d6850b09960e3408e8bef0dce1bfc37a83fc9713114c5c4431b8a1e123218cc31b09ce0c62329c0030261193632684dd0ca502161aa80849a7b14c459b819e9a770d5c4374d3984da223269bc1b9045e154400f408b811608a269ac56b006a072a152c5f3054908462b582111a6700bc0e541b38be604340d94c03827e300a2c3c58703b934c602781da9a5f012c0ef4d2d8096076a695c045035d34a632486629a4f0bfc0bb45d981221762692c17d0a02063a170c58715b90b7e17084a305bd348e26b8b409a430eb421e841e9a3f135c0b942b7948a0adc53d4911889e110c22a89108c7b146431e45c98b9210c21ebc3d70ad200c41d4408f8222023c00f4d1d89860a8a68dc497094214b459b819c98e705541af81a8950713242c98c729503134c037812b02e129b65418a6d0bca2a02517ca2f14121794516489f8b2a227a41dc595107534662ca888c9a2f13142278cb49a2b006400580ba9a2715d40e44c39811a30e2688c6870d260632687cab703253436582852e8b5b2b642d68aa909f1342e0398069003d2fde262859517ee14ba650cca11741342610481c69a0f005409b4d05811a33bc05a4d03897e2e6a680c033026d065e28580a9032906360c684df032d15fe2bf862c99ff13f42964cfd89fa113c2964cfb8072124a67cc039007a123267bc54b0aa2175254acbf70a591be63868b57152919c635186f90d42148406183ad0ce2138420f4cf5899a057a579c4cd15e52a562668a9516b530063868b6e952b30040af4573899e143c67885fb152a15ca679c56d0c392e065a28b8116a115ce30e8573091933c65a88b4502262e0601d8130810b189c2668c5b03021a84042870d022e2e0257ac4d115e927a612c89e899df00cc01b848c9973133465c40c999c203241f2cce10352069c0a983e499db021c06b4ceb898e14ba674c187034d339e25584b307c133965ad8b030d1903361db80cd0859338e1aa88c499c3060c0a781a48e231834388470589f61c12593c181164d337e1ae81a699bb053c5af409f8c660bc4329409b813e026a15fcbbf02420a7415f4ba997522e8266dc43719b30fa42104c35897e30d2360cc1d0d82316a5b3c0c104f603aa1fec44b07d22d9c1fe4821897e13244104cd78c4e212a66ac5cf1255075e0eb863499a7135423683e299a3164c4674ccf8b6a18ec3284c1d828a3072583c3f309f11b0658386c0999b18145864c1d86aa2a7a274c4e90ea502160a2808518392c662da83e90839121e58c84868d6f036423280d4857f1adc15f45bb8b761942665c62711d92356302860311a9332601c8cc78aea073a662c35906a621da5bcc13f010a2de22c0c5810afe12da1e5c44b0795330e31387e29983050c0af4cbf897e32f63058503174932ee1c68bee9973164c5f84cb78c4e23a265ac633160614b2659c627102d32c6266870d16ae18d4251815e995f12fc656c6030a0a2e9235bc7070d6d32ae22c8530995301f4182814d15812c6e1ab8714957f2afc5df41398d262c6a09ac139000e04d2653c58303c53296002807e992f325c3484ca38236147204dc0a301360e3c000c6cb00012c4608e8b1099432adc3464c9f871213e264ec0c70335326e241838b0825326613d80c101d9325e3fb8c5a95e701742c98af2845b16c404b822c854f12ac254835b054d32561ab819e8e1f00d40e7440f8e1e103c1c74c938186066a648c18106ae2de241fc5b5107d1aa636586a8991f15bc1d34c8d803e03460c280d10345322e0be819c99130ee425b464b8e92192a375c6eb0801321e31d86de990b1c3431a41d783ae1d0a62fcc5f0335320e5de85df080132062b38aa50d93152430e431d863a1b243aa4c7f8bf2187263ec14b010131ee04380b498f30ebc2154c77829a05da5f9c5950c6d2d4e3498b2117e52b1628a8b53091a17fc1c58ac498eb138c2004c738e1a1b945624c7182fa0642637c3e90dbd31b625a817298d70eb43ab47058e0a121a634cb370a59319e03b816e98cb01dc0bb42ab855611ea5b4c6e50e1a2da2631c6f90e3d31860a4817698bf128420f4c5d886e1d5a62dc3550302307262cc04b0435315e1c585ff1689315634380a31879314e0a18bb287970e3428183cb17dd2e965d2848698a31cf41114729875a030c39486e5079130b61c5811709190f1661683c4989f026420c4b8197022d42626c40118971bc434b4c49808e) (q (ReplayFast.packedGroup 6 0x7a2b6c56f0ada2d124aec605181105860b0895d17b51bf601981328d4f1bf4353819a98af376c62b4e1f95f62f4a0ebc4cd0c4e075a70ecb990ca1386e08280a9051622d22e1c5470b8537a66f487429c33189c65a4de9968637a270bc593093138562d98d41047e091452b4ab1827e2ac40cd44878a0a121a709c4690726104a708c5c5142932ee2258cba9c1f164c4024e0d86da2f7c0c9486390c6215c1c6885c9c1701dc1458177044608640a58ca69c1301cc35ac12902dd19ce1a781451719183e35a86730c1d381e23585c69c0b142c0548192943f287c0cf4e0386a22d72700c5b712f52c2e17f8b0a9bff2b1c4144dfd8b9e37926fdcbc106e137e605081929ab7030c6ad4df785020dc26fac5b70c990e6e3688b24807f0e6c39e8cef19f200fa6b0c5b50a1a028c22981930eab1a5c34d86f10eaa3582635c43518d5312e1f483ff98960ffa6f4c4c51bd12e462828b909be7166424c4c9b8e0e0f9c64d406787261344572806707b937c62648593075a11cc0eb40b38166042a352c28901861a926f7cacf16dd37b622e85389bd711b42e3439d873a29526f4c4ff0a5d32d62628cb49bcf189c6e9c1451ba537962f786750845378e1a88afe9ae735cc24c4bbb97761d126c2c46b1b0930fe24d8c3e9797376c5be4ae983022d32566c48d15d22d4231bc4c90a1e133c31b8acc8bab1b246c185d4975705f409f84cd17552b3656686951795378628580a30512064c6efcbdf06e137761b286649bb7164c264870d0c6e127c5b74dd982fa2d320cec17d06a206726ebc4bf0c16375a626c0a3189a2fb21efc38b07bd375e0be8121161d37561a5836a95072a0c3a74947928e075a44fc593113d22662ca85931131140e1c685029ba70eb40eb4503897e140c2414dd18386088a60bc62b182d027e313809e9587053403e83051585371e0c0834b1b8e126c57f4dc7869606041b58aff1b8e1b426e7c0a51b9b16e44bd4ad18b2a1262319cad10c65372e2d883f29b9310ec5004dc78e1a30fa6e2c4a303352b9e2678ae695cb0e1c5724daf8c0a36ba65dc5030b2632ec3738abd093e1cec5b74dc3899e33bc6c84c578dee1b7a31bc70d0dca18dc62b83c29b83289450882fd0b4136fe368836e981b164c2f84c0388a602942dc8400943f2b5407543a3943e0e8c512468b980630343454dbd88ca171a243c11f090d15962b2859a8c7f0a142ca863e8b7714242dd4dbb8c06193a5adc627099a1b3436886bb0e1a2d5c1718b5b0576057a396c593089617ba36fc439018e359a20ec5eb083a1cb424f8c84893b0fa437a86df093a1d5a6dcc5450aae1872589c23104a51b2629e86c8863b0c745894db78a86155430e4d898a7a3622057c54b0aaa18b40574db58a8a15342cd4db38a86152c2cd4db18b02166a6d7c60311ad292e2a583870aa20e245254dad88960e345484dab8296078a6d4c5450a9a06dc0da859b04352e9625f8ba481ab011c06a4da785ee0bbc31482b2839b00e40e64da58b7217c21ecc3d90b41368e36088ec9b4314fc2a086469b3f044c1594d9d8b42284a6cdca71148a09044c94d999992365e20d8a549b2b17dc30e853d0c59364e1e98c8114a936462678ae717060c6a1d3c3d50e7a0e9a545ca8f14e617945454d8f8b72363614180a513211cde04b823087670ecc39b45ab95b213e2117c5ab045d2a9636088ea8b07088c10c858315492dd62c9891a87a70f4c5ba4d739ae61d0a5c8c4bf1721109621284f88ae315c40e64d8b8aca166c6c4c5470b81361e25484ab05e5361623283f29b0714fc2a7861c9af7030c20f4cf39af633ca6c0c5f90c8e14fc63f4d7f8c4e22526beca71150e1784546404b8436012c1114c8784fa29d2325c63b190e192a6bdc5410a9e17026bcc27b13f9321e2908c869aef10dc67f4d758aea07326b9caf117a5316662c82228b7718ec2dd4c5998b201fa6b8c4c50a5e1c743868b57188135be2ba861c8097012c0f14d6d844a0c7a6b5c73d02e10bc617884989ad309e41a485cf06d217bc39786d28c43180c3104cbd8c1618825eeccbd09462f725c4c4530b9e359c33a8b889acf173c66c4d6389aa1184591463f83020d2c31f8d629acb0a1413f888c9a730a1469c4d6383020d2c5c64d618ca231d626e8c7497bb140c5ee4d5f8c0a16d43264d5d899a18d2601c4cd1805356e0c0834b0d49353631388e0815f0e1c23c84b6815702ac057801e9833134c0928c188b3f14fc2a3859e822b051c08a4c6d895231b202ac3b300a90f8603c8d4d07c10f8e1f183dd0ad20eaa693c4d902e205cc03e830c970f12fc5c3483b8b2620ea318c14d1a4d126631884990c6d188628184bf0b260e343108636990f06046434d59829a01dc18281769aaf0c246334d558b6a164c22583e9075a10726a9c4d508c214e265ec4cd023e32f26a8c1a9034e12ac2788538959b2d4418d85ff071618dc56683c29a9f119429c84a7095610b427b81a2999f140c65d4a6d8c4e2fda2f3c5e714d92fce2848cce97db142c5f64bd182862f425e7c4cd179d0f2e25e83ca96db13345f944c389862db2399c4c50e651b9e25e86e6969b0d445a64d09829e068a638c4cd17e1309e2668c268beb1404638447588ea17d2410c02f1a110bee2668820854f024411441c185f60a9a0d6c1ad0381347e0a48b5e8637) (ReplayFast.packedGroup 6 0x23a23ec47d08ee04da716c55500160acc09b8c6d05e535ae269812b1ad538ae058810a839b0b5c0e64091812208c2714c00501ad0f2624d84a107911d2e269874a9c4f1a443a48c0516c2076608b81d89c4b28fc52181ef1469386e4fe81f5142532262c48c8898df05245604a538dea1fdc529445189fa11442984bd98a3e13f46374bbd97b22ef26a7c1110261303e0a48c0f0ab5320e1a68b248d4f033c6a784ed09e210b425981a28d470c0c5c5443b87d210ec061850b014605f40cd86a70d3e1a8c37686831905156e0a481a88047008c2ad83fb1c130f041c74de78a92078a6f1c37f13f90d3e1a7814502fa2e3203ac14d06062b0403a87169ba702e45bb44ff89fe14c26b3c37d061d342621c8d66822b062408a42ab8c520aaa667c4bd199d1cde0c18d088b6316c439b4c8589923212562c4c915892abe2648aae9a0b11dc6824b69897a2da2620c4cd188119c6220867087fb10e41fe46a781861a9c2104db5898a2f4a6d2c34f06dd327e23c8c9e8bd7164c2f5411585520452217c3eb085d35ce3058c089a3b04fc67a4d178c7633ae2db8650973b14945ce4cbb873e123264aca471189317e1418da498af1284211473f81321cfa610c0c118412dae301862e948f06045234a9b8ab219145b54a538186317a523c0c1192916663058bbf157a1cec24c41e992c6291c0f48a52833f0c247044085810a067c6918668833f067c48280850cd2135c54d86650a2614e4232819f0b32315c2c98d4d0992148448588e1121211cc6e945999536315c042819f0cca19a428984d70a72356421984650b3232f44854599918e242c44e8909161616641d681170dcd315e0cf8905010a134c65d86650a2e067c33485c70866119462b8908876b0ed425b4cbb8cca067c28b86690b46240255fcabf15310f8e25983e300760f72621cc630a592fc6264811719752f962ca8bf09637051c09181708dbf17fc68b4085810a067c40f4085810a1b7c0cf866908d6171c58d890b0746231a58dc6650662067c36f8669010a11ac2e3890b023a141c58d88ee97bb02640c643a3827e2f920c7c09919d50586004801b026102160cf881f033e241436f8669010a067c33285130b462404485838d0896164c1d183fd08ca2422042c19f120a2a6c33486df0cca0214198819f0b8e1194484819f0cca171c26786df0a26122c44e84330b26231c266813f02c102162e38465099e1994289819f1212063c477808511c1063e0cf8665027e164c26685c7099e144c245889d08662f74463816182362f4c0b08057031d2f762e388550c2e0bf40978a5507a6284a54dc6690cca144c2d1819f120102ee04680ba831f142c0be86850d0e1fdc349819b031e02fc04c8e1a90cf2d4424984d10835087e6da821e8dbf067c429469d80ae0f2231bc4c906a2164c34e419f833e164c31b817d09920d4434ec2790d3918de31b819f0cca2a6c5ee88670a26348c26b8d590a721194425885f0c4e2dbc39c86f50dbe21825eecd1d033d2a6e6f1819f0cca202c26488450b262a6c433851317ba217c23585c710ca208c3058d7297bb2f742258865099e0a1254dc5930992115454d8c430e3a21946588517022e2aba6f1cde3066219926f1c80b179304fc5e4884e9a3b11547128d1c979306046f14aa5848e281a54dc4550545250647d8aa511b118de0cf8593128218dc6bf819f1bce132431a87390fee2a6c44a4637833e164c0cf83bb0b42379c4a08bc90cca284c17f86690a26348c26b8539086611940be8893114a229c6eb850b075a18dc4544b83891a2e0c5a84de7928220f25f5c5290cd125064a0817d033e16642648bea9283067c1dd85a10b322f2433289410cd2144c69184d70a7210cc2328e27099214844258de710c1389e1dd85a10b32284c17f885f108a32f443282859bb60a12711c34b109d379601c81c697c30eb421f8de497932f24408819f099216645f0817d17d52f864058bc9827e380c41e813f033e132402f816316ae0a163688e22833f19940cf86690a26135c2d182851ab22f2458088e2979319a433285130b462162142c6690cca067c5e485130b4621644518285119e375c48d42858a26135c29c85a309ae0a1431882ff020609cc4fe428582fa238c14286729793067c33286691a46144c2d1885902fa2f240378be11b212f260cf866516e219a469185130b46135c42c817d17922f8608b88a3122a142c1428be09c430c247104463820a042c23180d8807f1364095803e99d7041408580bf0866107a5a1c6cf0d262f1259bcb370a65067e332819f0a26168c412819f0cca144c2d18b430cca13340cf85130b460d4442c817d16f2045c08e885512352d0e26688cf10b2046c6eb817d17a6246c34385c70d2611ac0c8850b1229215630b8ae683b317fc573419f833e076441648078a1606420ecc19f027e0d4413c81d91719201630882aa83b305f4433419f900a33ac1a88e230d9a1b540ec819f168602fc063853308b6201a0ecc4c50daa2d0c29784fd104d067e3fb819f02fa202a02ac1d900a9208e422811f10c902ce23480b2900b2014411813f10aa380e0be8de299d704fc7128ceb09be378a402ce03100a14cc712c7250dae388e1a88b249c07380c42c419d827e0672692c105022e02646924e218386382a60ccad10e762c846af456f9832)))) (q (q (ReplayFast.packedGroup 6 0x8cc37c8721842a0a4a37cc5b30df2090c11e89eb06f6091c4b782330bc627d40808294854b04341524087810e2baa345c9d5047a27ba2bac2331a2615d438787210b96081c34547218b7a081c4b946f993ee08f451546a9840e27ba345ca15047e27ba304c60912de08d44b54609848208dc4e845cd8b9a196c11985c48bdb0b244fe45cd8466172c05c85bc8b97172c122823f13d5172e4fc8237140d16f64b8897b047225ba2d3c0fb141114ee09f84cd0b26115c02e868b16fd0e6e42f801786ca005c44080851bb21fe2072c17d06a22de2065cddf0319005e00b834d199e239200bc0cb104e217c710892701ca1fe400b89250a26168c29d89150b2632c41cd40178196209c00b885e8a77047435440e590be09dc1b786cf0d26032c413853b11e62d944918b2d124a388449386d116ae1be425184a10e1a1b3437a84cd0c6635742ff858d15ce045c0ad8b3f031a015c02e84db01ba039448a841f1ac6248229dc0cb104e217c13b8e21124e0dbc36786930662234408d818d01420ccc45c447580ba115c2c9836f0da21b945ab829f87922dfa125c14316b5032e42f80cb0ff2092c492819f8a661c9436b8b7a8197092c49285330e361a4c28087bf0f76067c46880cb0e4222920cfc24b124a14cc38d8abd0292388449387bf0f762edc5df83451246032428b8d6a81970524598819f1aae045c0918191003e05ec065424b9c42249c3df87bb0a26135c29c8e430ff2092c1ec829e8843074c5d843d98292067c1848e3d02ee05cc23880690246323214fce21124e2dc449184bf114a16545bd86d10e1a2f94472863105fe0f64509424b9c42249c26b8e430ff20a2442f85130a7210cc0a483650f721ef44688b7b0d9a1b3c36886d30d262af4386872f177e248c6ed891508c224842e685950b1e1644452824b060a2cba125c8a500fa1bd446881490f721ef44728d27022e06345e280a111720a7c125853b0e5616f439a424b8b96092c2f6429f8c4e180414f8474849702642d385a90842037451c824b12a1173624c85ef0be217fc30086090b9a172c573853b022e1cac0c680a10b79390e42f8e21124e144c26b8539086605243df87bb0b4624542c98e4311a216644918d6b1bb603243688b25868a2c92721ce21124e135c28985390f761efc690814900ca0b2c0b84ccf86920d444798b2b110130165cc8c048df32ecc67a86a99246045c08d885511a1158e0a186f8872314040bf80a11a1e14c20d6c56307221aa40d64bdd822e2f7237fc6ff199d33ee01e8cfa9403141c08e834b0e29063e1d683e9031e28025f7c28f00ee0412594c11d17dd1bfe37f86f518d503a6594865081cf046c073818d0d2a1a4c5ab86cf02b603a41b840e781ce03945e0c3711782056a093c73b0e861d143498af10dae046c0c6812702b539062208c249b93142c0518dc89c7f145c27c4e1386ca19a26dfc53918fb144c3324b9f89ae0c1c096840f02dd1cfe5cc819486cf045c5cf427384e60d9a032c149166231f4032439783261cfc328412781c60dc2056cb571b7d019e1cb84f709e211a457a8e13185204446a780ad00ce049a1cbc4f709e211a41cb80b10825109e21385d69c37052470d41cd8aea07321e8c4b707a205da704c1bb036e0bba2aec55d1c112ef61f48bbd083d38f61848b2f80fa2b02143c595050d005e597868c8023004400b80d69bfb06ec0dc83289af705c410981728e1703146fe44e18a3e189c0a28c090e721bd438584e11af51f6e37086e30dea2c8420f84db172d09f669c88b504fa0a0c3ed4e3b8126035a51cc97101ba254a1dcc3b913a5170e11f8a38884b14f42e143b993d608ec4b8404d879e01341dc41a183421092252c47316ca1a6c2524e3989ae356271bc0cf18e538d63018b611c672c745c8468984161a22718c1491a9537b62888dec99d714346754cff98161712362c35719221b146b6499d956a33fa2bec57d133a174a6b6c17f1ad929ae1be837506fe29aa710c6491bb9386e26b855b1c5e069218ec63b053a0c72035c14b00d62b025d4c11b17512e0e39e8b82881f143c39e8d9087ef0e0c20743bf87ee0efc1c749e99336275c13289d0933b14fc2ce426986f60a4a12dc25b141227a44d3425b84b6097413489e484b7268412d899c9c1702d404481a281030034002808096ff132c5bf4ae589b22b9400f806b07b9351601d841299db011c6764d21829205dc6908c7d81f2060c0d144a986be055460d8303030638bc6d384a915ba0bcc2a482b29897142c5738a55022e0e2c625818c8d4f119435340cb8296032c0d14c2980f2136428a839315ea11a401f83dd024a2b940568c2898df05cc63e816e88c7159c30e41c5801e005406b40ab86fa02aa059c111031502ae14680791582051c059814b038a0f840558c6f02de38c42318005066a04da0e2c07902de2b040a681471c6213647108e0b038a04da673cbe510e5216e27d84fd0a02216a2a6c5291c350eae2948662816738c403c828d016613642a2854d0012006c71983ab1a8a0c1c673813702e1339e03c859d19cd351603c859d1a8938ce0da81b706160862718cdeb1c370ce43314c198c0a306254ac4c5152934f60be8d3c96132c245734b039c362752317c62711850c5e50689ef062e282a295c4c50b2614ac581862e9c5f05dc0b98047005a) (ReplayFast.packedGroup 6 0x168c35388b711762cac2c9843f1ad222ca130c6910d2a1bd45ab841f094233d212fc05d0b26115c5b787410e862b2c578829e84b3376c37b4045817e011414a86a701f6175c514424f827e380a113c005039d084e2d98c4e836306c4228420f860631da100c3ad086a09e42e7872d0cea1d5a0fdc17d15fd07960f288b703f621046058209017219842e287df1172028c4bd85b5118107ee45b81fb18fa168a0fdc8b7116a07ec2898d530fbe080445d41fb916e07943ef81fb116a1e244378149067e0d0c59581871c7a22c44468d65052210820fdcc0b117222d40fd84d71aa6168c29c843310821f7c45d820d81860a2421d84a1177908266f58208841713a45f942099816135c2368bb500f20e040bb83e302dd081e1a28e1a83cb079445b42018512080204fc4bf0c06027a100c5d7052a173c50441e59816079410085a3017222e442087df116a028c1448203852a25c2100c1e518f907f60198a23026507ee2898ddc83eb0a6469c897083cb22dc33088c1108207d40f288130cc2302c2e284cd03f6168c6f584f1166a22f4458811d0c4e32b20fdc5b5181602e45bb87de83eb302c45c41e59082204c4378661181605f40fa81e50b8a22e42da87df08da37ac51388bd023a2aec30189b307f2122451841e583ea198460585c503ca22e20fac661118107962da81b283c3018c611816e83b7110439441cb99f2331a0e4c4cb00ba1ca20dec507163d014e0298c888367036c6e940f382fa030407941b1956e2fb20bcc1790651010e0a2804282bb2bec0ae41af8a9218ac15982f2831700b4623410d8c160afa080c3ad0286129207ecb6515f62eca079c27b0146287a043ca4f03ea2932040c49b0a59018e01d83a480870a740c086bc8083077469881db0a96000c1f2403d803200740c58c9e806b344c67d81c6804b2bec660402382fa2de2010c037080d000600080210d1500060108001141e0084011823913fa08cc11f8035142200944b9403584662b6c10585e314250096080802480430004011823f047206f41198021006a25dc37d8ada806b0b24387824f0aee2762010c9d3004225aa012c40d01710086010837b05290086079899b04c2273c10082688003008c11f8239037a08cc0008021004a0b2401a89710bca281201ac2c9040e1a241278978804b274c4ee837b0e41008634580011426008c11f823912e608cc69a820b13f90006011823f047206f4119800107820ef40128021059200d412781c7005e252201ac207041a254a010c9d312d625341bd80210425009e2698b44804b06f4011802500020ef41e0823f12d608cc11c89d300420722012c00107820eec011823f047208cc4aa89fd12e608240178080804303f408089568003008c11f8239037a00f400089d312e217b41274001807a008c010823f0466009c01a824f03960b4416182c90a7a1cac113855f070606c407e80f30202268c13089e703be01044aa8a11135e282c01283bf021a0002013c02712ea0dcc149402784be099c132896d12fa0b844b44021804606f4119803d047e25ac01089cf004e010c08089db0bba27844ea858705d227a2021c233007a1caa013c0f30e550086011823f0b5208e40d881bd0af60084021894d03e20984113825f004d010e0de8023047e25ac07e823f12d600ac1198086804306f4011823f12d608cc0108025036500f6011823f037a08cc0218021004a018c0d7803d12d606ce4a680fd010f31ec130899a807b018c0d7823f04720824130803c80c708fc11c89d312a607fc043826113c9010e0118239037a018c2bd81e100c615ec0214063804608e40de806303c2018c021c1b3037a010c011823f046625ac4cd80f30391010e0118239037a09842af82330b720e3c365867b008607864e989e503fa27f2021c1e5035e010c03080db03930dfc14a41b3840e07ec4f341af835e253c0fd894c835f080c10489ce810f08cc4e98971134200bc3de406383ca008c11f85a9047206c40de8233044e0984131825f004e00f42f18045041225ac4eb80fd06e60a52022c9a11412109c501403d846625344a98949129600d40434027808a157c1c185e30b7215741fb86db0d961894355866d0cf634ac031806102860a8407582e30d7e1a02011c9ef007a27cc01181bd13a216cc11982c90aea009c103820f13d5009e4fd82c90abe0eec0e3824f0392000c0038039005e25bc29e85410ad626ac4a883fb13ee120401386db0d561a3c0d789fb04b207c44f181e105b60b9c0d989ec84b3223c5a78890804f009c570403d93de06f44e8803d046615dc16481ce804706f44e887350d521cd40de89d10466008c4fb86f90d11008e0de89d10466008c01c81c7059e27ba011c25912a206f44e8823315b627cc1e089ab0f7625bc1fd80230db61aac3dc80070df2344c0e489fb0a8212044f78821035f0aec4f682b105b60b9c4f180450af607c40d748219196232428a8cfa8f7700d43dc4735837a27442d982330b9616f401a87b9037a27444f5820f13dd17962b5870e841f083c2f289f684b306f44e885b3046600bc39a85cb13d616f43dd81ff13c609644cf87bd81e231ea3ddc233005e1ee637c81c68e6b06f44e8823310421be616489ee810303f4040421384260a42040c081016906f60de86f90d151cae1bf82988df3090c11e89eb06f6)) (q (ReplayFast.packedGroup 6 0x79e0f381ed03de25820f3c95f03e229ba043c08703ce3892043c0871469079e0f381eb14dd06161538184834f28bc0d385df0bc228aa0d3ca070bb628120c2c1a7030a08a20fac1551b4d03662808d3c818f11ac6a84019826e007c0a5872680270c0c0a684d318c9002e2a8854b0ba2002c0cc87c30032004c06c85cf018d005e05080ea80170fdc005878516561e140c380190026005c1c48785030e084c332401785ae1f0c3c28017054612ac0c382131682256467b85cf03ea1ea43d28d550f4107d62aa854303ea186c19583fb14650e2606b8cde85af1e140c382131bb90a8e3c28527015e133c00b818704260f8200bc7850a4e05241fb800b09ae2cac057400b8f9a1e1400b83910016347c3cf400b802e002c3cf4255968a0b5c246400b80160d7467480bf03ea0eac3e1838908f2146442d85cf04a907d65af84ab077e0a8a005c1f507ee0f7400583fb865e1e32005c3bf09a2002a1eec32b07ed07d61fb81f5077e1344151c32b00170e14005801d026236dc24841f587ee1f0c0fa82a2870f046c6b841f5965607d43ca8ce50ee907d659584c509f60fec0fa876c85470fdc1ae8385070e152c21e8b5f19d212ac151875908d20f741ed80f100f62bbc20a42a3898a1f0c2228435054510f626287c30eca35dc21ac71d0e1a13145958c090ec50fee08e870487231e141c883f7802e1e7a1c8c5290722199c1dfc517077d0e461c883bf17990e4626285290f860e443e487bf1aee1c6c55e851b0efa2efc198879287c31f243e8877d16221da21c8c38908f214645e64255898a095421e8c4284ab1f0c21e8cd908460eb43d7425186163192063c0c7134d084e291838908f2144c22441938b2e2f6a01ec13f02fa327200bc77d0f8600f4262817f0a02110c296871b0d26005c0c9876917421da42808385042606443e481170a2e124c30b87928427140458f41938f8600f400b8501098a110c296871902fe1da43e883f707f62c340c9851504a1005e3e1803d0a021314221852d0e321c6c59080170fa20fec5b0849b04a1005e10987c3002e00f4221876107220ce43c54213802e00f400c8013042613646a180790a9a0f8468a830b17de318406c42138f6a00f43e18501062a1314221852d0b260eb46d987190e3e1cbc37a85510a9617442a880190462173c2f7842304aa29920c9c68d03261c6a01ec7cd0efa005c01e8435042619843e24213886a005c01e821309d21f4221ac03d070a1f2418d8a55080f045c2ff851c842719841c787c8807b00f43b4821309121df2109c7d10cc2005a01ec0170cc200f428385050ef100f600b86610fa2005c3e1877d0aaa198426b84730a460c542a8817f1c6a082c08b8bd50c8e1efc0578511029200f20c9c50d070a0e243498b210326084c32842518f92180c3e841f58886386200bc4bd0882005a0cfc1491715005e25e87ad0f86067c21a87610f9a1df40bf84bf1736141c2af81f50016154400c85430fa2152400b41f584a2135420387690016006412880b7029a005c3c980a31c7a0cec0fa44078512148c2ae8495080d157e5b28bdf16f515760bf87650ec6028c1a38e0c886b10d43e44251870a002c1c480190a22119c209841104a202d22a4c50d0c9205fc1fa80a30b6a082c05b85c1126d10d621a866b070a15542a1831b14aa0b5430e451d980a2d8221ac4bd09a20e1428b86591689005e3e68435002d067e3d6877d033e1d8225ec4bd0cd1075e0a181d689d30e14005801d0636295430b8130841718ec28f83e90415101e203878506961a940428760897b199429183890a2611e432a84f902f61ed42c984c90f8610fc3be85130c9236cc1c2800b0712006432d865914aa1f2425e8b9b0f260cec05a810108320b3c2388d3f132912f61c289671a7e2882252c05d180d126e28a8d48892b05240574489823a38d2228c31b19922952220c9590cd110ee3278b2117f510d61c2800b0712006428884670cca104c20885bf016910866348c8a880f06040bf876a87f7110c3df87d107ee1df40bf8bd917e612544ce43f98d262cfa1fbc63b0fa10f9634b86f11b910f8e0be8b3d17a50efe32083bd8a4e061c64f43a5801600745ea832b026d0e3e2878d4886f726144c5823d13250dce2e7890885d333bc63d42e79c3e0632170c5171689072609f81c885b70cbc19685c4859f02a405087f8858714045fb84a30a390afe25e859316d50ac609b80031c5109a60968b9284330864653822284cb078c569410191820ac4132804510821a9c13482bf09ae133c25c81e51166189c45d88bd1026147c08042bf8cc22d040f282bf116909a60f286a70cc222d41348b41057f22ec100839a84d3198445a81e50d4e12ac6a580bf04d1011613282b11182198415f86410a26148c45a82c309ae2be47188539052a10cc3ef8277008a24f42e781a111750b0e3ef81e515e6204a15fc66103ca22cc31388b51bde2dca132c265116103ce22980f285632304158886f0cc20212158c8c104ca1f7c458886f0cc222d40f282a18c4e0a245b78acf1b49099613288c08523164c6b44269917609e42c985cf17c1099642082650cc2059471c8305116a1f7c13b829513f9099e08d8bc084cb198445a881304ca1f7c13b884102ca0a540f284cd04be27f425182fd17d222ba132c661116a2104289824f10de) (q (ReplayFast.packedGroup 6 0x37ac30283a10b6a06fc48a8593065a23cc2d9885e874337ac28785c71c0e198415a857102d60dfc089860508ca0df454585d51af907ce0f988a3114e35fc44a886d0992164c1d6851f028a251a0f9c59514ea25940f98a48837f16dc2da88b88327094403b814b044608846f3858682d7143c2678c810257159c312405f8996017c0c941139c0e1984493850f1bd6198470385c708ca05ac47e82b50ae204ac08985a1037e0a342eb81a6837f19840b588fd025604042dc86611c0e0ad40df850f1bd615c421e85c708ca0dfc28784770a460e845aa864f064e0c9404b84f887431c84287852306360f745738d910742193c6c186c9064a025c54d41138cc2381c0df850f1bd615c42e38465051e0cb408085b902262b9c15d837d0b05044e28784cf08ee148c08980070e7a0df42c185ec82272d540988d4f0c9e044c1ba832702f21a020dfc5c708ca143c2678deb08ee148c20d8cf90b0e0c6c0b4ca550a9e17e4340412b9bd6133c3308e070b8e11940b588fd056a11dc29181bf04a21bec14784b50256364c0b4832d1b3106fe33088ad1bd6133c2878e07056a07342d0866102d623f42b88595065a04042dc81bf1491073667c81cd1aea219a15cc5b9190d05ae18a86610a1e0ae40b588688573381c3308deb099e143c2e384330e1e21a20b5c5a30cc2247c2d184cf0b8e198421e8e070866119447e82b50e4213242c9892d124e20bc2858377111605ac2ff84990e721d0435d8acb183a2f6c476818f80ae083a0b5c3e9075a0ad42e384331c0e198426785a315ce2d14312838b0836150458a83c31b3e16e437086e311821bd4376828d0eae063c2ef816b05711c862a28db90c490dde15183771a411c3e48f811b02fe376c34a8807124d15c62678cf30ada1892256c5cf1aa910a66b3837b8c3e15aa0b8c4d7029205c20f3c051095a13e42148e3a805f021c0f3802f0ae108fe11f8a6106f608ec522470589a605ac5c140bb88ee33bc05d46fb8616319a37cc60b10c91b2e36589ba88f711dc71f42ad8aae18a400f82ad08f51bc6004801b026d1aa60908bbf1572065a11cc2390d5105b60b6847d1a8d1b7605089728b7b0d4c53c42278506378a045c37f06fa196c1978339066e022c11385bc8117022c0008a148db7382471b800b01911aa63548a3e8b87134c2e142f79b4e0bdc0898c6c88f3000436d8479140d1b6e00089f888f308d44ef4227844e022c0f7c47903de277c120897a88f3274c5528970805700ac1098e0a848f11e4123446f84520a9c04a81a28833196c085841908dd170e28b8b5903960b82246c121023620aa113c22b045214fc1134237846e1232123c64f047b08f412385c2847b260c11e898884731edc51d823914891b2e3528239137902d600a800701691af60028d06838f00bc0e346ab847a271a354c7b114ad1a964e189bf048626e2351c9c5139208e44e042e782361334173468f80922b22345c37d04451a262e881a68d0308746a78b068cf70dfc50345db936626d42ed89b08ceb04b40b746718b262282336c89706a62252335c06f02dd199e53781f31485197e30284bd86a60c7222fc347155612f41b542b1838a0ac2074c4530b6a03a2083c4f709e202c422f80cf082600c4083419b8616342c0b740818cfa1a0c3fb871f0102066a327c4791482296c11d899087df028c34c86f318762fb2023c1491a9614641f780d7008e31822e5cbbb0c6916ae55485aa8b7b172c2de423f86f608fc1238a3a857329cc51f82b914d1190e2868b528c4b29543a38ae68c3b2d9434986cf1691058e6fd8162878b132c3728b57078918261a8887e8803144c6a940e989ca139c07484008bdf05fc6b0425d8b2616ca048c9ff1436095c12e89f1012226922f6c4cf170117961808de28bc719c464945dd800631122e0c17f1a0516ce1788b608b5316840d3421d800a30c20b4c077043a088c0b480528b0f35bc6cb42f98b120be22bdc4c50c0a37a460444878982121a2bbc11f0aeb182c4db456b823e182c4e545698b9e29f22b3c5690ace2d122afc501194115761ab80f28aa30534351454b887e0a422a4c3ad0b2e2c622a1c4cf1599146e2698acc8a0714340bf873f16c1108608d842089f70fe436744bd8d861b3224ecd3b116505d617f81748937197c60f449587aa308a249c6490cc9086e10d8087111907fe0ff8d2e8923040c07f8252846f38546a0823714c1123670a8a7088f311e41208245046e28f223cc463130e08d44c644638472090c4c041cd883607345a2444987362412214c525095a10a427c43b98c120ee2222c6030a05005e1418016818b09ec06241ad899a3302014c0290359103e2608b288577133c20742a585760a920abc5f708c501b6321806c80ab055c02a44419496002a21eca370015025e04b8dca87072b742a386dc81370e0c04d443588aa2aba210c4cd16f10fee28f849c818b03145c443f788a6317a1f0c4bf1ae501b6314880480ab01b402a43dd8a1e370a1c8c2d1007204c21c4c50108410b7628582dd09ca138c70e8bec85bb142c0518401189a1bc427387510ca10b5e05185090d262c845f6818d09ce045c58442ab82fa37e2151c14915020322109c02b18f507e640a811d108907c632182aa83df090c122896a83db145465d41eb94f60b7453f41e783ce256c52681f9149d) (ReplayFast.packedGroup 6 0x25e048804b05d6248c04b85d7123624ac66a846d087228a2175c0910776012c49182dd9266025c16e40538122198441580911266012c491850b11f216d40bf805285bb24ac256891a84ab171405c8dcd0201014e31d80530ca224ac3a484390b9e0fea0e4c17d02fe21d20e0c55d11090246048832f0cc505162dc8992816316d422982dc812323e4498809105d62192048cd29066e24ca02fc17f1c09012e025805f04aa017c0588c0b009602444438b5f09562d043fe82fb1055024602f804b1656221a02fc0b10cc202c4605804b0a22017c69184d70a7210cc22e88650ffa024448d817d099232dc474892b028a178a048c7fd065a0e9c45e405f90ca20ac02f80b11816024417d87fc8123302c48d852108d60244474892b0382164c1d6893f03ad0706048843f1255017e41580b11816012c28881c1168214e4219845d12361ff40cc832b00be164c0e441c18382017c49942fb91d22bcc48d405f80be20aa025c8f910ca02c4330804b181622f419a891b126636bc12e405f9756235a025c0b10096348c3fe83a110c9012e432808b0162302c191804b126633ac3a7870d123632dc5b7404b864624cc67587490ea61fdc34c86e90a1a302c415891b012224ac1c082fb0b2610fc3fe8bdb00be11ac02588a8874f0a0c05084d717aa083c077c11700ae06345a580ee82d30c0c1af8e0902d10e860bf8661064624cc1cbc50d19d62e646fc43778b26096e1d6827b0e1502c61fa80b1126107264428919039224a2058c86501622faa089c50119550336050827f1c1902c6491825b06ee1404089814901621ff43e487c708b21314299871b0e3a1a4c38686e5072e0c0c03a80cc872f14cc38e86e50e1a1c6c34984c50a0223a453688a906fa2cbc066c91b0b260e5a058c1490a0214a405888e9098a32dc066852d0e3a1c345f288a906fa2cbc083c4c3123503362198443019a24aa058c30306be2cd42a880b118e638dc27586db09ee03e407d80f50cd600ec20c8662819b2cc41f580cf019a11040d1842d085e060c08385850ba6154c00f4113910e14cc38c87f702260e0c299871d0dca1c3438d8693098a0c0c28085511236164c22a8397967e18d408b849f0d3a05ba1c1c88711d22cdc62d40b186060d7c59a86db09d613dc33580b11a890e060bf8df886ef096c1bb882b0d1a1c9436b8b4912150dde12d852905d60cdc331405580aa1c4a191c63b12650bb61a98d6c85d7235c2af882a84b723e41188bea84ab347c4434231865e0eaa115c6d7168d088e5ab8db483e706440bd8b34839b02840c64193850602844c7416b8b26115454a416989ae083c38b802d17a9044e52387fc8213115c0608c21020b2b545f340978122248c3538465110e025c6a9891b089602142c98661144a24cc6c58730812f144c332851312661a9c443805311f22eac19588d68123144422e8539094e2b1c05f8c0b12360fac2c980910d4e221c0be8be7010a1a7c35086610d261c3449980530db231c447c88d7038223a2029c17f126618ec28680531246302c28883eb08ba246c29c8593094e2b1c05f80910d4e221c5f3869f0d262c841cb409182b21ff402e845712ae289462483d7185d014e4998bf30bde014c3fe86a7110d014e286817d0e921d4c3fb869903222fb43fe8085022e316c4748bd5192220aa025c05700ba1ff4147810b0212026405f804b124616d428483e90dd63092025c7c90f8e02c4048886517ce221a003cdeb099e143c703804b000e05ac0e6400786fe37ac287804b1c0e19842678053012e001439e8cef020a001c287837d02260cb419a85711b062c4a089c5a10b8a0e0c123888d1a32199c4b040078a1e133c04b873d19de041400380531bd6012c2d081930226381c330837d06ea07cc2e2821b048e0a9c195832302d107ce1ba837d0cc20cb419a85fd02d30bbc0b4409780a637ac70386611b22025c16a8db8812f025c6f58e071b22014c02581930226198416a81698a1e15c42d08d670741025e6f58e071b22014c0c9850f087a171c232866108ee148c048809703e6360c0b441f39bd6381c6c882d500a5025e2e384650a7a14fc2e880530c3237ac7038d910096064c10e8131001e1adc0ef825a81230d7c0644053899e171c232850f1c0e37ac312853d0a7e17442b68deb0b52012e287843d0b8e119470384cf1bd60a3c1be8da9012e05ac0f9822315ce189401d853d0a7e159c2e8868b01fe03e4025832b066a1c5c33085c50456091c029849d0121012e147804a844705ac30c83a70b0507ce04b831b05aa2952029c4cf08ee148c2eb825b05d60bb4029416b8836095204bcdeb0a1e0a3c1be81930b8e11947038661099e11dc291816b037e364404b81f282d331fc34040979bd6381c267850f02260df4147866102d606fc6c885710326171c23284770a4603fc0b4821d1a9e088c1968491012e1ac411842238a1e19842b881ef115d05a62e38deb1c0e133c287837d051e19840b581bf1b22064c23284770a4605a20f9c22302d3106c0b485868327381c33084cf1bd62e7c0b581f3051e0df46ac819283e7133c2e3850f087a37ac3308e07173e1c841bb816b0ae2044c23281cd07ba0e04181870511b623442da81f287bb37ac3308e070a1e044c5cf857102d60e8666888db11a216d454341bf99f23142089c1131c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x8362848754813f141404f40438c76010a0dbc4390419068629281a0808306dc020434f89821212155c50d05550c362ca867083130c340c441d9864620320c4c86b1b3905e62fd851a81e70dc436786d10d261c3407981d91539054628784cf0a4611dc67885ed03e20e740c4815102f10be610e81c50ca6035a0bcc1790c560be20bac14d02e90ca65b088768647143c2678bca863f164c22b8ac4860f164c26483c685f737546e386cf0bfe1a4c5738117167d0bd62ca8baf0da20bb63868cb103b21262175cb5908a10b9628784cf087e376a171cdf70201096621c850f099e096463542db822e3642012c025167d0b662058a54858f18641ce42b1825e07b2046c467056100fe28784770a460e4c01f846717ae023457242b195ea2f745eb42a98bf60b1c56642a58146114c2858b7b0d9e1b5434983ef185a063208ac12502290a360bf83491c1909d626d841e84db0f945f642578a4a18ac1da425583ce0fb430a8aac84a706bc697419d833a206a0bcc64502f21562128c50f15ce17b4678810f05e9092e52a846508da11ac3128c8f07a614f429f868884932c0440b41c5838a2a9a10bc0a31895082628680e911a1081620d825283ff0d1c22f8b4306d5078621b81e119b503a605180e91ac107ae2e788f483c3318c29841dd83d629420eac8fb044a22fa0e9caf5080e2d3a0e6c30900ee31820e4cb2b061e26ba0e0c0650a7106ee46283471185046613b826d0fbd042e47581d31155041e1a8834d10e5033620a8417072a30da022c0cd008902b60568c5281e7073402240ef824207e206ac927115a247c2cb83ca81a7117460940098376002400d81b502660b62057c4fb169102ae5cc864c81030484388407199822d5c3688bb880a70344069801e808f020401780710156135c02980d501de1ff41448887181e02fc0238ded12462a8c34186d3190623a2023c4d70a460524057802f181e175c66a80111412250c33282971af6144c158853906120f6470d804706c503be26b80ef08ca36fa077c0d509ae175c66a8279110e303c33285130b4e14e206ac0850ffa0a241a788e880a7020405584d700e200bc0a680d501e61ff41448107110e37b449184530146014c20080ef060a0a5c44f8be281df0a2463080ef02e5041e07987fd0512053426b85d719aa282414b8305195205dc10b8b75145903ce26b8e390cca144c2d18539113e168423285d719aa28b206ac08502fa2d343fe408190560204038814300a61924266862701aa0c546418279069a1b34368824b0c661aec3868b5705c6357467a82a50be616443074081905603540408b2b11d10206040807081b337dc5ef8e0481ab01c4055805301aa03643fe828911f202dc1a4892308ea302c48d40d98d4e144c2d188f91236152c49540d580e223e457e8886816f05fc6f040ab805e19a2053c58d05fa3742030c627028613346418279069a1b3436885cb0c661aec5ab85950b260b9417181ad184e0754152811900c219e43594081849e221a038c02f1215017e2ca8bcf09463572029c02f0cc9012e1bf8990805f219402f832f075600bc3308930805f0df402f8071009602dc040802f1266012c49185b500be012c19680d4805f24cc02980970096248c017828f051a16842e280aa805f014c04b84d70096029c6c4856501b2077401788a881b301dc1288dab15a5029e02589230b6a014c04b80a701b2227c2d088a904ea29d206cc4d700ee319c128810b028e340206ac9230ffa17140d940b78656017a055c5b5113e2a1a053c46519aa175c54640818c3e248c49788d50b6a0b6c547407180a6017c68f804b12460c0c0a6835b1c120cac30f81f10cc6148c26b8bd5074a083c35e802d026e11f400782a903120bbc258858900e21ff405b80a301aa077c0ff8ca9040a0cb416d81e10af219142ac832902f22b5c116853508621fc466a899880e30c0c1ad82ef09ae083c71c8d2e80bf23e4025892300be1ff40388661014605fc28589311a1e044a038c04b1246017c3fe85ef1265017e025892300a601c4330805f1262113c2628cfd0e321c7437a870d010223a465b80a7117a02ac08340818aa231cc71b891b017e1e3c495407180be014c0a4804b124601c426b80970d4e094448d893319aa24ac454844b0a9101c60258923126201c4499406f80de0c1c35a405f91f2017c3fe804b12461574443405f910e014c04086610096248c4988357089e142c1c1853101b2131418185510e361c7405f838912361a4c37285930792017c02b88bd02de0a3469240a7815216e4112827104921ab435786c30de631d417640818392012c491850b00a6029c3fe80a3038221d422980f301822d9c1ac867f0102237434988f706ce2f520e0c9230bde0702053c8f900a607240258923110e24cc19180711262025c48d844b06ae16d45f987490ea21b0c397831f0bd6164c12b85f0812f02ac1044091814e19ba038c44f09fe2ad45f9405390ca012c03880530122198419687fd1246028c2e280b9162e0952038c82b0122012c0298097030e1a9c21e835d154212cc330892305d613bc6fe807101910b762dc8a1480e3335449982dd125616d403884cd07d210e420e858d19a50bae048804b0cc2248c2d182dc820b16e408040978122198441580970096248c44387fd08a6028c060810516cd) (ReplayFast.packedGroup 6 0x143c152824916f61b3435d86d10e1a014401284cf0a1e171c1cd843308ce1174478806111c6245c2eb8d690b9e165450b8305114501861a381ff153e045c02acc33187d014603080251bba0144324808d02fa01541cd80d901230ccc080405580c2377402a8365004a014404680850ec21d7c0be81150c8200fc31b87f4811b143c3ec85a31a4601b66de887f0736080444140619bb2018202ac36500aa02140368b010fc501b66ec805580c201546ee802516e2014428783650fb20e6c43985a31b7a142c313887f11060624264859308960eb41f482e504b201dc2e586f70dde09ac2ef8b3280c3143c2678055054a0e6a02ac02500a2348c3ec828900a237741b882490d9e21fc349808c80a337743208025099e143c23b8523077e05240c38b2b15f238c46b584f90b8e0d1405f84270342024c1f38433009a36141f981e71816100c20284b705c217fc308857f0c46069c135836f0c661b3424b84c90dea107c48b404d88ee151c2a9854f0c5a12dc028804d0add009604884cd1bba018442a81170c9201b402a80f30736142c05780b701ca05fc0128afd167e0bd460380d910e61a54436805702020bb414580a681cb3774048806d00aa01842668855022e039443b40b78802049c57e80b70fb1049e3f38877036e23d2057cddd00c20154079839b0a1601b40488855022e093c3508695167e067443b405580da01846ee8855025e045c30b84e9099e143c079839b0a1601542d1874d0b8e1514219824b019209ac1a2836f0d9e1b443498ddb167e23c202acddd00c203cc1cd850b00da024428784cf0c2e2d141c58855025e045c274812700aa02bc3f340558146114c05b8c3d0f3a1b3c39d86870cfe2cec67a81ad00be2a8c1a2813b11be225c05f8054824f377403080f30736142c03680910a1e133c30b8b450716215408b81270fce1fd459f859305da1a52093c0b701ba23c2079cddd00c202442668855022e185c3248b4f1c0e049c08082811bee2f0c36884a30e1a03cc5b787f4824f377419d806081cf164c22b825b11e9037602e844d18aa056a04ec3311bb902466ee806110aa045c036881b01220e6c28580ae812337740308617169e381c073406d9bba0cc4030c06102c2037428785a3099e0952030c16101ba01840dd81c500da046c266839b0a160f8c285846d05ea046c26684cf10ee21b459f8ba900f61a4434a869309421bd417686cf0b1a0dc459185e90bc21d5c441406d82c2071423681bb023613346ee850f00c20e6406e84e9099e11dc291812707361c345ab82ed0ac631045e9815b19ea16342c7859110e617fc30087810efe1e0c02b813b027a05040368b23182e220c2ac84391896169404e8090838b06ec08d84cd0a1e018406e84cf024e0e6c5ab82a517a61f62030c0610376143c0b085a3038a133c28782a50a16046c26687e702fe2cfc5d48c070d221a5434984a100ae1bd417686cf0b1a0dc46b185e90bc21d5c3fd41c581ba0e6a030c1bb02c2377406e84e90a1e11dc2918ddd0c82061c27c83e70236168c1cc8649099e0e6c152875f00c21f8c0aa8c17035601b405f855907e21fec199843904c20404167818c80c30c5403041bb8a1e05842d180dd0a1e133c1cd82a50fa905860ec81bb038a05820ecc1610376076413386a70b8e10cc66888c51ad2234a133c0dd0376133c287825591a20a943f041d999a20bb43688c831656230a0ddc1d903760582127c4cd16ae0bb45e9859310fd07662e38433099e058406e850f0736142c0ec811b024e376c05788f083b337740b0864916560e94368833305c505860b080dd099e143c407839b104a112c142416181ba039c353839b021f2094100882881cf209412487d481bb377427484cf0a1e11dc29180dd08ce0e6457a8b4f07262f5c10e85dd02c2184432b841119de007c1f6810f01cd07161278870837706ec43f817d0c1210820ddc59305da049a06ec0dd1c0e1f8406e8e070fea037470387d50236164c65881278da22d1a06ecc0b01b9039e2ac83b10b020f6a06ec0dd04aa039c467853b10e1039e2678ddd0b8e143c23b8523024e2d145a885ed0806044432a84f881bb037412488ce81bb095408d81bb03b213340aa8ddd09d2133c28784770a46039c0938b4516a20e742f6838b02c2060c1b081c505122dec1338bc30d9a1b3c25086f50d26063406e88f1122e09d45d0436187d6095c31e41c581b601741e286d106d60d140e24127824e13342ff838884a3055427484cf0a1e11dc29186550cb22d145a8839d0bda0e7c10e85dd02c2060c15684f907da1564315858904a10c8e21980ea84ab2094124c457064507660aa80db1bba13a4267850f08ee148c0c3864103560d8403685191bfa09540a841bb83760e0c2e38433049207621c4cc3f05122fa21c1c3a516f906ee6ee850f07060e541c485bf074211746098099074a1b4434a836b031a046c0dd43a5899e143c2b182ed0b26238a1d0c3831bba0d9406d84cf0a1e0d8c0e2865917010e566598b7b0da21c345b78824871313346ee80db0c92040413f80f309462fa431743839bba0d9418780db04f227f4199829486ab062c15d42458b9e0962021c355008508f611e824508c50d3e283834e842703c410943678a0e103a1adc1cd07b1007600e8e2c86b3347c25441b387ea06ca1a8c4d907a1)) (q (ReplayFast.packedGroup 6 0x1a9c6918909048a1122029c3bb004a1eb43d5814909ae09ec05389091bda03442248d910a16028c08b8125032a007c0298697076e068c39784f70b921cb2049c8ef0f5a1eac4638149181e0d8c470842719c20d4c14e82af00a60dcc53e404d965638c40c386410a260ef457c84d70a7205243308523004a02bc23b8d6b08f606840498909009a0fcc6c284670fde039e053890081371984073401d813622fc04d80fd102621bc01288b5003a018c45840fd804a22d44098d1f10dd03d647d88d9021a23aa079ce330651031661a802e8137026c062866281cb134c6a48e2e818b031407980e50cca007443840e58cca2f5408b801d111621dc26b86051c6a140c01780070fb2028c072401d860605341af8169071e0072079c815018a039c4078b3509e205541af81a9030620bc3b487671036181402287530e9e1c1c3868bbf005e133c2f685fd15a20dfc408830103ea0bcc0278157037e1c8a073c025103d031619680c481cb02c444040c59656009443e409b81360314065c93511f6236407288ea818b031404d882d1a3e2222062c09b013b0094486409b813a1994073809b111621cc43888770a1a33140bf80ca8137018c46f879b11861e644768605008a1d3c3868ad1112a0c2c1ba8e1a80c7018c46d88c50c7605fc28681490c4e026c0178daf097e38d421d811719a216540b8807d1125026e28684d70a1e001c2e38d6b0fc210cc03888d10b6a0314051820d11a6065423082da80c7189c61a802f000e018c40088fd04f60d4c53540638b8e135c2868605013603cc28787e711e603146af88f50e9e118403188f081371814286809b01e705fc25e409b81361f9a073c09d105e205c40d881501cb14340bf865e8197181418e40b1981637b443f80a7110502be0128d4d118e30d448540ad81ea081204ec32d0cc9023641787d50162209a036c5ff0c061d2c023405589a6145c02a40638896376a030c00b019e110202cc0b90a2a3412028c5670b3901162868b96804b384c1b28045010a0144012804700b2011403087e10fce0d2c500863f0faa1f7426b827916021f8c283817d06da2e3436786d10942128c349870d0dca064408b81751586015c07287f480b33774028806106621f82028cdd9008b37742898061004a011402384bf00a2135c2d18d230a7210cc232839b00b221c443f88830b260e341d686e70786045c5658d5716161d04673886c80b3377421e851309ae14e42d18025008e12fc0308059119e1ecc0e6833100ca228c478863101e6238a02cc0251bba144c2d18d2300c60184023839b09ae14e423286490b260e3402c81cd0b42196c19d81051525018e611806302e10166691806c80a301440128047101e016430e887680b3018404e887080a30114028805907361a9c6ee85130b460094023861d021d01663538ddd0a26168c012804708d6175c30e8825105210fc2e78a2880a301143538ddd0a26168c012804708e6014404e881b11e223d42c983fd0a3e10fc1d688f303ae11ac6e088de80a301840128365118a04d40fc81c8808b01446ee85130c920184291836500b2135c13c808d052a040402287e70fb21f840a48349044a11bc52c893b06c6196c32a8b0b14b630e4168823c808b02346ee864902020d9414a8059004a011c2838051015a05fc1a48044815b135c43b814908de026c2e6408d9bba0184046833b0fc1026e6058ded01ce23c2046cddd00a2016413c833b004a3774023850709ae144c03088c502fe0d2429c8e0d0866028c4688071981637b466888cf04b6234a02cc051004a011c02c811900e21f9c05787d480e304646ee86490202009402380a100e101660288061004a011c02c833b1bb901c62838071023a032a038c28d1035016628384bf118a20543c887e103f205fc5fc834f094a03f41a48277161e01642b0813d01363832028c2791bba01840288b2b066221c2028c05100e23774198812706da1b4c3418ddd0c920404028851300c2135c43887e11c62028429c80bf064501c61a28af9020d014602884bf015a045408e80710f2e02343f141278666377208ac34d102d02b66ee80510662018446180ad102903ce1a38be5159e09ca072c4bf0b2630ac18340d9887e3032055c5b701560aaa057c34917f9029e2238376811b047428384bf17860dc4251813d02821b3c3688ba50d262af45ab8b630c0e06341b3815b0782026a030c025008e2efc115870880a3011c012cddd004a2dc4030808d0a1e168c02888c502fe302c3f08de111a102360308ddd004a2dc446782490fc2348c6de806d87360804469406186ca01b40428051011a01843f382fb1b8e142c2ff8b4f0ff102361b2806d010a014403087f50fce0d2c6ea81fb0da2128c600406d80a200946ee850f00c201b42d187d90a1e168c5b885c71aa61f9c21987fb011a32a405b87dc811b1f9c0a483651a4e1f8c56f829d068e1fec1b185d70ad101b6030808d014e01b43ec40a7804a133c28781490b8e35ac2198d91024a029c353875f0fea1d846ed80530da22c942ad40a7804a171c219850f073601442678471014e38e405788f1122e228c05bc5951ad102be6ed86d104f208041b4834911e9029e01285c708e20e6c028800b06ca0d8c15187b304021f02046c061004a348c02884cf0b8e37b43f387fb0fea10cc1484061899e) (q (ReplayFast.packedGroup 6 0x182c5df835f060601d40258709035233840d78d87123a1ae434d82a705360acc2fe82c1032a150411d85930b36299a01ec015003a20b4012890d11121f343e5823309a6012c01e87cb0f9a134c02588eb1a3e23ec14e814903aa11bc1a983190d8e1c3435f8a9f05be01540858adf06162972025c149170900f6012890d111220b468f80ca803b007401e82330cc20d0201ec01d0cc2012c01e8053805e0146306812117221c0c026c74f1be900f600e8661007a012e4458d1f105d00f600e8007099e08cc324803d1a3e1f64050826f0b6e02c42e280b9009500f6324850f0466203c1ae8b2b19ba2d7c40b85730bda054c3648d8303c6307c2db837d03b90076012881f004a21f400e80510cc900760268664802b005400e803d117e22bc5d58100807b00f400a801d00a62364044866111b502260be8b39005e001c3f0850d02fa03045f3869f0d260b5c0c888d1022e2bd408488ce80a7005400e803d0112014c19c893481132eac04483a3005d02263308007100202241be8de2811305f426682e701be038c558404589ba1c5201ec01d002a009448688c7023604fc0be802500a60b9c67a890f01321a1434385130fee1a4c0c8850b120a16fc069803d1211007600e88bf008a007400a8089005e375c46c4089808a007400a8089105a024c1818940812720b446c894111f60ce449a8605126a147408b8b9481130cb4022407189a605e45a840458cd2007600a801d0cc219240808025103e011401288c7010a1fbc19988ef00e2157422440718a26135c29c8433004a05f4681890b0b7e302c48084c90b26196401288ef08ee053426b87ad0f56144c2918199091e009c1ce8117071601c4484836101a60224059407182fa0eb41e186e10dc6294c34984db167d011601288e1118e1b0419988ee807f00fc0928af4803b0054332801d102a22bc46d850d09ae05f404687e100e22f5408b81910d2a1c0c5c88045005d02366918007012e23440178621119d01c646188db00e2187c6d78375065a338c50e407181b6135c46d80458b8e10cc038401d802a199400e84d7008a023404988c101361f7c6918d59117230644464093805e048426b8093041e015c19680a31a46025c6ac80d5015b38d4478862111e5028e4008e350fcd024e01780c50126348c0178121172212fc55e87030e761d3c4ae8d5f11c9024e6618c34811b001c4008605011a2f5408b851d0219023600388010fc62c9c0864045802a05f4049801509ae011446081e50a1a03a445c8ded014e22ea022c5c70866135c022808d17aa083c08b8057065a028c493855d11f90236022832d011a143407488e5164e23ca022c5c70866135c6f68c0b008a2f54107811700ae028c49680a7123d028e0be850d03221a5c3418c98808b302c26b8ded0b8e10cc1968045011b368c47e4045811a01144738b2711e902364718b2711e101161d680c30a1a05f430284c90b26138446f863b1c4e10ec3fb8dc4803b19944178813003a1f54003802f091a38d4196881a803b20bc30280db0e0200bc267808d065a206c02281d30a3a1d4c3a78825022e1ba4386831e8037039c4844015820a005433080fc802b0094463801d020a19a4012887d01ba009445a810f004a22d41998015008e00942e088ee802b009445a815906260ccc289852302b2196c32c865514aa17b40c1847b015a148c0ac85130bda060c23d84e9001e00545738a5500760ab400d8155004a23bc0bf80a2815b05542d18e070516171c0d185b10159028e1f38a5507162b9c26784770a46056401287ef014624145a78115080624040c585810b26115c02e896281bb009445a802510fa0ccc06e810e8147142c0518bed08a60ffa093ca5515ce189401d853f0d0104561ce8c3681bb0094477817f0a26009406e86a70b46242448085d70b2610fc2e7859915122a1448586590a6e11ac09540dd804a046c3f78d031216133c23b80250f5a1eac0aa85130a46056432c865514aa17b4573838b0076003c00a8183055a11ec08a890904ae0fac1f884490ab203741cc8900822b111c12882170891043e0ac830f0666144c0ac802511c223bc32c80af099e33c41b185bc820b007433281050cc504363ef832d0fcd04160828871020a014c4454105820a236c082810d021e2c44017410f9816001c10487e0821b043459a817b021e2ce4017410f820a171c2198007099e01c63f080710411043608288c3119e18bc5d3802f000e2bcc3f0410582b2014c082810d166a05ec049835f09d6354c2d1815515ee06a429180d705f20ecc3148542821b0414605811b11da031449384cd0286028c688815e818b20046658c35018904160828b3502f60d7c275891f1a0600bc267800709162004456827b0bc9041e0ac802f026a10a2082c11b11da247c0d686770e8a32e2062c007005d026e3ef88b1000e189c06240538c0a046c321873b0d0e310200ec01d00a6026c07ec339117d026e00e80530cd1024e681802e80a7026c330802510fa0134028c66109ae009446388ef02fe014402380af0a0e04845df860b0e122af434d873b032a2b4444e8e3919521fbc48080a7014624246f6844880a3198401288ef02fe135c28985390292148c23b8d6b0126014c4808401182e37ac65485d712121fbc14b889d00a2173c13d859514ed014e01280530fde) (ReplayFast.packedGroup 6 0x141c08e8b3d176503062358e2a81630a644c8403f9c4200fa04cc6271821016616582c505e500fe01283650a46035c26b8ddd0cb6195432e803f01b6211404c833316562eb40808cd7068a0c8414083690da21c345b78b8710b221942d185c300b2043a04cc02501b6026405887d71a461a9c2d1885f10c2080442c40b1804a0a2442284d70a7210cc63083690d9a1b4436986bb0d861bd4083872f10b21004605886110be0304182883d01620a1a060c025109e2114425829d153e0b7c18c84a101b1026601280c0807f009401f883906ca02146ee833101b900fe01280e710720d940428ddd0666040432e86550cb6196406b84d7004a148c3bd877d108a1f5c14083710d9e1b4436986ed0e1a1a0c397803f109605340f8810710b204144308447018603ac04c80a510be119c20b80cd09e6305a083c70d0b26115c6ed86f9093104166b1858d07ee126442f860b169e219201fc281004a1df43bd82a10ce60f8442c84df09ca219401f8c0310bd039e012883906ca021406ec025109e2ba43eb40d984c61d5a06bc10501ba039c6ee86590cb6195432e839b004a035c35385a3020e0cec08082810b720dc442c88610da61cbc06c41078b461a9c291810b08ee049a06bc39b01ea035c19d81010172373a06bc0fd099e2b9c5a285ed0b8e045c10e85dd022200ec0a783d3020e068c6b180d681bb377432c80e701d20cc41998101050200941b886d116ae037457381171a3a20e2087c295048d042648988cd197e2462082c02506ca377432c810502120cc4605808510721a9c086c859109e152c430410988d600941b28c0b1c0e021409a80e702121a9c422885910ca208c430860b087e2732085c0e7026a00944228865104615d2084c8310aee20d2082cddd020a0cec0808c0b01ce037e01280f504fe0dc436886e516ae037c42c41059bba039c32c810501fa2b9c08b8107899a009407a82891786128c12f885881fb03d414480fc820b041414480f4820b2d3c07ec3710da203765ab870d004a211406e886481eb00943eb40e9804a2f2441c40e7804a202a06ec60b01b9037e2c9805d08ae0a7a06ec11f188100f640d8825102620ac01e85ba81b7135c0b882cb18c103562828dba81a7133409f8162819703c4676400d801a3292062c80b00ba216205ac0b5109a0d4c42440c18692213a05ac349069a211a059c12d057502c62e78860815f217c1c688588147388c429409d8302082a04dc60305e101be03781010b722172037c5b7107d0016003832b04660b44002806f0ab6061460a8246800b3384119813303fa0014114824681270b4c1688866806f2b642088417006e0ea429f8aec8023135c0088ded001501d603a8a548023135c70d855b1bda0042046c31b00eb102c2e34071935a26a412189b280c716bc323405582aa11ba029c08510f5014636586a5046a1aaa025c50717221c24381869b0e9e06542738dba800300044d940339c6a22ca011c0b50df900864598a8316c1005e26b814902e5005600a80250042005c04588c6802f005c00a802304660d0c1bf802f023a056409a82711359008e010801511b208cc028834280430054010808b00420df400a8233068200cc595801700420154029802f02b2008a019c0150042022c00a80170042012c019805591122eac49a4033802a08cc1a08021002e046c0ac837d19ba378c4d7839102622754019824112e5012e025866100a708cc028c34106fa0bac23b85230466378c4ea8235048609044f78a1512e60c9c19284090b89012e0458106804704d41bd4021802e0054010802304660cf40128b2b10f20b9c04280a10fd5008e1198343067a046c0ac80250f561eb42668b2b10fa0e8c1738023121602a41a289050cb20542010c015002e02740ac830f015e08cc17584cf08ee0d0c2898523067a19040ac86590cb62d445a285ed022211ec010822d047d00f658e8444803b009405080a90fd1005e00a801d002e20b400a803d004a022c486403d91b20094486817d002a24d401e87ff00a6236449a86050f960094486801509a637d43a9874f0d321c34568804b115624741858c671852045c0cb8924809713246f98c0911563564475401780960154330801700a2236c0468daf01561f82028c661002e187c017817d0242182c03186a900a22004691892680c708cc06d80a1136e25fc05a8d00802f198426b817d000e171c219801711b61f841558209072e1a446f684e314a6234a00bc50f000e198426b817d0466018c00b88010c0a14342db8df50ea61d3c34c870d032a2b4408b87dd00e2146c573830b0a9e072c60f82b6802f171c219823300ea005c496845d124e1714044c5b90365005e0be80c3002e19f433f8a530d26136c6fc4075800e08cc03a80b90b8a380203ac5c70b6e02ac141867b0bfe0b62031c5c70866001c33084d701420b3c4008c0b1bda18146fa87f50ff61d4c3a784c90b261ba4386895d17b6063c3f140558096198440a804b105e1814029800701561f52025c025103e0094463823300960cf401280850fde135c141817d1a06242c05085230466190402c82028097009446380850fde243c01ec6050155007600e88d9102a21c401288c71a3e1e4c0b488c30cc2018a00ec015003a00944868889105a347c47d817f02921f343e58233007a00bc283812101ea)))) (q (q (ReplayFast.packedGroup 6 0xcd400285c501720164010802f0a1e024c036884111722c5c3ef4005866a0cac005866106fa0dfc0008c0b001a00440178bc70042007c42788590c76001200fc021162200cc0c987d48023020c2918477099e0b1c158807f009236c462c82d305a22b9a005c66106fa0dd400085290022007c00a804b065a002c0318c1b002e05242ad8ce109e200b409b8d530e420392031c84510be21a441c884f0c0a30645938d5f107a212c3a78ca90e1a385c42c400b8016018c03580170de2386a035c02f08e6218442f88691072213c284809c80c7135c28785c70e7a11c41ea83cf00fa01ac2918a5506361b240b68167024a36540ef8da6803f0044330837d06fe000419583350b8a02e400f8063173e00bc02cc0b9004202e42e2805905a608443018a8a80c70eec6a9846103ca13b411b8c790bb22aca00fc011066a02e433085c506fa0dfc000801f0bce171c108802f00b20086010810080b301b4026c1e50c4222e200fc011066a02e433085c506560df41bf80010a4614d423883bb00fa079400f802190d2064c400401f846e01b42db8d33128a14fc6d085aa8023135c330837d06ea000402b85290a22302c6f680110a7210cc00f801510d2008419688450fae20e4427885910c2030c2648593075a1f6c5ed402189ae21a442288410fae216430281070099007e26b85110a7210cc6f6800b06fe0df460586610002148c195833500b200bc23b873d0e9609a4096807518de17fc16986130092051c18d8da9003e0e2c20684030042040411c80630179008603681e500422102036c5b71b35016619a832b06fa0dd433080d90a2201642db81e5108222cc036825c80b3135c00880711616053408b80590c4632ba038c0710c06027c425887301561f8a038c09f116101be31d84730a0a180c06a864b19361d4a022c04710aa045c4778357008a1b1202ec1fd12f500262a285570c36002201ec03d104d00fe19d8523099e215468282d1052a07ba011c295050602844d6802312e100ce4098b11108100162c9809b01a9000601f800510a600042948014800b0004294837d0cc200540028007005e187c0198051826a00de01b8daf1016208c4e54037908615ac4044033800e00bc26b8d23012e083c0b7811719ae32bc421885d197a0422002c0010cc20df41bf83750a5200540028869108a1f5c3028033065a210414185b7006d00ce2948015101621a442286050682213c31d8487005e133c287803305522862021c0dd10110016294801509ae31841078005065a21a442088450fae16dc3028283006f29cc5388d830935001666b8869109e211441c80431095000601f80050002214a014c0b9014a0512000c00500ba0c540008029059a0b2c57380470592001401f806f011a196c32e833b116a00dc35385a3103e047402d805505fa0a4c028405b9a9a238448489010286016a037c03f01b6021443e4001807e0014046833111de00fc002808d0676197432a865b00520b341658ae7008e01bc06d833b066222d416682cb15ce011c164852300020bf413e8299127a07bc23c80b90b5616b4605859f034d000645a83110002047440f400180e2000449c82150b5a176a037c507006e22d417f80e110f900a6002802900bb00fc332833111dd00de43e80cd103d00a618a8029000a00fc291803708ee133c2878deb1c0e024c04686590cb6195419d8625017622d429f85ab047d00de0148005010a0c5401f808d0cb6197419d85a3116a21f402e846b006e24043538909087e089452f405d916a0b74224405b8a3e37c2014c005007e148c06084cf0a1e00a4332865506620cec68287e50dba22d2014c3150182143c267847f00de001401f85230cea00a432d86550676215468288b505a208fc56c847b012a08a2014c17f062a1fb419f881d0466255402d805d113623fc0e18c0b1aa627544818907005209b2060c0d7008e001401f808d0cb6195432e833106761f9445a80c11032047406240e3852a179a070c7ef11c2325c1c040d7862a011c002803f011a196c32a865d067622d4060881f023a03143f740c18a46135c58d816f02ee04a416884af029630e411f8ad9017a34da046c0050cc901be0028492806727f44aa831701c609344b9400586ea0cdc195833506fe0df40468033000a21a2025c06f1c21001619a8337065600cc0808007005e10f43e7804b105e047406680051115012e691809702de249c5f8891e800b0cd41958337019203042e28005030a1a8a019c007005e141430180331082213c2db8d170e9e1c3424c8593142a33fc42c4033800e00bc301843d01ae038408e80cd091203cc02580330f3a032405480c111e503863018505097e206c4098d170b661d4c2c685930e0e2094241846d07bd02361be837f066a0cdc04680d98202089c40040c582b202844b98023135d023619a832b066e03640ac80e10fae21042db828314e2257c2e28c0b018901d62e2808d05aa01d2070cb11005e133c28785c701c210cc3f387df0c7616dc675874f1bb61fd460582cf0b8a02e44c940e19bc6255407180e112e60ba44d140d9866a0cdc06c80dd09ae083c0b78cd7022e04b4657802e81bb200c3e985b7050629c42e28425181615947078a6e81b30cd419580d71026089c3ea40d789ae083c0b78117025a00bc71a8caf0c4e237a066c13f02fa) (q (ReplayFast.packedGroup 6 0xd4c28088290b9e110c2628627000a14b454a8cb5005e1c642c985ff0d761bd44128a9f169e128462e88268023002c5958c731c6e02fc00d85d70d1a1c6437a80110abe07ac47a8ca30886315a008c8d30b9e110c0088a290846234423483ad119d006e63980bf00c22cd471b800b0a0220543b388290b9e110c262852d0e321c6c37a8abd1a12108c5df8827075a00bc03388248033230c5d088de802f0064098401189fa0782006c593097614046458d1b09460f0c240852a80030004334400b8002001c19b8668801308cc1dc822f03dd001e0008662800b189c61a4001800e0014332864900160ccc080828100121964012800100ae00341b886d116ae056c08b8ae71045002e00580050cca197400380250022002400286650cb2001c0008057001a03d407e8b7b15ce1b4408b8bf48013002c00286650cba001c01283310012004635385a30219002600286650c920cec08083310cb6001c01280090002015c008800d0fae2dec06f86d10e1a2d5c2c5805f094620f46ae82fd0b1a005c014839a802f119c071400d801a001a008c02510161f5c26680108017001c012800b1071004601280b510962cec0a18bfe800f00144298529002a002400280010a46005c008801b0cb2196c32a865d06620cec45a801d0b46007c0238477099e215470385c705a2189405d81030a7e001a00fc5a30d4e22d402d805511de1a9c2eb8373023a168c4848901087e1bfc112890508d6298a00ec005001621f200bc01700360cec32a865d000a22d432d803e802f00143f7801b002e0cec023811d000a22d40048022802f0024008c005103d002e0058199000a000402b86650c92004406980e905020242008c00b001b0094004880a8017001442980050cca14a400a833b116a0cc40be80090002015c40f813f008a13040de811d02b90026002800109ae002400580250036192432d865d0022003400b833302020e6c41c85b91c6214e410980f90fae0a546c64017804a135c29c8433108a1df43bd884f107201943eb801700fa100441e80b710c1005e14480250ef60e6c3be84d710b232f408388650da21c141038368801b004400d865b0c92002c0128005010a0034199810101721f5c6e7839a801b0014042801b0cba002c01280090002028c3eb800d004a135c14483690da2213c083863f10b201f441e40118016348c00f400d804a2112005c005001214a400a88528013135c002800100220034012801700ee01e4691800b010a168441d801d0cb6197419d8539087a34e4080810314ea20e42dc800900c9007603c8c230eee1de442b886310ba20dc22580651521005e00680250022135c00280010036196c32e833106762dc4080801d029200ac29c801f002e00843eb4017800205240158005061201f40398069002e11c4168812301a234dc08740218532363c1cd401f89ae00946f68c0b0fae009443080a710b1007608c865d0cb6000400f80b901ea14e424a80251072009400e84010736219405780a50b72265a00fc119004a37b441c87d7003b00944278d5b10c1006e0028664801b004426b80050002003403b8079010a226400d88510ede1dc4419865d0381006e0008d23001601e4611807709ae0014023801b0cb6197419d81650a7210f408180ff10fa01940da81b9048d006e03c80770b421ea43d3805311fe240c0328dac801b001442984d7000a0004332865b0cba0cc419d88b5003e052401585390036007401087e90eba1d6c2dc835b0019008645a801b09ae1eac3d6844906b616e414c8d8c80371fbc60584d71bda006a00fc01f116a1fbc0448448803f19945b880470a0e12fc45a805709ae37b460587ef11de21f448089090b26076c1c084a3190a1a52008c0050925003613e80b08017348c03c80b280131e8c0128772800f16ac12340058cc20df40008529000a001c0178009002a187c4228869001601dc691883d1832217a005c845101604d42b54009800a001c017843d0cc20dd4000832b066a0024434884f1082141430184bf1a2e16dc3a9874f0e0e1c34241800b015e01ec04b883d16da202a005c4bf0ef6015c288846b1682302c00584a710b220e45b4806f087e03c4563886080130cd41958005000e00bc21e866106fa0dfc1ba8001001217140068101124e02a42dc8011105e047402e89b2802301dc03c88ad0b420c3415c400d897e141c23980070c0601342db864d0ea61d3c383870d090600345c7838b1036209c01e817f041601ec26a846d0b4620a427683af085615f41ed400d897e01dc03c80ad022e2f5400688a317ca238a006c38d057e189c4724009897e015c6918b4118160024253800b001a23f4417888b02fe047409f815d03790036691846b0a2212fc02b8603001a16dc32687530e9e1c1c5c7881b104a203c5b4806f087e03c46ff400d90261224459400b968212ac23585110d4e031c06481a5019600c43f940058cc20df400085290016001400a800d065a004400f802f0c3e014200fc52308ee0d54267850f0b8e1cf46a983d514aa0c6c6c18d810d010046605818b002200bc30f80368023302c28884cf03da2b9c18d85431bda01fc36483cd0bee1a3a006c529000a0054005866106fa0dfc000804b0086302c041818b001a00bc30f856b1089003626781ed05d62b9c6408c58800b19841be837f0002) (ReplayFast.packedGroup 5 0x11542a8887e801f003c54c871d003603bc1118814801f002400d887080132fac001c00306f20044004830b002d000e0088149000606a405f800f04d6006402b801d0d061c7c2994019802200241858c1b02f60062007c01102922bdc670800906162cbc00185290016003c08b817309a636a4331802f03360ce404581210f0d003e0088c1b02f6003a00cc011029214040bb816f0972045c686400986fa002200bcd7900050026004800306f235e2004c019002205242938529183613d40058009002e0dfc331808b067222340e38b02802f005c2d04009801600440a48af719c2347c294817702de2b0426985a1026e340401c837f00122c0c33183391119007622c80ec801f140458281128007000c00783aa802f2b8c2bf8350801f0ce404587de8007004403081491662002c1d58019003a0c2c5978077051e319c10f8003043200e4132853d0672073a001c003001e005a00ec54d06fa00440a4801d003e03dc1bc81a8803f00740058019002205bc6f2837902de05240bb84d30de2347c56f819f0b42018460d8ce10352010406484f109ee340406780fb0076104c2eb8911003e19b4449889514f2225a00fc1f703d2173c2cb8916803b00440cf85a100160064280801d1a5a071c04388a31afe05aa00ec011033e168400583ab003205bc6f283750082022c10d40198022006415a85290cc600740a4835f0352347c1818ce103ea013c2758e09166a2e546b5808f070a19640134019802205241af81a909d633841818e09166a347c00581f5009e00645ca8d6b0f26023a00cc5010022002c0178a990e361a4c00c811703e500660a4835f0352347c1818ce115ee38240b98d87056615540cd8358802314a43348231003e0064263868d0e3a2d5c008855f17a2237a00fc019003e140408d868d0e361a4c0f9401f9656004600880190756002c346871b0d2614044628381067222ba008c01100161f8200cc01f065e0064010882f0af6205a010c019003e061c00881ab017e1f5441780810a662e8c302802f0e321c6c27384e30c72190c23b86f50362045c413851515ea2e744128e411051007e40d801f0042145c0bf8501004606c441385330e361c743498b3f022e2bd421a8824804700443ea402180323334417401f8032007655f802e803704842808139167d0066005881480232fac00583ab0022006c197868d0e3a2d5c386871b0d261c6435d84c70a0200645e888c51ace0d4c3178c2717ee31c404c8a0d00ae224c2c681d106f2088200dc3ab065e00441d5800b0a02205c40a801b019e1cdc3138005005e145c0b5882508b6134441386df1701006e40d8815102e))) (q (ReplayFast.packedGroup 3 0x1fdc52387de80070eac001800e801b0eac006800f800e022c420400d800e002c00283ab0a2e00d411880110116140429488af111a14cc00789d50e360af41fc800c80230dd400284d3041e2e54092814d001608c41298010801f14cc38e870d001d00460a682f705dd003e280838715a22042006c8c511f6003440d40078672001a006c11b05850016017800500160eac19784bb0a0214bc38d8abd0e321fdc0048bbf192a21c2002c231005e00140058abf11890016017800b001e001454c87190e361c7400d87e10fee1a4c3728c5b11861544467845502fe0d5c00685f4800b003c00488710fb20484002873310e6) (q (ReplayFast.packedGroup 1 0x54420800910de210401288b5000622c454b884080070df4001808b0755000e00388410006001c118849d001a001443788b316ba14cc40987190026) (ReplayFast.packedGroup 0 0x837d1bc6001c13888410016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20305 : (runProg 6 (evenMask 217) (s20305,get4 s20305 0) p20305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20305 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4903 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1020,(R (R Z7336 u16 16) u80 80),Z1020,Z1020⟩,Z1967,(R u60 Z2950 60)⟩,⟨⟨Z190,(R (R Z5291 u63 63) u127 127),Z190,Z190⟩,⟨(R u56 Z1216 56),(R Z7754 u28 28),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2175,Z3394⟩,⟨⟨Z395,(R (R Z5760 u63 63) u127 127),Z395,Z395⟩,Z1444,(R u45 Z2333 45),Z3708⟩,⟨⟨(R u45 Z634 45),Z6933,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u128 Z1669 128),(R u113 Z2604 113),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z5023,Z35,Z35⟩,⟨Z1040,(R (R Z7378 u16 16) u80 80),Z1040,Z1040⟩,Z2020,(R Z2998 u124 124)⟩,⟨⟨Z261,Z5388,Z261,Z261⟩,Z1270,(R u43 Z2223 43),Z3463⟩,⟨⟨Z478,(R (R Z5822 u63 63) u127 127),Z478,Z478⟩,(R u94 Z1494 94),(R u45 (R u43 Z2395 43) 45),Z3762⟩,⟨⟨Z764,(R (R Z7056 u16 16) u80 80),Z764,Z764⟩,Z1777,(R (R Z2679 u120 120) u124 124),Z4556⟩⟩,⟨⟨⟨Z88,(R (R (R Z5101 u63 63) u78 78) u127 127),Z88,Z88⟩,⟨Z1107,Z7430,Z1107,Z1107⟩,Z2056,(R u109 Z3141 109)⟩,⟨⟨(R u23 Z308 23),(R (R Z5508 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,(R Z1332 u30 30),(R u43 Z2246 43),Z3578⟩,⟨⟨(R u43 Z521 43),(R (R Z6273 u16 16) u80 80),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u94 (R Z1570 u78 78) 94),(R u113 Z2508 113),Z3862⟩,⟨⟨Z906,(R Z7217 u28 28),Z906,Z906⟩,Z1853,(R Z2781 u120 120),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5177 u63 63) u78 78) u127 127),Z164,Z164⟩,⟨(R u23 Z1160 23),(R Z7593 u28 28),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2080,(R u128 Z3306 128)⟩,⟨⟨Z359,(R (R Z5671 u63 63) u127 127),Z359,Z359⟩,(R Z1382 u28 28),(R u45 Z2306 45),Z3652⟩,⟨⟨(R Z589 u28 28),(R Z6843 u28 28),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1610,(R u49 Z2530 49),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z986,(R (R Z7304 u16 16) u80 80),Z986,Z986⟩,Z1887,(R u56 Z2847 56),(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4919 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R (R Z7340 u16 16) u80 80),Z1027,Z1027⟩,Z1979,(R u60 Z2961 60)⟩,⟨⟨(R u65 Z225 65),(R (R Z5306 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u56 Z1221 56),(R Z7760 u28 28),(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2201,Z3434⟩,⟨⟨(R Z404 u80 80),(R (R Z5773 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1453,(R u45 Z2337 45),Z3715⟩,⟨⟨(R u109 Z663 109),Z6959,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2616 113),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5041 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1089 u87 87),(R (R Z7385 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2035,(R u107 Z3041 107)⟩,⟨⟨Z267,(R (R Z5407 u63 63) u127 127),Z267,Z267⟩,Z1292,(R u107 Z2229 107),Z3496⟩,⟨⟨Z499,Z5841,Z499,Z499⟩,Z1518,Z2435,Z3773⟩,⟨⟨(R Z775 u80 80),(R (R Z7173 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1781,(R u49 Z2688 49),Z4584⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5128 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1119 u30 30),Z7479,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2060,Z3158⟩,⟨⟨Z328,Z5617,Z328,Z328⟩,(R u94 Z1344 94),(R u60 (R u43 Z2250 43) 60),Z3596⟩,⟨⟨(R u107 Z545 107),(R (R Z6715 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u23 Z1574 23),(R u113 Z2512 113),Z3873⟩,⟨⟨Z931,(R Z7253 u28 28),Z931,Z931⟩,Z1862,Z2787,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5192 u63 63) u78 78) u127 127),Z175,Z175⟩,⟨(R u23 Z1167 23),(R Z7633 u28 28),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2088,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z372,(R (R Z5697 u63 63) u127 127),Z372,Z372⟩,Z1391,(R u45 Z2312 45),Z3658⟩,⟨⟨Z594,(R (R Z6885 u16 16) u80 80),Z594,Z594⟩,(R (R (R Z1647 u28 28) u30 30) u64 64),(R u113 Z2551 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z992,(R (R Z7317 u16 16) u80 80),Z992,Z992⟩,(R u45 Z1892 45),(R u56 Z2859 56),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4951 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R (R (R Z7356 u16 16) u28 28) u80 80),Z1031,Z1031⟩,Z1990,Z2978⟩,⟨⟨(R u65 Z232 65),Z5346,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1248 u87 87),Z7818,(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2205,Z3451⟩,⟨⟨(R u65 Z437 65),Z5789,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1464 u124 124),(R u109 Z2357 109),Z3724⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6978,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1755,(R u60 (R u56 Z2639 56) 60),(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5060 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1094 u87 87),(R (R Z7393 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2048,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z286,(R (R Z5453 u63 63) u127 127),Z286,Z286⟩,Z1304,(R u107 Z2238 107),Z3553⟩,⟨⟨(R Z506 u78 78),(R (R Z5856 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u94 Z1552 94),(R (R Z2459 u16 16) u64 64),Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7183 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z1818 107),(R u113 Z2726 113),Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5155 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1141 94),(R Z7527 u28 28),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2064,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z341,(R (R Z5631 u63 63) u127 127),Z341,Z341⟩,(R u94 Z1350 94),(R u107 Z2270 107),Z3616⟩,⟨⟨(R u107 Z554 107),(R (R Z6766 u16 16) u80 80),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u23 Z1580 23),(R u113 Z2516 113),Z3877⟩,⟨⟨Z936,(R (R Z7294 u16 16) u80 80),Z936,Z936⟩,Z1873,(R (R Z2834 u120 120) u127 127),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z5246 u63 63) u127 127),Z180,Z180⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z7648 u28 28),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R Z2098 u120 120),Z3327⟩,⟨⟨Z380,(R (R Z5724 u63 63) u127 127),Z380,Z380⟩,Z1408,(R u109 Z2317 109),Z3675⟩,⟨⟨(R Z613 u80 80),(R (R Z6920 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R u113 Z2555 113),(R Z4152 u78 78)⟩,⟨⟨Z999,(R (R Z7324 u16 16) u80 80),Z999,Z999⟩,(R u109 Z1930 109),(R (R u56 Z2866 56) u64 64),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5002,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1036,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1036,Z1036⟩,Z1994,Z2992⟩,⟨⟨Z247,Z5373,Z247,Z247⟩,(R Z1253 u120 120),(R u43 Z2213 43),Z3456⟩,⟨⟨Z470,Z5805,Z470,Z470⟩,(R Z1487 u30 30),(R u109 Z2363 109),Z3758⟩,⟨⟨Z724,Z7024,Z724,Z724⟩,Z1771,(R u60 Z2648 60),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,Z7411,Z1099,Z1099⟩,(R u56 Z2052 56),Z3105⟩,⟨⟨(R Z297 u78 78),(R (R Z5487 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1316,Z2242,Z3570⟩,⟨⟨(R Z511 u78 78),(R (R Z6170 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u94 Z1560 94),(R Z2483 u80 80),Z3858⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7189,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1833,(R u56 Z2750 56),(R (R Z4645 u63 63) u127 127)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5164 u63 63) u78 78) u127 127),Z146,Z146⟩,⟨(R u23 Z1154 23),Z7570,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u56 Z2069 56),(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R Z352 u87 87),(R (R Z5646 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1357,(R u107 Z2277 107),Z3620⟩,⟨⟨Z565,Z6790,Z565,Z565⟩,(R u23 Z1589 23),(R u113 Z2521 113),Z3976⟩,⟨⟨Z970,(R (R Z7300 u16 16) u80 80),Z970,Z970⟩,Z1882,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,Z5272,Z185,Z185⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z7689 u28 28),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,(R u109 (R u107 Z2139 107) 109),Z3357⟩,⟨⟨Z386,(R (R Z5742 u63 63) u127 127),Z386,Z386⟩,Z1412,(R u109 Z2328 109),Z3684⟩,⟨⟨(R Z617 u80 80),(R (R Z6927 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u128 Z1660 128),Z2574,(R Z4184 u78 78)⟩,⟨⟨Z1008,(R (R Z7328 u16 16) u80 80),Z1008,Z1008⟩,Z1956,(R u113 Z2924 113),(R (R Z4882 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4906 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,(R (R Z7337 u16 16) u80 80),Z1021,Z1021⟩,Z1970,(R u60 Z2958 60)⟩,⟨⟨Z192,(R (R Z5297 u63 63) u127 127),Z192,Z192⟩,⟨(R u56 Z1217 56),(R Z7755 u28 28),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2176,Z3395⟩,⟨⟨Z398,Z5766,Z398,Z398⟩,Z1445,(R u45 Z2334 45),Z3710⟩,⟨⟨(R u109 Z657 109),Z6934,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2605 113),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5024,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R (R Z7379 u16 16) u80 80),Z1041,Z1041⟩,Z2021,Z2999⟩,⟨⟨Z262,(R (R Z5389 u63 63) u127 127),Z262,Z262⟩,Z1278,(R u43 Z2224 43),Z3464⟩,⟨⟨Z488,(R (R Z5827 u63 63) u127 127),Z488,Z488⟩,(R u94 Z1497 94),(R u109 (R u107 Z2409 107) 109),Z3763⟩,⟨⟨(R Z772 u80 80),(R (R (R Z7058 u16 16) u28 28) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1778,(R (R Z2680 u120 120) u124 124),Z4558⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5125 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z7448 u28 28),Z1108,Z1108⟩,(R u56 Z2057 56),(R u109 Z3150 109)⟩,⟨⟨Z309,(R (R Z5597 u63 63) u127 127),Z309,Z309⟩,(R u94 Z1338 94),(R u43 Z2247 43),Z3589⟩,⟨⟨(R u43 Z522 43),(R (R Z6282 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u94 (R Z1571 u78 78) 94),(R u113 Z2509 113),Z3863⟩,⟨⟨Z920,Z7223,Z920,Z920⟩,Z1858,(R Z2782 u120 120),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨Z165,(R Z5181 u78 78),Z165,Z165⟩,⟨(R u23 Z1161 23),Z7620,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2082,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z365,(R (R Z5679 u63 63) u127 127),Z365,Z365⟩,(R Z1383 u28 28),(R u45 Z2309 45),Z3653⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6869,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R (R Z1620 u87 87) u127 127),(R u49 Z2532 49),Z4076⟩,⟨⟨(R Z988 u87 87),(R (R Z7307 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1888,(R u56 Z2852 56),(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R (R (R Z7343 u16 16) u28 28) u80 80),Z1028,Z1028⟩,Z1981,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z5312 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1239,(R Z7761 u28 28),Z1239,Z1239⟩,Z2202,Z3436⟩,⟨⟨(R Z405 u80 80),(R (R Z5778 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1456,(R u45 Z2338 45),Z3716⟩,⟨⟨(R Z665 u78 78),(R Z6961 u28 28),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1731,(R u113 Z2617 113),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5046 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1090 u87 87),(R (R Z7388 u16 16) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2043,(R u107 Z3045 107)⟩,⟨⟨Z276,(R (R Z5411 u63 63) u127 127),Z276,Z276⟩,Z1293,(R u107 Z2230 107),Z3498⟩,⟨⟨Z500,(R (R Z5842 u63 63) u127 127),Z500,Z500⟩,(R u94 Z1546 94),(R Z2456 u64 64),Z3810⟩,⟨⟨Z776,(R (R Z7175 u16 16) u80 80),Z776,Z776⟩,Z1782,(R u113 Z2714 113),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1123 94),Z7480,(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R u56 Z2061 56),(R Z3179 u64 64)⟩,⟨⟨Z331,Z5619,Z331,Z331⟩,(R u94 Z1345 94),(R u43 Z2251 43),Z3613⟩,⟨⟨(R u107 Z547 107),(R (R Z6732 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1575,(R u113 Z2513 113),Z3874⟩,⟨⟨Z932,(R Z7255 u28 28),Z932,Z932⟩,Z1863,(R u56 Z2790 56),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,Z5199,Z176,Z176⟩,⟨Z1201,(R Z7644 u28 28),Z1201,Z1201⟩,Z2090,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z5701 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1403,(R u109 Z2313 109),Z3671⟩,⟨⟨Z605,(R (R Z6917 u16 16) u80 80),Z605,Z605⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R u113 Z2552 113),(R Z4124 u78 78)⟩,⟨⟨Z993,(R (R Z7320 u16 16) u80 80),Z993,Z993⟩,(R u109 Z1918 109),(R (R u56 Z2861 56) u64 64),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4965 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R (R Z7357 u16 16) u28 28) u80 80),Z1032,Z1032⟩,Z1991,Z2982⟩,⟨⟨(R u65 Z233 65),(R (R Z5351 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z7823,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,Z2206,Z3452⟩,⟨⟨(R u65 Z440 65),Z5794,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1465 u124 124),(R u109 Z2358 109),Z3733⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6997 u28 28),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1768,(R u60 (R u56 Z2645 56) 60),(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5063 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z7395 u16 16) u80 80),Z1095,Z1095⟩,Z2049,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z289,(R (R Z5463 u63 63) u127 127),Z289,Z289⟩,Z1305,(R u107 Z2239 107),Z3560⟩,⟨⟨(R Z507 u78 78),(R (R Z5862 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u94 Z1554 94),(R (R Z2460 u16 16) u64 64),Z3831⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7184 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z1819 107),Z2734,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1144,Z7552,Z1144,Z1144⟩,(R u56 Z2065 56),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z344,(R (R Z5637 u63 63) u127 127),Z344,Z344⟩,(R u94 Z1351 94),(R u107 Z2272 107),Z3617⟩,⟨⟨(R u107 Z556 107),(R (R Z6767 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u23 Z1583 23),(R u113 Z2517 113),Z3878⟩,⟨⟨(R u23 Z941 23),(R (R Z7295 u16 16) u80 80),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1875,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4733 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z5257 u63 63) u127 127),Z181,Z181⟩,⟨(R u23 Z1206 23),(R Z7650 u28 28),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3328⟩,⟨⟨Z382,(R (R Z5731 u63 63) u127 127),Z382,Z382⟩,Z1409,(R u109 Z2322 109),Z3677⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6922 u16 16) u28 28) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u94 Z1653 94),(R u113 Z2556 113),(R Z4158 u78 78)⟩,⟨⟨Z1001,(R (R Z7325 u16 16) u80 80),Z1001,Z1001⟩,Z1939,(R u49 Z2902 49),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5011 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,(R (R Z7374 u16 16) u80 80),Z1037,Z1037⟩,Z1995,(R Z2993 u124 124)⟩,⟨⟨Z249,Z5380,Z249,Z249⟩,Z1254,(R u43 Z2214 43),Z3458⟩,⟨⟨Z471,(R (R Z5806 u63 63) u127 127),Z471,Z471⟩,(R Z1488 u30 30),(R Z2381 u78 78),Z3759⟩,⟨⟨(R Z746 u16 16),(R (R Z7053 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1772,(R (R Z2675 u120 120) u124 124),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5079 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R Z7413 u28 28),Z1101,Z1101⟩,Z2053,(R u45 Z3115 45)⟩,⟨⟨(R Z298 u78 78),(R (R Z5493 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1317,(R u43 Z2243 43),Z3572⟩,⟨⟨Z512,(R (R Z6242 u16 16) u80 80),Z512,Z512⟩,(R u94 Z1563 94),(R u49 Z2505 49),Z3859⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7190,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1837,Z2754,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z5166 u78 78),Z158,Z158⟩,⟨(R u23 Z1155 23),Z7574,(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2076,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z353,(R (R Z5652 u63 63) u127 127),Z353,Z353⟩,Z1360,(R u45 Z2299 45),Z3632⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6796 u28 28),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1599,(R u49 Z2523 49),Z4010⟩,⟨⟨(R Z983 u87 87),(R (R Z7301 u16 16) u80 80),(R Z983 u87 87),(R Z983 u87 87)⟩,Z1884,(R u56 Z2841 56),Z4789⟩⟩,⟨⟨⟨Z186,Z5275,Z186,Z186⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z7693 u28 28),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R u109 (R u107 Z2140 107) 109),Z3359⟩,⟨⟨Z389,(R (R Z5746 u63 63) u127 127),Z389,Z389⟩,Z1440,(R u45 Z2330 45),Z3686⟩,⟨⟨Z618,(R (R Z6928 u16 16) u80 80),Z618,Z618⟩,(R u94 Z1662 94),(R u49 Z2579 49),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨Z1016,(R (R Z7330 u16 16) u80 80),Z1016,Z1016⟩,Z1962,(R u113 Z2928 113),(R (R Z4888 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4912 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z7338 u16 16) u80 80),Z1025,Z1025⟩,Z1972,(R u60 Z2959 60)⟩,⟨⟨Z193,Z5301,Z193,Z193⟩,⟨(R u56 Z1219 56),(R Z7756 u28 28),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2177,Z3432⟩,⟨⟨(R Z400 u80 80),(R (R Z5767 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1447,(R u45 Z2335 45),Z3712⟩,⟨⟨(R u109 Z659 109),(R Z6936 u28 28),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2613 113),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5028 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1044 23),(R (R Z7383 u16 16) u80 80),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z2026,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z263,(R (R Z5396 u63 63) u127 127),Z263,Z263⟩,Z1279,(R u43 Z2225 43),Z3465⟩,⟨⟨Z489,(R (R Z5831 u63 63) u127 127),Z489,Z489⟩,(R u94 Z1500 94),(R u109 (R u107 Z2419 107) 109),Z3764⟩,⟨⟨(R Z773 u80 80),(R (R Z7060 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1779,Z2681,Z4560⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z7449 u28 28),Z1111,Z1111⟩,Z2058,(R u109 Z3151 109)⟩,⟨⟨(R u23 Z310 23),(R (R Z5607 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u94 Z1339 94),(R u60 (R u43 Z2248 43) 60),Z3591⟩,⟨⟨(R u43 Z531 43),(R Z6554 u28 28),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1572,(R u113 Z2510 113),Z3864⟩,⟨⟨Z921,(R Z7228 u28 28),Z921,Z921⟩,Z1859,(R Z2784 u120 120),Z4688⟩⟩,⟨⟨⟨Z172,(R (R (R Z5182 u63 63) u78 78) u127 127),Z172,Z172⟩,⟨(R u23 Z1162 23),Z7624,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2084,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z366,(R (R Z5686 u63 63) u127 127),Z366,Z366⟩,(R Z1385 u28 28),(R u45 Z2310 45),Z3654⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6874,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1625,(R u113 Z2549 113),Z4092⟩,⟨⟨Z989,(R (R Z7308 u16 16) u80 80),Z989,Z989⟩,Z1889,(R u56 Z2853 56),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4928,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R (R Z7354 u16 16) u28 28) u80 80),Z1029,Z1029⟩,Z1982,Z2965⟩,⟨⟨(R u65 Z227 65),(R (R Z5326 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1241,(R Z7763 u28 28),Z1241,Z1241⟩,Z2203,Z3437⟩,⟨⟨(R u1 Z414 1),(R (R Z5782 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1461 u124 124),(R u45 Z2339 45),Z3719⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6967,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1742,Z2628,Z4448⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5050 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R (R Z7389 u16 16) u80 80),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2044,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z277,(R (R Z5417 u63 63) u127 127),Z277,Z277⟩,Z1296,(R u107 Z2232 107),Z3527⟩,⟨⟨Z501,(R (R Z5852 u63 63) u127 127),Z501,Z501⟩,(R u94 Z1547 94),(R Z2457 u16 16),Z3828⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7176 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z1789 43),(R u113 Z2720 113),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5138 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1129 94),(R Z7502 u28 28),(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2062,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z333,Z5623,Z333,Z333⟩,(R u94 Z1346 94),(R u60 (R u43 Z2252 43) 60),Z3614⟩,⟨⟨(R u107 Z548 107),(R (R Z6764 u16 16) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u23 Z1577 23),(R u113 Z2514 113),Z3875⟩,⟨⟨Z933,Z7281,Z933,Z933⟩,Z1867,(R u56 Z2793 56),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z177,(R (R Z5207 u63 63) u127 127),Z177,Z177⟩,⟨(R u23 Z1203 23),(R Z7646 u28 28),(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2093,Z3317⟩,⟨⟨(R Z378 u16 16),(R (R Z5707 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1404,(R u109 Z2315 109),Z3672⟩,⟨⟨Z606,(R (R Z6918 u16 16) u80 80),Z606,Z606⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2553 113),(R Z4144 u78 78)⟩,⟨⟨Z995,(R (R Z7321 u16 16) u80 80),Z995,Z995⟩,(R u109 Z1924 109),(R (R u56 Z2864 56) u64 64),Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4990 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1033,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1033,Z1033⟩,Z1992,Z2989⟩,⟨⟨(R u65 Z237 65),(R (R Z5362 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1251 u87 87) u120 120),(R u43 Z2210 43),Z3454⟩,⟨⟨Z455,(R (R Z5795 u63 63) u127 127),Z455,Z455⟩,Z1466,(R u109 Z2360 109),Z3739⟩,⟨⟨(R Z696 u30 30),Z7016,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1769,(R u60 (R u56 Z2646 56) 60),Z4492⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5067 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R Z7401 u28 28),Z1096,Z1096⟩,Z2050,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R Z5472 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1307,(R u107 Z2240 107),Z3561⟩,⟨⟨(R Z508 u78 78),(R (R Z5868 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u94 Z1556 94),(R u128 Z2475 128),Z3833⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7185 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z1827 107),(R u56 Z2748 56),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R Z5160 u78 78),Z139,Z139⟩,⟨(R u23 Z1151 23),Z7558,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u56 Z2066 56),(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R Z347 u87 87),Z5638,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u94 Z1352 94),(R u107 Z2273 107),Z3618⟩,⟨⟨(R u107 Z557 107),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1584,(R u113 Z2518 113),Z3879⟩,⟨⟨(R u23 Z953 23),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u23 Z953 23),(R u23 Z953 23)⟩,Z1876,(R (R Z2836 u87 87) u120 120),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,Z5262,Z182,Z182⟩,⟨(R u56 (R u23 Z1208 23) 56),Z7678,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,(R u45 (R u43 Z2114 43) 45),Z3337⟩,⟨⟨Z383,(R (R Z5737 u63 63) u127 127),Z383,Z383⟩,Z1410,(R u109 Z2324 109),Z3680⟩,⟨⟨Z615,(R (R Z6924 u16 16) u80 80),Z615,Z615⟩,(R u128 (R u94 Z1655 94) 128),(R u113 Z2557 113),(R Z4168 u78 78)⟩,⟨⟨Z1002,(R (R Z7326 u16 16) u80 80),Z1002,Z1002⟩,Z1943,Z2916,(R (R Z4875 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R Z7375 u16 16) u80 80),Z1038,Z1038⟩,Z2017,(R Z2994 u124 124)⟩,⟨⟨Z256,(R (R Z5381 u63 63) u127 127),Z256,Z256⟩,Z1255,(R u43 Z2216 43),Z3460⟩,⟨⟨Z472,(R (R Z5810 u63 63) u127 127),Z472,Z472⟩,(R Z1489 u30 30),(R u45 (R u43 Z2383 43) 45),Z3760⟩,⟨⟨(R Z747 u16 16),(R (R Z7054 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1774,(R (R Z2676 u120 120) u124 124),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z7419,Z1102,Z1102⟩,Z2054,(R u109 Z3137 109)⟩,⟨⟨(R Z299 u78 78),(R (R Z5498 u63 63) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1327,(R u43 Z2244 43),Z3574⟩,⟨⟨(R u43 Z516 43),(R (R Z6246 u16 16) u80 80),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u94 (R Z1566 u78 78) 94),(R u113 Z2506 113),Z3860⟩,⟨⟨Z883,Z7198,Z883,Z883⟩,Z1849,Z2759,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5170 u78 78),Z159,Z159⟩,⟨(R u23 Z1158 23),(R Z7578 u28 28),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2077,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z354,Z5657,Z354,Z354⟩,Z1371,(R u45 Z2300 45),Z3639⟩,⟨⟨(R Z587 u16 16),Z6803,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1601,(R u49 Z2525 49),Z4012⟩,⟨⟨(R Z984 u87 87),(R (R Z7302 u16 16) u80 80),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1885,(R u56 Z2843 56),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨Z187,(R (R Z5276 u63 63) u127 127),Z187,Z187⟩,⟨(R u56 Z1214 56),Z7709,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u109 (R u107 Z2141 107) 109),Z3392⟩,⟨⟨Z391,(R (R Z5752 u63 63) u127 127),Z391,Z391⟩,Z1441,(R u45 Z2331 45),Z3688⟩,⟨⟨(R u45 Z622 45),(R (R Z6929 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u128 (R u94 Z1664 94) 128),(R u113 Z2602 113),(R (R (R Z4188 u63 63) u78 78) u127 127)⟩,⟨⟨Z1017,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1017,Z1017⟩,Z1964,Z2942,(R (R Z4893 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4914 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R (R Z7339 u16 16) u80 80),Z1026,Z1026⟩,Z1976,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5302 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1220 56),(R Z7759 u28 28),(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2178,Z3433⟩,⟨⟨(R Z401 u80 80),Z5772,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1451,(R u45 Z2336 45),Z3713⟩,⟨⟨(R u109 Z660 109),Z6942,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2614 113),Z4320⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5035 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1045 23),(R (R Z7384 u16 16) u80 80),(R u23 Z1045 23),(R u23 Z1045 23)⟩,Z2032,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z265,(R (R Z5402 u63 63) u127 127),Z265,Z265⟩,Z1281,(R u107 Z2228 107),Z3467⟩,⟨⟨Z495,(R (R Z5837 u63 63) u127 127),Z495,Z495⟩,(R u94 Z1501 94),(R u109 (R u107 Z2421 107) 109),Z3765⟩,⟨⟨(R Z774 u80 80),(R (R Z7065 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1780,(R u49 Z2687 49),Z4582⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5127 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z7474,Z1114,Z1114⟩,(R u56 Z2059 56),(R Z3153 u127 127)⟩,⟨⟨(R u23 Z320 23),(R (R Z5616 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1343,(R u43 Z2249 43),Z3593⟩,⟨⟨(R u107 Z542 107),Z6673,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1573,(R u113 Z2511 113),Z3866⟩,⟨⟨Z930,Z7234,Z930,Z930⟩,Z1861,(R Z2786 u120 120),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,(R (R (R Z5186 u63 63) u78 78) u127 127),Z174,Z174⟩,⟨(R u23 Z1163 23),Z7625,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2086,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z369,(R (R Z5692 u63 63) u127 127),Z369,Z369⟩,Z1388,(R u45 Z2311 45),Z3656⟩,⟨⟨Z593,Z6875,Z593,Z593⟩,(R (R (R Z1646 u16 16) u28 28) u30 30),(R u113 Z2550 113),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z990,(R (R (R Z7310 u16 16) u28 28) u80 80),Z990,Z990⟩,Z1890,(R u56 Z2856 56),(R (R Z4858 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4936 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R (R Z7355 u16 16) u28 28) u80 80),Z1030,Z1030⟩,Z1989,Z2971⟩,⟨⟨(R u65 Z231 65),Z5344,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1244,(R Z7764 u28 28),Z1244,Z1244⟩,Z2204,Z3439⟩,⟨⟨(R u65 Z434 65),(R (R Z5788 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1462 u124 124),(R u109 Z2356 109),Z3722⟩,⟨⟨(R Z693 u16 16),(R Z6972 u28 28),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1754,(R u60 (R u56 Z2633 56) 60),Z4464⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5056 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,(R (R Z7392 u16 16) u80 80),Z1093,Z1093⟩,Z2046,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z285,(R (R Z5442 u63 63) u127 127),Z285,Z285⟩,Z1301,(R u107 Z2234 107),Z3533⟩,⟨⟨Z505,Z5855,Z505,Z505⟩,(R u94 Z1549 94),(R (R Z2458 u16 16) u64 64),Z3829⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z1815 107),(R u113 Z2725 113),Z4592⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1138 94),(R Z7526 u28 28),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u56 Z2063 56),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z335,(R (R Z5624 u63 63) u127 127),Z335,Z335⟩,Z1347,(R u107 Z2269 107),Z3615⟩,⟨⟨(R u107 Z551 107),(R (R Z6765 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1578,(R u113 Z2515 113),Z3876⟩,⟨⟨Z934,(R (R Z7293 u16 16) u80 80),Z934,Z934⟩,Z1870,(R u56 (R u23 Z2797 23) 56),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,(R (R Z5221 u63 63) u127 127),Z178,Z178⟩,⟨(R u23 Z1204 23),(R Z7647 u28 28),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R Z2096 u120 120),Z3325⟩,⟨⟨(R Z379 u16 16),(R (R Z5716 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1407,(R u109 Z2316 109),Z3674⟩,⟨⟨(R Z612 u80 80),(R (R Z6919 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R u113 Z2554 113),(R Z4150 u78 78)⟩,⟨⟨Z996,(R (R (R Z7322 u16 16) u28 28) u80 80),Z996,Z996⟩,(R u109 Z1925 109),(R (R u56 Z2865 56) u64 64),(R (R Z4867 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5001 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R (R (R Z7359 u16 16) u28 28) u80 80),Z1034,Z1034⟩,Z1993,Z2991⟩,⟨⟨(R u65 Z239 65),(R (R Z5372 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1252 u87 87) u120 120),(R u43 Z2212 43),Z3455⟩,⟨⟨Z459,(R (R Z5801 u63 63) u127 127),Z459,Z459⟩,Z1477,(R u109 Z2361 109),Z3756⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z7018,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1770,(R u56 Z2647 56),(R (R Z4509 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5071 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,Z7408,Z1098,Z1098⟩,Z2051,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z5480 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1315,(R u107 Z2241 107),Z3569⟩,⟨⟨(R Z510 u78 78),Z6085,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u94 Z1558 94),(R u128 Z2478 128),Z3849⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7186 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1828 107),(R u56 Z2749 56),Z4624⟩⟩,⟨⟨⟨Z141,(R Z5163 u78 78),Z141,Z141⟩,⟨(R u23 Z1152 23),(R Z7568 u28 28),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u56 Z2068 56),(R u128 Z3195 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z5642 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1353,(R u107 Z2275 107),Z3619⟩,⟨⟨(R u107 Z558 107),(R (R Z6773 u16 16) u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u23 Z1586 23),(R u113 Z2519 113),Z3881⟩,⟨⟨Z960,(R (R Z7299 u16 16) u80 80),Z960,Z960⟩,Z1879,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z4767 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z184,(R (R Z5267 u63 63) u127 127),Z184,Z184⟩,⟨(R u23 Z1209 23),Z7679,(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3339⟩,⟨⟨Z385,Z5738,Z385,Z385⟩,Z1411,(R u109 Z2326 109),Z3683⟩,⟨⟨(R Z616 u80 80),(R (R Z6925 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u128 Z1658 128),(R u113 Z2558 113),(R Z4182 u78 78)⟩,⟨⟨Z1005,(R (R Z7327 u16 16) u80 80),Z1005,Z1005⟩,Z1955,(R u113 Z2921 113),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5020 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1039,(R (R Z7377 u16 16) u80 80),Z1039,Z1039⟩,Z2018,(R Z2995 u124 124)⟩,⟨⟨Z258,Z5384,Z258,Z258⟩,Z1258,(R u43 Z2222 43),Z3462⟩,⟨⟨Z475,(R (R Z5816 u63 63) u127 127),Z475,Z475⟩,(R Z1490 u30 30),(R u45 (R u43 Z2393 43) 45),Z3761⟩,⟨⟨(R Z748 u16 16),(R (R Z7055 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1775,(R Z2678 u124 124),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5094 u78 78),Z87,Z87⟩,⟨Z1105,(R Z7424 u28 28),Z1105,Z1105⟩,(R u56 Z2055 56),(R u109 Z3139 109)⟩,⟨⟨Z300,(R (R Z5502 u63 63) u127 127),Z300,Z300⟩,(R (R Z1330 u28 28) u30 30),(R u60 (R u43 Z2245 43) 60),Z3575⟩,⟨⟨(R u43 Z519 43),(R (R Z6269 u16 16) u80 80),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u94 (R Z1569 u78 78) 94),(R u113 Z2507 113),Z3861⟩,⟨⟨Z894,Z7215,Z894,Z894⟩,Z1850,Z2780,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5171 u63 63) u78 78) u127 127),Z161,Z161⟩,⟨(R u23 Z1159 23),(R Z7591 u28 28),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2079,(R u94 Z3202 94)⟩,⟨⟨Z356,(R (R Z5662 u63 63) u127 127),Z356,Z356⟩,(R Z1381 u28 28),(R u45 Z2301 45),Z3641⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6819 u28 28),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1604,(R u49 Z2528 49),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z985 u87 87),(R (R Z7303 u16 16) u80 80),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1886,(R u56 Z2844 56),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z5284 u63 63) u127 127),Z189,Z189⟩,⟨Z1215,(R Z7744 u28 28),Z1215,Z1215⟩,Z2155,Z3393⟩,⟨⟨Z392,Z5759,Z392,Z392⟩,Z1442,(R u45 Z2332 45),Z3707⟩,⟨⟨(R u45 Z628 45),(R (R Z6930 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u128 (R u94 Z1666 94) 128),(R u113 Z2603 113),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z1018,(R (R Z7335 u16 16) u80 80),Z1018,Z1018⟩,Z1965,Z2946,(R (R Z4897 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20305 ok20305)
