import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 12214255640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 105565599498304) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1099008062188847212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92368171745412) (lf 3195235) (lf 92368171745412) (lf 92368171745412)) (node (lf 925741) (lf 100066161770526) (lf 925741) (lf 925741)) (node (lf 5436448841) (lf 950362886474530852) (lf 5436448841) (lf 5436448841)) (node (lf 62129856897103) (lf 8707908139066776682552) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691241495) (lf 10603487262) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 7527172394363048755240) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1153024867827154952) (lf 6510288981) (lf 6510288981)) (lf 66528306045013)) (node (node (lf 1368227) (lf 112163273785420) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545760) (lf 131953610063926) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942183) (lf 1062963868517138444) (lf 942183) (lf 942183)) (lf 141304291786944))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 3020251173) (lf 109963645616152) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 1080980471284629588) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 7674674287159932289060) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 909820593553129611) (lf 3342703) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089973376418857106) (lf 918836589168787486) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353741) (lf 846751500762972168) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 9002947960054632546364) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560971784) (lf 11544059948) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685107373) (lf 131952938975276) (lf 12685107373) (lf 12685107373)) (node (lf 680011) (lf 846754799297871884) (lf 680011) (lf 680011)) (lf 17114783975)) (node (node (lf 1026915284114751620) (lf 954873085252239432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8707709957593427836942) (lf 1990851) (lf 1990851)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 954873077803057176) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 8265069192104676802624) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943819) (lf 7674674288259443916838) (lf 16040943819) (lf 16040943819))) (node (node (lf 122889) (lf 3187075) (lf 122889) (lf 122889)) (node (lf 101717107859607) (lf 927828392710619166) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 936836692550746120) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 8707908152260916215888) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684845205) (lf 12885426211) (lf 12684845205) (lf 12684845205)) (node (lf 140200686117047) (lf 102266125090860) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 130852622024716) (lf 6510321741) (lf 6510321741)) (lf 17114816699)) (node (node (lf 1384489) (lf 1144046259834699888) (lf 1384489) (lf 1384489)) (node (lf 6912811079) (lf 139651667968076) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 846770199171924010) (lf 16443580645) (lf 16443580645)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (node (lf 16040419495) (lf 1144046255204073496) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 8855392031758801862734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 1153024870645727282) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013756563) (lf 94568939094040) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 11275272232) (lf 66524816023593) (lf 66524816023593)) (node (lf 974919) (lf 8707610875103090622472) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 1153055660998295662) (lf 1990771) (lf 1990771))) (node (node (lf 105014166282383) (lf 15033172003) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 9371873825534146887724) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457348696) (lf 846777889042399244) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358985975)) (node (node (lf 3825541129) (lf 102265856000024) (lf 3825541129) (lf 3825541129)) (node (lf 99135754527527676485877828) (lf 864793395250855990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 936853186835775550) (lf 6912794663) (lf 6912794663)) (lf 3195173)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 1342130966025822242) (lf 13690830872) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8560262142083443753096) (lf 1080973874214862920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 6936723459416915230756) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109962438189188) (lf 3178857) (lf 109962438189188) (lf 109962438189188)) (node (lf 1369155863667114024) (lf 112160789856286) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 62128917192777) (lf 140750105600060) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 1153051259327840312) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12282224791) (lf 864777994168983582) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109995) (lf 9371873823335123632168) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 8560226073697495678984) (lf 6510288969) (lf 6510288969)) (lf 134706416615636)) (node (node (lf 10773096719422698307588) (lf 131953878917232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 565315) (lf 13423296584) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1099008059235991564) (lf 1892581) (lf 1892581)) (lf 3162371))) (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 33538124898341) (lf 123157785346072) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 1144037463137697888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 8560136017098110894116) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772796967) (lf 102265185566750) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 720654014831771656) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773452495) (lf 8781713131959281877052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1270031589404983306) (lf 954870334929666092) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211743) (lf 7600878308063751618604) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 846758097832804364) (lf 1007643) (lf 1007643)) (lf 66528306077753)) (node (node (lf 10847144904496058220550) (lf 1144024269602144328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9002947934765865107470) (lf 1876069) (lf 1876069)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 1008918473160097816) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756332400836) (lf 9372026958916594040896) (lf 129756332400836) (lf 129756332400836)) (node (lf 9224444023324234301610) (lf 8707709970787567370278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435924489) (lf 3416479) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651925158) (lf 9372026940224896368670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 1098966279136378888) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 8781713142954398154832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103364831690900) (lf 13422362659) (lf 103364831690900) (lf 103364831690900)) (node (lf 12819325111) (lf 7822320301741961707564) (lf 12819325111) (lf 12819325111)) (node (lf 761933) (lf 765702099425329164) (lf 761933) (lf 761933)) (lf 8255348845)) (node (node (lf 57727112241189) (lf 819741997224149016) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 13825409102) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 846777895753318456) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 12819161231) (lf 7379454321087469649950) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 1144037459111116896) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 1153024871048380472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243006692703223812) (lf 548888) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242404392) (lf 864793394311331880) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827033) (lf 6936804508817045258248) (lf 1827033) (lf 1827033)) (lf 16577896691)) (node (node (lf 8191210140627843072142) (lf 16107724912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 8855446056262632734764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709622460577) (lf 855787287454646284) (lf 123709622460577) (lf 123709622460577)) (lf 141304358887615)) (node (node (lf 101716168335525) (lf 92367030124568) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 1008908583326974006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1098982773421408318) (lf 15638257831) (lf 15638257831)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 16107044888) (lf 11611234443) (lf 11611234443)) (node (lf 7181295691) (lf 1008918479200059468) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 6789167521225479897124) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885787659) (lf 3342697) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 131951999451166) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858317001) (lf 1098994321514725456) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 8707718990081450033212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301653) (lf 900827138461597726) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150619963546) (lf 100067101294636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 1153035862943596552) (lf 5973286937) (lf 5973286937)) (lf 8523817079)) (node (node (lf 10773348923200854310916) (lf 918841539252813888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 15033909344) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 936836692953399310) (lf 1876131) (lf 1876131)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 59927477723179) (lf 900825483422728216) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827885064449117683724) (lf 7822320312737077985344) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8255299691) (lf 1153024869706203172) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 7822284265248361283614) (lf 65424633258023) (lf 65424633258023)) (node (lf 696403) (lf 7674512142180183867400) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1153055657642852412) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 12214255651) (lf 1532059) (lf 1532059)) (node (lf 1432179870104207390) (lf 819749698234925100) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1826971) (lf 93469226123276) (lf 1826971) (lf 1826971)) (lf 113643491687329514818043960)) (node (node (lf 15503532199) (lf 1144026468625399884) (lf 15503532199) (lf 15503532199)) (node (lf 117111747289221) (lf 131954818023496) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 8707709960891962720276) (lf 7047258149) (lf 7047258149)) (lf 3326221))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 103365704237220) (lf 1144027563506122776) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929465358) (lf 8855355999663247949896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742765) (lf 1153055656166457382) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 12483625000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 6936714436824497684488) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057856721) (lf 1153055658985029712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 13691543628) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9371846803936382615596) (lf 17114325179) (lf 17114325179)) (node (lf 778271) (lf 1098968476816801804) (lf 778271) (lf 778271)) (lf 1711434936395464764)) (node (node (lf 31338833174537) (lf 918821190502694936) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 14228062292) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1062950677867495480) (lf 15369543845) (lf 15369543845)) (lf 3244315))) (node (node (node (lf 1677795335) (lf 3375457) (lf 1677795335) (lf 1677795335)) (node (lf 104465014505614) (lf 7379472335485979164702) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 1153025970560024632) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408773) (lf 13087752216) (lf 14295408773) (lf 14295408773)) (node (lf 12416630952) (lf 1080966176425508904) (lf 12416630952) (lf 12416630952)) (node (lf 1728711) (lf 8560117987306438590472) (lf 1728711) (lf 1728711)) (lf 16577880243)) (node (node (lf 123708011454623) (lf 1597560) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744825) (lf 1144008871808794668) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976446263456) (lf 1098981670956531724) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 9445881521099197104318)) (node (node (lf 128105521160359) (lf 102266124468248) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 7527136373262611120182) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1044949473497514064) (lf 16577781927) (lf 16577781927)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 954863182198259736) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1008919578711687246) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 1153014974101405732) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 7084369466302363254814) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595529) (lf 639585914816921608) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 8707746011679214305340) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 1153052355618258952) (lf 15101272265) (lf 15101272265)) (lf 8523800679)) (node (node (lf 774711505958748292) (lf 107215269593152) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734143692805) (lf 109964048269376) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892515) (lf 1153012773601722382) (lf 1892515) (lf 1892515)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 1008911876090232856) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 1153035864822644772) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892837519) (lf 3449251) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091763) (lf 9371846796239801221150) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 828750301493657608) (lf 1728707) (lf 1728707)) (node (lf 7584211049) (lf 1153035866970128452) (lf 7584211049) (lf 7584211049))) (node (node (lf 12550627475) (lf 1523747) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405471) (lf 927843789363068972) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 107762877497356) (lf 1663131) (lf 1663131)) (lf 1040507)) (node (node (lf 12282290311) (lf 1144030866671910996) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 116561923440716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 936838893184614436) (lf 7852564549) (lf 7852564549)) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 1144030862041055256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 113813078204559) (lf 8265069198701746569292) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722466349) (lf 8707709972986590625834) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 31339772715033) (lf 113260972589096) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 6789149491433807593480) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 1153052362060709992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399822) (lf 14227767331) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 918828890037256236) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 828755793682972684) (lf 1826975) (lf 1826975)) (lf 2089087)) (node (node (lf 2751766537) (lf 1080950779503951896) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 139653010145376) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 936852087324147772) (lf 7047274535) (lf 7047274535)) (lf 3473695))) (node (node (node (lf 4899282953) (lf 3490145) (lf 4899282953) (lf 4899282953)) (node (lf 130854635749518) (lf 8264916051025648255006) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510223439) (lf 116011228725310) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 8707800052675719594040) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 131954482479128) (lf 1677910023) (lf 1677910023)) (node (lf 105016045559979) (lf 7527136365566029725736) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 7231970428395444469768) (lf 1630359) (lf 1630359)) (lf 8121131123)) (node (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 112162400469046) (lf 141300197728417) (lf 141300197728417)) (node (lf 843877) (lf 936856480001851404) (lf 843877) (lf 843877)) (lf 141304358904001)) (node (node (lf 128105521160329) (lf 1008900880973791256) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 8855392018564662329398) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 140751448309840) (lf 66528037642343) (lf 66528037642343)) (lf 3326251))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 90117) (lf 90117)) (node (lf 1044936279962468488) (lf 1523736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 1144019870951653440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 140753327358060) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 109960357789828) (lf 3228003) (lf 109960357789828) (lf 109960357789828)) (node (lf 532521) (lf 12483543070) (lf 532521) (lf 532521)) (node (lf 62128917192781) (lf 950373883201585212) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1153049060304551992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 8265042157312772997160) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7674701293364533772296) (lf 5973385289) (lf 5973385289)) (lf 134706416615636)) (node (node (lf 1400995) (lf 113262181245006) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151776) (lf 12214796342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843843) (lf 1098992666072973324) (lf 843843) (lf 843843)) (lf 141304291655872))) (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 4094009387) (lf 112162668904472) (lf 4094009387) (lf 4094009387)) (node (lf 59928551710789) (lf 116560715776084) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855486620552901755048) (lf 8560118002699601379364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167489035) (lf 3375473) (lf 5167489035) (lf 5167489035)) (node (lf 8929061901273685835922) (lf 954865386187816990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 936823494652559368) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 1153035866433257532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 11543273516) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 11543707692) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 936826793187459084) (lf 679963) (lf 679963)) (lf 17114783927)) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 131954281152576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1153024868229808142) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 1080973869248479256) (lf 59927477723173) (lf 59927477723173)) (node (lf 114362968260804) (lf 927847084408291392) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040943787) (lf 8560118003799113007142) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940873) (lf 3219847) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 9371873817837565493278) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 1044923083607834632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 8781695128555888640080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894357) (lf 12886237248) (lf 12684894357) (lf 12684894357)) (node (lf 12953575583) (lf 1144016571477245996) (lf 12953575583) (lf 12953575583)) (node (lf 794717) (lf 134151156957196) (lf 794717) (lf 794717)) (lf 16846315707)) (node (node (lf 2751782949) (lf 756691601501437976) (lf 2751782949) (lf 2751782949)) (node (lf 6912860231) (lf 116562057658446) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 936842191719497770) (lf 15638241477) (lf 15638241477)) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 12819193999) (lf 139646433427480) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 8855446074954330406990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 7010609525898806263864) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 107213926793240) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 139649252048936) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 6936741458422261956616) (lf 581655) (lf 581655)) (lf 7852679219)) (node (node (lf 8191075032088930599054) (lf 15033720928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592317) (lf 8265096202707324796972) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457348688) (lf 855785088431357964) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358985967)) (node (node (lf 7046897705) (lf 864783491727163416) (lf 7046897705) (lf 7046897705)) (node (lf 99135164195684672269221896) (lf 900822192269885494) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1044939577892864062) (lf 16040927463) (lf 16040927463)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 10994736873683535806474) (lf 13825064984) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 109963646009416) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 7674593222366639472676) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 113260301500446) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 140752455172156) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666995278) (lf 9003083065844430651448) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159239) (lf 864780749256523806) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 8265096200508301541416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 8707800026287440527368) (lf 8120967257) (lf 8120967257)) (lf 16443539668)) (node (node (lf 10773348923201055662114) (lf 131954483085424) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 581699) (lf 13691732044) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 140753326931980) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 131953878499352) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1144046259230720112) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8707709969688055742500) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 1144016570537721886) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670284) (lf 6789041405042750504968) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718439) (lf 9003074060844199149628) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 1080971124496269356) (lf 1302683) (lf 1302683)) (node (lf 69823350956087) (lf 7822239236948668891180) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 1062930883167813644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543863466164312)) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 113263120072776) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1153035863346249742) (lf 7315726437) (lf 7315726437)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 112158239719448) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 1144019866925072448) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1153024869840420902) (lf 1941613) (lf 1941613))) (node (node (lf 663565) (lf 3441021) (lf 663565) (lf 663565)) (node (lf 9076653869361651925142) (lf 94569274638376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 140748226887688) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 9003074071839315427408) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12617777306) (lf 13423108168) (lf 12617777306) (lf 12617777306)) (node (lf 105015911309471) (lf 8265042159511796252716) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 828752495148040204) (lf 794719) (lf 794719)) (lf 7852630077)) (node (node (lf 3825541159) (lf 102265184829464) (lf 3825541159) (lf 3825541159)) (node (lf 15503794375) (lf 139651802185806) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 855785095008075832) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 16040583335) (lf 94568603549726) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 936823494854443016) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 7674701319752812838968) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243039678253408274) (lf 1597464) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 106115288719529) (lf 918836589839876136) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777863) (lf 7010591485112017682440) (lf 1777863) (lf 1777863)) (lf 16846332147)) (node (node (lf 8191210140077751713934) (lf 983075) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421881) (lf 1008900882584829996) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441441) (lf 882808885621522444) (lf 141302345441441) (lf 141302345441441)) (lf 140204578824383)) (node (node (lf 92919941079177) (lf 1144006672784883736) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 1080966177365033014) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 140750240350270) (lf 16577847527) (lf 16577847527)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 983064) (lf 15772000427) (lf 15772000427)) (node (lf 5302214667) (lf 1080976073238118476) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 6936741473815424745508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033271307) (lf 3178861) (lf 5033271307) (lf 5033271307)) (node (lf 1378164161560985618) (lf 10604183582) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 123709085573325) (lf 140751447679056) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 1153025970828460092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759301641) (lf 918841536971112478) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224218816401005428890) (lf 12483657772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 8707908112678497615880) (lf 8120901657) (lf 8120901657)) (lf 8121147495)) (node (node (lf 95119098552453) (lf 954870336271843392) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 16107651184) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1098966279539032078) (lf 1925351) (lf 1925351)) (lf 3260675))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 918839882200645656) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 900825486644019264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 8707718976887310499876) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3375481) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 864777997927317534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 738678308946083848) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 9002947961154144174142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 12215148598) (lf 10671579283) (lf 10671579283)) (node (lf 1432213955031851062) (lf 9371765739143089799212) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1728715) (lf 101165807632396) (lf 1728715) (lf 1728715)) (lf 13872496543862660726840)) (node (node (lf 100616656707719) (lf 1008922877850550356) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 13422755912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1153051256911921172) (lf 7852630117) (lf 7852630117)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 1008922871206674456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 8855365006862502707272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194661) (lf 8707664936990316838954) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109332) (lf 7674584199774221926408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347153) (lf 8781713156148537688168) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 34636696870935) (lf 13691805772) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 7600977387255553949740) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843423) (lf 140748494503948) (lf 1843423) (lf 1843423)) (lf 1711434935858593852)) (node (node (lf 57728185999399) (lf 927828389891653656) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 139652204838996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1098979474886524984) (lf 1892455) (lf 1892455)) (lf 3359007))) (node (node (node (lf 1677795333) (lf 3408225) (lf 1677795333) (lf 1677795333)) (node (lf 130854635782310) (lf 7527046288075924013086) (lf 130854635782310) (lf 130854635782310)) (node (lf 62127843434569) (lf 116011093688332) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218401956012) (lf 8707746009480191049784) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 116558232961156) (lf 107215269134360) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 102265856655400) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023635) (lf 8707691939896383438856) (lf 2023635) (lf 2023635)) (lf 16846315699)) (node (node (lf 15101075617) (lf 17046986878) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744801) (lf 12483739702) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564909216) (lf 140750105313292) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 9445881518900173848766)) (node (node (lf 101716168319113) (lf 918828887084204056) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9371810780636921724982) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1062963872007028816) (lf 15503777959) (lf 15503777959)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 100063611633688) (lf 15772115115) (lf 15772115115)) (node (lf 15772278987) (lf 1080977172749746254) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 8707664933691781955620) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 3162479) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 819742001653530654) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 87970057125896) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1153029269363392572) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988180) (lf 13087604776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 173727132655660) (lf 113261241024556) (lf 173727132655660) (lf 173727132655660)) (node (lf 761931) (lf 1153055654153191432) (lf 761931) (lf 761931)) (lf 8523800631)) (node (node (lf 1026915284316102818) (lf 1144019869408149568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 55531042086981) (lf 112163071557696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 7010591488410552565774) (lf 1990891) (lf 1990891)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 4094009357) (lf 105561169854488) (lf 4094009357) (lf 4094009357)) (node (lf 130306155323595) (lf 8855355995265201438784) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9003074047650059616292) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 3473785) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957927) (lf 918821193455861790) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 846764700003172360) (lf 1990867) (lf 1990867)) (node (lf 7584211025) (lf 1153049061109858372) (lf 7584211025) (lf 7584211025))) (node (node (lf 12550627467) (lf 1523875) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 954865387127341100) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 114359947362316) (lf 2056347) (lf 2056347)) (lf 1007723)) (node (node (lf 15503646887) (lf 1080987068958376032) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 140748495519780) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 129754989961380) (lf 123153356161048) (lf 129754989961380) (lf 129754989961380)) (node (lf 131405532717199) (lf 8855365009061525962828) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315693645) (lf 1153024870108856362) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 116559507521576) (lf 66524279136297) (lf 66524279136297)) (node (lf 974937) (lf 6936723444023752441864) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 1153055660595642472) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10551960982613777367054) (lf 14228414548) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9371864818334892130348) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 846770192460890124) (lf 1843297) (lf 1843297)) (lf 69827243663423)) (node (node (lf 7046766629) (lf 86869471903768) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 16107110512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 1062952876890751036) (lf 7449927751) (lf 7449927751)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 368681) (lf 8855211861385427648542) (lf 368681) (lf 368681)) (node (lf 7583965263) (lf 134151156957267) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574827) (lf 8781587028970692018232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3691192343) (lf 139648916504600) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 8265006128515753967656) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 7674692286165279014920) (lf 2023575) (lf 2023575)) (lf 66528306159701)) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 141300197695649) (lf 113261912113206) (lf 141300197695649) (lf 141300197695649)) (node (lf 876645) (lf 1062957271447273484) (lf 876645) (lf 876645)) (lf 141304358772929)) (node (node (lf 828755251310133384) (lf 1080958476085461016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035209) (lf 918839889582719040) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755017) (lf 1062977066146562152) (lf 66527500755017) (lf 66527500755017)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (node (lf 1044936279962452104) (lf 12885426200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 927851486883987528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 140753864228980) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812293645844612) (lf 3309923) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 925737) (lf 105563719991326) (lf 925737) (lf 925737)) (node (lf 6510223437) (lf 140750105501756) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324303) (lf 8781713129760258621496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159251) (lf 10603749406) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610987) (lf 900812292504485928) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1153025967338799112) (lf 8120901717) (lf 8120901717)) (lf 16443654372)) (node (node (lf 1466531) (lf 113262785413198) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119008) (lf 139650191573046) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 140751447654412) (lf 942187) (lf 942187)) (lf 1157564758318907584))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 3020251149) (lf 113262180548632) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 1080987068354396256) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 8707691955289546227748) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167489029) (lf 3441009) (lf 5167489029) (lf 5167489029)) (node (lf 1499191) (lf 1008908581716361246) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 1098953083653816328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718443) (lf 8707908141265799938108) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080595987) (lf 13087637548) (lf 2080595987) (lf 2080595987)) (node (lf 105565801365676) (lf 139649520484396) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007691) (lf 140747017928716) (lf 1007691) (lf 1007691)) (lf 16577781943)) (node (node (lf 10846928731713944436742) (lf 1080973874818842696) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 12885884992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1153025967741452302) (lf 1597603) (lf 1597603)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 109959216431128) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756332400842) (lf 9371873836529263165504) (lf 129756332400842) (lf 129756332400842)) (node (lf 16846250155) (lf 8707691956389057855526) (lf 16846250155) (lf 16846250155))) (node (node (lf 663567) (lf 3375485) (lf 663567) (lf 663567)) (node (lf 135802505322675) (lf 9371900839435329765406) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 1062937482117349384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 9003056057440805912656) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103364831690900) (lf 12885450816) (lf 103364831690900) (lf 103364831690900)) (node (lf 17114341567) (lf 7527172396562072010796) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 17181179916) (lf 6241820749) (lf 6241820749)) (lf 16846250171)) (node (node (lf 31338833174565) (lf 774706000279355416) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 123159127523406) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 1062942981286101034) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 16040583339) (lf 92369580261406) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 1008922872817385556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 8560136028093227171896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 286744) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 7600878305864728363048) (lf 66524279021593) (lf 66524279021593)) (node (lf 974871) (lf 7674611221371986198536) (lf 974871) (lf 974871)) (lf 7986896947)) (node (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592313) (lf 8855392013067104190508) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457315920) (lf 936849882931986444) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358953199)) (node (node (lf 7046766601) (lf 918826688060915736) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527523827993837576) (lf 918836590779400246) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 1062953976402378814) (lf 16577798375) (lf 16577798375)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 10994736873683535806474) (lf 14227767320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302231115) (lf 1144024268998164552) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 8560036937906308562980) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 1378131176212152338) (lf 116558836432926) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 7583965257) (lf 950373883335802942) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573198) (lf 1153055657374416952) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 819742003734659206) (lf 864777994370547742) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150620029098) (lf 9371900844932887904296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 8781587002582412951560) (lf 6510288921) (lf 6510288921)) (lf 2023543)) (node (node (lf 88255274378863047984037892) (lf 13087752312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 13825949774) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 140753461166092) (lf 1990885) (lf 1990885)) (lf 3219847))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 12483231768) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 139650460008568) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8781496945983028166692) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 3391859) (lf 2080497671) (lf 2080497671)) (node (lf 34638307680295) (lf 7379562407478526738462) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670280) (lf 7674485120582419595272) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 1153051259596275772) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 8264961094718503436332) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 90170691190796) (lf 1827019) (lf 1827019)) (lf 13872496543863466164280)) (node (node (lf 12282306727) (lf 1080976073842098252) (lf 12282306727) (lf 12282306727)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1153052356020912142) (lf 7852597349) (lf 7852597349)) (lf 3260685))) (node (node (node (lf 882795696851320965) (lf 3490125) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 130304812884139) (lf 954876376337989656) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 7600977402648716738632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194667) (lf 8560226090190170095654) (lf 7584194667) (lf 7584194667))) (node (node (lf 663561) (lf 3506557) (lf 663561) (lf 663561)) (node (lf 9076626847213796245654) (lf 774711502937882664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 1153051260938453072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12617728148) (lf 13423370312) (lf 12617728148) (lf 12617728148)) (node (lf 140200551866551) (lf 8855337969871575646252) (lf 140200551866551) (lf 140200551866551)) (node (lf 778319) (lf 846766893925957644) (lf 778319) (lf 778319)) (lf 1711434936395595868)) (node (node (lf 2751782921) (lf 864777994168942616) (lf 2751782921) (lf 2751782921)) (node (lf 13490512007) (lf 123159530176596) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 936849888300892216) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 6715389548831227346974) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434573) (lf 950373879711924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 8560145035292481929272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1243039678052057092) (lf 12482535448) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105565532897448) (lf 927843789094633512) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023641) (lf 7231952413996934955016) (lf 2023641) (lf 2023641)) (lf 16443662515)) (node (node (lf 12953329823) (lf 1335416) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744829) (lf 1080958476622889004) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345375905) (lf 936852081955274764) (lf 141302345375905) (lf 141302345375905)) (lf 9445881521099734106334)) (node (node (lf 128104447402149) (lf 11543085080) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 102266796179510) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1098986071956291652) (lf 16040911047) (lf 16040911047)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3195197) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 17046683672) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 1144026468021420108) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 7010528450110397169700) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 139648580960286) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595533) (lf 140752455336016) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194347) (lf 7674728343549600366652) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 105564659515436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1153049057083326472) (lf 15101272277) (lf 15101272277)) (lf 8121147447)) (node (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1523832) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 140748226936846) (lf 1990887) (lf 1990887)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 4094009381) (lf 927847081589604376) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939107644646129676) (lf 9371846814931498893376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 1153025969217847332) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671480967) (lf 3408249) (lf 10671480967) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 9371810767442782191646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 679955) (lf 747685508200841224) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 1153035866567475262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 12214362166) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 900822191598796844) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 103364830920716) (lf 1728667) (lf 1728667)) (lf 13872496542763149099064)) (node (node (lf 127005875314855) (lf 1080980471888609364) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 139651399532616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 846766900637040676) (lf 7315693637) (lf 7315693637)) (lf 3490065))) (node (node (node (lf 4764803079) (lf 3457359) (lf 4764803079) (lf 4764803079)) (node (lf 129753983303844) (lf 1080980466318344216) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967755) (lf 9371900862525073948744) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 8707691958588081111082) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 109962437656616) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 8560027915313891016712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 9003074085033454960744) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960965571011592206) (lf 13825761358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 8265060173910305767468) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 846767993437601804) (lf 1827023) (lf 1827023)) (lf 14020074998952721350716)) (node (node (lf 57727112241161) (lf 954849988058529816) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 140749837697080) (lf 7449944167) (lf 7449944167)) (lf 3408159))) (node (node (node (lf 2751668233) (lf 3440993) (lf 2751668233) (lf 2751668233)) (node (lf 130853293572238) (lf 7600833264370896437278) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436465225) (lf 17181597708) (lf 5436465225) (lf 5436465225)) (node (lf 1067481769849749676) (lf 1153029269094957112) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 116561319460888) (lf 1237015) (lf 1237015)) (node (lf 12886417576) (lf 1144016571208810536) (lf 12886417576) (lf 12886417576)) (node (lf 1728663) (lf 9002839845076273135624) (lf 1728663) (lf 1728663)) (lf 9224480056519836713138)) (node (node (lf 123158188531870) (lf 17047249022) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557171361) (lf 105565330604086) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564843680) (lf 1098982770468175884) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9408965512754617893054)) (node (node (lf 128105521160357) (lf 927836086473162776) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 918834387595395126) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1071971071261786192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1144014369366392856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 113262180892750) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 6936804524210208047140) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 3211631) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 864793393640243230) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 765686706262343688) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 8560226102284798001212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252196339615170568) (lf 878307491728326696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115557187757) (lf 116559775957036) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007709) (lf 87970459795468) (lf 1007709) (lf 1007709)) (lf 17114783987)) (node (node (lf 8412490009117514285188) (lf 1144021520621748288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 113262583201856) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 7674674275065304383502) (lf 1925315) (lf 1925315)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 1144019866924613656) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871749) (lf 9371864829330008408128) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1153051257985663012) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 3506553) (lf 1006739465) (lf 1006739465)) (node (lf 101717107957911) (lf 9371864810638310735902) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 855771899257929736) (lf 1728659) (lf 1728659)) (node (lf 7584194665) (lf 1153052359644790852) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805797013) (lf 1523779) (lf 10805797013) (lf 10805797013)) (node (lf 12953575607) (lf 1008908582655885356) (lf 12953575607) (lf 12953575607)) (node (lf 1126021966727823514) (lf 127554087092236) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 17114816755)) (node (node (lf 127005875298439) (lf 123158389522528) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 936839992696242214) (lf 6778560549) (lf 6778560549)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 12819194023) (lf 1144037459110920216) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 8855446073854818779212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 8707718980185845383210) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 123156577386536) (lf 66524279136281) (lf 66524279136281)) (node (lf 729111) (lf 7674593206973476683784) (lf 729111) (lf 729111)) (node (lf 1153054011731804368) (lf 1153052362329145452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9371810785588751548574) (lf 8265069181109560524844) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12986944728738600517712) (lf 1062942977795899404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 31338833158153) (lf 1144001175226662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 139654083887216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140750106132540) (lf 7449927719) (lf 7449927719)) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 532525) (lf 774706005379743774) (lf 532525) (lf 532525)) (node (lf 53331750395977) (lf 134154579869812) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 9002947957855609290808) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2080563219) (lf 139651063988248) (lf 2080563219) (lf 2080563219)) (node (lf 103916399583387) (lf 8855301938875533361192) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 8560136001704948105224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8121131109)) (node (node (lf 417827) (lf 954870335600754742) (lf 417827) (lf 417827)) (node (lf 869299194305118368) (lf 116560447045686) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942181) (lf 140750642249740) (lf 942181) (lf 942181)) (lf 141303419248833)) (node (node (lf 1044936279962468516) (lf 94566053412888) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 954868686601748544) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 1099005863165591656) (lf 62129454227529) (lf 62129454227529)) (lf 3211569))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 90119) (lf 90119)) (node (lf 1342096881098178570) (lf 13422362648) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8560262142083443769480) (lf 1008916280176803912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 6789149506826970382372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 109962438189190) (lf 3342691) (lf 109962438189190) (lf 109962438189190)) (node (lf 925761) (lf 109961766567966) (lf 925761) (lf 925761)) (node (lf 7583965261) (lf 140751649865788) (lf 7583965261) (lf 7583965261)) (node (lf 69826438291535) (lf 9003074058645175894072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 9371846801737359360040) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241)) (lf 16443654356)) (node (node (lf 1351717) (lf 116561320296532) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901280) (lf 12886425664) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 106994141370981130044981282) (lf 140753058463756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303352131776))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 7315234859) (lf 116560715481112) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 123157785542752) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 7010609514903689986084) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5167751181) (lf 3457393) (lf 5167751181) (lf 5167751181)) (node (lf 34638441930803) (lf 1080966175754420254) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 140746615259144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040943823) (lf 1153049060572987452) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080595979) (lf 918841537910636588) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 837769597792206892) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 765693303332175884) (lf 614427) (lf 614427)) (lf 66528440295481)) (node (node (lf 10847144912192706764834) (lf 109964249989192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1153029266276384782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723149) (lf 1144024264971190296) (lf 59927477723149) (lf 59927477723149)) (node (lf 129756131049668) (lf 954868682172563520) (lf 129756131049668) (lf 129756131049668)) (node (lf 15772246187) (lf 8560136018197622521894) (lf 15772246187) (lf 15772246187))) (node (node (lf 106505) (lf 3391869) (lf 106505) (lf 106505)) (node (lf 7010591510958326464662) (lf 9371954882630858309662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1071944681372106760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1153049061915164752) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10738679956) (lf 13087801408) (lf 10738679956) (lf 10738679956)) (node (lf 140200686117023) (lf 7600959372857044434988) (lf 140200686117023) (lf 140200686117023)) (node (lf 761941) (lf 747687700647411724) (lf 761941) (lf 761941)) (lf 1144052310303654074)) (node (node (lf 22542605918217) (lf 10603446296) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 131955220676686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 140749435043890) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 16040419471) (lf 837761900271173662) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 9371954912317672259668) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 8707709980683172020280) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46730922074117) (lf 1335320) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511056563710617518104) (lf 819747499211669544) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 103367511432038938879508502) (lf 7674647250169005228040) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 111830139851395719213236274)) (node (node (lf 8191210140627843104910) (lf 16107462768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362575929) (lf 954857687056285740) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 1062950674377408524) (lf 141302345441489) (lf 141302345441489)) (lf 141304358953151)) (node (node (lf 57728185999369) (lf 927833887449874456) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 927843790034157622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1071961175657136190) (lf 15638257863) (lf 15638257863)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3178809) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 15033171992) (lf 12550774955) (lf 12550774955)) (node (lf 7181279307) (lf 927853685907243084) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 6567806592340562624548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 3309929) (lf 1812045835) (lf 1812045835)) (node (lf 1378164161762451490) (lf 123155906297886) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 7584096337) (lf 140750642372676) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541540430) (lf 7674701321951836094524) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13745439023113) (lf 878307491057238046) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 8855446054063609479208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 9002947931467330224136) (lf 8120901705) (lf 8120901705)) (lf 8121147507)) (node (node (lf 10773348921001831055364) (lf 900827140743299136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 14228602964) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 140753863868428) (lf 1876163) (lf 1876163)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 139650460008472) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 7527172407557188288576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 9002857874867945439268) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301854223) (lf 3506547) (lf 5301854223) (lf 5301854223)) (node (lf 30239992635415) (lf 7600923336363444011038) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 1152999579059339272) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 1153052359107919932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 1269899) (lf 1269899)) (node (lf 69823216672799) (lf 8855256905078282829868) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 91270202834956) (lf 2056415) (lf 2056415)) (lf 13872496543863466033208)) (node (node (lf 11342766215) (lf 112163273244748) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 123158724870216) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1153055654555844622) (lf 7047258181) (lf 7047258181)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 113257751363608) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 8265060189303468556360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 1153035864956862502) (lf 7315742797) (lf 7315742797))) (node (node (lf 1225023080049508360) (lf 3539325) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 6789140484234552836104) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347177) (lf 1153052360450097232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12617777300) (lf 13690830883) (lf 12617777300) (lf 12617777300)) (node (lf 12819325087) (lf 900814491527741484) (lf 12819325087) (lf 12819325087)) (node (lf 1040479) (lf 1062939679260966924) (lf 1040479) (lf 1040479)) (lf 1711434936395595836)) (node (node (lf 7046766631) (lf 900806791724777496) (lf 7046766631) (lf 7046766631)) (node (lf 15503843527) (lf 131955623329876) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1044936279357980728) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 16040583311) (lf 837764099294461982) (lf 16040583311) (lf 16040583311)) (node (lf 5436465229) (lf 936823495659749384) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218402152652) (lf 8781505964177399201848) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295408787) (lf 12482797592) (lf 14295408787) (lf 14295408787)) (node (lf 12886417590) (lf 1008908582387449896) (lf 12886417590) (lf 12886417590)) (node (lf 1777815) (lf 7674674271766769500168) (lf 1777815) (lf 1777815)) (lf 16846348531)) (node (node (lf 15100813471) (lf 983107) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389089) (lf 9372026947921477763116) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564909264) (lf 1062952873400696844) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 9445881521099733975230)) (node (node (lf 101716168335497) (lf 819749693805658136) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1144016572148334646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 140750643003460) (lf 16040911015) (lf 16040911015)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 102266795638808) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 954876383183142990) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 8707628904894762926116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 133603213631667) (lf 837769596852682782) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 140753326932051) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 8560172059089269456956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1153051256106614792) (lf 14564368585) (lf 14564368585)) (lf 8523800691)) (node (node (lf 125905424130181) (lf 1080971125838446656) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 17047175294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1153011674090078222) (lf 1892547) (lf 1892547)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 954868679756480536) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 7600977398250670227520) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 8560226089090658467876) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 7822320294045380313118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 765699906710355976) (lf 1745107) (lf 1745107)) (node (lf 7584211053) (lf 1153055657777070142) (lf 7584211053) (lf 7584211053))) (node (node (lf 12550660251) (lf 13087719478) (lf 12550660251) (lf 12550660251)) (node (lf 12953575611) (lf 918836590108311596) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 104464342564876) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 127004935774343) (lf 116561319755860) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 113263388508236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 855774099891798052) (lf 7315693605) (lf 7315693605)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 129754989961386) (lf 116556286296088) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967695) (lf 8855446071655795523656) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 7010609518202224869418) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 112161460944936) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 8707601867903835865096) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011731837160) (lf 1153051262549065832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777399830) (lf 13826023502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 8855355984270085161004) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 140748628738060) (lf 2089183) (lf 2089183)) (lf 1711431637323710524)) (node (node (lf 3825541157) (lf 1008893184392282136) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 15033368672) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 855787294031331388) (lf 7047274567) (lf 7047274567)) (lf 3440927))) (node (node (node (lf 4899151881) (lf 3473761) (lf 4899151881) (lf 4899151881)) (node (lf 130854635782286) (lf 7822194193255813709854) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192783) (lf 140751649488910) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 8560226100085774745656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080579607) (lf 123158389325848) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559987) (lf 7379562412976084877352) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 1153022668803866632) (lf 2023623) (lf 2023623)) (lf 2007157)) (node (node (lf 303139) (lf 107214867447862) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 109963377180726) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397715736690848) (lf 140750239547404) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 141304358904033)) (node (node (lf 128104447385737) (lf 954857684640038936) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 8855364996966898057270) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1098992669026058320) (lf 1908841) (lf 1908841)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3326271) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 105565599039512) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1008922877246570580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 7010591500505180471332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 900822190659272734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 828737101985054728) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 8707800054874742849596) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573028832560988168) (lf 11543085091) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559227) (lf 123156845821996) (lf 12953559227) (lf 12953559227)) (node (lf 761883) (lf 828740400519954444) (lf 761883) (lf 761883)) (lf 16577880247)) (node (node (lf 1026913085091496068) (lf 918844288233209928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926090784102505085681668) (lf 116561118134336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 7674692289463813898254) (lf 1925283) (lf 1925283)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 927851479636181016) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 7822347334334842257472) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 6936804525309719674918) (lf 16846282987) (lf 16846282987))) (node (node (lf 122893) (lf 3539321) (lf 122893) (lf 122893)) (node (lf 105015777091751) (lf 7822347315643144585246) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 882793497022201864) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1153055658179723332) (lf 7584194641) (lf 7584194641))) (node (node (lf 12684894363) (lf 1597626) (lf 12684894363) (lf 12684894363)) (node (lf 106115691372703) (lf 1080966176693944364) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 129753110380556) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 8486322021408760414342) (lf 131954482544752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 13691191372) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 140748629737510) (lf 15906709733) (lf 15906709733)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 11476983951) (lf 131949449314328) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 9371954907919625748556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 9003074050948594499626) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 107212987154456) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 131952670539816) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 8560036922513145774088) (lf 679959) (lf 679959)) (node (lf 1153054011597586640) (lf 1153055660864077932) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88521357582479) (lf 14228676692) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 927836089292013612) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 140748897206284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014)) (node (node (lf 57728185999397) (lf 11274616856) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 17046683768) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 882809991307231294) (lf 7986798631) (lf 7986798631)) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 3162467) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834157) (lf 9371720695450234617886) (lf 7583834157) (lf 7583834157)) (node (lf 62127843418185) (lf 17181179987) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 1153035866164822072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080563207) (lf 774708756708950046) (lf 2080563207) (lf 2080563207)) (node (lf 138001394393259) (lf 864783495485456424) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 8707709954294892953608) (lf 1777753) (lf 1777753)) (lf 8121131093)) (node (node (lf 1351843) (lf 109964250529864) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 1044949469739221004) (lf 876647) (lf 876647)) (lf 141304291786976)) (node (node (lf 1044928033423917192) (lf 1144008871808172056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 1080969476168351808) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 140753058922600) (lf 66527500738633) (lf 66527500738633)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p32505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c0d08b15008e0dec0a24fa584ce3d527aec5cb0ce11ef63de88b1102d200e0b08cc08357066c0f48cdd03560ab47ae8d028357200c0cd81f51a1207a466e85d902f23ba40e0817f051e3e24146857d0b0a1b8c65880091a1e011c0d585cf03421fac125878b1a16328c44986bd1f49200e0cd81c103d233740fa8d090bb2200c3c687ed1f4f05e40d381a9055a015c681826319593ba67d38ee919f608ec6514faf8bba3f3a7d4c1790556069c0d285dd00ae34341338cac9f071ae43054f578ce2344435886c50d9e343468487291ead3ba67d78ee919453df63678d109dd3087c7748cb1033607040bf822519ca18f40d08fa91efa087467382f902fa035468180bf195a099c12f8d0d19ba17741568f829dd305fc7744795887a14f20cdc17f0f2a087c0cd8fa70f293ebe685823f19451e567d78d0f1f7a33ec3a58d0b0b963ef467d8faf1a1e3f047e680170062328c688874b1a1633bc0bf8fd51fa6340c1b1819b04960c6c3ca8ce49fab3ef467d8faf1a1e3f340188ca30096341c0238cb11a221d2c68584c102fe066c1258ce502f61e547eb8d031faa339c06a80ed05261ee47ecc8c110013f5e1b1831a9fab3f046888cef06e20ae41764fd382fe1b843718ce705720a7a7e8c11f0f4b1e943e74fcf84ca34327e2c5370889067e0bf85c5033d3f067e08faf1a1e34447e78d090d9e31b47d78d0f1f9a011c658804b1a0e13047e78d091f82172c7e881cb1f8a33727e8c0470096135c56d4fcf83c61ca45704fcd9f823f2e2e58fc982fe067a7e3c26919593f162f486208f5b01a427e4795812205ec40988190f161e543f987ad041602a4315863508423434362866e9f870e3c1dd4fc19f7a33ec7d78d0f1f7f1d2c6854fbd9f5e343c7d88d070b723ef42e285cb1a12342c35e8ca3089210b458c824919ca3d6e317817b1eb53ef67d78d0f1f62341c2dc838902fe066c0cf8249049e00c40238ce51946342c658817b012218bc21684c104160e943f988c1105d3ebe7d78fbd0496083c6518d0b1f62341c224842d17153ef62e78fbb82fe066a7d7c5cf02fe066c6728fbb1a1618bc2e78faf02f63ec46518d07041b024421685b504193eee651824f19f633940bd8f871f760d7c1b3836315a233bc681834905d93eee651824f19f605ec1418f869f7303747b54fb79a1a3ed61378cac913333940e081e903ea337468485d9034e3e34105479d8f3a22627d9c8c10fd53d6e048842d041b3d6c1064fb182fe012c2e8819e9f5f342c35886bd1de234242f186209f5b224c32f47ef8f221fba7d5cfa30c5e1fe4443c5870f3a221a7d4c21f02fe00540d08fa79946172c11f8d0a9f4b197c210842d1e5e341a7b0cf6119c93e8e31782089f4319bc7cfc6390c7614f27cec2891f371fac46087fa9f33169c01781bd0b4e00bc3928f9782160b3a7becca3002a05fc11d823f19f6342c17d8f7c9f2b05fc2e786ed0342005c14f4f938dda1c127c8cca31f1f024411282069f1b1fb47c5c8c30fe93e2606a828c9f0f0244117831b040e3dec4094f8582fe06827c1c28d10061e343f681a68f533dec3d44f5982fe3d627c0c38f009617441db4f7f871e012c2e883b89efb18f410e47c182f2069a3ccc7990f813dee46087f29ef3342c2e581a09eef1fb44618802852300241484f7589de0b3a7b9c41908893dc6794814c8f5f21bc3d74f6f8a2e134a7b6c7ab106722c44194f6b8dda0a820ccc17f03313da60bf804b0ba206727b3c8b10fc53d962db803b03213d8e323809f04393d8617d8cfa9ebf1e4444185869ebb098c7aa4f5b8cbe1fcc46088929eb30bdc14d829d002e16340d04f578baa182a7aacca3017e32b233bc5150ae119ce339858b0ced3d4e0bd805703513d4646987d29e97170c30f4c538dda1c22626cf4b189a31442378c52989b121c23d8c4c9e9f39fc75183611d693d360c2812d02620a827a5c48d090211d462d4f49942601dc5d94b4f80a617640d44acd959a18145a74f47840607ec2e2861e9e8b04bc7a1c09f0a793d0645b88b9104d1e8e2a9856b0ad21db429b845c8f4322ec45e87a10f46210c3e683e709c6047279fc8a9108518a636a86278c5216243134f3d8aa612dc28a84fc9e77073c0e18cd49e73007c0098f3781e6051a79ac5530926105422f41638256058a799c5551e310fd61fa83ed09f93a0636086bf1d013cc679586ae88131d143a185a6826b04d40174403881213ac2014f2f871e13342e683ba9e5b05fc2e881a09e57190431f853c9e5304b4097802e9e4f21cc792c8c910b53c8e46488729e431074232420182fe06041004f1f8aaa0f2420a849108bd3c7610782769e37154c24b8f198792118a78bc3c90aa6125c22f4f158e821dc2789c553093a15ba788c41508813c3e2ab87230e821dd413383109e1b1d0437982a09e17154428980f705c6056c08f8f098fa6234c3e24f078ebe0c363ed887b11b50bf617e809d04390c2e186853b061504ce081813302d53c160ca861b03f93c0e2e0861e9e0304dc0b24eff92e225b42d34efd8a260b743974efb86523bca77cc54b0a0214fc2b04ef78256059277aca13174a0b545c14ef38202055a778cd0d0d6e342a777c54b091e14342b24eed8a82152c242855d8a1a1572775c59f0b163ba602381a09dcf05ec1044ee581ba0a7a771c1770319) (ReplayFast.packedGroup 6 0x3d4c0278cad02c2025c68686b90d16112c05d409799ba066c02c81f51a1217640e081ab19ca05ec77482f71946024410587f50f1a1fb47a98cad034233ec0458363012d022e0d08cfb0336070477481ab19ca337402c81f51a12176417b85810f161fec14486b91a1a328c05f82a9011506867748059052206842c18b148523066c0e08ee90356339466e805903ea34242ec82f70b021e2c4498889049e342c65186bd0b563d6c306865f1a0e0f542108f8083430a4402c81a105723d620d0c05903563ba417b8ce502f6066c68182730bbe068444c45df86562c9434f85d3850e2c8217bc1ab19ca18ac31786351a1634342e582f71a2216e636286708b070ddc68842f78356339431a8d0d0c5e342c66e819b00b207d468485d90382093c67d8ca30552340c1378cad1f9e3d4a154c1ab19ca05ec1b18f86852333740cd805903ea34242ec81ab19ca05ec0e08ce705221fd43c687ed034e3d4c1568cad1a060aa46738cdd033607040d58ce502f601640fa8d090bb20a443fa878d0fda069c1568d031ea632b40d4804f113a002c1378d0d0d721a2c225880301750a4666e819b00b207d468485d90356339477481c105210aa61378fbc852305ec10482070b0a001c00681a91eee0a4a02cc1ab19ba33940bd819b038233bc02c829119ce0aa47e781a68523066c0e08cef19ba0a4468182ab035633940bd80591f9a069a148c29119de3ba417b8789162916060bd87eb0fe606a42bec00704150bde1af836719f60bdc192429180b233bc0d58cdd19ca05ec774819b03820a4468686350afa069c0d48f53054a001c656820b0fe61fd43c5878d0ff622742c0835f06ce33ec660824f05ee0584778835d0eb21a222c0c1ab19ca066c0bd8ee903820a24778824f19f63e1c651457d83563394686863502f63ba43f6878d0fea0ac60d0820a855f0d9c144405999de337402c82ab1a061774686829184de3d5202cc1ab19ca01640d0c0911945025e1378d0280b3066c66e85dd1a1a15fc0d58ce502f63ba40e0820b0fea1e343f681a500ae32b41378d0319ba06ac672817b03360704774857f04161fd43c687ed034a016402b804f0fe61e2c40787fb012e339c0d081930bba34342ef85e10ba6080c2e285f719de002c0bf8c6f18d60d9414482e905ce144c66084e710c6219c3d3879f1146214c2298d110d86192c12b8faf06f200bc5ce8b7505321a9c2d341a199ba177468685d30b0615fc2bc819b0406171467781ab19ca05ec77481c1055e00c4025804719463d546838cb1012209bc04b820b1a06339c3f983650f161fec41782890d623d1c1ea83a3097e13046298d0e81173ed4681400b8562022c1488ce70016009400a81ab19ba33940bd819b038205fc0fa8d09034217642c681a7054a0a7a158c00b002a0abe0cd817f040617140d0408b8016022c00a81ab19ca05ec774817f055d0a46005808b002a06ac672817b1dd205fc14882af8fda1e343fa820b0c5e3de2148c08b012e002c00a81ab19ba33940bd8ee9033607040bf81a703523d4c1568009195a340c1378d0d0c6a082c3fb8791100a0a4c37181a10b9e343a04bc1ab19ba33940bd8ee9033607042bf85810bb2082c68487f50fee07d43c6879119de1fb44028290801706ac66e8ce502f6066c0e0800b19ce025c3fa87f70f1a1e443f68805055e16042ec8d0903ea33bc148c2a905220692157c1ab0016339c04b87f70f2220143fa878d0fda1fcc3c5888919ba33940bd819b038231bc63581a703523d4c15482ad05620abc004805b195a33bc68181f504de342468686b9052615f4371860d0c16143c273872f10c6234c4594097835633940bd8f90801706ac7d582571f823eac0cd8195011600940d58cdd19ca05ec77481c102fe31b46388fcf034e06a47a982a5001632b414d829f012e1d0c188859b0dc21bb4103826f1a1e1fdc68687910c6a220c2c385ad0b72342468387951f0218743374fcf835633940bd8fcd8fda1e343fa8f909f833eac67d808b03563374672817b1dd2066c0e0857f0ba617742ec820b1a1a34243f987f503ea1e2c3c68cef0ff6206c1b382890d623f046858637194602fc65680b304de1abc681875905560cca7e0c1ab1f56192c12b4fab8336022c01281ab19ba33940bd8ee9038231bc635824f1a1618bc10587f30fea1e2c3c6880f0fda3eac1528899034e069467785dd0bc2177c02b80591a1a32b4059826f1a060d9417482e70a26344466084e706f2219c5ce879f10a6114a7d5c24f1a16066c0d58cdd19ca3ba40e0817f05360a7c18e82f70dc21bb46818d0f0b663eac2ec8d0903ea33bc1b282ab16e93eae0bd81a900163eaa7dec6351a193e9666083791a211e267de8cc084931e2400841ab84923f042e28f5504ce098c68181ab0d623bc431e86708357066c7e081ed19ba06ac6778ee903820d947d24fc1849206ac6778ee903363424101825d035a340c58882a719ce3e54687872916453ef61b98d109f5f328c685838f1a0e11242168952849306ac677824919f60d9c1258ee9033607047aa826704be098c7788cdd1a063e961448f9b1f510c1e7d480571a063ebc0d441ab83363e947aa81f51a12343435c82631a0606ac125820f0db22e4a0d5c19b03ea34247d28d0d0d7206ac6738ee902fe2c4c59082fb060e1b6436e8cfb0b96)) (q (ReplayFast.packedGroup 6 0x5dc2c28208800b002c6698177051a00142d485c3032200fc6834005851a036465880d10009082610481f1849a3392002c00f19ce002c669817703e20a4c00281910b7a16ec68383071a1d07c60078ce70dc21b8c3828d0e81a30344681826b19f60d8c154880481b30a340048cdd01b233bc0f885e90016334c0bb8f651a163df4310428d81a2340c1358cfb06c60bda06cc0d11a0609ac67d83630bee003c673800b19a605dc15381d7053a1f7c3f088c111862004408828f1f120a3417382e90dca1b8c06c85130e560464158c8bd055b21ec3e6426b81a2340c0078ce70016334c0bb826b19de0a9c0eb829d0fbe23044008f89056109ae0048cdd1a220ddc13540098016334c0e1800f19ce034468182ad02ee0a743ef88c10fd620040d2800905190c1e2e684cd0e1509ae0f882f484d316fc31041ab843e19c20d3c177045a3e8a0d0c5950e09063e2cd8704831705dc0c740d181a207040058cd303ae070c6778cdd057e34441b882ec81a3002c669817701a2337412e826b04d233946868cad044215e43fb88b10fc60a72068c0d1034233940058cd3053a062c3ef8cad118209bc0d540d18342339400580d119a506860078ce70016334c1328d0d0bba3e9c3f588c10fbe0c0414e400f8016334c0bb800f19de075c1dd87a30fbe23043f5878b19ba069c68181a119ca098c1838cac8343069c681878b19ba0eec3d187df1182003c677800b19a6075c0d0818b1f6d069e3c58cdd07761e8c3ef88c10fe61fac0078cef0016334c0eb817705563ea40d381a519ca15fc2be478b87761e8c3ef88c10fe6002c6698177194602fc656826d04be343467286350f151e8e0078cef0016334c0eb829c8f170244105457b830a3ee22bcc6350f15062e02b81770af606a42bc857f03161e243c5457b82ee1fac3f688c111861f7c3fa818b0af61e2a3cfc06509f91e4627584ed0f451e3644f88188f17025410547899ef61f7a353c1850dda0a7a315c1850de60a7a2efc86f106d160e7d987de8b0305dc0c843f58b8e1c12158ccb102863302068c22b194500ee1e6802e801f002c669800f038633740e082bb05e1003e0c2800b19a605dc06882bb07ea339411085810b0606fc0f882b11a1200ec370800f0016334c0bb818a8077002c6698221030a05dc77285df1962343401d826d031a32b43ef809511821fcc10345838016334c2ca85ef0bd2343468485b10bbd16060338583195a1bb42c08d0e8bbf06140058cd302ee088431a82090fee22c43f1818d00763b9465845838576061400f829e8b03002c66985bb02ee088404a82070fee22c43f1818a801f1f7c46087f310fe003c686826d195a0254127400f8c6a175400743f581a2093612f8f5481a3002c669817701a223043ef83bb056209340c642b18016334c2dd8d0f0dda0ac21ddc00b19a60c0611b8ca2856316a4382429d8016334c0bb81890016334c126c037194503860bb85bb0315034666e80e101a106ae68681a18bba18d42c040e18fe61fac0058cd302ee0a940d081a50afe177400380571a1a32b40d5820b01c106ae0058cd3044203861338ce481a333740c2800b19a6034414d829f0b1a166c3768d0f0bbe002c66985bb0fe605dc0d58ce506020bec6818cfb06c6062c3f088c30ffa0a2407086b11a16083c33841ab8fe61fac10482070afe001c0d440e18016334c0bb8fa319ca0bec3a58cfa81a31fcc0c2800b19a605dc0128017005a034407080df01ba32c401d81ab0b060a742c6859b0de61bc43768d0f0b76063c3f187e51162227c44a87bf0c560ac410e86a719f6093468580ed0016334c2dd8c6d18e212fc2608d0707720eec1fa84211a121af432f46a79f7e002c669803b18da31c407684bf0982341c3ca83ba8563002c66981770fe60ac4672462b8016334c10f8221043a33922c1c00b19a6160c2efc23504423d822c1c00b19a632c401d81770412339418082fb1a0633ec1b182f7031106ae0058cd301ba32c401d87f30fd633740bb857b0afe06a40038057195a06ac1278ce506020bec6818cfb046a0d8c0c782f78fc60aa64588291902e0c6a127c177052106ae06e8cb1004a061414e858d0356342c0058cd3007605dc2bd818f0fc622c43d587e111861ff4315824f19ca0a461108206849f002c669803b04c60874681821f049a328c67d836301520a2421086b10cdd06ae317862d19ca099c68641a18016334c0bb82a5057633740e181a68337145c27e405980923cba005c19b03823ba40d58ce502f6002c0f481ed19de342402c8cfb06ce3e443f9878b0ff60a2435c81a080b3066c02c800b03da34240f48cef035633940bd8ee90382093c6858ca30c5e1af4048820b0fe61e2c3fd828906ca02fc7e38d0280b3002c0d58ce500b218d40d0cd0d04da3d5202cc19b001607a467781a11a060d9402c8cfb1dd23e9458a41a1801609a47aa400f8416003c2c341399162223204bc6370ce1022e09d8139005d01660cd800b03d233bc1b3831703563ba458a805916260cdc18540598336002c0f48cef06ce07b468481ab19ca05ec77481c1041206b43f98f950f16343c3fd88890b5a0a2435c86bd1a1a342c2e586371ead002e0d08cfb011633041b18d030336070477481ab19ca337402c81f51a12176417b800b02f6328c048820b0fea1e343f6889d0352) (ReplayFast.packedGroup 6 0x6720dfc181037d15d62a985748ae7154c2b945718aa615c22b7c5530add135e25b84d689a312dc26844d5896e135220fc393083d0ed61c783b4876f0e3c1db445f8aaa117a2bbc5530aed0f4e1c883d2843b060c10e44618aaa118222ec55508b9118e2aa846288cb155423247758aae1dd23b6c5570ed91dc62ab87708543061415042a3830a0a8a14fc185053d0a6e0c2829a9dcb061477241698ab205a277bc5591ded05962ac816482cf15640b3476f8aae1dba3b9c5570ee5213628c884c9faf0d2c7eb433f82da0cfa629c71d18a53d8e0c18f629e27146478941338ab204ca811c10906aa05ae2ac816a8113155c1938088a043120c32a8ecca03f0554293844ea03b195480dc40d085d406600f80f28abb14342a5811f19ca157280bc50d1fa23be280ac41508893f467e8887ca0273e9c39750058a861ce43889004a01b03ec15b43e58c0e0f92774c555079213f243cc06f072a1002426c553093a15c2421c8cd0f9b21ec42647c990c22332372c5531dd1188e2e2862285d3155c3a082e8899f152c372887910ea21ec45c88bd0f923fc21f2c4b700f6144c172900d09ca138408f87cb0f9a22a443d8843117a0f9439a83950dee133a808c8a909c2210c1f34ff18a260b9403d86071fe115862a58560a00b142c802500f85921d42806c4b70a260b94303900b0e66138c45d88bd115221ec42187cd07ca045c1ca80e309a1402e28982e500f6181c804c11f05621cca803c493088140164638750a00722d439550018aa203dc0ab4fef88e23fba7ffccdd023d3ff607184d2908322e44204ffb99ca045a423c7c91172209c1b4482d8cf209ca3e7c7cf07c620b44234ff19fe2047a78cc6a11e313fe62348b5491a31ccc45988d30a9e23443af4ff38aae1a7c7f948038aae200a7fbc24f0e652236361844d0c96223216dc2db1feb1c5439940098ab20d640044ff386b61dc278cc55901723c62262c4b109893fc62728732969b180c3038b4c9fdf0efc1f34797802221bc3cb4d038aa2340a7f6c0f702353fae03a811e9de715441978ef29f7b155c7de4c71879231c27f4cf3f0f95218643d88608f6f20b43db484f91a6213a090c5e30d5d045e09084dd022d3f9e66e8826913312dc44c40d9896e03627f2c6070a1e01e41df847507cd3f8e1958368914f22a44534fe19bd60d8c6ee424d8aa20932463c72f05930b244634fdf8bd22092787c34d026e3c3c7eb4f078a9e3c1a7e3c5131f8d3f767db872e8dc3153c3704fdb80ee038c08c4fd78ab2042409b816a9fab18041f3400d8e46155c0064fd3882a14f2006c34d001a1d047e687749f9f0bd41674fcd8d3e1e1a3f5c54b0a861ce43f5485b8a8e216a7e3c11b05621cba164c8c911690b1e16384fb0591216e39c87110962141437f885a9f8303dc1804f099e121caa783cf0702ad3efe25886ff098d1e8e2ac87a29f7b0d34006485b898e216c43088c910f622d446a88cd0e561d747dcc6b30e993ede79288b49f6b1c442bc42a98a96142c2a182a89edf12dc7b74faf868a0df27d5c4b1072e130a404c8d310113ea645a872e8d4b1a947d24fa78fca22ca431c8d310c6139a7d2c71d0e42169a7cac5290fb53e462a984a30a3215ba415c82d10553df646c8855915221527bcc077023d0c362a8832f06191fae3af87eb0ac13c062ac83531e013d962878f618c021cca797c55302de3cba3d3c4090f4d3d6e19a8f59863e0df219fc12b067d3d5e25d853c8f4f0d241878311052e1e9a7aac48b00ee00127a9cf2902953cbe08483551ded3c8e058802e9e1313841f34ef18e721f6a774c4a10add343627181189a1701dc08c4d078ab2341a186c739061a3bca684c5090916157a683c3391e01340e37280f710fa055c3eec82d0fb933be159880b9172202a673c11b19cb21d466ec8b90f91334e32a8ede861b0c343ed482981e202c405a80ef005d093612681569047232446387528fa7208c41488d310f61f4c43c81570a3e158233bc32b0cee1f8a658c559069e3c02638c69d08b931be2ab834702ca14ec3b74c6d8aae0d1c77b47f58fea1f4a635c73f0e7a169a629c4bb0e7a1bd2451c5570e820d4c3ba44d3896e134a44cc3a7099d22561b38dca911b102c223488381c6046a42ec4b7099d20fe43d8878906f3c2408d48198aae0d6c044c69f0ee5021e04380130111204635286ab0b4d201603b83e290071a7c3b648018d221a5c2d347f591a621c219fc559067e04240b243018a0e12c418043bb8776216a3f9c7391df21f6c3f5c8710fcb234c46847e38a9e1c6c195875e8fb7153c38d832f0ebd1e9e10d85a68f470d2c0848f008f1706ec16846e58a1a1582370c75f0cef2344469882306d117ce1e484068be30a743a845e99192231a2c2c85b119220fa2bec8b910b915e62a7873904121d7c46383bb91922352180c4c702360bde42d88c90f8d0ba61a8876e85531d442b0829d9e46231a146c6f70ea109ae43d87da849f21e443d88bc849b0da43e988d31045082639c875083e3154c33b418d807e06320c8c51709a103661d384d081a30b8c289811e801f17cc2f884fc801b1d04004c7230edd00160058cd30602003c673800b19a605dc0048cdd000a34240ed829d0fbe23043f9880101a20a4c006824f03e103460058cd3000a34240ed829d0fbe23043f9800919ba))) (q (q (ReplayFast.packedGroup 6 0xf5432984c3098e055401e80e5015602bc3c68b1b1e3e2c62897c61b07520ffa896c0151ee144ae3a0830e8f1b20842f4878ca25301d489182e5117a0ab408f51278e721c443a6872b0d661d72892cef910ea21a439784e5202d448e17286030e69436e05790db08a1194e2948652a2430554091814c8f1b19543ab874d0a5214940aa843306360234056878ca23f05b453e511d82da29b288dc16d14fd446610d8310a22f02bc0675115815e0552889c34118d61dba329c5e91e4a151c26184c70ea21d3401e831b0caa194c40b88330741444620b8442a21f0cf41bf49f993f227dc2868b6293f3141c28089f8a21b195458c46a990721fa2351c6a90d46169a1e9c3d309f9442e05790649097130c4258436a2131f3446d51079f6e1caa69cc3971a7120ee41d88bca20b0e5422350e3a1c6055279ac3d1016e3cd2881c419088d44063758704a1ff1d043ba50fd8792117287dc525086542c62a184830abe21cc41085e90caa42c421750f98a721112828d051098d43de1dc85c9088943d60b590f3816202d401750f1877e4292788c4951e213eb62c38faca1df0d343ba50ed835e01b23fac7f50abd43ae14b86f4a1d31c6c8225061908221a483050e78ba23f0a872c85510ed438e271844ea1c31ab422e50df8d064376229845109c6436e2938154a1b31ce4341875d09c2114a86bc06103f943561ca86f710b9434e27b8464a0e701dc83950d186b20592867c3a7118143367ee84c6a197038c83a50c98de63b92863c7c90e9943162268f7d0eb9430e07b80af0232430666e9078919f1e9446750bf894614642b850bd825642ee084835502c942de1df80af216e41e2817d02f098d42e6356902ca16f21041f350b590820f8a686c3e907ce130468650b3886642c6292874c8f1b1e343c94fff9ffe41e283ac5110dee135c1ca83e920ea0f8a857c4e3023d42b60da87250be942ae0228082a153017404150998e721c4484c50a781ee429605788aca1470d6c850c7410edd427e42a87d8a13b1ce43ae509b89ca1cba84cc6830eb9425e292875ca12b14a43af50938f8a42467a887e51f2b3e54779508f8a2a15ba846c5a708361a4c22e508b90aa1142844c739210f1c443ae50858fb63e9c77e47d18962101c20183bd072a1f4479284c2a10741a41588ff4a10304dc0b5507f8082020a83ec7a511b941ee2ca87028b0b0fa42c284c2a0f31f5c42988aca0ef41a41588efca0b30cbc82c87daa0eb138c394811ea0e7143430083e907ce138c270811909821caa838c7110ebd41be37b8ffc88b73cac22d841e9feb0b747fa506d872e4152835c419088541a607d82dd023d419e38887eaa0cb0efc227506390ca222a830c6ff20bf1804784505d8dfe1c1c768505b8b8e19c2457c10b115d416646d826b02b5415e39c874ca0ab14fc37f8ef91e4f3c9c261505390e23d440aa50519e4a21cc2b0484b9096217a827c4550a7941362628f2510e6157a825c5c103423c0a7eac3bf1fa94126081802ea08f1c44822c7390ebd410e3918f96a08313bc0b1503f80de046281ec5cd076d40ee7db84c29f53105422e470b877e114a383c70b0b1a1c1a180c5070dfe151c26383011e4a13947d45039881a113a81bc527089d40d629f86ff0abe3c9c26347978f2e219a819c67b078e219a818c5c3076d40be17b8118a05b06b413c4f9783663e5a7c3cf870e5540ae37b84d6a03f06b41014fe384921ee27d1c6ff1df93e3e7c7811e9e5b012c7964f8f99ba34227c4c24f0ac93e1e27083e09e77180439a4d0990ea1592638cf5110e215925a7c84110d218041f084e10e65234e02483b6919306b416348c3887614f2460c3c907fd22e6020804509a122de03184fc9163192c3a648af820a00ba446c54d111922b62a6901e8fa7152c3e947a18a221e82454c17b1f0d228616b8fe2913f1264638489b8a9634220c6c5bd031922460e68f3a910b05f47c4488183aa2d3a43fc17b1f1d21ee0bd8fa282b315440ac41a582f206922b2c54b0ac90a3e0be828e852705f414941a982f206a2105c17b0415081e0bd820687430e241d043a387120e8a1cfc389073d0e961c483a4889f153422744c78962131a261c4b10985158e2a585628ebf153c3af415d8aa205720aac55102a9056e2a8815a8ebb153c3ae44538a9a114a226c54d089911462a68450831305dc0c4483b90f620ea3dac87b0f69211643d88448f1f22c43c7486591862192418c8c31061205646188148f77230c3dd47e191861f82425c8a910951ece45487b289cf22e42734869917222da424c8c910d120f6464883c90432324424452b91a614aa3cdc8210f3521be41088a090db20844484839904220e21e3c86f078d1efe44f87be8b0f23042c3424991820922435c8c111351b9e45786e690d322b4373458790fe161a433c8850b0d219644085868a5721ac295483d90da14aa273c86709cd20ee43484e68fa3219427343c790760f1a3cdc83d078d04a63e8812880231e6c00847938f2600423c7c78f002140a62e08704a04f04040abc55102ad4096286855f8a96157a44cc51711313bf638a8efc9df7154477d4f1989323c62636c16d18d9064625b819082c715640b14f6b830a3daa78ac5571e293c862aa8f209e1b061478643b3871e0eca1dcc38f07711bd625d86f485fb060c17e419d82fe) (ReplayFast.packedGroup 6 0x1a7430e86dca40304dc0b351ff89de13e42024e15847238528fed1551df947ee133816aa3f31c6c3f550518a7e4142081c1031ded47de0958148a3eb083c12b51f388ae12aa8f8c46b23df103422851ed8dee3f1a8f5c17322f547a6107830aa3cf04040aa8a03015e3c543568a0aa3cb14dc3b851e381f603dc540519581f64652824c107209147863398edea3bf14142878a40a3bb0cdc1c14c6f8ef615cc27684ef18dd476e41d8732a3b30d1c3b751d799ba41a27eec6ff1fb9475634f86d6a3a719cc18e918e8aef14642518576a3a3144c03b9068a39f02e40b3518380de10028bdc0e122f6460c38391cd06ee053a8e6c6ff1c093f767ee84c2a38f0bdc26151c38ef638128cdc12d083e14f28c1c0e110962e3a8bdc0e110962e527e0c53b028d212e098831f029118fe2a283971095038607081730c7d03868e182eb01c22a0417580e116fa038c1698b7f140245ec7e040e1a38e03840718b8f0e2a0b4c8c350c38e0e381241bc101106e409a31fd183068a18fa3aac3bf218518fe8c1877b0ae613b43b787370ee618fc8e684ff2386471c8da80e101c61ab434f8383062e0c8c10e827103de2c4c8cd85470dfe131c2be88cb0eaa195c5c9519b951a466c5e151cda3061dec2b984ed0aea470c80c91b5068a1dcc22b80baa38705b409591c3238e038c17582d3239a2c748e78b10a39b0bac0709183238e05b4095834702ce31b427d810301e6011c8e191b52396038c16991bd06ee47343b951cf8e2a461a8e6cb730e2a461c34f8281179d472e10e826723931cfc3ba51c781c22e528e2c65d0ea5470e191814aa30703845ca80e305d60b4c8c182d301c61c448c380e1171d470637f8bcca37f2dcc5cb832f150546f68de8221046e08d46ad51bda37a352411d8e12a37b08941118d4ca033004c80c51bb808e46e62e78f84a36f04ac0a551b5802a00940794fc18a7e3f02775ceeb0439468628591a0a36703dc41b9000a36301247e151af80ee1572861c0772185468e28e8560a34314142898a52a0fb179c2f284fc98cb03cc096814a823b41f408e4a5794ae1434632519f8922110a849c17b04420632070c0e123593ade07d8ce799ce3bb271ac0fb02350386849919f063e038c17582d306be07041b7837b02da1c1c8d08d771d263adc11d831b102e3d9c0708e3503e6031c68251a1a3422a345e9832f16f9468628283010a8e468c8d05093a33e038c17582d3235a05b484951ad863e46ae098814aa127284c5c18bdf17a22a4c08085072126046a8d4c711230d1f263e48208a34f1ce4809d0130ebd4696397824f0abd468e38887151439468637f90cca33f0c7c09882eb06761d048ba8ee50de21dbc1bd814aa33b144c4348cdd0e66139408d519b815e32a28ccc74122ea1dbc3788ee4a32f0c7c1c1519581ee2a6a04ac095040d464e24d8574a323147c28e8f06a31f0cdc8c6c20f0621462e1078312a3130ddc2b951878a0a1bfc2a390cca30b03ec7e3518397a6141437f8547219a460638a8b84a2ff12842ba517d8a3215ca8bdc6ff170533be38d8cef11ad3e2e7c587fca2f31d4418b8148995334740638ca8a2ef0f2424c84068fa70ca408087d306d145d6098912aa2e70eb40788190a2e3118c275856e93f327e41ff516f8f3a197a8b6c075159545ae37f872ea2d317a43ea5167802a020a8b2c2d306fd458e1df90c2a067153c3f288630eba1a0c33f9032a2c30264017515980fa00ba88fc33506fd447605c8464a237161c4174f5d8c7a3d72329cb1502e6194a80bc49b0d421b727f5c72313e12dae39c908496cf1a7c3b84b638c3a080a5a4c2e51fd52cf68488870967712542304b359dca05324fcc0451f851cc61c9853c8ca727e4329873113da2c7c58a816d0a962cec53b911f223612c429f86ff20aa1c4477c887110e621d479285e910d2131c397811116692cee58e853f096203dc2a58ef910e221cc43a85e910d22c8c37f9055166b2c94388820910c61cbc395831b05ca16bc2eb83d714f3183409c88168e632c543298731162a1c8c1a08a7916412cb6175837e94f31de44f8c69f0ee51cc639889fb0ef245744f8473182da1cc453c8a77223e455c88e473193f2154407b8b3b166a2d8c5968b4b16d612c42a382dd0e2a01dc37f811f0f8a1f1c15688631e4a22f426183d70e612cd659d80f713f22cd45b38b491656150c59e4b35a2b2457c59a4b3d891601dc16e855c966b2cd48b04b3b93f22cec5b4915f16792cee80b8b6522be2cea80bd15922be405a44fc415113d405e3bc80f722c2119c23c90171596187436e869d1671405e03a901705ca0b645985161a29a21d44348b411f462c428afc77922bb0cec8adc69f1e2945665978b6d22af3e8c8aac24f1df1454e38d9151865e1faa8a7c33706fd453629f855ea2971a7422e4b35966a122c59e50738d3a1dca329cb1502e62c7c4f68653163a3bbc43a8cdd108221a458b90731645452637f9076a28f0c6c3a95145868a1ab43b9514389f605aa839c48f20e5450603b8601210544fe635876ca27b235c7ca513b8e221cba89cc1ad03f944de098814ca26b038c0a6461b8c2a186c2d351338f360042898c1af03f5194e3298b1c9e3f01d4172855c8ca727e44f68b1f162a3be4247887110e63d440b68a6b0ca61bfc591465381ee3c9448f89230a8e)) (q (ReplayFast.packedGroup 6 0x213c77990f117be25564aa8bc8a19306140c1830b127514863ec88550fae1544290501d8a26180403b811f1fd20fa2290c0af077e139c290844e92ab1ab478a48358a26046a3d0c0110a2a0bac16985730ef61df43d0895514222f6c5ee80fb0a261ce48648a911de220d4842495585a60bac00885150ae61dec3be87a112aa2f7c50a901d10962e5a80ec0e30a2603ec28a81f108ce046c8a08c970f8e2ed437b8821109a125c42e8bc117960e542a4901c92ab0b4c17580110a2a15cc3bd877d0f420dc4649895521922a4c1868b950246212c0a28281041e2c8a864c515192646da4aac01103e20b4c28a857306e21dec3be82eb0f42255424b8493219228245d485132281432632a85490e7200440f882d30a2a324c2b983710ef61df417587a112aa125c2498467219222d441085e90e9a1bdc42e84d3072a3e040248437076e029c2e4825b23562c4a864c71b0a2a3d944a58a07129a3bf437b885d09a603c41db85c9020e2a1c1978de492ab145488490c9109a255446b886919ba449488d8a0aa24b14544aa88d719ba21a48198a09223703ec837c51320de3bf2819c5492065442638d8f6511661f944aa50d58a4a11324aad0991de225544ab81071515432638d8515140e2eac07d85130d0642643f9883591ae1bdc66e88348f4328045c18b81170a1c443d08b7b2132435446b8549219143864268b768f43144c28a81f108ce125c5bb80770c023d943d088bb01c63cfc268839507d1435638890992066235c864cb7910d221347b28b76a0df41bc08d50338e72195428a81f108ce103484c88d5104217a421790d50e993ff62068683086644243ae4c978e2a4612649c37523111ee63dc831f1721323e1408b1f063a2e4241acffd02351ee65c8883506f61ee450782eb16fe03ec5eb8513191e325c5ec873902da324c5474f239a0203046d14c978e821dbc38e829f22e9324e778905911ae03048eb4c8f8022007c00b896512c603bc7b8495d85022c7a44fc131231d20d68d58b90820f040c1cf8ef70256059c07881071e4520be38285cd09a11fce39c872f1f4e1d723e1c69f0ee61dc4276872109a2134c2e68c6a8f730cdc5c8478d883a00ba39dc46308c213e429c816a8b0f145c06c416981e2053a0a2c31121920c2a09ac10302d2059c083813481c33e943b94011a3d600448aa8bcd05d62dfc5eb80e1028a2f648d0870722f60dd41b7837b17221d040988f1506221bfc8a480c104ce36ba0a2c5470dfe1ce477e9085116a2a3c2f4816d04120c5c8fb4011a2aa0bac286801117062f442c38bdf0e361fcc549814502da1fac1939197172905160088bd105d62e0c2c38bdf0fe62a4c09580e106f60ddc0a24587802203842c3837b06ee2e5409881448e1f1a7420a86dd08ba184c30c84f7227d161e2ab80110b0e123c245848508f22f6c5d98bbf113e2f222c3d15500222f441758b8301f61434070914d10e23d4442785868d4b31ac326c76f0d4a1dc22c3c3450b0e3c545ca45878cf2161c3568bc88b0f436c549816d073f04ac0a3410f891646ba069cf2d03fd0046008853f0e1e455428682eb05a60d7c37f91fd1df20c0482a9125126224d4438887310ea039c072839500de043c7a8884f0fca20842f488691e761cbc893873516ee13845c285f7080647fc2338c6d1502429c5bd849116f219543c680558e9a029c87d4011a2aa14342a1856122aa0bac5be80fb0e2a25744ac870f0a1a152c169887110e621d4404886919ba3d8477e8ff5175a1be437e85f9023e046c2078bb901a61494205852110c60ef402a903317a600445e1849121c1004602a803301f625744ac84110826219444380110fda0e7a069d1550a1a1c3c4ac895d05d62df438a80fb10e221cc169887510d23d8477e86f90dfa3fd42fc8cdd023e046c20780331012034c2c388650f721fb4076839f81aa220415a40d381c245542f4854305d62df407d850d0a961cec3268753062e034c25a8bb9006603b43e18839073e123c417837b029d20be6498c97087e323a069c317006625744ac8863107a015409180d301da1ee40a4824902da049c546440f806620842a1854b0caa120c207842f074620bc41a85870f7e1cec07684b501a620f2207c521081a103c431886700aa0f1a4adc433086e103c88d83a28e1f455428682eb0e1e2df4906887510d23bf44ad8ff4a41b150c8aa92098a1a15824adc5f70e1e2f3c2a1915505d62df407d871512b6257c28682d303821be437e9209175a484c5dc849f0ac2483443a8bd319ba1de408f86df0dba18dc33386971f4a31ac3b7836f241d484e5d68bcf0a8645541758b7d01f6143416981c10ac221cc43a882119ba047c9068bd30ef2483c1ba8485242212645e1840d018e35cc3a58432a423031c6c2520f818e3512906c5430ac221c43f28bad179e25744ac8ef10e721d7454685d50c1a3c644448bc324171a142c352098e1e150c8aa82eb16fa03ec28682d30ac221d4389ccdd1ef11c3e8aa850d05d60b4c0e0853f1df221cc43a8f250bd221a437f8fa30e5e130c2638735126224d4272870f0e26039c90483d907ba1572904c5af0c1a2224445858710621cec1d0864f0e99481e3a0833b0ef21dba902c60d10da1fa28aad1eb05d60b4c5098a0f141a28048d087150dfe4554397520388ce11ac23e8a0b140e) (q (ReplayFast.packedGroup 6 0x383a1b5c5cb1f750d1e28a857281130dac1a383710112271c1bd88eb11ce041c008434781120dac4e38c97142a0d1c3d087b90a86284c1758a010e2a142c47588e700220b4c4478a11073e186426a855f10ea21a439786f723aa172440c44d589aa1c4a447c5430a16223c4398875104217a4434872f1eca1bdc50385171132217450483950906195421785251a131d4c18b8b3c992f0dac50987a10f720bac50087150a160b4c39c8c9710e221d43f288690eba1ccc68486b9142134261b582eb1402284c38a87a10f721ce464b88710fca1d7c04489c705a6142c43a88690e6617dc193875d0cf221cc2f485430dae192c3a9831702da0e0a64bc36b0f421ee42a18a13169f142c2b04b3d82da46da447c48f0abd206642e84ed10310e7e1cf87710ee61c84635439f8d221a5c7d28c6b23b10dae3d087b90a1a022400882eb05a62cf41b58a81169e159443a8cdd1a1203d41cf436b8f421ee4044801105d60b4c1b5888e910718748bb436b81f6004459e87a10f721434169836b2236159443a8cdd073f046c071839e86d7004459e888306d603ec3d087b90a1a0b4c7c4436b825613bc2648ef706d60522441c7a10f72022400882eb05a6220c447ca93111e2a02441c0110f421ee459e82d31106325c27783431ded220e00887a10f722cf428682eb05a62d3c2b2887519ba342427780f511061342684cd0716e5325e07d850d09a2217407186f70236325c66e911b1a112d3e233848f090a122c23c8b8116f22ddc8678b7a967b02241758b3d02da2a0259ec089167a05b45494b3d8f421ee4044801105a605b4447c955111e2a1a4aac50d091601dc2b28ce520d1223e07d851712de3bcc54488751dd90f1e1c585d7078e223c30649358dbe115c36b4931a0c618323c9c20f1f091c3e02384d681b3011c02584d081131e843dc801105a61e4c28580d90202150c044870f0ac221c443a8f5119ba047c2078f6100ee2ed2387c0890f421ee43c980d902af103c50a408981121c3c50887a10f72150c3c980d90e2a055c285801105a61584777887110e621d45038f51104221a428b872f14061bdc19d88991412195424191e70a4e10bc1ca885c8e1f055c00884bf0f421ee42a587930a16036438a810105a6150c2b0887519ba047c4388f51101205f441a8033064e022477984ed0a2e1dbc3a08b931dde2e22044c7a10f72150c3c980d902ae142c00882d30e1e157c0448157100345745014713a4062822387c4670e2a142c2b0887510d21ccc2fb869f0db9135647388eb09aa11e450540898e2a0404438880902fa21d466e8f510a16152c25f8ef3106a047c27680890065135624a870e881f040438a850b065e4644028cb3d0ac100ce019900102b6148c093812500a2139c076838b1fc503660ab879302a21e843dc801105d60b4c0e08a0123c61c4c5bb840f01b22de2207cb770a2e05448f189351262142c25f82d30a821584438887310ea3d443f2886919ba20d408f80e300de255426a8b850e221ce439787330eba1bf437c85f70baa103c5c0860d22ee22249058b7a89ab038c2a0850b0ac221d4434887310e22ddc28b8933126e24d449884bf16e61d0478a876f0e1a1c7439787330dee1bf437c84d5075620045c085f9081d1c4e3d087b905d628040a891e30f26142c389887512d7150c2b0471385d628043d087b90a160b4c3894955864e0dac1b79001024605220abc7a10f721e4c285801105d60b4c4aa8157140225ac5bb84890c02159443a8869169e467479d839501c640aa4b5c2eb02a2055c50091e312aa1e843dc879300220b4c06c896b16f1036628b8933126e142c06c80e3106a337443a912508ce15924b5c51702a2478c28585410ac221d466e883501c6134c26886f7072a42c20abc95506f61e843dc87930a160044169810102ae25ac28b8f898a861584779887492d71c5477781010a162e242a1896b0ac13d86080850b0a2e25bc77988d710ea3e542b0854117813bce4348cdd20dd3bbe28584891f123d824b7c5171132036437b80e3192d05f60bc817d0569227e32b910c82af1e4c4aa837706e21e843dc82d302ae0cbc50a8a030e82227c4aa828113d9055e08087150a1625bc0ab8a030246147c2b0887110121f941598f95051644ac50a496f8a161f5c7a8886910e21ccc360856492ab0dec3d087b90f26142c0a882eb05a6255450091e30a8615845b9896b90ea33743df883492ab142c38a895514221de48a88a1492ab04041bd850b05a625542a1856110ea337441a87bf172525561bd82d30ef2040428585430ac221c443a87e519ba3bc441a87bf172d1e4e3d087b905d6284c5c1850d0f2625545ed877922a62f7a4aac79306f61e843dc8a130a1a0bac0a8919505a63bbc43a8cdd02362e543dfc0e310951e4e3d087b9142614341758151232a25ac4b78b83002212fc169911b22123bcc4aa851f024e04942af855d10ea01cc0388cdd0f26046c3df80ec9de7145c28687d71ea23374438811b204a038c2a080d9177d2556779902702aa2e545ef8327015e2552884ca130a1a05447a4855d023e147c3e291091ea20c9c8135125a2e6145c1d380d920d603bc017807d079a100288dc467090a123c2458479177e2f6c5d98bc9219f187428b90ce8f4305cc3d051099526284c5d98f490a22047c3e28b951ea2) (ReplayFast.packedGroup 6 0x46c61a2837e9a1b1de419d837e8abb142c2a0847d0abe21d466e88411e4e0e5c68683e30e52138c2ae47bda3622e8c0b69289236d108e19f8b80873b1ce428585410a96158482a82a910e60e7479285e908463efc3a681250cba0c6c3de80e8a4f3145c77951b1a4f22e8a39ac5c92361108e2f48f250a92141437f84c308461cd2793c47d072e3c9c2af5279a4f22a42947c5cf0e0949e693c8bd4a4f71ab43ba853708c211941e484aea3933e248e4866ea4f349e493d52818fca411a93cc50b0a92158443988751e4a337493c80e31f7e4a04508528d8a7a3cac941528181c64a247f682d325022f3c946877f223e2e4a946c0f1096e259c4b483410e463e5c9268f2917263d0e2ab87411e860c42945c07720e94a2618f8b92a50f3744942c65d16414a0e356841ea5030b9456f527f80fe013293ec6ff179d108e211874ca4f7142c2a4856110ea3374932927901c63fb45085279972649de18f9136a4eb03dc5a440558bd220842a4865d00a949ce8808705052e0c3a80fc2eb203d49c629d814ca4df103c5c0526d81ee038c890526b8a26047c399806f0bee080a934c183043608647cc5267a33a1d7a932ca1105ba2e02931cfed24c33394904475789da13bc3ab525fa26a046292ec1310642052a81dc6ff2075496e1718a0695570ca45f74a97952e2aaa7efcfdf0e9d17ce28c84970be549666e5856d1cd5495e141827d1595492e7a887e52495492619480f720ee3bf44598f512491495607b832d208e235c46d8cdd04d6494e92480d0a4a30cb412685290dc14926060815a8fb703ec08d88370f8a14a43f287daa48f491c6e850fba492376a28ec51d21f5493e15082d0a49b03bc078802ea2b3146424b83c907fe101c0229158a4970cb4838d0710a524002924cead0ada3a7a923ce890ada39e2922c51305c61cca804c5132011490e53f80af16c14906395923f85921d3291ec6130c3231aa91dc69f06ae09e291cc3510e8248c291bc6ff173d48d60d688af042209c2919c27104ee06bc0d88f291e6148c60988321231948be097814aa45b08742c58f84a337009425e919aa457162c2c98624a4530cb4541522786a20ba47e690fe907b15cc2b884a30f011cd6258854510791cb639684db0e69489635090fca4473df48f7503b8a8a1414300839720761cd277fc5051dfd3c860598f20a4431c441968578a43f1a84799521d8e461c7414f521b8a32125c2b852198caa197453d52178a920e5c7ee4e8189d615c2729ce811ca51fce38887f2a39702648e54b498a262d2283bc51320ed41b6284906ca247144c89150838a26420a82cc10120b14576195915ca0df010404050698c7a41ba52bd1a114ad415628090549feb144c7fa46e78a2641a2259c4b30dcd212625988488f370e2c3cd51df8e721f8a868c51323bd063608490d082ef05dc0c6504d8a0214fc82652158a2a1342637c17118dd1e36231846107a21e32909c77906fd066e25b819aa41b12dc29e845b8136116a463c711118e08228f5c38f0b42163c8f5489586c62252495c6ff12bd249e49386550cba24aa493c9ad0cae249a895c31f02620cec8954ed58c3e2b3476a520b91aa3ff62f4874c88db11b47fe5007871e0e4c80352058a2a2172901c3970cba35ea8ffce1b045547f61a28384a3d71c1442e51e78e8e14f2863c5030a1e26da77fc6ff218d3b0e1c78393088d3b0676086b71d85384e2c785a10b3a165c77f4acd9c2626ea448cacd112238340ec8cdea3b301d42ae4187830e08ac1218e1a86070c0c29e4e55844208e472a51d793220e5c4c949b9936226a41cb89b8a3ab0b8c41a50c78a8e431c26351af893223023abc1ad06920b3a3a7c74f0a3a1d5a81ac50b206931c6638815aa33b14742948d028d2b1a6c34a85a6a32f06b41664881830a060c189417982f222028cac183043a167401751918dc60a4a2c1c5830349463e2e281f700860672297c5310a5e46328c5c3fb01094626030805d04e9402607b9008a30b18b432f517b8d720a22252c3d509492a5e196832b152d45de298852f0aae15648c5835ca2bb0cbc54e515580a644fa8a9c2ab0f81454631a820aa29b1ae42ea860c80af015c89f514980c200ba8a0c32d15e944fe2ee81a8a24b1ac47c4511b8cca169a88bc057221b17640d451098a024532867c05d017542c601b81888f131e24105506f8b96092c33a50638baa16c4902902b806e3b8a813c0af08f231c40ac4fe3877e11c42274f9581723f5a7c4c6370cdd1a6634c83cf08b93d8620a84950cce0ebc2204f3b88de445a31fc5030c7d3bbe28484710abd39de28485649ca739e435e8e7699ab180c3008b0283a3394c7118e0d03a23352729ce53038a077466f4e5399e2071c7214e2787aa187a5a6cadf0c022b52566c1db039e07946664819903238c411b8d72903308d411d8d528feb2b2c5a68acd16d908a61148e191abe090472d42298fea08bc1148d528feb2064718422b84561fd46ad822d1a991fd611987f4845735bc715822b1cb1386e70d822f0482385a70dcd5d0452353a709c9bd0c02268a707c02100463e9264bcc971c6608f47134c97846a08e4748488f892615ba40ccd730456396a3fac2451c251ee600882f08f4302241784713817e032c3fa815489ab142c3018ff70ac10e7e1cf82270442386a1cfce530472))))) (q (q (q (ReplayFast.packedGroup 6 0x83c0a2439b8f7a157432d8385102e0e6a458c8b10c32184c3d348b1835a3cec94b81fc902f04c418f850b0a82038c3de88170e2222c416982eb230e23ac47389df141a158443a88690e661cbc30386f70376281a48dd23f0e5d22c63de8335063e205c39c8711143a142c2a0929f01e212142b0887110e61f943ae8679116227b4107825704a209cc33481ad1f9122c641088e711d619740538055252610dc37b840b081a0e54505885d09d613b42778f2108ca0b3c033924c902f287450a479384ae1cdc458439b94060e161c280f70a16038c776887519ba04647f682e505a621cc79285411f7e0e6c098831f00de142c49b8933159e2df46868b850e221fac1938145043201dc9268b77035e2d8a1cdc50b01c63bb443a8cdd1fda21cc79285411f7e03dc08c806f05ca205c3c98adb254e0e6a3c9c50b01c63bb443a8cdd1fda0c7c19a90c902620b9407b81190f26246c03b8a7915aa1bdc0ddc1bb0c2e18443d3479381e2142c0718eed10ea33747f682d30e2221c43f287390eba19e419a80f7023201bc0d6901f04e607ec30c879290b308541884817943a204e0378ae300ee4a9c5da438596e63bb44398f250a1615040718fbf10ea33747f682e505a621c43f283850e22499c39c83270eba19e449f893b15a22e3c0d680f101de0b1c13982790542026438f8f97005d0e1628580e31dda21d466e8fed05ca21c44278f5101ee2e5c3bc83410e461dcc33c869d070a2cb456c848521b50e1616981430709196e50787bd1722457c3de8d4b0ab9193e39c87110a9203dc289855109621bfc7df91871dfe2164792857d05ca196c32e864f0fca218c45a88cb0eba176c39582090636205c409813910d618341df868a8377145c42e83ab0f4e1c941e581bb0d3617d279dc757035a217416381fd052e1744934869504e5352e5c88bd916fe1ce4388833701ee144c0718d4b05a60b9456e8757035a4ad408c87c50fca1d7433c82731e76083c58f4f3b81ee144c95a81190f961ecc3e388210a9219740538eff179a40fc37b885d072a10d421b8f3b081612045e29225175d4ad60378077203e18745d7503f8a261d3492088cd0bee0ab481f901e9a97258c4b287390e220cdc098831f01ee144c071811b0f8a1f1c3f285e90eba19e46a58b1f041e09cc0dd87a70cd2095a6a5c5490842197405387531a960bac13d8adc9a97359c11182351ab241a46a552b38b9e3f22633c30118cd4ac61728adca55f0ab47f6513d8fae44f2956c3d108c928660d1926a8abb157450c52a98aaa0f240cd48cf919e047a903c20f04e520be41784d2943349dc5c84a17813209e23e1c0b7005d15762ae87c3138e285c4aa8a86942f03ec16e8eed22ae21d493c8a8c8f8715743de8a19240e142c2a084850abe21c43f28ef1142a23ac4738a170ef21f0a903c50b0a824aa49038560a5531bdc37f8f6f1419481e43887e51de221cc50a848500aa27b491c8a0294334aa4776887505ba1c540808871101205f47a885410a16014450c8ef309da25545c4920717694aa6776887510d23bf437b8f6f0a160b7477688750e2a0404438880902fa3d442a080511433142c16e8cdd1fda1b9c43481010e2a152c7d18b8f00662f4c1938a188f870d143e1528186763c5250cc77922b51576940855d14314a5e2e79272a0af415c1024a19a4ee280a50bca0d20da281a2aec7bd0aba28641cd8feb090a49dc5c48eed10ea337442088730bd221c43f28f5101ee142c2a08b4900ee41d45cb87110fd61ce4104875d15a20c9c18b8679035a4a5c890439b9dda21f43db88710fca15047f58a170e220e6c39c875d175a19e423e84cf00ee2b6c0d682eb171e0cd47ad827904e602ac10780cf014e194a50bcbd320da2ed22aeca19142e15725f1c07717c5285e2428eed10ea33744208871109e3d4407b854116ee133c03b90f1159e41d45bd80891dda21c47a8887301ee142c02a8b1106464a448908b8501561c443f58b73064e1a8478e455d942e15745be4a1994324a0693b8a82a22721a489d50d7a502231250cca1921ae3dbc0c8838f075649dc50186f707aa1c148898b9714f33bb443985e90a8229e2889c71f0b4616543bc9112a1af286486b92a8a55702ac90fc499243d4aa65018a1d253f28541cd8a0ca1af28641ea929f063e435a953c61d203d4a7e94f8a18a54b17dc80f529f87aa44dc86bd0d725331bfc5c750d79dda21cc2f485411fd62e5c53cc73921ae21cc2f4850b0a821ce43a6865d14f128763bc8fbc943349dc5b94a178f724a7c50c84850a82142c2b08873253228744f78a170ef20cec191837ea53f15042858561254621cc2f4929f062e0c7c191874f0cba2c9a951c6ff16f94a7e43985e90a16150495187390e9a197494f52a396e61ee46868b84a5430d04909529f8cb629e286bc65b0e99198e33185a69eeb13b47ba5057a1ae020a1cec5570ef20cec3a08f151e8614f4348869d083d0e6e2a0850b0ac221cc2f49057073a41b41cd455d80ee157294ec32706f94a6e19e837c8737150428585610dfe41541cd8a78a5331bfc02a4a7990ea21a443985e910e21f94388873904121cbc395875d06360b942ea8a78a52f02ac13c4feb86821de47f550578dfe197482b4a1d943a0e7637f839ca52b0cec85052938cba029c2195291868a484a912c4992449) (ReplayFast.packedGroup 6 0x9c04d92328af71ab487f418b86de0e6c0c58089207d062e1b7839b0caa1ac42a48421031615ec686895d1dbe19cc1918a3e92bb0dbc210839b0d6219540c5857b1a1a15244ae8143147f3adc1bf495d86de10841cd86b1230e19540c58e028af73a248c38e8c83170dbc1cd86550d6210843bf8a79028604f41b9818b1a1a3eac3918f970af628fc28b91eb10ba0eac8e4895d04b6095c0bf8211249915ee68687231f563e5c07780f1096e132c8f5857b085345d47a18185005d062e2ab84b70caa1ac4210818b1d0e10a428b885d07563e82214c6b1084212bc934418b896e12fc32a86b1084201648c384cb1ce6359c8f584291cf212bc25583d51d963894142818a9d97063c2ab817f0b9e3e94880904f0ee929e61b7839b0d621dfc32a842114f234341a0929706fa0c8c94a4a3f8d6210842578baf0c0211fc7658a3f1d894a5e1b78a7907361ac43bf8d0d06820df43588fab0efe34341a0831f0af715ec46452958ce63802784c50f0c0211fc7844a799ba60dbc1cd86b10caa29e20c5c03f0b7a0e8c2ef87e7031549a62438e7ca33318f43374a798842461c6e84a3f8b7e187c31cc5930cdd0e6e31c926906be05441cd8a79147e4664942c17325092d9602380f2947f0d7c0a8839b02e61df42b984ed24d228fc94a929906be05441cd877d02e629e47024a3f86be05441cd81730efa42fc9348639002229e470286ff17a628345d68adb0e2203dc8054639947e0d7c0a8839b02e618e419191aa947f0d7c0a8839b02e618e41918b930efa0e1a31cd26914f20d7c0a8839b02e6108451f8673251218e43bd838106820cec5f592970dfe2d9452a865d05ba3a2294bc4210ce63a3476f82dd0cba27ea31cc0e324d228fc1af8151073605cc94491ab0c7128fe9348a7906be05441cd81730efa0e1c18f8a3ea50f1d2c76b526994f20d7c0a8839b02e603c40778515068e07c490291eb0ef61df49348c93245e284416980f70f42259c5ee808915be00bc3888fb100ea402c8048bb10bee06e41f98890a4d30d7c0a8839b02e60d1c3be926906be05441cd817306464a168d58b92a4d30d7c0a8839b02e60d1c3be926924ca3d6c5c9526986be05441cd8173068e1df42108673250d47fe32e8b6e94f329e438346398c72197459f46398c723bfc6104d4b8cba47fa53cc35f02a20e6c0b985151a96324c8d58a789f8f03dc7e35267835e07fa0c7c58b031d482e057844ea30f3cec1fa4d4b86be05441cd8173068e1df43bd8a790dee3d6c5088bdd16d62e0253cc35f02a20e6c0b983470efa2e4a274c6eb0e8e162c880436f86de352c2748a79230d47f602e8080969b180c5a64a7994f205cc0a74db38e7236ca53cc173109629e421083230ce64a6432a8e00a3c329641cb8a46a3330044210832319260ddc93e86730a323b7c313865d0fea3b6a8c3cd4b02e6212c53c8b92a1af162c2cd870295eb1ce457a50c9835e080a6a5c36f06be05441c28d4b002240fe1428adc9a9713a41af8151070a19541b78a790a9210846a58ae51e1b0dfc8e08e8d1a1a3ade19a90d69a9713a46a5835f02a20e141b78a7908421dfc1b9903f0caa10848e08e871a1a1c8c2438eb71d960b1c16784ab020a1ab47868774a07f1dfc81f86729f574ac45074d0d9a1a283a7c9c723191f06b4584c2c7059e04141504ae5864647048f044e98e0e0dbe1b781730a2a13a4649814e89d305cc274814e93cf152421b88430e9918e639c8c2a89d329e419184e90caa4a12274c3230a2a05cc26992150b9a051c38286e90b460d1c18b842114f212dc8f584e9072a1bdc0f884670ef615243a788cd0f9a10dc2178525081a18e402280c7198918e62a98f29076e3e1490d83cd07e60fc427e8205021601ac4488b0915ca42144f344e98b9a3cec382436f94f20d7c0a88421070a323c86484e90c722e44425836f0caa10848c381311f563e4c880830ea30f3dbc2578ecd08fe2eba7c9cf931f5717342e081911dae12bc3608ecc8c733eac337863d0c722e44098884b06de0c4286bc32721ae0d048afca2905ba2fa286bd15f0a521d3486b8c28a2bf457c462874d0e7230a28afcf510fca40048238a5c9b67482c82344e9a1920d7c0a883850caa12dc53c84211b663cec7d5866f17221c1431d86390262134c274853c9b6710846d98e89141e121c08a8ecd1a2e12bc1f98190a19329e43bf835f02a20e144ae903fa4722e427e0c6ed251d3eae2e385c909ad3cee2c6859b0cdd3ade14281ad15b9352e0a78c8f86be054464783849a1b0b745bf4b638e463f043ba4a7986be0544358839b02e61df41a3884b0e0e28fe94c8e048abb29347d58a3e87371ef42ae838507362a3a50ec3cd080d0e6e1cd89c70a16038c16e8eb68cb71de48fe439b938e2a0c32d8a81066a04c418f850b01c6240c48384851dda40d443a8a8d19ba03c4077839b143a0b944588a64943b3374434871114f1196e54a8a1d0cb529e639981170bee01bc03a901f14c90e6e16982eb022e01d453243858f7a15741c2839b14f2038c3ed82a50cb6055a53cc0e314061f6e0808eed05ba339441a439b8f7a15741cd83848cb70c7c3bc833b23310e762e58f848737283c071842117220e6c098831f05ba144c8e084b7073a2f6419787da87371c5416e81011f8d0e162ae87bd0cb60e141cd8a00902f)) (q (ReplayFast.packedGroup 6 0x3f7e5c382e301ee3f7c5c9848705622e227efcb871f9a1e443bb908f08ce2e2407b807701a21f147a8884f21e22e327e6d255172d3ede24d86a10db13dae24380a70cb210ca3e5d00920221f2a3c8c7770d3a126c8c987910add3c360d6923a9dd31c8c2a98ee90792125c08588af0ade3ca420e853d0ec6117277fc7771f213bae28980770c023bac37b885d09a60e5407183e91fd20462775c74d24822334270884507cd0ac680e82b1072a1bdc90242b18a2601dc300811f05621cb2765c0af077e3ffa75bc4a31d17187436c4e878e72300a742c71505ae1cba15bc0ab04e10a4e171886919ba202c7fa8efd23aa034415982b70dc603541498f7702f139ee7ef83689cc71bfc3a848258a720532411c76f1f9a1dd2126ca0f1cf634340c582ef17222dfc742818b17420ca407b824d24720d4458f83191cc509362a4831706420da41268b1f104a14a432e88229d0b25840c58ba10ebe2f6273dca0f1722062c5d089610ebe00345ec475f85c603dc28985510e220cb439c875f1cf2235c46d88b30f8a09ac39780d102361bfc0194e799ea21f948384e73825e14f272fc85510bd2d8e34f8b629c7716442d1870496131c8c34f81ad0eea1cf458441b3803e06cc0858f6b05a1095633485cf04a906862c481a090c322bc4304dfb8b1e16843824b2f8cba2cba0dfc00f037d18e62c486389a9716842ce839323cd16662c885990c3d319e2c785970c3d30a683e861e983f1bfc5e94b4d8a0a433222fc4650d9a117a150c2cf058e1c7c1504b0d8096439a585c07719952bd639788b31ea21f9484a900095df011c1ce4ae581ba0a8253cc51509a640f490a4a538cb2491a4aec6b71cf521861e6819a8c773d8c29e44378c7a0872218c17f03060942214c3230ce50dbe218851b086d0c06614832f17d10b2e041805d04f1062e0c582cb060205cc8d6929886030b2c8e0818a8597062c1b7830105950e6e31d85c90a7a1d143374301884203c40b981f10dee481448d83470ef60e6c32a830112ba37ec3018429243621824aecfb108421ac433985c9064629e2430cae320662b62214c6b116990c0621080f102e607c437b9205123614548f580ef07361954358808908520c04430491b87e240c2430c42107361ac407880ef02e607c428a91eb011210a42338e72885319cc1918eb686031ca46fd42cb86de03bc07884b70736038c4b282cb17220c7c098833b085240fc19d8a0f0a2602241808fed20863432180c487096e04c42ab87410a7a102c2a487c710424a4c91c8b1e8597283c289836f07361ac4071877f17b21c445c882cb15ba3eac3018733255e22f2165c31f0112453a0c5c36f03160b2c180885b82e646b2180c70702e6470c2a480e30736195443082d310b62574180485b8aa21c4439c885b1236144c513430185a6294c1808a2e94a70a145864861884215241cd86b10caa1c1c430895d02e6038c52e877b2356294a52ec1731c09294e0b986550a920df41938db31ba6294c77f8af505ca28ba529cb0d05ca29624aec4210a920e6c358865500221c1c4308173070e0df43bd91ab0a9219541938db3172d21860718317063e0c8c3a791b50ce623346c488610f9a2c7411b82251c763bac72f47cd8a0a3efa165c18b06de0e6c32a80e30a921f341658a530e722bbc4ae82d306f61ee47de8c6714b925762a480e30caa294c5778737027a1ac421087071f56474c74342cb86de1f340a1818b07361954358835f00221c1c4ae8edf1d0e3624755877f06e608ec329825b008e3434079872301b60374165495d86de0e6c0c587cd0e0e004409e81430caa1ac42a484210ce625743bf837317221d048ba8311030a0374125863d042a19bc2c785bf03fa0814020914892bb004478647cd86de0e6c32a87cd1c0215241b780e30736062c4ae8aef0f9a1ac4210867324722b92577d1a1183e28a45778fbf1f6e448a529ceff0e9a294c58588cb10d2448a572c6b115c9324e098874106212b963bf8e0492bb062c1b7839b0caa1ac4071854908421f344ae92950d621dfc00891a106460df41a0833b0ed2457c74586b90e5a22d47928fbf183d25760088ae5070d1f360c5870686e33a1435d8e7883170dbc1cd8655031605cc28a87cd19260dc44ae8e0101e246ac6a5495d81121f321b8c173068e0dc428a8c930d6210843399187240a17247c4866f0c7a09447d881e904e51f360b9839b0caa3b2c7008ecb096e03c42a98173068e1dec0f8846712ba1f3482783371a974acc12d8d4aa09f12dc2a98173068e1dec0f884670f9a0df26a5d2b3031e052c097821d1a962c4a765c4b701e2154c0b983470ef607c4233895d0f9a0e6c35884210ce6461c7e592050b9229e6337863d04a11f361cd86550d62108418b831f064605043a78673119a1f3453c84e91c0129e632a85490a7a102c21980a7162518ee2e4863b0cdd25764ae8173068e14548f581f101de03c41cd86550d62108453c92051c023ade2e4922f0cde0edc2cf83f107e643240174a7988ce1dec1cd86550d621524210918714f20c9c6d98eb7067a285416e8b849d6f0e6c739c655248d29e60b9837c92bb05cc1a3877b073619543588421063e0c8c1b686731c021ac421081410a2a47ac2a980f1096e063c27491bb0a7a3d8c53c921b12b929e68259056947f0b944f6495d883e) (q (ReplayFast.packedGroup 6 0x1d24422c28714211d260dd87490f26280a3a4ca0b142a18fc1968f7d208d01660dd8a070a2a47ac15882870376284442284810a2a10843c8849b03e2016437b874b0e9248142698a1500920edc0a18711065a170c37087291d39016624d8791108a1204501813100b20c5c43c814c80b304c432e8549084248844ff83211d42053402c8e95085a35b2422ca110a2a211437b84d310f3239c3c648458f2215244228879145e23ec4ff813106421e340a64879865a36ca422c5490632488450a483d865a411c1dd84c290771e3489b483788de113a3c6c0ef01e2126c350878d016e02cc926463f8902103488542b1940a06ee1588287056206ec31f8f211dfe48e43d2c27d164118fe0dd82b11e4220ec177863f090e48e435882e3084220dc33992468c7f18fc3a081310aa610841a8879322ea20f459a86f10ee918fe17187410262108419083510f2619cc31f86ad1e2a2ec42409259248e0ca4597463f8952313431f927d0e0e1e9241dc2871f7a1ddc3a08723069a1dd40988553084220ec41ec7410622190c35682190952313420f853d191a0d8c641483b9f7a1ddc3a08723069a1dd4098842106421ab42548c4d0c7e49f43838b21014e360a41bc421113d18fe2a984b70a2a07c429e81430c7e134a3e3c7071ba51e4e3bb864f86a2456a31fc707031e29e400a841e886b145426942558a320f2424b840083770ac414382b124aa0ac4790863f037604c460f92490c9e09f4592820f170a0d24185814d04a20a545b2403b872200ea0ddc51923d60b8c07b81310a26193c89b80e323aa1f143e38f51104209f459282550dee48141ca81bb0a922e141078329106e095c0ad85270c9602fc21a425584fa2c9441e81bb97ba25cc0dd820f06920954939464f86420fa231fc2b11e42193c3c982ef05c6495431f883b0e0e307c3d2924909022dda41dc13108420534078883b24aa20f69248b848f273c84158864f0f2603dc289854924aa307c5e98bb5072e01dc808479381ee04c4210814d01c603c48ea87c5249618fc3c9883b8dee48147c083b7041e1724129479381ee04c40a680e323aa1f1c2f487c52496152431f8349041e1e4c918463f8c7e0c64592464f85623c8418b83210c7f03dc171903f07d309f459242b7904217a485942b18c7e3c8415b82b107d23bfc2108ba30e0e48dc243864f05de1b0c3d2cdd31cfa15b4746464f82621d042a98723069a3ef43ba83110c86052c2b68c910a7a3d0c941463f9e420adc15883e91dfe108431f8ba305de193c361c2dd16e9193e2438eff084248e458a867314a518fe09887410aa612dc29e839322e6220428c8723069a3ba43ba8f430622190c20f43e987d20ac4358851901ee1e042b78467092e2e745d380af20610fa615882b71e420fa416982e505ba18fc0988b9f174e44d4327463fa2e604c4569894712862e8c5ba913701de0d2445843e985620fa45cf80f70aa2151425885190a2648dc5d184a3174e1c4443c872f077a20ea1f4c2b1056e3c8407b83e9226e038c41a8cdd174e44f45ba43e98a3247ac09883e90dee250c0dd8ba287d318fc07b913701c620d43e2884f1ea23f1c2708711214a266c1f48c488c7f119c84787810a3247ac098863f0dee250c0dd463f88ce423c3c0913701c611bc7e3871113360fa678d8c4485633c8407b85130c7e1d043d282b105ba2e645ba860108fe1c8c1a687750caa19e436188ab114a0ab4422886900ee046478483e901c648dc1ca921485630ac43d2c63f056e3c840988513029a038c5cc8ba3090201dc3c89163173918fe07b85130c7e2e645d385490caa180423f87110e72490491b85151dd518fe15b8f2101ee144c3d282d305ca0b74569894712862e8c5cc8ba716ea1c4439c8481069206b441e863f162a083c13986790d422e7420683bf218920f61a481ad058e0a543ab81310dee48dc26980f1116118fe053865d00ee120402a863f13ce1f1c5cf83950232038c90a47a581ee144c5d18b99174e1c4439c9217173e145424080772016047c56987c519ba1e947a8884f0fca39e489e88bf21e21d741938b750e5e2e7433c81ad0dee126c13c84d3000a02dc0788082856f3c841908b1505020ada158c0f7173240ec23f82b1173d0ade79082b7107a3bfc5d1483d8a320c8458a8317107a050c46688cf05a60b9416e8ad3174e2dd42a4865d0e721c441048db3118a0c9c3f281ad0eba0b1c33c82fb04e5233e4668513174e152446348cd8dee3dbc91b42b79e420adc46682dd17461ed45ba48cd856e03dc2898ba317321e4424080771d962e723dac7771f790ade7908321162a0c5c46782d305ca0b745698b99174e2dd42a4865d0e72029c24080770ea623341a481ad0f6a0b1c06782fb056d233e790831706422c5407b8513174e2e642a4865d0e7201dc4678752a07f1c4492850318d0647bc42b88550fba23640aa8529210d27e624b83c90a3227e42f948798a261cbc45a88bd1e4a0ab42618879023d407639183570ee9402603b80af077e43040684fcd8e460d5c4f84af585c6144c388832d15e93c865c38f211f9a40242a480f70a262e245c78077072e1bfc808d1c701a13f7e3bb89f09e432e1c7ef8f2120133bfc7ffc28717253c867e68b869e3745cc28a91eb07921a847908f1b115e02dc79e924d0e3e48547b783ab0e09) (ReplayFast.packedGroup 6 0x227416b87291266378c7d286cf0c912276391835106be0bbc6e548798d621c1c38284bf0b52199c1d785cf0b8237946ef8db71bc618b401f85d50d120e94418889c901b2eec285835f06a2489c3918b7905ae0ace3e982b3062e22fa1cdc39b101a09fc3a085570f260d4443c828724f921e663c86f718f90e6e40686ff0dee21e413f855700660d7c5bc8bb905ae040425b83470a2a48143bb8131073628241778ef31ba2209c3a583689297124c2b8480d90f209fc3c983511bd21c1c0d081f108ce203442684931e06378c4a88601170236cc5e3480d86a209fc406487990f20d344a5487984fe0d346f4870703e2119c0d0872321fe1ed43568879109a25a67818de312a218043964951850e2ec243cc34d04fe37a43da880d80662ef48c38de52472227a13fc74100660d7c193832904fe21e437b800d16f24a8c49b8933244e13b438e872110ba0ebc32688110b4e20343c3487984fe0ca41af887916fe142c4b5922710ea1c344348be10e5d21e643c827f86521d042ab803304fe1bdc4a88b791b9e4a8a4a8c32704fe252e3a086f70e4643ac87f87b50dfe00cc4a88969109a252c3568eeb141a2f0c2398b629dd71d042ab8dcf896e31f60f89205087204c429e49698dee25a44b38c7d24f9252e4a5894d175a31f64088b2f875e48124a8c72321fe1ab43a086f721d61ed437f895112a62ee440881f1240a11361d584a884ff0ca413f83d5089a1e4c5c0860117c21e4c1af82ef1ba6412c6e7444d864e1d0439190ff026200cc13f87b5089a0f542ab8eeb0e0e31f4597853c9dd70c9c39190ff0d5a1ed40f88467050e1cb63968a109dd307e46f8472d96c62f1a226c679177a1ab43008bb708e60efc226872d11670b8c504444d916622d442785e9089a149428d83630ea109fe194803304fe43845bc427f864e1ed43a08ee9109a2ec4918827f162d3ba63da8033050e2ef2765d0b510e921868b9886124990ace38a8101056520363308649882e086c32442b38566203441f826b1df63a8628f85609d3b0c9474ac66b088939f644c83a70e0a17041ff4e7b8a86397e28591a49c031a7c80e4db3815e143c38a8329020214840ad4b6381ee4022597c415083205440a38d431e7241fc05d8cc9017a364a3edc4dd213500ce59780330fb62d8a646c2e314292d8e5c88b970a161c4419687ea965f15243ed80590a16158443a8cdd006632346488b2f19ba0a1c5c98b6316e61c54080829314052d8e1ab8b631405324618b835f064e27dc1b08723104614ec0a48a0301c63fb2646c0330a920164285856110fa20ac6468b2f06d1323601987db00b21f4c5b987230a92142c2b0887519ba21cc2f4832711f61cdc3a986551726280c1718b639fda038c5b14b2f85c6280a47dc35f11f500ce2a4803300b2142c2b0887110e61f9441085e9107a04c4242851d164a0c840a480e3165e285228ec65d014e14740c54b2f85c603dc673403380660c5c8d540338a921f6c02c850b0ac221cc41087410aae00cc25b87d310f21214098853d0816266e949899a8fb7156c02c403380662e3c019805920da1f6c5c448fb864e208a019c03300b121e61af800c856311fc15847db80b200cc5c7805900661c1c2a0850b0ac221d466e886910e2213c7a8835f0ab61bfc82a8e05072a1e1c50182e301ee0344397872d00de13842fb840308ce126447d40338e0e1504285856110ea33744388f5106be154443c8b2f05de320c6e992a312b2283438a832901f61b9c01987da99070b5c5be4b2f8a82142c2b088710fca20f4383835f0ab62cbc0068c1e90f31c1c1af86ff10f20bbc6e98c4d85ae2f861718a0090f3156c37f8e050f0e21e45f04b2f86be156c5978e049893038c0a74c4588d640e25f0c55b0dfe41546fb8e05084e1e0c7008723069a1b1487f47d38a160b5c3e94b2f801a1e0a529c69d10bd27de1948b7293cf0cbc5f048cd872e2332158c545072e18041584837881a20da4cdd239162123ee8528b8c919f14e422e48cd8a0a151426148bf851645d2455c34920591d26057840d0e912296190814c90f31e0c366885f8e460d3487f43b38b920eca158c50f056109361a492308317152418c91c480b3062c02c824c908b06b40ff478d8a32125c2b7474982b6427c41b455d8e460d5c7ef42b18986217c7928f3f116a3e1a02cc2b10376211402c8eff0aba0ac40dd8a0d142a14143a4455d856201640dd855d14161e3450a8eff10891e36057840d065a20f446c88db10aa09ac41b84e302b515ee323841e8abb016415881bb0aba211437b8f6f11ce14648f5878c8abb016424b908f0a3247ac8b984b7056206ec2ae878110f215ec32a8a1090f3146416b88e71dd228022bdca030af639ec18c8851a47227b22bdc32706522804391857a9077102429e455d83760ac42a480590f2214648f58a151406239c91083171075016615881bb00b2157450347498dfe15243889221107a235c43483670e5d15763a488510aba2112428c4810a921bfc526840d0c7e214442a8a2710422364949883d13ee48e452c455da1a215242ae883d114a1e4c5138a25072e21e22aec8d511b23c9442a863f0ab9229652c8a5123c221e631f8e5f09851d263a48844907b0cb482347498f221d2437f8a0c8e9343442a48a0d142a0e5c41e4059856206ec02c8a070376)))) (q (q (ReplayFast.packedGroup 6 0x33742a1886910e617a4438884f1ea21d641af881d015e2e3240ec0f702aa14a440e874d0caa303c85390db09c22bc240ec0f702aa0494093815b0df21bf45c690a721b60e2c1e283c30cfa20724c1c07720bd186e2718452889f49b408c407f9406186c03f86ad12de142c247856501ee21d466e8b4915a202242278b8912aa2dca227c345203a1cf47c9407f8eb20d7c22780f70a16123c2b2887519ba210443488730bd221c44278f510eb20d7c2a18a2700fe301403b860120c204641f38c1701c6138483a872a80ff142c247856510ea337407b8b4906be1d644388f51109e21cc2f488690a86289c576898513060d146048efd17ce06b4175875f1e0a02ac1408b39246a01fc0c981fa9e0b3bf42a180f702aa056c29482a90e9a0ccc32b8c1b9036205418d4c098dee1bfc44c8c16944f03dc05790a721b605540ad838b09c20f141e1867d0a52049c0928af10df21bf440ec9390d033d7c3cb881d00e61b9c199444f8a16123c2b2887510d221cc2f48871109e3d4447688ef144a150c057841102aa43c485290db0a5228842708af10dee1bfc44c8a26882302bc2a1850b091e159443a886910e617a4438884f09c61394080844f08a6149c29284110d02409c57883330df21bf47af881c97d719b412d85d1088d2bc67dc872a931302bc505461b8c3611e42458c1b18121ab44b7461b8a16159443a8cdd0c3628ac07b8a2b0a160d14356896f1812255403b8beb02321c8c80e80e30ee614ec1bc814c92df105424890fc8c37142c2b2887519ba21c44278f5112de1c8c1a0898b131228ac60d80f71692429c87890db15e20ef4604867905d61dd439f873d0c3642b46358723035a09e47828c21a39609ca4b7c87510d228ac5f58fa312aa0b74610896f18112cb619e8b2c9fdb105424a84449f87155434c8f569ec311e42a0855f10e23d444278fc290773d8441d4f578b4e10247ab4fc3881a02bc8714f878e460d048394e7d893e39f2777c415092a452a412c82508853b2e2388ecb1ddd3ce688384c69e430f3c27e42db8c060b6a3c5c3490f153c7616e8ef3227916660d681fa840316641004f1b8b923f0a784c13111013c0e4f38c029df728141728ad29dd73a046ea4ea18e4643ba4f9c05913e53a061b38ddc9bd746cc7f6851f24c137a643787f09bcf134481e84d29bcb0d2478e4de39f62096a468c71111a1377e1968b969baf011c0cc42e185c20b8c4ef4dd180b22eea555c32d155530361968c0c9b9f0bbc6ea4dcb839a45526dbc157140136ce9268f6e9a0722546eb4c91830a060c1854c83808e4aca63ecf3f10ed31ee1df846907c531e61de840097e317242e3885c97c31e0c6ea485790ae1f740aa4b6385ba01645f84969862e0c8c3a9865716390ade2a1850b02a20e1432a84830abe0adc4394961a08e0eec0a0495982a20e145de49518a72052a3cfc0690f3d253e2a18d0291f7150c93148bf8a0a45aa158c6ff0561229e2879216913b43dc22148078156056a075c88501aa201c3cc80eb01d200f482a488d8b1e00ba43cc4ed09a520d639b8e0090471d04700480d8caa47fa1d8c4a10ae101361d8804c875b0eb4026c8b901b201323e6c81120391d7e0d6872306ae0b3a396c50b065a1c4407b924b233a03464388ea11e0d00ce0688033107a236c41f857912c21d7c50745798a1625aa019c03301a105062a387cc806720f446a8f25065a1c440a0803306be1da4396880d0a8e1bfc3e6857915ea038c18b9137140520364ac875f14191da64a7875f141103460a0803306be2f043b4878317b22034285896b10ea337450a82e301ee034441a807701c6161c5da4769828200cc5e0835f109a1cb45da8707183e20343c084a11bee11d43b48bca901b1c1c60f8e048fa7406483f47698d421922396c1f1068e12843c0439b86920bba159c4f10a7909fe1d3858720d621820a0c27f02820acc5c88b730a1625ac3e98871062e3d4477d812302950ace159870704fe05043918b91171e142c2a1896b0dfe21cc79285e9098e038c1cd88fb0e590e6e39b853b22f10ace13f814107362e443b4893b127e00cc5c587230eb20d7c1ab88230d3e14dc39e8de710f222641598b888ed30d7c3c383571bd50e6e13f81411722142c4b58877114e21d466e8871109e24ec49f803317161c8c1af832711f61cdc29b873d19220aa437b889917120e6c159c2b3171a3d8424a869918d50ace23882b2873724ec49f8b910f0e2e4c3b98601091219e43568811171a0ebc1df888c828309fc019839b02822e2c4068707253221347028de918f61ddc3b486490aa22e4c5c48b8d16e6180428783bf0e2a0b5c08091da901b21340f8846709262e245c68db316e5050613f8141253200cc13f839b02821c1c396c3571bd119262498e811f510506019827f073607c41a3851508ce1ddc32486f709a648145c5884d092610e421f84b70aae0d5c6f2874b1bae050429e87631bce1adc3968bb08c930d1c3bb81f108ce00cc13f839b1716213424983571bd206844b4439b864e27dc5c58723109a3f7c5c48b93073607c43838b8f091a1bfc6fb439b88ce124c5c682b396c6280a13fc03304fe0e6c406875906be0d449138deb0e461c743b287871bce21e46f486ff0c9247049518c830a160aca324c3511bd237ac3b2872309da1d0442e838f075e) (ReplayFast.packedGroup 6 0x210466e875d169219e45c7893f12762b4417581ad04f209cc05580990542161c5c4848b056e448418b8208854303bc07888af054110ce20a8b3a814b142c4b5887510d221cc79288710dfe1cac39782e501490b6e25b8555082a125434c883a82fb05f416d8a14866715547e942db802e1de4400417d85b605f407b833282fb0b6c0be831f172d05f616d8017172e05f421944b58d4222aa219c0f70a1625ac43a8cdd1692204c08c43c5882a48921c5c555082a125434c8f110cce19847ab42db85b6005c3bc850b0d3e0d144f892810ee213b438e873707160dfc18b8143055220bc94c438b85a61ee447d80e3105d0dee044921285b73fac00bc2db14220b6c00b837b24de2f721bdc0f70ab60b6c00b850b12d61dfc43a8cdd16922e4c18f8b2d15bd0dbe24580771f1d0b6e00b855b05b61dfc6db85430a16285438887eb064e280c18f8b2d13be459426a42db802e156c3bf82db0a86123c07b8f1f0a1625ac43887e506663bc48238acf16e60c9c044831f06fd0cce285896b10ea21a45c28fa312aa0b745e9927917690b6e2a180170ab61dfc24780f71e3e142c4b5887519ba210443488730bd221c43f283330e72411c89383270dee1bfc1b782db06f60c7c1c58b2d15a90e2e18f86f70a163dbc071916511f50dee5688b891ede050c596436f95b625a459643338ab61dfc2a1848f01ee3c7c5718b97063e2cb216dc0771306432c08c42b78dee22645c48fdb2515065e2c3889901c647b20c8c0e3203246d406e8119005e01bc02381fa824f02cc3e140738a72111a00bc073002e2842092c61b086502962a1850b09623efc82a8863007a16bc2eb83d70c1a0e8403fc8311115005e039850b12d621cc4108871109e01fc2478127002e282402a8850802f142c03f8741067625ac43a886910e2213c439882100e6049c0528131063e45d42ab88ed096e23bc29e850b1402049416d86ed0e0a1a9c2e785cd0b82277c77280170322415a093c48f0a861d0409885570dee1bfc50684b70a7a102c0928a0925262142092c40b113210545038a0b015e3f8a076c79910cd01ce1af855b024e2564039812701ee142c4b5887510d201fc07681251dfa2de2076c0ed096e0cec098831f1e861d0418885570a7a191c20f83930a1625ac43a88691082123c4c180f722ea22043918ea1052e1a8c0928ba910c20eac0c840ed81da03dc0928bb881db142c4b5887510d2210424789831dfa337407b8b4910e63c942a1835f1f7e4154071839501da2de402a833281db142c3a0833b12d621d443480a510e2213c7a88131063e0c448ba888106be1c8c7508297052a19e421982810ca608540928ad71f2e03b2092c50b12d621cc2f4854306be156c32a82b70e9a14a438940ed92a62ea45db802f0d46065c93f40a585a60dec397870d0edd01ce093835f0ab62564093850b12d621cc410854300fe0c7c19d917505161d0409885570ab6123c03988ed096e14f420580a513362de2052c4b7067604c418f8f430e820c442ab853d0c8e107c750920d014901ce37f80f70a1625ac43a8cdd10d221c44048f510aa2255438a82dd1fea1b9c15a88fb02f217e403880730fda1fc43dd80ed096a04944318155015e1e6a093c50b12d621d44348871109e3d4403f81310e82155c40e874f024e3bf41b78bf9096e14f420a8bf708f2429c27092650e5d0dbe07b850b12d621d443488730bd221c44278f510a861d040988557091e0e2c25b853d082a0f1405790db214e0554270836e878b21a477e8b7a87173bf45be436f8a522bc2093c07f0e9e207437b812717022f3c4aa88991761049e37e86f90dee142c4b5887519ba03dc5a4886910e2213c4048f51063e0cec8ba828b0e8204c42ab875906be123c1b784b7113214f420a895b015e436c85390f1078a0f0c33e815b02aa0e2c4a48127024a1a024adcbab12aa2dea1b7d2a30f720dbc56d474f8a1625ac4398f250a8601fc098831f0e9d2076285896b01ee21c44278f5100fe04c418f874106763ef4750837b0cf210cc40e88ef11da1ab463048ed850223b2477d175052e1d04750872302620c444408557096e3d0c29e839304c20b3c277810b249a20ba476c35f06652076285896b10e63c942a1874fa26a3efa219c47921b5104605790dc86df1c5416e8a1905690cce91c865282fb038c89b40a58e4649ea03fca0300fe02942ad817d06be0544208417d81ee142c4b5887519ba2d2443488730bd2150c225875906be123c40e80ab02fa3bf41b7865500aa1d343a7919d18360cca1b7cbe515d60d0485c417d891e03dc285896b10ea33745a4886910e6208443888091ea2150c37f86f90dfa10cc4aa87151fea0b7437385f902fa01cc05e8b8b0caa0dbc1c4895a886702ac5c5843320020c9c56890b916e510ce293848f0a86195405f8432903b03dc285896b10e617a441088711ea2150c3ac855102b605542918127024a207443a8cdd10d221c4404850b12aa1c547fa82dd0dce218c2fc817d00e201cc1c59132903b0d7c199881b102a2e2c29485270caa3dac8a340a580fe0d7c2ad8151014a10461c28c12814b142c247856510e617a44108871109e3d443ac835f0a86207447688ef1446289432a8f61081a104485290db0a52049c0928433078a0f0c33e874d014a1be437e8796903b142c247856510ea)) (q (ReplayFast.packedGroup 6 0x25a2578c0990f750a36146843495db0d4c09b90a11e2a13ec8fd4207840e3e343e04aeb8e224602446c17f111a3f2256fc6bb0d723b1a418c415092a3a523ccc8310fd90f4e3cc83d289bb137427183e6942f285c10e41138a22138c08983e6875b145c1d64adb8396454a56cc64504392b562ac812b0321114642787e508a12aae37f8af4952f144c171872e944f1dec1a34a198086067a500c1db205527c671181cf1c0d266e09581668f3308e411a82371add0f4e1e9823d0f310f4e6a7823b1c55003e00783d287370cdc1cd498586be313477a4969863a0df24afc541090a158a07fc4b701fd256e3d082ee88a3114c22884e1212d25662df8624910305bc85f451b90ea1c4407d832b0525104623c841110e2220428d495382e615ca42bc16f1ded17e6125839c8823213c7a884108a37158c2b2851b10ad056623c85f910e205623dcc7b905dd25265558a9688b714e422d403d8a0200f2477c71f21d523b616e8ef291633d3459a48ad8a2644a2290c4750a4105a60b48f528b0b140c2c247738a0e40ba106c17b0419147e869877280770e9c8b985870a2e41ac07180ef0076460c08c42098a3e0822452c44f102700c45ca44d9815e2f220acc0af08f2204c2b2851f0a3613640ac909f2415215e26e88569103147c2b14857815e215c22848678d5a1f0a092c0af08f2204c2b1832710e21dd47a8884f0cf20492428d09116e920ee1d791008f2f42443cb481d8cd6111a40bc48b1ced204e23c85630bf221c2407c66b093e1112400c66b041e0c8412b47c386a243fa3ddc2571f9609423cdc337102d1e6611f8d4c8f2f21c42b14771805a006c079474f81ba2d92398cce5023112ce26684b28e271ce43a94709818e348a382c07716091b0e02191b88d4f41ac92646818f8a33747a888750d011a8e20a92ac889f113c018855b02a205d419d874124721a8c591828117b50b6603a82d88d471de45b34681a412147c800467d80622e92319c0771759185e28688fa889f113c30b81510ab605d40188a1309be21d466e80f7063e04c4286855b0efe2cb43198ae08c2f00c430b463380ea497a30bcbdf0c23284c0288b828967416c22342d985b2047a227c1510ab605d40188611063e0cd4648813109662f2422784790985113e438884f1ea204c418f8335192212cc5098971179203dc23c80af21e2436c8528bb30cf20ef42278ae105d6185a227c50d01ee21d466e88711ea201d42274617893e1d5c30e912f215a1e9a308c1510ab605d418f813100620cdc64884b317be2e0c5e48739015e41622fcc84f1ea202bc0ad815909c640da294c0f702b512ce35084b30565137e286896a8987150c2b144b38a6e12547d486990722102433384410b861b62028c5430a1a0142159c555082a12541598fa8871b038c7b743858d862812173c53f177103468ce80f70a161c4473c80d0856f39d41ee8e828493185c12442a189de0b42124c6110b4d028620c80a0832312e4398417d81c603aa0a9c543041103fe25d870881fb3bf450240ed891e1592075c131114903a607b91d4814b0a743a9403d8a7e130a018c1510ab605d400bc55b02a20d7c00b86b1070a029450480a51406005c0be80a503220a8401880fd09be02940be840f0e22142c2a8854312d61ce43f5887102a61f94295875d071a18cc285896b10ea21a44398f25107e150c4728a0d1f7e415437f80eb007a1cac25980e90baa16bc076403181fa03fc26f840f0e22142c2a8854312d61ce43f5887102a614ac38887390a1625ac43887e50eba21d4420886910e617a42a1831f02620cd464886790c3618cc1c687390e2223944758a0b0d0e104c12486f70df21bf444c8797140e00c47f2852913bd092619a8c910c36282c47588e506be1cbc395874d0bee192c36c849f140e3f9417389df101e14a401882488543005c0be80a503220cd418f855105421c44285896b0e7221c43f2875d0cf2142c4b5887510d221cc2f488710a86283425890550dfe218c3a6872b07ae192c2fb8a07093e1b62150c7110a163244098896b0e7221c47a8884f0fca1d7433c861b0262282c23c90f1214a281c1de88990a2e39f42c692728323103c50040a582fa005c0c8855b06be054435883851716156c1af81510d620e1407b855105421c440528bb88543142c150927701c60adc17288fa856f49dc078831f0262254c2948ad68543103c5bc419181ee05f420787110ab60d7c0a880170d620e1428582a102620c7c0c882b712d61ce43f5887110ea0c9c7a8884f0fca3374648875d169219e430d8b7b159e11e487890a716ee0ef42fc461b892a0b6c1c88fa88bf3127c1d385170baf18741ff42b781ee103c38886b10aa202945be4191802e05f415080f70a1625ac43a8cdd1692064415b92768a530bac19a8c91035a22c414a82c6856f25ac43a8cdd10e2213c7a8831f026203dc07180ef01e223ec08c82d300de01dc15b84d5a3d6145c4a642b7866a324416d88b115b22b5423c80af115a127c1d3851718f106460be87110e72142c4b588710fca1d7433c80f710ea33745a48f510aa2005c358855b06be05441c280a505420c7c19a8c9112be2b6c17581ad11560b1c055819122410a862078b7301ee1c442ad835f02a21ac41c2850b0aa2150c4b587390fd60294438887310ea0c9c7a887e50bd2) (q (ReplayFast.packedGroup 6 0x23d413e88e291eb23d413e892e91eb2aac13e892891e30c84098801b005a03cc0a648bb9c260ce42ad893f02a2255c0148023006202ec0578d951e7e1e0a429c51912a50ce649f833912ca241c429816f09de04dc00d802d23d63cda429c90702de32c4483436190a6235c45d4339920e0d8470988f5067223c44bf833f12aa25da47ec71501f6218a19cc16d1a0e13bc8f583390f461ee47ac48f591ea384c843892a91eb421c49f8e1312ae05b418f88fd11ea47dc0718479206923f619f8e1312ae23f44be871505ba150c23c8e5e91fb24fc0b68e13063e142c624905086c3241c49f894706c24254709895723d6145c47e87110a1611e42b2887510d2337447591eb0a2e0e3c1718a970dee135c071811700ee253247ec50b11fa26a44b582e308e20dbc03b887509ca210466e81131cf50d864ba89471c261c444ab836111ea11e4171892b1cf50d8650c87371c261bfc2a187110a1615846e482a910ea0d848054975a12a25d24d0c6ff134142563a08a18a117029c6c04f3f8e82155c79f49b38dfe26ca7efc1730ae613b41a28fde9ceb1bfc4da4d4b82da39d225cc4b91a953c9e28b885c9d8b1bfc79345d7871e006c1c880230a32175c251908a922f245c02c89aa9bfb3b6c762856d1bf930861ab87231841422e0408400a10f145c8f550338dfe264a801d215237648127fec2d30ebd3fbe28a91ea9e4f1d442f49002903b0e3c1c9881c8baf0e3c1c885190946175a115c5011e4d061e0c3822a88830e3c1c984409fcf1d047b2c5531e7f04c40c84f1d85c61c4445f4a198ab204dc0c8468f83ee2862346c5091fdd15fe346857f0d1d390607b8e408cc719a43314d0983e64aca637c0bf1b452dc605f8c9a876b0ed40a34b5f8a1a47e223bc4770d061142413c5d9040d0a4e149882696b73f9c5be480581ee424416a880491770efc239868321aa421a26ec0770c0212347b288bb117a3cfc15684dc96b305bc5354b5781c603a2598c0f71e3920163e28b7c8fb30e5c4024523962e1f642918287162924c61718b228fb342fc59047018e021bec4984523962e21342918b1888db4264206868308da236405f908a8a47148c440921b16421f647fd8b408fb331bc5928b1b0e7219542a4909911aa17a468445238a3221342918a73217e254c2a4921b14fa29ec90c877b14ea29fc81990990e7229dc46a86ff1ff9148e28c884d0a4642fc4a9921b0ae22d645ab877b16a6119c5ad80af21321f6446c885521bd148e28c855b217e254c02c921b0ef62dc45b68b5f0e7202bc82c828516622d0456582eb1eb5148629084e70a46445283ac52309cd342e2888d0aa0e70efc7df5071815e11d41df80f721822df2836c0d9237139062888077216d140e2a385029c4341b472081c31c4141b60eb81cb1c15419e66c81c3199d41860ed8e428a07140c263505f8a6a052a1dac04907692d8628682d981f60b621a1cb6f05b62d82161c16d0686041a160c5950c49003e16082c3001d00460088ff982e60d1a5a5cb4b08e23fe25a5cb4b08d62d1243bc86b0d151ece3d98877102d416e10f8f2c9b8b192c81e4d31843e010c0cc4231a282299206ac0d5232108be1178d351a6208c469f422fa0b637141178ddaa0b7091c1198dc0a09f063c33a504b844634c2821c3d5010540f681e823f044a371281ecd3f044e34c23e5c0f70a260b8c300848d00ee1f2c5be42938e2a0a4a007c1b9001d137626e8b7ca0771e046a648ed81f623b23ecc7dd11ba1f6442a80af21b11aa63548176a07341fc0a3470f80961c3a81bc07708ea033a818d04909f9114e1df847508a540be206929288a3114488450278a0a1bfc38891a68a3f479428f501d8926110a3e7c47520c9046603b8475077e1f3c08b4113a0ea038c08b81190e52044a808c64b0e25402e43488be8c83190420f5009868e1c1c7464a2782e6289a7fdc31f16793f964a884469fb706140c082c69fa704dc3a083530621082e2ee863504153efe19680f70e913ee601880589f6b16fc3374fa386b602e43ba85370a76119427c816a9e1b151c37f8fb4984306b4786869f18413e4e7fd85609cfb12ac44c84ac8cef0b5c33b47898c5e39f404887889f1f06140c183149f1b05045464f79974a3db65cd8f6b80b22a127b0c919006626fa57ed257162a09ec1408afc9ea724ac4b84f4d8a924a4a78ad1d7131d3c467b680a89e0b48dc5d24ef78dfe2a32779d27d17b53b762ab876325193b2e7958455083d3a869438eda90b300bc04588588b0b0e5c2c246938d2643f273ec5b7048a40aa73bc50d0fd515de3be85769ceb0d0c1c14e358efa45fa70dc34302da0df2361c1ad22721b0c1014dc98a16419a6dbc16f0f4535360b785729a470d64672445188a221c2681c03100653396084885696730d5459c4c7981f60b7408d4c6185aa19da626c71105c61b8260dc0db01e5305e8a187749827199c2d34c0f8a120efc7654a79917229e244acd03112a0d946e44c09866e0872602cd95017e35125fcc01d002a0202115c22b1c36091c1188d4897ef1adc8c243fd87fa021a5f3c7f10ff2082e0d4800704152f4e16a8e34975b170c3124b7d8a223de25bbc32316792d9e3be919296770d0c8e74b39821202e459ac12b02d52c1668083dd1d352bc635c86bd1db918e600a8af084d318e41344969866e) (ReplayFast.packedGroup 6 0x1cee05c873a8f1316ac597422d845a1e22326c3910c9920463a088108d3b10b452b46978b6224aa119c01d04651a4e24c869288b714b422d46918d2e1a4434e80170b4d044e287811292ef12344bb48fd8a2623f2720c5c7209d32a623a8e4096e332a40608b7093930b8c4e342d785ae0b8c4e450a58e4a4232817c66b205d428e03b90a188ea0012846c4f70e3e423284fc13b08323d5a657c0bf195d170e2e18c28a13743ec35e8ea6a1333cb4801506d86b60382790c79524093b767de8edd10bd369605f8da488d315543928f20881b1034234464d8b1e168483640e181c2193279ac3a708910cce79a808b06654196242879688d311a48324c5386ba2524749418d98a6063284ac46b212a47c284bc4b717e23e8284ad0e50ac52b067cf8670957729f45608843157527f64fe8843149542063509062a0f7098c748506d8d2a0e4c88e8016a0c7124c7d447c9826e0d3c8c644c78f92131a830c7770dc9414e336911aa0a33a4c1b28e6897a704cc14f48a391460d4c27d908090230d4c09b8314821f03ec08745f18be225aa0c6c6ad002e2042004c0090a760632423c2d5108e2f4a74ac4a11d2940be36c856d0dad403e9119088987f11d461f42e985d213b42b746a98d523ae27eac48d06c2210428980771fa9402e205845e88db1c4424386550e72152423650079a4a03146c24ff18d7a37c278fc4e51e3d3f7629b8539061d114e34184529f9714dc2214c138cc2304a127c24f1d093a2e24f8e8a9f77199410982569f5b1c5416e926a9f4702e413b483f8a1a1f8c16a80fb11ae236c66e883f023e03342b24f019e0213ec8514f9b82de15d2421c8f11086062a7ccc09f06053e4e04f853c9cb3164471d88d28d531aa43ae4e3582e638d22dcc59f0b2216e271fc183237a094449041d783ae072c0218fca9c5f072471f473b869e1a8439d4d678a1a3e4a6afc2e11de90b7e1708a1305be2e920c8c0170aaa06426a8cd51046a08dc6b84d519c5e08ec6a842c18b1a0b026aec4eb09da17d26adcd5b1cb608ec6af4b5d8d2a09ca5a9c3910726117400b4b4b969608ec11e8d669697358411f8e6686030c045524b4783f21b5a23ecb4b16ba2d4c23e8b468d2b1a8400b86949ab708941118d7299bf356c6ae822519bd35766ad8e59047635726adc23d047e089c6ad4f838b461c7c01782990de93df62ca8725249d04d687981349ecb01445714e558a16157a712d06d10b9088611082371abd384672a8e11044e3892719d07d0c4938666a982251c31385670a8e330442397270ac2271c293d769088d109eb7033406087089eb3162483d4e2382620c42390c6ab0e421f0a534c07714d11dae1a380f28c570c2c31583108007000c41344658a6e1dac23241e183c207647114f438f0215d22d9c5b31f5900f643a886910e63c94284803d07ba1caa776ceed01ee414a79cc5470e720b8c732c7110dfe403c45f463b9cca0d8c73642fd85fa18ea79bc10906aa43d2469d20511a610d278dc5111082337485783e2965f1acc8c24a578b6a00e41d0473f9982031c69d46a5802e1a9435744ff89fe20bc283ca57234214042838a5a889b4814597844c81c31cf439f881101c106d60da82ce9df70bac89c4c8f85d6323a3afc2eb0ebd170e2e185c110b927de4fb8a829c9b14544174e438926405232fc6b70c5a10b432f4e37839e445a70bc1fd03ae2b2a394c5d50b5a078c3948f828b7716ec2c0486f8bba1f023fcc63522a21ae42ea87f910de1a22709c1e322f5382e02181f3010137ae023814c9b5307d40cf4d95808a3c6a6a7c5b1039217643064d4987aa021a684cb230dfe2c72683c5dd00ae339e6f4868a99bf088c6b74c7998f208dc11f82251c2d31e663c8d4f0442357263cc22704723522628c3df20c50b7e16f8ae0989f122c2478c50982f12dc29e4b09890e123c6274a798aaa13c422c853c943321a466e8ff094032a3c7dc8bd6860b28244e3805914250c0e1828302919b1bfc466436f8a220dba4abc82312ad24fe2a3893e93e3144c63c48f18a9223c23aac5110ea9279e28a8a78925708dc500422b8a8208aa119c02912550836119820c8ebb16f43ae49a984963d72349c41b0d250ff60fc83fc88b714cc22d457b8086342204fc09f0af5260e803801692ef143c4c149759fb63e6207ece8501f925962828f3892af0d5c584494d8a1a339a49fc5051fb924de2868dea925f04ec7a1492b804e44b2106c62f04191e2e392878a85c30b8477d48ef865a279a3aec03f0749114e3ae8f7d08a5160e3a188ee8007001c00185831dc524a649481c3039e38da494ce4d03b6382a0e5c1cb1252078c0f08cde9253072c66c81e51c85072e0e581cd039e33c20ebc1d70386072c4f841d79252075c83049299c0e078c70648fb8ab214f427a816491eb060c00a8029013204d20cccfbb0332162c00a821c91e311bc81748bb85123e6c3e0485b95621bfc55947619e0213ec451433986b61ab405c851f1f461d8460b4017917624fc19c8e1310b62594475857910ea337400b884b01c6142c47d8c7905a63d6c49b485b90b624fa3aac4750ea922ee49f833902a2384c4ab85a10052163c01188bb11e226547b28fef0e821c0c4c986ff00b202ec4c880af1b5e1e042508da90bae11d44c748f19176259449f8f650e823fbc47883391c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321464480a90eba023c049853f0a5618c434542539c6216f401c8580845b35cc04a89e31d4608a411680030ab6129c637804300ba24d40fb8084845b08a44f18d73012a01bc001825b1d5a10b411f8b450a121ac475185b50ab6129c05f88170896368c43a8457126a210475785f70c5a197c1f38893078221da114c9e31d46000c2ad84ae841b178c0fb862283f3087c339417981923402099c42b085a3a8c04fc3f31d3500461338da2800704cc0fc800300223e4404380959a02031c6b940118022430457e4011841e47d40988c8719163e842e58250800704cc0fc8003002205e404a8b151ab6004458a821b013e3ab41148818813f08fc6b9409583f204cc0018179038204c46438c8b041a3e7c04a8e5b0cea17242e58e9b1c62424c12987de812b04c46438c8b1f3e08a40e080951d2604c450f88191c62321c6458f9f0f263e440e086750c32171c2e490171d62481474d809f02ee14f43ef83091fb23984371828f06520cac55e40958262321c6458f9f045a0254114c5cb0ce9025672d8e31045219d42e48e9b02ee1f7c7bd8095117508b613182651f32126c8b8420d826607e40018f910d620704756820d052641440e086b1041a35cc05f8da3018e099c5a38d00841b3ab472d822d1c623e0474d820d1ae508b61168d728527321c6458f99089628020bcc6b10382087c1078e5b02f20a243fd82539ef621fc6b94179841e094c6489051246205e43a18ead0cd22d740f4825084a70d241494003826607e4001817323b9000e00181c10262321c6458a9b043e083c91c8e5b153a28e4756825310f63dec3fd82890d6e1afc84d8eaf1d4607b42f187db1e612a761078a9d14723ab254ece5b043e0704325887b04a63dec3fd82890d7a1adc7538eaf03ee09bc7914a9b962a19cc61d8eac8007287c14982a51f7a0d240d69051000609f41438b6d14f628ec4fd40039c96070410f820f246205e49038e5b0e8a3ab47c48fb50b52065475380031c6128e60988c8719163e84517c19504a1280613182651b463abc35b8a0082f3396c10f864b10f6094c3fb81e903ea07cc3f78e4b1d4e05e46804a0184ca09747578e4b0c5a341a45dcda31dce09bc31a8eae8f8309146b945e193922a4a008c17300220e1a23ed25b17650a4e1af82ef130a39a2099c133140207e41498fd7067e3e5405a88bb0bc23e541a582a50d6207040d68e4b145e11f41ea861d1d4e17643e087f110da353c3068e310b5e3cb474d447d894e3a8c13e847c945f324432687c9041e481c3a1869b0d2a198c51745e194ae0bd47344293826628040fc8d4b17420d3c749864f16fe0cac5ec4133940207e40998f95052504ce0fc8a0116aa0a4c098834f0172083c099862a80b7178402d81a883f307e450f8b9091770a943588c39188211bc75184a7147207040d6861d1c963a9c2ec88ba947328e457d80751a020fec0408ea700863ffa519c075160528be0ca825294472c147534a1f82de37722aec12b06710a4e2558ea3052631742378c62852712ac7518487181907e65178f03216e0a4c2ae81f9143e3e445118a3b1466302c5df8c2d20e63072534c4e11f7d28ee07b805905c640fc5e04a33893628b675189e3819635ca4e1ca3100f2278a0fcc1f9153917fe51689cf00f2270a0fcc2a51f22271c54f80771a02021c0d68e4b04fa2a4c0e082e31cd207e40f98ea71c6217ec2ff87c10fda1f848158d7291772a9445d455d8526157485b4a2d80ea29a2149c29318a630ac51d48fd81f60b545ad8368852742dc3c88f9111fa28cc511829318162fb460e82d520e10a4e02c8be506520a4a511ca2d00b2288a519ca3315362d8c6004a9b953601646179071186d2a6e6199071188523f63c88c89190a3e4447e8ab305de39a417182d515352ace6448c851f221e4447e89db05ae309a47ec9cd15662a6455788fd1559317e62f805918d13ffe0ed8e309e074304608cc11151d2c0e03b8b0298570d747818e9294772ad41ae8a9922ba3a4a519ca3300b228ea613c2ef1cd12af655e8ac5072e2ae2552c0a71ae528be6ee8c27145e05cc5524c27945e309c6ee4b558ce62d547564c2782e630466088059184d30362558c5908f63a8a4e8c9d113aa0e5c4e74a2f9ffe2a7450fcb9b00b230024f0c5490e2501ee03d89e1153d01ee50f9141181a0cb403d8a2e943f42cc50f4bff954e2ffc6154c15a18a30525ffc32d17fd43161968bfaa18305cc6ee50b782ea37725b4c2631d251ea63d49150940337745008bba94b729244eb805914b52d5685b8b690caa2d5285cc6450e8d3b1638887391d89399639c8bfd1cca30026dac2371b6942de32b865d18b923f68e883bf11fa1f12560cbf1158130ee32b865d18750a3639c8435051a1bdc88988caa16b102c88250b380ee01d457b4d6199d2031c6b0508d863a447a24cc8ed11ad114e24c908d25510d86300850f091a1c442298361077e210406083e68fb7115c138472596262c4442f80af0d5a2c6a0dac72503690b2616487da852703ec171829306d142be31286d8a14f065412d4de98bba06a46f48688a09f181c62b502f844a34d2738ce7106c639a27a0d02f076106c60d88b5c91430cac45080fb05253b2e1b48f41152d27ae03b807913d5278603b807913c138fe2998eca965f3bdc5494a5786be0b7a495c17f1c7d) (ReplayFast.packedGroup 6 0x822344ca31146a02bc23a8709195919de7828707140a18d403b8b988c6b0014318c0cb1949186e25085871e0a281428980f7173e153e388854f0a8e1f442fb8ec4876b41cc5e4418b8faa17a45df818b1645034e0698b95040b0c8413e8b2281a708141da80d3217e1ddc3be86310942126c00b812b0c3639640a3882916e1186e6468c1f0e0e186c6e9463183e21c1c60f828c840b0ed406990bf0efa0c5c31884a10daa18d419087a3130a0bbc102865f1e72228413e8b2a840b426410292568cbf1c445048a0d114e281a31ac7390e22280c17188a10dc20c9c67282ef17c632e2318c73903e215fc193862f9e1a313450646239972186e79782ee8c133e9c54b45cd93963ce455143b5876a034c3bb8033152916de39c8a6b1512210c54544c78a922ee21dac77d01a600cc85f84c709421b541da832115050ed618b8033098e119c39c8677064a04c41da909904fa495c4228a6c876b00cc3838ef7076a37f46648ded04fa0f7429144c783e21c1c77b828d999203346fb41b38a0a1bfc2a384c681a705bc2b58777027e050c06985b70642280c5cb809b862e0b8c28985530e723ce46268327065a2524551828309a210d4417828d14ce173488086e90a92305c0d98aa10136105405d45b781a61ddc2db83e90ad6050c1718513027e154c18b87391e72313433b8327065a495c13e8a6d14de23fc53b81ad096e134421a9099105e0a340ff85cd22021ba414b85490d920c54539861b0271034e3bb80d30642280c3048b968c1703140658c988c130b8c18b87110e7248a437040d38eee16dc06983e88b7b1bdc21a8c1e81a7050c2b583170e723ce46268677064e0cb492b827d14ee29b481684d1035a1b2406945b784fa27b22dac07719e916c6823873911aa17a42958b9e8b5728f47868a368b032ad402c8c3c8aff05bc42b84ef0ae114ae2a38e62885705bc8208570884b0c9c78644098e0a27a21fdc9eb160d0fc66188c3518660f7e2a386ff0a0a231a14dc5890b2619d2070c6ad002e060c07040df81be0a6a1ebc3d707bd0f9e0218fc887bf0f7c69042cd8b7e0b321efc0c51ad90f6e00e916687af032c05f8d9e8783320411b8c72876f34a46b584c11ae10b367d282cc874b1ba494743a18c5a37a21cec3a71e950e265eb82dd141d0b3691e876c85473a3c0648d6885270f54257408f8d6e023a147c05f116d094e2468b08848b2c0403b89e4845b08b474b83df19f108b61ec83db19f9038613280e083b740547c0409f83b6027a114c55920610836824816284171e641d241db819a031c6b641d986121bcc15141a7915e0b320bdd06309d6223a0bcc04b088d04e604c80d78176024c3d640a3961a0fc4847409f9942032c005409380ca02ea047cf9d1b9502160428cd103ca38a2042c1db03b233f203fc3d5095100fe2de803f074201fc6a7403787aa0eda008c5dd19ce4552003c18308122b62001ca2d012a001c00880430252004400380950086000c6b9843f1d3600e421080371d5e028c75385af011e396c04880a901ae1eac1ea87ef010a392c71b8092811f00dc757817b1ae500de00880070b96025402180031ae610fc74d8039084200dc72d824b033a07cc09c826318dd00de04887a90151001e00880031ae610fc74d8819000e1eac7b38252800f001c7578011000620646b9843f1d3600e421080bf0152368c0488036800f004400188191c6235cc21f8e9b0072108412987df0fce3ecc3d780bf0152368c00380911cb6097c72581c3227d00460088a2c806f099c72d40119d5a05e475385ab0d7a004404a8003084235cc11f808f013e3abc0428e4b039e176401b8e5b02f7099c637409f9d5a000c04a801102f235cc047823f1d4e1af4210862d0baa1e24449879d1f663dec43587ff010a392c0e78e37041621bc34482891b46396c1958b68810b010c03081eb0109023e04a808f013d05e6008868f0129028e1fd80a2806f18bc8b78be680233ab46b98e31006e08e42db8003084216043ef87e91ef61e740d380bf17ee004209cd05106fe2c52099c3f11f01028e365820c800316c42ec8d4f1112222c7d987e1035200047714045890a313a001c0031d3601146b9809507e6028a046c1791ae5000e0228d73012a0234021808f1d5a04a4022809507aa02346b9808f1d5a28b41fd8ea70b5e119c01c83890006156c0998e5b02f6024406b8541017e368c1148eaf0d7218d42ea91510ff21fdc09c88331ebe453430483a30e2e078c37d8e5e8267010c2fc408f87aa04cc2da869d047e177c06580d7017e225c75180911b46023c72d40119d5e004472d408d812a35cc02283d50006156c71885bd011a3ab40658ea307f63a9c34b81db0fd221b405f914d1b463abc114c6c723e5035e01c8f1107410236718803907aa04cc34e82450bbe20e444b87b1015202440468e5b1b46023c051c0cb1d45023e1fd82671d4e1e2475740459ae602540478e9b008a028a047c0951ae6035c0474129843e0e7206bc043014702fc049d0a91b45023e11486b1045a35cc001855b1c6220642de82530fbe1f9c3f48f671ef621ac3d785df10da032c75186d10d8e129c7538eaf0896076c2ea914d0c160f5c28480bf1b46321464488171bba21c443a8031011e150421280a322a2396c1318e930afe1c443ad84e70a56035c094408f8072)) (q (ReplayFast.packedGroup 6 0x594190865909420bfa32cc27d13f50bfe23a80811e26484417f4425862e02040b289db13ba2764250908f13aa17841ef41659f3635340b7812b094213bc28a816514c229542128a5e8c5f02047898317148e290c2508a45211e3e6c52084e9139d173617e8b9c8b8736bc05f8d8e88fb1ee41c28e8c8413082423e875c8b7b02041a385ab02861d0c72645ab8102154c84783470a2a04fc0a18c170872134223ec2870411034e04080d2841302042a9847d04120d1c28a813f0286134421a8439075e131e8808c168413131c104847d0926020478987071de6363c5d880771a360f6c86780bf1b5d15f67de87071de60bbc4c28e8c88fb082404085750286423c2be870708f915fe05f80cb1b550826040820909421b9427682e91d3a153629b880285ff02bc23a8d111b560f6c8674209898e08245ee84c704120c5c39c8ba30f4a0c845ff8c4d17b50826040917f07f2050c250908f1e2608245cb8b87062e0bfc5ca42098102423c383820917be16f423eced10196363a104c47d04122e9223ec7390e0e0c5c23e82051e7231341968abf165e11d4768447d8e7211f45d983df189a0cb455b452192921962263c08102de3e6c2508d4d0a2a11b677990c288533fa408b43f98102223c275908087d303dc68542fd877e11d42a6851301ee02bc8388ca920f21c9c29040d38d5a05ea040c0d301020bf450241478a8e131a069c2fd01a602045d18b8701020bf434e40d381020bf4069855b04fe3de4069827f0eee020417e8147174e2e945c38209950a1ce47828317210a08245ba8327173e1ce418b83df0a560b4c17088c5035a23243f282fb105a422204dc55301350206143808086f314140414081810215fa192cbc1152a01645ef4081864a1ddc0408b96828f1284069851503e2050c21a84d1105e161c0a390aa864b0c843bb808107d109fe0b788810419026e24e827e8103026c0408b94828f1ba4282409b840a02060a384290e221d6417e80d3062e1e0404090bf0e7200cc17f89c90a2a22e40f886e1010642a4366832700c209e2040c1470852034c2ad83170ad6050c39c82ff117210d441786e90a0a020c2c385ab01a60c5c21481470eb20bfc0a184350ad620bc37488b90a0a020c1bc80811c760bf41928553027e12e4193832d129248d404d89ca85ff1ce417f862e862b09f438242ff865a17320a3c75905fa034c2a981310f020c5485f9039028e12dc28a81f10762126c36682ff2311051e0698131062a0bf43ac8781217e1f4c0a3431585fa1d643c083210852034c2b5814308da12dc45c843509a220bc0c787430dda1ba428280830b0e0fe41bc8e41062916ae626875a862b04c42a98fb705fe466c18a83490219141602f80631e7911b618b846d05c6178450684e9865a3c32236c73906421c4418b83df0dc20cb413e8a7688531d640b782fd01a6083485f8780841b04ac106802320710836095903907b6004c010805d04190de62c38553242a279c1f7819a85fb0bf43be928885fb0bf4191831f0ef60a045a142fd86460c7c3be877b06ee0de406983170df61414274884d243610a417e8bb908da2f0a274c5530b862e3a17ec553096e14540f890990b560f541f98523240a063c27482fd18f1170e28a90990b55141639c85050a8e14ac76288c50fca1ae484445ab917212dc043808320ae017c2e140d38f1216ac069870917451e2638485ab0ebb1a745c3475b938e1c5e02c8a088e130c8c18f80d317260a04589470593e6271237dc32305022c8a1b0c73906c11bce06b8b70870b0e1477a469d86421a72375cd83018e343a2c0c58118951b8e29a879e8d9734dc0638cbc8d3b0a0458a46999972031c69946598cb2300a34bcb99173a41c4502468b896e2b0232cc8ef0cb11a2678287c68cef099c9004659a2ba2a6231ac715201918ce37f8bb88c3709f453545ab850e16aa2dac7071972374c7a486ff0c6516c64e38033142516ae069857f97260c843d242ff85fe3e4a2bec6f7086a3bca2a7c65513c1116e2f489e087e30d7c3c043ab843e0c9217cc4870cb2422a164c12b0e820d4c3b088fb08b6266a159c3ab08a506ce0d98c34851b106474a41118d8a2d4a069c0d30efa2e9406987770efa04445d341b38dfe2334792857d116a232c77e852b17e61e8c743411181a61df40888321170d04d62d8832719ca2dd416e8e6517f615145fe41118efa034c088877703662814095888102de2c54146849b0da6005c1598325213239640a38c7901de03c417c813485670c5c1928f050e0e1e8c1778b7505ba16d41f8428d82de0c5c2bf81f1064e16c20d9c16f062e12842bf81f1064e16ac250857f064e05bc1d884eb03e2220418b8739208e23542f4852b186201dc2509081187e0012088c1110642034c3be8b868223034c3be81110ab63db2088c4a101a61df414689cd022242fc1d88aad09d601dc840800508ea2aba088c77d01a6243c48584a1062e15ac09f814302222ab403b800508ea2abc20a86a11fda1a641598c130dd610d442d86348223144c39c85871562216c0d9854f0a560444164428d8942034c3be861b03e23c14383828c8c37034c3be856b027e050c2508b150aa60c5c192861b0cee12dc7f79099105e10d490a85a30e861ba43ca82db18f204e43448b9921462e72104c0f70e721c4473c8f07118a) (q (ReplayFast.packedGroup 6 0x22c188431d863a0cec3a0862a8c07317c56342e78a820b9a2bbca8f1ba22f5a178cc23185a140429f85b681db022434e867f01da1e841758ad0857f1df41a340ed8c0603b40b9867f172219fc37440ed8382180c07683230cfe1b340e082f10dd230442bb877d010e0d1c1c18707172a4a6415f8d1b039a3942374c50d12d621d466e8b9524ea2a0a366c66b1bc63f92076c323167a03b234ec33f05e103b607687a105d62b84076828517b51a5e3de8bbc801f003c44840ed8c0603b40b987a105d619fc34b8ad10d3a0a14553469d8a2a156c02c83e5171621345c446978c061e84175867f15062e4c56880f7253222b2301c67f140503b63d0869705a60c8c17580ed15ba0a145ea40ed8a86180c5328a9101da123c78f46978f420bac4ef82851421180e0188c490c2d03b628586031fee03b2346c5390885147e21f825a827704ec012851e8cff0c7410780890cf703ac3dd804704a119de6c5874b1b1d19ce2a0848523b1197e38887390dfe48fc45f465982020cbc6778ef08c5700a400e8015004a18aa326c54300ea186a31aca6314364194525462f9002292210bc44f24b906d6648825704b6085410b81930b4e22bc0da462b9922216230dc50d01ee3f4490445f18a1a03dc39892088b7b18dc35745b78ac221c4554909117d916d68488b728aeb0cdc2ba45ab8efe443a2cdc34b1921161678c8b9c8afb483c66544e9832e2ec2254c4ed0e3a20ba0d1c4e9034612a22bac31d06fd147e10a862a8a3b4224893867f0cf61bf437c8f5e89d303ec7d644d18ec219dc7e940a58a8602920e4c5450b09023e0e6808e8003072400044a985ba18d21c2c9850709028e0518f8088fb208c61044758b4a1932236c027213d115619e8c8e889b150484a44298b423e0a0ebc1c103ad10962268e7c87f302e400b90f287d71d1488c43b3a37a10dc1e943158a2e23b217fcf1b10e90ba67a888068593340c61642218442386214ec4710d1a31f4812427f8a8617c2104c077022508164af829d12be121443988210a3904fe2a18dc5014904d603b848b022502960528578821b123403b886910823374089897681a70d6c35680b90a3d020632e8d8880130024069810d010205cc2ba813512a613b4429914509510436004813501023f7a004c009010204d40698553096e423c1a3851502de04fc0a1882f09a2166c38e873d0eda1dbc29e84551c7e466c00e80151bce0fac79e835702190026102800904fe2e52004c009040a082413fc707010204d47de827f01a60c843398081026a3ef417789850afa227c74442098ab6034c5c5805915220a1c5424009810204d40b7800922fa083417782091dea3d2467b420981a605bc09a82c9010245f41068009041109fe782847c840b02047c881350f22034c2ad820505de09fc18a898505d2284c5d98bc920e22a4a174c2ff05d10c5654283850d2d0bfe4c2870700b22cbc74642e997522a2450482fd176d09fe04080d3026a08141778f9102de0b2413f82ff130a08242da8a1284130ba410442ff85de0e1434442e99616280a104c2ef1732496c2da8a20840b156c7de800917162e540d9c059150500260b7800882cb3f5c5e9415b995e329a09ac13501023fe40ad813501a60c8c5df8b2317a2029c32e81730102214c0698d3f076634e45d9415b8366056c09a80810ab6059452c817310a6016460f8c550e0e2b1403b820d1a3506ce0ad81350102156c18b816512a60c8c02c84ef036623143f29047064e215c54641b38a921ce438987510cba34220b2c13501021c1c37f8a5c82b7034c09a808102e61c1c8e68bb8826b08245d28209140a08240b281bb0102081410481650376034c040855b062e056c09a85811a9a05bc28c81b282b72ac46a6816f0a3208345858c30826b056c10481650376034c18b813515090826104815b172908260ad8a0302b6034c040831704120d1c0b7855b14762a0a104c7070ab628ec1748c1f04123812174cf39171d062e9028435072a038c2148c7a82b7056c5d2815b0102034c2ad816500b2062c102c34702de2a120c5c55b1ef248dc383816f1c0905960698b9a82b70814190815b01a6020418b82870ab605940c58bc114c2016417f82e883172844388855b1f22282402c8a0b0936423c7cd89d113aa178449f41658ab628ec0b28bc105d20bfc339880d03162b2217fc49b17950ba67cd8a9482cb156c51d816505d2126c3d242e99f36186a104c16f1529062e0b78e0282b70c84069808104122f7c39c89fd0e72112c1748abb01ee02bc196818b02b50ba66a6816f09de32c2104c32101a602042ad831704122f046468059152a05bc6db8dce8413112c2ad8165062a35346db85150a32261432f41658e72156c51d8c4d064e16dc6a684ef10ad034e0698e35010205cc1a3832308da02041a387071c0a0a0468440d384122814143816504120ba4508808107f2034c78984251442128417f8a2485d302040b285bd0afa1284174442581023c4c4ed89cf13b2274c2508475211e41744ea43f99f3605bc78084a11455059618b8081041210940b28493211e0fe45308a5f09d229520b2c08102ca0d1c28a85ab0286134441d843482cb0824212831702ca293c52884e9149905961048425062e02040b2862f0cb20bfc2508a6114be2ffc7868a548cb318bc21283170102) (ReplayFast.packedGroup 6 0x14544fd8b6f16622e02007c09b162a05cc29183d5213207c415f851512a6156c02c8553096e2c644a582011596021c31487f502ba01e40078cf08403026c58a82eb02e6148c1ea909903e20afc28a91eb0012154c25b894b066a03c40a58951025e0cec2128343004241fc100434385d622bc61490568677063c25943358012053a04dc33b066a00cc1af85150ab647ac02c8131068224b45e089ff01ee0b8c1c48b3301362d4483887cb0685026e0cb870d01350e2619a803302a20d7c19d855b068227fc02c8bc1125a04c428a91eb065223b414387d716de14a416d9242868304c428a80090aa612dc3a0879306a214f4188830f0d160d0400484b706a224bc390879321320bbc1c4871d0dda1f0c90282611c2e219c1ce864087133b947264341801212dc1a8892f0e823c2409887210a2a47ac76e87a71f7a0ebc2b684488677156c02c8515066a2cdc5a19061050e2cfa19ac83d11ae337446d826b13da0cb407b9252864700240b7835309a10bc6178830c863b1acc35a8ec686372b7c76c86c11d9d0c3676086bb0d7e3b4a178c6b90d823b2214ec29d017e03146b2429d9b3a032c68f4297882e1112129c36b2079085e69a82351a59072e2e09272836b3cb4712415d947e2c8a0abc73904fd048e5ef8611152504764818907005d03b61c48b7e81cf2f1c3c68bb0808b011408e407381da01cc073832302e64a6a08ec25318ae120462e410d8e32139c84e407380e62e5408680e7064603b419a8fdb041e47a414b811d035a28bc5ae411d841e19ea086c15d05e201ce08e80e7067e01cc0868123151d043608e8031021a055a0a0cf6f04122a1a086c0e70a1604744b588730bd200c42a1810d067e0a94191821f06be083c54a86e90662206c40a831b0cfd0436073833f021a2a3c08e8073021a048e7dc8bba80e701cc073833f151e048c0da814100e6039c19180ed141e443c3bf866b10621a7460c82fd180d048e0a08122836b050403980e717221c1c19180ed066a03ac2c18771236a40642ed877f0cd6096c0da80471f62223422382951fb9050614e80e7028248e407683411fb60c8c10b8073023a072c18e8627010e28cc7d5830d161e413c678431d86821c8c7cb88c9035a11543af85950dda13bc7a3907f09a50c36313808714663eac66a8cf0839722646fd81ca853b01cc50741cb896e1c8c2ab8899074e161c430813d0832440c29e873d07e905060738073172203b41a08fdb064644ac075885f1e7e0a5c14a80f30082011c12d90530bde178c0fd81cb15b901ce08e832300620434039815d0cd620c412d869d0282039c19e833f0a1625ac43887e50a862a1c54a8a8b00ee133c844829d14ca19e42fb8193205a42a480f41418062039c19f89c6824720040ae40738646048c0a0830d0cd6096c7bf80730892053423380e3206a2e3a0a0c1230a1625ac4398f2506460c3424f834501c605045c7430d821a0576073832301da16aa091c50b023a25ac4398f250062039c19f830c821b142c08e896b10ea00c4073833f0646085c091815d138e2a1c0868a9082bb039c08e8031067e0574285896b10e63c94186c0eb01c63e32091c0e7023a00c4091815c842f03b4950415d823a00c40abc0e7067e2a0a091c0ed06823f6c39185570a1625ac4398f25067e0c740758f3f01c621847c6411d81ce0c8c31540e782ae03b4073817312d22dca073cb7701ce055c19181730296048c92e82170ef60474616830d152504761918173029e038c07d80ed05ba144c0ae837d0d320c9c037811d21d105761918173042e1dec92e8b9681cf284c0ab80e70ab61d6a073c15701ce284c0b980ed0646053c50a80e30296048c1be832721d2258446d826b067614544a589c7020226240ae433b861a2752073c17306461dec10b40e581ce03943c7421781da0e1a0adc15b0182031c692415796ee055c5eb8157042e284c19d850d0a8616dc616421782ae2f5c19d81570a86085c2868730842f276c10b8634868b10c40a6433b82ae0bc691c8b9482af2ddc0ab832305e22fa4098879b01d50bc60ab8a8f05e2055c1a28b9105ba15d2178c34502ae275c02c8a290c5e1b320abc1571502055c1a283230062141c19d415785e2055c32c82dd064603b4018837d064e24dc07181490246253a0abc9c702ae0d161a28b7f064603b494882f1068a283c07d82dd0e2a48e46088c25032e13746034345868a180c540434585e20d1430186598a1625544b58875062a2a1a301c323006203b47d74345864603b41a2837d0062271a2bac323066e15d48f4877f0516200432c86028a0f0c9c6e4833717dd10c633590f885e31c9c178816d0a0e10c45eb850705e205b4393843123822dfc5078a8f16d62f62218c4310e63150c2b088710fca2a4c5c18ef117bd1c9e91c82f102da2e445ca84318062271c546915715010bc619180ed1c360c8c39380ed070e1dfc218837d064e0cdc60882f10e8a1cc2218c14b0cd620740a784311fca40640248f288e8b2a0c2078b968e6337245f7472781da0c8c7d747098efa2cb2382c07d143906d685381b48df743a446b886919ba202c0d146e99526372454a46cd8efe15d217bc2f71a151a7624f8f348bb703b484644e78bb6139a2bac0ed0ae90eb604391fd20de0eb233fd01104ad18ae076929a867703b41be408b8e82)))) (q (q (ReplayFast.packedGroup 6 0x16743378787050e26fc4da82ff135a142c6818ebf1dbe109c2af891910ea034c43489c11e3a23e21a6c633135d0c8e0a985430a162d4c233855f10ea21a474283230456261c42f897c864725fc42f897a82fb093c2ce858f1d8619c400d8393064622742338f5312e216842c787030b2e187c01e87871db6054c2a1850b0abe21cc792834d136a2694281817d13150d363008287131d054e01e899502a60a1c4dd4153849e0cec23a89ab137a26cc01e85a10b1e1c0c2ce89bb0cde1e1c669403d807a02044de89b300e616842c78703002e16742cb8153049e19c422084911da9054e01e8081137a26cc039800f0b42163c381859d135619d40538d88810301cc00786570cba26ec12789aa807b01cc2ce858f007a19c40a9877f069a249c040434d8b3a163c3388ec285ff39d44df415380e600f4014801b0b3a163c33885a1002e00b401182ff232a1ab4895885f053d02062d0858f0e063d4c76f403d80e616842c780170036167401685a5072200a4011803d1dde1a443bc86752502465417f403d802e0e4c912824f010201cc007859d0b1e19d401e8055871e26dc1a689ae807b01cc00d90c70a86003c2d0858f0e06008c245855f10e617a402a8bb913621bfc39c871102a600f43a682470106329202ac073001e3d4c02a408180e6003c2d0858f0e0616744d389a1049e19d44cf80a701010d3605392028687005c106c49b04190d06095816f05cd0cee48b89bc866b005c1c9839108be02ac2ad801b0046020c1c78175122201dc245824f1eaa033c65f89130da610b46624323802e0e3c1c9919e862b099c12b42ff80e6003c00d858f1f0a31e2173c00902950b0e91c800e84af337c12b800e857f005c1c78393203909661738562849f005c24a820d8d422d4a0c3d02f1b81047e29c849d088502a612c8187001f2c4c054831f023e003c054831f162a156c15f89ed16460a1c590882303220c54588419182621d040c883531f1e0c7c0839227028612a2060c50b049e15e2054c9ed01522c94589813101820a94007834d10be324c1338f0f041a0d7c16184b7125e3b7417f88a514d50bfe58980c1069a0834007854310960df407182d305d645b46b342c38ca61c1c6848d930e4a29aa106cb1301823c3c08fc00f0ab62c540ba820c81f304c4227814a818303e458a8b1105860bfc060832914dd030607c8b1105860bfc58a8a6f05aa03ec007850d0d02047c06080cd18e10c568ab8b1c85ff0afc1a8800f0ab603e41618175162a0bbc44a42c3857e2c4c7e98aed06b6324409583eb0672005c07c8b1516220b5407d800f0a1a156c4b5887519ba047c0378787244e1a7c7d288a304be495c30c820185de080a07cc35f001e143410080f902da194c5368a7d12d6255443a831514e10806007820101f10afe0548b2481f32c8c007850d12d621d466e814f01c627c458840a98586003c59180a9162a1cb44f640a9801e0b0c591871101f202a458e89ed01ee2c4c42580e3057e3f1c4a6836f0dee2c6444c8b16857f0b0c591800f13da2c4c18f80d1064e0bfc07cc0f9057d044e28680770916205c43a886910823374089913a858729ac07cc9ed01f202a458e892102bb05b40958b3b002e0b0a07ccb1516461c44007850d01522c746e4896b065621d4492892116222c4c434884119ba3f5c59c80b1152e02d458d86f708f236cc1048b1681cb143441f851b234502a60548b1301f21e8c0ae8b15001e140429f856110e21f9407291df13dd03960548b1301f21e8c07240f994d6057458a80a900662c8a054c9ed01520396007815d162a2c441958b5e81532c4c15f8b39064627b47eb80ab001e140429f856110fa1edc43a8cdd108221c4427815d162a2c6c58b8923123e40dc2068471077e3f8c03b841307c60e6449880a916fa359c3d580f901c90c8e4f68b1b07aa3f5c055800f08f2057458a800f08ee140429f856110ea21a422886850d0e248c48f8b230e22491454b925703821c0215fc00f14d608060188b2282bb12fc1af8653235a2c4a007cb1f0012080458a81731646057415f80e3001e25848d4832705ff0b4c1be42bf963e080458a8173066908061008b22801f003c5924201801e2c944f682e3163e057455591a9204e038c193832b040229bc6728b26840300240988b590291003e58f8201162a003c3bb85d2841b2c8c0198a6a801f27b458f8201057e2c54498820d001e0d045a0420d9a121c1c1068e8c857f2c541a389311a124024106c2ef1f7a2c4a100cb1f02e6289c3bd87071a1238120c5c077102e122c17f415d801e2c7204dc83d15ea235c37b8cdd16ae10d2007c09b0a4605bc0078a6a8137026c51389ed162a0a1c28a8b1507ca2b2c17180770136143c007815d14f641843c88a7314ea062c37b907708fa29b20aec3231625026e0078a6b013627b4590816f02b905c624c91de82bb057458a82e300ee0f54106862282bb05c415f409b801e1454358809b138a40ec47188e10585026e007809b02ba1c4426e82e3162a05c4535415d82de29fa04dc6b1068e1e0404d83d51cb214548f5800f058629aa04dc5151296005c35883470f02003c58d8fd5125a0b0c53f400f8a2a156c04d8b1500b205cc5138523001e2c644a5815d0c02080403b82fd21062ca2100c9ff06c227d20aec09b162a05cc00782bf144e) (ReplayFast.packedGroup 6 0x5c6d94249802e0922127c0170f99090e00b838a845b005c7ab422b802e3f0a110c01705b5083e00b924c841b005c8ac41df802e22ba0b4c01702d1041e00b810683bb005c3d341c7802e3e920e2c01718d506a600b8f708333005c7944181802e169a017c017005d05f600b80190e0e13343534163845a33ea0a9c24302a633cc0e28ce082a707740e38e44824b04940ef8e2e824b38240e98e1c8117005c045411d85362562088c00f0332094a07dc20f001d039e1708a5715fd035618f80091721034e0698e311aa6091c71e40d381a61f0475640d38486034a04ec09d0295034e1208d8a810737641238d3a804f0c7c039812b133623d4013405581020154237847918b9020623d8487091e316202acc63090a316a01ec4ed09ee101421f8406804f3d8c1318ad911f5006600c89431276009c01e89031a0625b201ec02703060614408897311ce1ce4286896b10e21f943f189330b3600ae190803c804f258c004892a80330154040836d00e6060c0c080190b7209ca00cc0170b3e00ac02a808106ee006401385910b460db44ba8073001e060c0bf81851c220e7c70a82a7126502060bf8073001e060c110405580e6003c0c1817f237900b601680d3152100b6508808317ba01545ed87110059015606a8081174500b60418bdd01aa2e8c02a802d17aa0cb482288db172609ac1a48529170202bc40280e681ab00b45ea80092509020e0168bd501062e8c3bd80d315222f6c4a98853142213b45d882fd228a2f1a041c0d301062a42069c02d06822f52041c08300a9020602a808117ba020e1a88b9281031d641f8405580aa2f7413e800f172602040758a11065a03dc0168bd501c6020c5e3878d1762342c3e28e7917b5020e196802d17aa02bc3aa852917621f7478988dd177a29a4822408180aa0fc2038d231001d01565c98741246200f2022d239007b09f40074033801205bc8fb402d97b6005c01e8bdd005a2a440198ba3142214344b382e301ca2e040848b3906aa2cd45e380b5016211e42b2887510d2210466e913b0dee3bcc6d98209176100f601e802d152100f60198ba314222f6c171850d0a9604ac19c8bc708f215944388875101221a466e803d170203ec4f88efd0dce1c544aa8ff516c2038c37b8071176216b47b78bcf0962218c1e1860d11123ecc7ec81a901aa0ad201ec0330ab600345c94033805a2a442118a1106be2f6c07d855b0d2e0b748ab871512aa13a45e7402d972600b45ee8033063e156c5ed877f00623724193884b0702038c1698617142100b62a180330e8244ac5ed80311096037490e802c80672e8c6818bda805b04944338bc68053005c0c1916080470dac12b401b8642003a00bc02d08ea00f400d802323d6145c04184ef1fde005c014897102ea0cec2a18033121e263c479895500ee133c4bc8ccb0c3624747fe8782806700a401e8fef12e2005c19d857910fa1edc0ba801b004647ac28b8083005a00cc46f8911066a2c2a016c03d1fde005c014803d0f0e00b48f5803d071e006c2cb858f0046145c04180450c3e12bc7638eb902223442016c0290f0e163c00b859d0cde00f44ca8991132e408484384ae802f00a401e80171fde00b40ba80b9007a005c0148fef005a05d456a812b23d613bc2aa839102d611941a784b8805b163c2cb803d23d6145c127861f00aa0e3c00d8023010613bc7f7802912e200b40b18dff1bde332c56683dd131e340c488402d8052251c127801b005a16941fc82871ec1015601e8fef0052005c1c887871dde1e0a014c02900e600f400d859d0b2e163c01191eb1fde015404088f70a2e0cec4d1824f010619c430f8acd00ee344a014c8eb00aa00f41c7801b005a00a401180d310ea33740a98dfb09ae038c1f4811c82a7135401e40d38af225c202ac03d23d613bc2ce85a11ff631b43a38ad4807b3d4c00b803d01a6006c011878d0106163c2cb820d0c3e01542d08703071e3b6c68d8ebf02230f7414389a481a700f400b80d302a6126c088415381a6163c2ce81530cdd034e01e8983041a034c0be8c6681a701541af820d0f0200f44c1858f002e27e40698fe712fd034e01e8983041a01541af878101a63f9c4c5898d0562261a069c03d1fce260202ac0d30456083401e80730b3a163c3388983069a0bfc007801704b2015417c8497134d096601e855b0dfe01641a089148457034c8198998841b0d0c01e40d3807a005c10680d302a626444d680730502003a0a9c2bf0079034e210803d001216842c787030b3a034c337817d02a601cc00789271d5608ec6c4417d8b1e1674337803d0012005c1c984971e2e0c545a941539332264c4c782b1132d034e01e80170f22126c5a9867901a6054c3be8999132626744c79089077623320a9c0d3002e00f424d84210b42163c381838f0b3a3afc76884271dbe19d40398f1481a7175c01ec017072600f40a9817d01a626644c989910dfe08ac4c79225007a034c4cc89930dfe05f44c885a10b1e1c0c2ce866f0f0e334c4cb40d39ea6054c0be80d308ea0d8400b86a116a6119c12c88730bd220841c992250a860d4c3a685250e7210bc19189b886c326bc681891286a7034c0a9803d002e1a841c992250b42163c38183530f060c8e19189b70456269a1a9c38f1d7e10b46c740d382fa054c2a1803d0b42163c3818017071e)) (q (ReplayFast.packedGroup 6 0x3ec10d819106c203ec350849b0db20e6436d877d0132064410d81e504c600240c182051fba3f040f082278012011c025870f066609545dc809f014e089c24083191861089e11e8d80840b126c098822a83cb172c23a41e1870204a423a419183063ea4721841509e20f3c2e58443000e012c16d418b82da3d6c005418989da0a820b6cf5b0c15055e2e08e32827f376469d82411b71037e08480de826f132c38341138de22b92086d06b041d035639182d0814b07940f040518d423e8a015cd3b017e364200dc5590256145c84b84b71f3e02e405a80b1083e0d342ac812b0032131c129400d801200345c8800d0012006c0158ba0804f09ec039401b81aa0036028801b174a006c028800d174e0c5c39c82a91e0a04340c4813e801b006c02880270012044c09f813706722e7423c84c310ea21a40528191244e00345cf870d070a22fa089c01b00a2044a086c15100a20432052c01b174a014618f8027972a055c013857910ea3374052813f02da31b450180f500a102960ab8b950af221d466e80270062280c07b80519692014456880890cb5014603982810059009e0138b9500a22e5a013cb9502ae05b419f8073062e142c5758b970e721fac0528327004d055e00d8b86828721d44208871109e01dc3e783bf216a0f8a089cba502a20432088ca05113640945cc84790b09041e1028bbe803700ac5ca835f021a0c5c0ab84df10e617a40158287005a006c5c791571e7214ac5b98835172d006e088831702ae137c43e882b00560da41938287005a006400d8107200a044c0a186f702bb3dbc5c441578056280a088c2e314060b8c088815d142a295c1af838505a60c5c3d1814302ae1d5c37b86ff09a628320aec11106be0e140848ffd14ad006e00c815d062e006c85e8107070a0c9c1ad8bdf142a2e142858aeb1d9623f442386f7071a2ed200dc18b04fa006c5cb418b8a86050c00c815d0256002418b819106b60ce434f84a907561dd439b873d09fe20bc13f84ef0a2e1bdc0b584d701560e540c58f491792303c5d9418b872a150c3ba8737062e25ac43985e90ea621d44208871109e09fc35886f9031623a44728a0b140e11e438583bf081a0f8431685fb0b65062e171839503162e220d2c2091731062600c815d140a143418b873912d621d413f884119ba1bdc0c48b7523f20c9c08381431ede2e644aa8ba483131bdc00c815d140a04ac85d8b3902862e747b78479173208245d2404d81e20132013c0271b89055e2858156827f0624004813f151d062618f8a82827f0434549413585ba2a4a086c10d138e281401885b0821b0144086857910ea04445428031170e0024006922705de2dd41c284ed11da1a22088c02b1a062a0a086cba71a062a52028c50b00120c5c3ac8711021a1e0c028873912d63724052887110ea0cb432587e510d2271c84e92450cf217dc35c86d70059043618f80730a160c5c39c857904fe029443a8a030dee4a6432e884119ba2e2c44c81351711016e2bc8a830b6a21c2028c7110eb2142c2a58009062e25144a08a85140a1e0c2a1873901ee00c4904805118fe09fc052887110ea2dd408886f90dfa1f944318cdd1baa42740868b4905c218b443281ad0fda016c6df411192b604fc5c3807306ea0bac1bb81111b7608dc6a2413f92b60c7c17a82d30382006c18f8009062e00340d68349005628145d28ba1174e069439c83df05f60a545cf8227031204fa113c13100320ad48b9811317310696004831f001a1e0c1528317174a2e845d383df200a2e7c37b81a5217a04240a1887905a1069618f80091742150c5028a850312185c6e38dbf110a186c0298f770349062600d831f062e28145d38a850a86113c9048b9b10e6197422d4035806a0622111c227047a088c72e42279d22089c72b430d8b96025a178c2f10d7a0c3223ac5c50db10d0e5f88360843f087c1a14097843e025a011c21f0045047610f811c8767087c1d941b5843e06d2007c80f001d11c68f4800e868b0d14007446d8cf6003a232c51f001d04ee09d800e80e701cc007428d851a003a003c21f000d117e10f909888ab379400744539e82003a15fc2bf001d11463e4800e88833a5400744379f76003a218c21f200510be10f843685370a6c007442d843e375a213c21f1811109610f86c28847497400744139062003a1f8c639001d0fa6903800e87cb087c8dc43bb9002003a075c0eb001d0ede10f9256875f2fac007439f843e2bba1cec21f24590e6610f918e872745dc00743918a5e003a1b5c21f06d50e3e10f8f688717087c7b143898cca003a0c9c193001d0e0610f8f848497092c00742138426003a108c211001d067610f819c86db19ac0074361843e19d210ec21f0439096e12d800e86a719b40074195832a003a1a6c669001d0946128800e842b08540074343942e09ca126c24d001d0cee56e8ae10062299219ac23d1a7d045608a823b0446327208ac23b0446356408a8d2686670ccc11d823d1af636242608d2a822301cc0884333876e08fc6d88e9909823aaa191c509140d049e19786fa802f005c09342b3802e0aca166c0170599001e00b8006834f005c0d34229802e08a2190c01708a50c5600b90a485ff005c83642f9802e11b216dc01706650afe00b9052856b005c79b42a7802e43d214dc0170cc5096600b904884a7) (q (ReplayFast.packedGroup 6 0x9e4116830309e617d201ec6e50d8a25bc00491bd0d9e12842a98407007a13c409c8006807f0ec400484a10dca04940a3813d02de00fc04286670cc21b14367896f125646f41e08093087a054c1d9809907ad054e2a9822d0796101c837806106062fe486782788127100c1ff806320dd021600483d2807f0024250812507a6128404383b100121b940928147027a05bc8308e3508421ac433386610d9e46f404283c107ae026412f8263076600040498153007e0a8c08e83fb065a17fa0a9c0091256154c21e8795045a0c243c582df05de35820a3c23303120532092c38f06d6112208ed0b3138500fe67c8cfd19b6058c01f8cd0818b340468d874b1a2d00ae01580c501963472061c0f70a2641d480040a58326096a003cf5b02da0012000c00709361a8400091710efa118420e86470a7214dc23183cf07a213dc0048183014a0bbc81688ab057208740cf86f50e0e083c0a640a58012000490f849b0d42118c1e884610a7202e4003842b22e21df420e8647079e13dc27c8791014a0e2c45583851eb600140628caa814b060c07d819f1eb6029205cd07f029902960528599232e064c14c802e814b14841ae838519d5001e00386a1093600048b8877d086610ac046c9df15c22b5c0dd8a64800f1a8424d8001085645c43be8463079e13c427c84eb243e1e4400485530382021c00380fb011a0294367815705ea0b7c05c825d018633a4679874b19e9030e03d8d9b018639aa05cc1c105be021c83380cd1c4102960e0808d05ea070416f80a5193e032c002408d83ca092c85740078002487c24d86a10382021c8b8877d08c2191c29c8463079e0f4427884f909d610cc004855303060e2c003862503ba0d840df82f3011a37ac0ce408d83a20494046815303aa079c703408d82a6074466781d31999001e24d86a1000211841c5921f0382021c8b8877d08c60f4427884f909d600242a981e5000e2244042825d037e3f7415d82df014a004611a8cce800f126c35081e50012051a000c49b04be064400880070002070417a8e20800f05cc5b340018d420644000808d016e076c0bd80110936001405c825f04c602640048183023a184c30c81fb000e075c53c845d0716077417741d78012062609883b2823b126c0c1922b043a04c408e8fa903ae090a08ec11d048905ee0048f91028f1b3c1e9411d8f2200242ad85ff07f6047464b832d00b22bfa046c01109361a8400081910172097c05b80990ab6060c36c9017125218f42178131028e02340ff85f3000a17fc12280590811004624d86a10002064412f80b70132060c00886d9202e18f4217877d0262051c0ff88910be6023413e8af709022be2046c4150cce08aa008c001032202dc350800903b6004411a823902f6033467f40118d4202dc0c8800103b6023422580090d6206246688e2d039a00443168e2b0d9e38c20edc09900120ecc1e981310d9e05343c6907e831308f40bd80cd19ad05ee31e86cf0b7e05ec1b0408d8002064412f8009011a06240ed8e090476351a0edc009046a08e472486cf1c95062670682351c8d023624d86a10002064412f80b7013217dc36c9017085e02340a3c63d028e42ac2e4896f06c1051e098849b00120534173907f0ad62302046c009011a0334666408d846a08dc6aa4029842e08ec6da400181f602e4000826300e61e44290849b070a0bbc73580cb1ac5000600082130d42126c0c180e7033e1c7c0c186a10002039c24d8213033e163413180fb032202e412f802909f20f2422c82d1059e1bb4169844111a6002412d864b08b2110403980ab09361e442ad808d03fe01bc0c481db03c216045fe81470cbe2e920f0cddf1505076e6ba80cb1d6506267828b2f03122e5478587168313305402c8b948053098c12f819100520236039849b0012096c367908f0ade3dd41fe818903b60d8c0468ea283b71c1c78286eb019a18c20c4ceb51a0a03246bb40298d42126c22e8537030600040738213033e098c0c8825f016e026480b81ff03fa00a40c482d10dea077c45c8706805312ec004855305320af401484fd008215ac0a740e7879e039a0cfc29b0302186436c40e78c2642b2000c0fb00e6064405c825f04c602dc04c86a10936060c0cf81db069a0c54000829b079e17d4367856f05ea3dd2000c49b069a0c54039800109f23f3a000c0730d42126c1b6879100121ac422e8539029a41bc107873504aa0b0480b889105ea039c1028ae900f618ec0028ccf19da33641ec800083b7002412d41c3996a070c65941d7879e2eb20cfc07301f61e4405c85210322097c13180b70d42126c35882ed033e1b640eb836d069a076c0438d5f1c3e358c6758e6d1cd6314473741db8be60eb44fc419f8012096c03986cf0f1a126c1768d5f010e087a0c8c0b904be098c04c86a109361e4400481e50322078436d86d90efa086c22e853903b637ac0cf41db8d42126c3c880b704c6097c05c81e5032202640f086db0db21df40ed82130306064c0fa861303ee00a40c0822705320b1a113c521070a087e6b18ceb019239aa10dc55309d613e427883c91c6607d40fb84f709f20b3c2908385040b49646b180c919d5076e24d86a1013206440f086db0efa1b6412f8263043e0e64349809903c2076c21890d701320784721822707390786217824a8323126c35081e50132) (ReplayFast.packedGroup 6 0x2ed450a854305aa043a06acb85152a2f2c194815881870cac38d91f91cee0c8a060c26704ca2cd2046c32b23f1006e07d846c801300240608009011a01141af878317ae2e441a7827d01f6006c0288bc4803700240228bd9141e0b8c5c8834f001a11c4228874302ca02ac1dd8bbb02560fac23380190896129c124900f0cf21b5c325801b01862f32046c009011a03062bb827d07762e42046c04500120d7c3c1808d178a00345c8834f018204945dd40c188de024c75a408d80122e44004808d0e762a3a046c35f02a205d45c8827d08450026022800100120d041924059829e10b40144045808a023402c8b908173017405c4059811a00041a08305068201643c98a8280b31e4477f835f00b22f245d99071172a1ed41c2405980021ddc04680590c9e2e2a046c08d12b603a40068f0f06be023407482f506b20424095800d1c0206b439e810701a9023604680c10506255c56840c1822e25ac43a8cdd011a280c5ca80c116e50466006814c818303044f889550dee4a64071815c822f14342858a12820f2b940a641058e3a3b94254408d81d200340468fd281d3156c0748d03020a045c0838d031729041e1af8bc9244e0b0c27b8eef020d045e681800d022e03e408c800d177e193c16183510cba11ac18c8e910da63a3a08cc3291705045e4fb8158820b03a46818823172903a65498a83001a1a7c1a888230f8645d454084ed0e3a3b94060882f1ded039e34984b70a2e4aa4234871f056609248d740c38a8e197a059c00d06f502be0398392815b109c039409ba37a094204ac1990295024e23783631d45002601f8f91000200245d980950126423c24d8bbf076a284a049c0091426002401f8f911766025404d84e509b613840008bbf065a1d2424080930fae2f4442087d88137000404a832d007e3e440048bb3208a236446d885504d62efc31f8a1301270254196803f001214a40558093179102561a08a93001300042ad800900b21da2004c00906822a0a004c03f06823e4413e80fb00120d8c01f834100023e444e38a8905c6144c39c855b015a234405985f7202e0462004c009012a04c43888739017201740308271064e0d2416b86e0807f02bc01f808d84fa03ea026c3d304b500fe2ad809b007e01641a089c7011a00fc2ad809b00b20d04546803f05c61c44057834101861ce437083190ab6026c02c851502e22a041a4804c818700fc046809b0ab60164057834102620004004832707d62a3428a804d0686117c054404d8012030c026846c818700247118743026205242b5882e811b026c01f855b00b20d0437f89c71e720d8c056404d803204c4711814500231d0c008403f86be02bc1a08001001200fc1a48e2319221d0c13e801105060232008c1ad00222d7414d8195015100fe0268b831426201439c8bb320b20a0c01f84d8816701643888ef7202502be1a0809b172a156c0d940ad8e221824823409b86820004544800101362ee41968bbf1166409a04dc00106822a245df809b1411024e24d86a122e100fe39c80ad01260c649128537015e00fc5c140af95ce093457940938e7202b4570832d0e72000430e803f0126152450d921f1f6e02ac325852922d21c4a056d2ab20b1024e5258c6117e900fe00c803e809b0d04549403fa43e02cc35085190002187444180e71f6e46bc10685c91b2a0414190400186820002008c5950b1206c2000c0110942105400484410886000482d91bc8023128400480af009a004413e803e8023004430e8519009a02bc05680930186178459781170a262a543f9867904fa114a026c4a100221454026801901d10136056804d138d045e09289ca809b02bc056804d00ee049454f404d818602b425080af05c604642898515009a024c00481170e5e44ec3868ab906f242845614117917a0ab408b827d0239046628986f7240a10d45458a87072a038c08c40e98c3a1c1408640af815a38d454240ad80121284061814701d238d43588153015a2dd42508011015e146430e87050012030c0a380e91c6a006409c8157021a05f47828d5120b6011c0948448815f030c2508e35028e054c00480e90b9a030c2508e35028e00240748b98815b1ce482c80af0159055e5c38009226d054e00484a10186051c0748e35140903a641e827d11ae0d141dd8cdd01c603a45014147828e024c13e83bb172d051e0498e35174d04361d3810d0b0d030e71a80c3174904e625080110a321874382801900120db41468345010a3adc0528fc5060e0ea42148694818709f41dd8b94815b0cbc82388db04d6235c66e88690e361ce408085510a260b7484290591fea0b640618b7d0dfa02b41e3412584fa0eea08ec0e30689024e83084ed09421ddc8478eff001200fc049811d024a227402492711005049621e83d2823b12843bb80112222006434f86db059a1b72049c4a11dfe1ddc847906109da3dfc2a68442807f0db40428f7f04b5004625080110a32145401f8f7f024a02161b68448807f38d417a8e35001200f400885190a2a0edc16f8707010e3c1408e8cf480231284008836d08923ec40048011007b0db412d40118942002409283d3007e0ec400484a1024a051c09e816f1c6a00f404382df05ea004418c811c807b002437291bd12561b3c36286610cce12842a9896f012610f401e8bf920de0fbc03090cf0766))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc19e81ad11923dd40da885d1df61bb48144009801a004404492a1152a2a4c388850d120224141528073001212fc29f8ef910e221cc43a87e50bd221a419e88c9165e0a2c82a90470e724274395884906621d342ea85af103e1944443405181ee03d4008833f00322a4c0428a8d011a2a2c02880e7150d0236008833f08f203dc27285791cf621d437b88410281021607b8011067e2a4c27284bf010a11e45978e7a810b14fc25f8011067e2a4c2868a8b010a2a545a7887510d22cbc89d40858ef23e1a038c011001a1de4038405180a2122c0088073001a021404680f7067a1ecc04980cf04f602ac053837d05a60dba053c011067e156c0188813067612d45e44093802201cc19e80f7001a029c1b782d306fa22940188bbe811b004419f8a93152a2a2c40b887514322994008881710fa1edc43985e9091601cc19e86a1205a02ac2a180cf047e08ec389408580a20044042808d007a01da046c011007a2a02042c95b002200340428b8517060344018929c810b054403bc95502450146008800d0ef20144038c95b236101467f58011801200340288011173600045d0807102622e943c1850b0af21a7c41187c30e820d4443a8b75061e21a40828f0501f901c60048b86808b00348d54011801200445d28f6b00120d045d040118012257c43a886919ba2814286801116ea2e944aa80fd13e22e6437b838d1e090046028800900222a1409590230156156c59c8b9d089a257c438884f188a0f0c27084e3077a10341aa8109140a156443a8cdd00e22b4c0d68ba5008a1c8c3c1404580122e64286895f10ea3374434887310421504242894512821ac40cd82cf173e0b4c72f873302361c04260862d008901c60048b49174900460048b87001202145ba801100e202ac3508455115601da042c00900e202ac008805112be21cc4108541090a1e5c5d38b8710ce0b0c27b900b1e9901de13d8ad280e300245c3800912be21cc4108871090a02147a6807705860d24038408580120044028895f10e23d442ad852702aa04045ba8a530f0501de00886a112be21cc4108871090a00240068f4d058603ec1f48ba721222dd40d6846c802305444af8873104221c4004800d173a104433c8b8711e20b0c008807190a22e9a028c009001a01445d0800106822e6c5428f91140a2e6403b848100e22e7417e8ba480e33e4424d86a10ade00148b884eb119e02e2028c00900a22e9c3278b8680a300242a18085150a00345c3813100a22e7423c841109861e5c33c887316ea208400888f1173622940a5405180120144245848517320f145cd40518012021454285430e7202345c38131098621cc410809317360144912840b0a6e3d340384093914a12546fc405180122e642a18a85001a01440a48a0501c601dc2f8405180120142046c009170e0c9c1a4815916ea2e743cb90590d42119c24580ab1e662e62042c009016a02342a1811110e617a4042864b01621d32042c08d08ce00242a1811110ea3374420886910e21f94502850d00122e9404980850dad02d600487370e723fcc5d340b180122e942338543022221d466e884110e6208450286f71e0a08245cc849f1e323c9c5cd8b9d072a0112049c009174a28142fb8ff516ea3f345d387110e661cac1708f050c3a0692046c0090a86044443a8cdd108221a443985e910e21f940958a0500322e9404286db0dba192c2df85f705fe3fd45d38b750e722ce4811874d173a02d405886f71e0a11e410482531731021600486790d3e42245d340518cfa2a12022c46b203500f619f800d12b6386a00dc00d0efa05cc1c38383067a256a008c34908aa0fa40d681b907e202ea007ca9500622f7a004c0090ab601141af8783001e00340ba85b11d022f847f0839b15060b243968b94801f003c01e835f0012156c022800d06ca0d9c1aa87831d25003e01e8b39007a04ac81180ab0012011408b801117be28545e584790aca21c4427827d001e2f042a0840d106e2ed427184e1129a397c07186f71ede307a007c00908f201141b6800f02862ed2008c009022e00f40959023016202d405586b1001a006413e80110036257c4388875109e21a45ca8b8d127a280c49c87110e661cbc206844d106e175437b8b890d0a138c12986730e022e3a00dc00d007a09f40088009022e04ac81180b5015601440048b8d1716280c23c836d02860212008c3550032093407d8011003502160078b8880a3006440b8ef90aca119c23c8bb7178604345d5403d84fa011400480510126030c007803d010a2f0406a8a9512be487c194810105d221c2042c03d00a2030c0048093001e041c549850b011900f602280090126030c1af855b001a0e1408b895b0aca21c443a880910d2337401e87831ce100f6193834f05062e5401e80e5140500f657181a31429003e004800d06da00f424f8345010a1a74007825701c6011c1ca8fb112a2413474588a51836030454640c3812601440048045090a11e40618bc1177e2edc2078f191511030e20983bb1719024e5c18045170a00240068b731b9204c407d8327028a0532028c35f008a00242ad800d00a2030c5c28b8316f61c4428587830fd62dcc1dd84a701262de2061c009008a030a028c0450012030c5c28b831a0637245b98a81064e03ec02840c3818603a2083c40f0f2e15045df40e9970a) (ReplayFast.packedGroup 6 0x8a04fc36d039901ce039809e841301cc7bc420580e60b7a083c073020d080e039838480f701cc03d420180e63d0a0ffc0731e0906ee03981ba83fb01cc48641fb80e624220bac07302e9079e0398c3683cb01cc5cd41e380e62e720f0c073188d0776039878683b701cc56941d780e62e1a0eac07305e9074e0398b9e83a301cc50241cf80e62e920e6c0730f01072e0398784839301cc55841bf80e62ad20dec073150906e60398ba680d701cc02f806b040106d638384288367084406041b18632015a0d4c4030335069603987870062029c4d480ec834743f40cd419f8182008c2e5866e833703440398b98800701cc3c38002832f01cc0db81bd05e5064606380aa831301cc5d041878032007400a91b5028505f629c811881c7038c09c417b80121dfa0b9c6af0635003600688248173003405c40cf801a033a0b8c00d1dd5025600680948037003400d413f801a04fa052c00d0149031600680c4804f0034013416d801a288a0b5c00d08a105a6006922e811700340454083801a020a07cc00d01f10596006895082c700341d9415d801a119209dc00d02750566006843682af003482f4155801a3f920a9c00d24e1053e00683ae829b003464840af801a02ba0a5c00d072105160068144829300340b44147801a3d3a0a1c00d035105060068cd0827300340a74135801a0c42094c00d1ad9049e0068ca0824b003469a4123801a33ea08ec00d1975046e0068312822f00341854115801a338a088c00d1d4d01ce039810f850202b204ec00d013a10ba086c4191ce5041e1188ae8820b00346ec4003801a000a050c12f014103f600691b680af003407e800d00ae3aa407ac267018100d63f687e100690306006825680af003402b8e9f019635ba02bc00d00ae33fc0638d6e80af003412b800d009a35bc07a8e4900ae030402e8e0a81eb00346b780bf04be368202bc00d1ade015c060c0bf1b41015e006804d020a015c7d987fb1cce010c07a867900ba098c7488365051203040fb918a80af00342ee8e6701ea2b6c02b8e9104c63682082c00d009a010c1cc8ea50baa04140f981eb1cce39240838da1021a3aac39488891f662b6c83d410d809a010c1f24107801a013471b87f110da1ca41f28eaa820b34c402640f5801a03d407ecda1017e35ba07ac00d01fa33fc07a82568203002431040fd809a003412b825f1c92073c07e40a9801a02a207ec68f1d4903d600681cd04be3922076c00d103103a600c818081cf1af405640e58d8202b2069c00d01a503860f983e68127071c04940d595e23b6435b8ed681a30a1c05640cf98ca053a061c26702b5030675286b91d5102ce0d780b2807b003401e40b98172376c11d8d3e817302e41238334817308fc69a40b5961a21347bf40b3a312080a026c00d009902c6108820e80ab015439f40ad801200b2053c0a71b1608f4055c00d1ae5029e11f823b001a3ab204fc0090f0d026e36c82f10059024e070876c811b077c16840898b160872042c12b056901e60b5816501bd01de29a828f033101d60f182ae80e314d408c806f896e12f45b2405b801a052a02cc00903f100f601e818680a311cc2448bc4807718f40d54027808e053a00dc14f029601040cc40118b96011c0ce400f8c7a172c1b040098022006c007801100760dcc004400f801e009c0088073007b08ec825400f807a00260068027001e0c2c0048e230e8622c201ec011004e01cc0068d5b06e6061a007c03d001a009c00880731ab60044039800f073e01440068373029d01460078027002201cc006803d06d60e7c094808900860dfc369809f022a280a01ec0270047003404d400f80a2009c01e8009002201cc00680a90446008c04480b306fa0c04007805b02450146013801100e6003401d8373045d00ee008802700e600c60068d5a805300340144027807a00240088073001a01c4013808900a200a4026863d00de0dfc36786d303fa097c14e8059007600c42bb406f84ba02b40fd81fd0c3a0f6a01dc03d001200640378a81151e271c549811723c6137c03b915710ea2a1c5468cdd093e00ea037c011011200244528b7f141e2f640938bd680a30044039800d00a217e41cf8015226e10ba028c03d001a0044013808900a2002403880731696016407680318062048a02cca81026a271a028c07306fa098c19b8b71008602741ce4027801200f40388051004e0042028cadd159e29947b289de807b00f4008400980220cfc008801b00120044039800d003201445eb8a0f01ee3fac19e8bd90aee1c445c8813100b208845e282fd175e065c44c82d31f56072c2124059941e03dc0088feb17b22e440988711001a2f348e08547226a1dcc5a6896500de4a947d5405180120044039800d067a01441be88a50062150c5df8a1324121214439882111e23d342938eed015609ec053405180220024169808900a2277c19d86170f7e2b42028c01101120b4c0048073001a0144018805880a31934509400980220144547877d10a6014454780110efa2a1c7fc800914ca01e4549860700a22a3c0008a8909022a3459781c880a3002453289c71526045c03a82e50a8625ac6b3887501c633740288b48801302145478009138d0216006870900210026008808900e600340048a8d067a2cb40d680851eea416c77d85990d92187445c82ca810b)) (q (ReplayFast.packedGroup 6 0x325427e810902e901862f685eb0ade00b4030848d1d8e325473f860109fa073c5eb81090bc203e40eb406184063a0c73f860109122f5a002c02d063617ac2468d85192a0a3c3cf8005017a36aa027c08b097e0064210920520d621741078233009e02440308d5d0d3600b40ee848d1d8e393c6c28eb90c0a17f48868039041501860db819700c2081400481dd01110246045885d0466481425f80530b2616242108009005a06ac0ee824901220704347848d0d5238e2048c02d03ba12347ae408b80a616541fa40538892013404585e300a6006411b8009005a162482d807103ea064c024824d21f2111410181190a5a106426481df20f9022e026905b00a6064c038858921f2111402d81190832024404d85eb0bda025c264824d046a022c0604097803215bc11481748123026c00486ab0399023e060809b0117099c0c5407584221454126405384b61122024c3710d7e257201fc2c303ad00f609c81f10092033a01ac22f033500a60dc868303c5003e016800f091a0a4c0e1401380ea00a4009808b03b600d401e827b002202e40c986b1018e34fc6978053011e04a40b6803f01ad00f601a8097019900d60488075019a00b404581db005200d406386b71a7d00d601680110b9626a401e8193018e0a1c01a8115013e461c0d08e270449027e6a1920503fd025e369857c812307742be408b805200440668b710122172c36380970326092c2be809f01ce022c10881dc811709bc36380970c6e115c0eb814b0116048435785ed001d039e36385cb087e3e2204fcb710d8e172c04b863708ae09442a98567023e01c404f879e81171d8c3b2808b0dc604d2048c0f516e1004e5b8826d0afa004401481ed00ea03340ed80130da600b401ac0c70d7234f2014cb710046097c5b8802304f6099c0ed802900ea031c6968d2f006a455203ac01100ea04fc0114075823a326c11d8b710326039c1258cb7012204ec6618103196a09b40f481db0d321ae48a88f8b00e904ee64d811d0476039c1258cb703ea1a641b388a90239045621f891a81cf332c66280c1019a2dc407382670daa04540ed40e7998a039c66141039986047464d823b019a09ec1258cb7199602442ec823b16e20064369802d0d72076c22b826f03ae21fc10387f7054a1fbc09d910d009e00bc08180ba827f047464d823b020b03ec0eb40cd80aa033413e40cb891e2eea041c0550196351202ac02b00aa008a015c10f002209ec02a8dc3010634ec015873f012209bc13681f703e637846de8df11b9a0aac41340839bea043c00880551b86041469d873f012207dc0f991511be237347bd83670ff6384a02ac055010602b202ac13f1b7234ec082827b00561cfc02a8011041a097c6f090b11bea36f41b187df0fc217747d987fd15b60a246e686b91dd1020e358808304961cfc6f9801103ee0a0a041c083135237ca141c6bf1fe109fe108857084fb326c0658cc08027004c060427b8382004213cc285015909c608b81d781a2075a135c11902720976095817484430db401640038442000a127c655015902363918357049e06b4376808c84b73ec40264257842e118a12ac259005e08c48764253858a1bc414f421d8422353203bc53100ed042e2a9821c80d7042c03540ab8cee02aa045c14d011509461ea84ac849b0f541dc424987aa189a0cdc4070335091e1ff819a848b10040cd424387e6066a120c3a7033508fe1f7819a847b0fb40cd42398c3a066a11bc615033508d61fb819a8467145c0cd4231879a066a117c3cb033508b607d811a8387070c688422b8946066a112c49d0335087e298811883b7331c0638d40816302c40a141c39d8e0f7475c41a79af2328c6bf8403043d0676789819a8323125c0cd417b8e3e010c012829901c2069a0b8c51105ee1312083c327237e2324083416d82e236a436b4141839a0c6a094c6b70741049e06a80ac824b050c0d9820e823f05fc0138094816f075405b41158d6e00b205bc20501130adc67b4057863600b2007c4050335000e0078191001e015c05b8089023e000c2b680c7024902de04480b7017215b403940578112015c00480b9014e15b40d240b78322003a02bc1f9001e02243698190801f022409380b7046e089402b8141022a003c4d4811f887e1b44369811e8247127c0cd411f893e05b40cd40d780a60e843ac817a816f08fc09340898112033406381288113048c0658126810f02b4142828703b50046004801103ba07541028dd480f701342e3821a80ab098c011401780322dc400b84ab00a90046173819d009a004409c80410112021c05b807b0435021e21f811f010d02de85f8086811315c428c808680230b9c0ce812f06820044044802316e202ec13380090c92086a044c19d009a16fc0118013112203440ed401384be2dc2008c19d009a004c008807b8b8e1724044401185ce00440968013033a14d4098853b068204bc09c876b0046154c5b882630d9602dc133825f009a18f404f80d70eea1464083807b0385027e2768e0f0ae2027c369866e844f084c70781cc833b04e40138c831f92009c2e88089a40a033a008c131025e04e40b180270022067404480c08447071c0bd42218632075a05ac1f10169087e1ee819a843b12dc790421b809a4664011407d80fa066a10bc3c9033506c632b81b0842314640cd420d84ce) (q (ReplayFast.packedGroup 6 0xd04249822500060134011815b06a60264131825f017644c4933801f00ca256c7be8e26804b000c012802781d6075a012c0470036009c2b482250002154c001801d004a111c299802b0b8a389c83e81a110ba306a015c0250182009c00d856d000200b406180d4804b006c1a08493006a007c01280bb003600ac01340358036154c013813d000601bc4618353008e007407991012409009e0bf801b0002000c00e805b02aa04e4013812d03320d4c1c48b7100ca01a43b5901901723cf200dc26b0006075c00d842280631714026400998ea02fc63b40038012000a00dc175069e0182001c045000600c400d80a7039609442ae8034808b006c09181a48063000c02680310181006e001804d0182006c018c539025e04c40bc839c8037000c02d856d014d000e0048019006201ac2b682e7008a000c097809d0036058c186918880d700240d2403181da172c01840678012073201dc5330885005e00b8448806300ec018406387120a5a02fc28f2085015e36e805680a7002479d40518a2a05d2027c00700970414011403d81f6008a01bc12b00b6022c08c403582ea016a00ec00702ba01342e480090435005e003804c8027121c0654007803a001c002906902fe012c2e88b0d006e3ec40388009002600d401e8017009301f40a4403d87f205d201acf891e7609d413b81af035a066414f80af1f41007600e80070ba2001458680710012154c79d8fa1027a393200ec005161a174402580370aa6001c83482331f6201c40bf8149016a15cc03e86d301ce2dc4033879f04e61d9c0e64013803e03bc0a14007800e001458685d1009600dc1198fb102fe030401a801d003e08c401e802d002601245b8818b026615b406a826100d601b2024c553005a001458685d1009600dc119807102fe1e7c10980b901460322009c01d003e004a01ec239033608ac009c26b002605d40458254806b03040028b0d009605fc0584007800a2c342e8804b006e3ec40bf807d024900167d8804b0ba200d40028139023204ac003807d00c6017c0ba824d1e7a0e9421a4007800e00f421f818a807b001408c812b027205d40038139023214e4222802b8ada056a003c005023204ac10f8139001200d42e8804b00e205fc0ba80750f3e001c12683a509a5001e112819d21f20e2405c4005801200d42e8804b1f62406426684c904820014003843f00b6011400981c102fe038402e80770182044c01582270ae500ae07e817f04a21a8c0c68265044e041c05e4007806a001480c8241001200b4246802a800b04f401a901904821324004801d0ba2012c038817f0112001c0b7825900a20584002843904a214f41e886a3011e13f2002c009005a00d480c8241091a13242e8807102fe001420a8417087a014c01e802d0446071c7668f311c4e0c74767400582fe062c14780050129001e00480352032022409e84c90ba201c40bf8175009215bc027809b000e02543cf818a800f002401a85d100e205fc20b80b90f3e001a04dc56f02fe141404a84170171025622280950a7901260ba8089027a00d480c84c9001200b42e88fb100e205fc21f84390ada14f402481f70a0a0354047c6ef019901260bf80c10c8a056c3cf86ef038e03ec85c4035809617440bf8143006a0934107811f00923dcc12580a10712022c0ba8553009e0be40eb408b82be022a024c17f009617440a18035049a083c21f81b2806b047c025817f0286090460d809b006a0894121817503ba022c0ad4035823e0224025817f0286047c1208c1b0332026c0248389011e1d3c0c38071006a1e5204ac6ef057d00d602585d102fe047c01a818a81170584045403584821c1c04a807502de067401a80bb039a08f40c69062812b00b40ee8094806b00b401a819b038a085c0e68172811f00b47d885d100e205fc0fb8235047e02243ca84fd0dde03340e381408113156404f4049809617440bf81430482026c01680f3030e3ec40678fc5009207dc0f5817b01110126016808f1b5203040c581b504ce080c024409b84821d3c2e88fb102fe00041b681230472030436f809b019e3f143218223060e1bd204ac707012a034e14381fe819f014c222841701d1033679585eb0301032613380d48173071c0e6409f8aa605d204bc6ef217101e6020807680c301e4030808b09ea04ac2ac8009004603042e58fa080f3022c04b8061011613ec27c84f509de01e40c1815b008208a40eb8215001207e40534079868201ca030c08b0212036c27a812b0ab201840c2834101fa057c04f8259008e010406f8079028a163405c80fb001200ec069409f821a07640504061811613ec27c84f509de027c03080fd02be09c40ad8041045208640eb40bd9b4a35da05cc04d000e1b4c0ee409f8256027c0b3816f00e5027e045809782be03f2045c08b10ae01ca04acd8f1a360324768408b8116011c01180ed020902460638d1881172cd40eb80610122022c08b409181f6029c1cf80ec811703741fc408992b6080c7294061829a075a028c12b01de03c400c82a6809f0024002403d851e001a002c04f0116014c00281dd039a00f409e810b0e82075a002c04f099215bc016824101e212dc00285e70bca178c7d48051192a01841478f5c80c3410c7ae4005809e1324016824101e212dc00c8005012a0c6c2b7802d0bd617b4030895b091a) (ReplayFast.packedGroup 5 0xb2010c0ad0002449200fc6b90159006e00081e4802f11fc0564013890602b2006c4870159002e00080ad167201b2002c005000e0004056848703c9001e00080ad008a06c2002c0ad0002001c002800b010215740ba400b815a0004003848d08ce084400682170d5a013c0d1825700ee091420d80410062004c00582630d1e02a2009c019038d002e0058774801b02b4000847b090e0a1c0f3400b8a6e068a003c0ad0002004c056848d08ce0844010856e800b02b40008467091e1234243827f1775000e0308152800302b408780050002006c0038003091a003400580c7034d0036001801b002e00040878007001a011c22483530076018c00f40038036005c000810f000e003422483531f9600ec346906b02fe018c2a980ad000a067410881a90006083c3a7806a803f410c00f80270a2a03ca013c0170aa602b400080030add006e087804a802f043c0278017000205d40b28442802f043c0278017021e000422482210682006c1ad80610019005e0008037200e00042bf4005815a0a0400b804b007a009c012800102fe092c0028047088600ec7e5906b0a5a00ac014868f01ba062c017825301161e7c028874e802f000400b40778422091a001c6b1000501d6358829280e31ac4252406f8d6201fa036c6b1095501ae11681d6801f1ac400740698d6201ea032c6b10435017e358819e80bb05ac0eb40458d6207e2021c6b1040101063588fb4807b108c0eb40358d6209a2016c6b1230d00ae09a81d68053046c0eb40258262075a010c6b10399006e35881ca802b0d3c0eb40118696075a004cea10221000e01080b9051d000600d80110002000c00e801902b200242b6856700b6055409c8353017201e2004c003003608940088d4902b200642498341002a00042a98009180a15a401280c100460d4c02181f703e6410c02f80b3038e17ac2de4025803608940088d490006124c1a08015180a15a40048159003200042a98025009a02940fb819500be049c13285eb0d49009600180fb0036089400884930682005460285690012056400c843b06a600a4012853b012500a6001801d00360044112801902b2124c1a08015001203ec223814f004a15cc09e8001005a00a490a8f5901a6170a014c01b044a124c1a08011002a000c0ac8001005a1abc143802b00523632015c287017e00a46d64025844a154c02d8119118615a4020805f038e025a00ac05d2086005405d4011803600440128001044a000c00e8249016d004600d856d0022009600d8341092600042a98003003a0064012856d0ace05540b4815706a60e2405c86f2804b00940158003007900ae012801b0002)))) (q (q (ReplayFast.packedGroup 4 0x9e40688023008e01142d48039017e01242e18d97010e16ec0f787e70fd2006c0e98d990bbe21b41cb80428093003c00c8021004e0024068802304ce07fc77040479d7635f400f80bf1d7a099c6d340438bb2017a015c019001200aa016c1ff1db500862e4801d0042015a015c0230086007c0ad82670059002600c800f005600242e580e10087361c0638d148057003c01585cb0042038400f802d81223632015c0ab03aa07cc06380c4804f217490280010465006600c804d03ea021a00cc02d0c7a00ac0fa8022801f003c2e081a1020207d4023400f801e154c0ea801900ce011c0bf85cf01fe4404383818f12b6010c28a8f4501b2023200cc0470af6009c0c7804302b6099c093400f801e04e40a9817d043e1c1c12e8c16801f01cc0ea8307026e006438380ef01e2256c007808502e9003e041804b0002085c024800e80bf0e8c37f860e80b300f400e8053807a09e405f8d7d02ee1f7c7d98e3704c2355a000c00100ea02b2028c0ad000201c2027c0ad000201ba025c0ad000201b2007c001001e02b2023c0ad000201a2022c0ad00020192021c00100be02b2020c001041100f600080588077000452d40378a3a02b201ac54f015900c602180ac805f0ac4056402d80020104056402b815a000401a40298002014a013c0ad0002) (ReplayFast.packedGroup 3 0xfd4746800d238239fc00e8026800b00140018bd7001e0b8c0398009000634340058011028d002e005803a802300ec0088d0c801f0624001c003001e00947dc805a801f03440e74003801e043c001400f801e142c2a480131caa21c43f288730bd221d4434810f01a215240fd81fd007e06fc01a80370521003e54981cf000e000e02e801500050026068800900e6156c004895b00ce348c0204009801200f40534009801201340048023003200840078057003e039471c805304ce36aa00fc0051d8d003e007801900420344013802d0012008c00f802b1aa6363402c82671a4900ae007801900120084015801f004e)) (q (ReplayFast.packedGroup 2 0x4006821100ce15ca000c0070002005c005805100a9002e0008759009e00c2000c1bd0002002c006c005000d00060068007002e000402a400d8eb200340f08067068d003600380f70a8a0e5c07181708017064413f40098ab60102003c0d1003500160018bd7049e01cc00480051d1200a400780070006) (q (ReplayFast.packedGroup 1 0xcc030835b02de00c4033804f043900060dc81d1000e0014000816f0011000607e80070eb200040338005000e06ec1a38573039200bc10840018eb2) (ReplayFast.packedGroup 0 0x3440038003000205440204001837a00142ae8000800b00342ad8041001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32505 : (runProg 6 (evenMask 217) (s32505,get4 s32505 0) p32505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h29 h62 h64 h70 h76 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1039,Z1039⟩,⟨Z1885,(R (R Z5714 u29 29) u124 124),Z1885,Z1885⟩,⟨Z2645,(R Z7393 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3767,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5235 u26 26) u90 90),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2062 8),Z6314,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2793,Z7759,Z2793,Z2793⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4201 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1503,Z5382,Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R Z6855 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2960⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4524 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1674,(R (R Z5594 u26 26) u90 90),Z1674,Z1674⟩,⟨(R u49 Z2496 49),(R Z7023 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1096 24),(R (R Z5003 u29 29) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,(R Z5739 u29 29),Z1943,Z1943⟩,⟨(R Z2676 u124 124),Z7447,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z244 u70 70),Z3825,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1305 u90 90),(R Z5260 u29 29),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,(R Z6722 u70 70),Z2089,Z2089⟩,⟨(R u87 Z2823 87),Z7785,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4318 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1553 78),(R (R Z5439 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2306 45),(R Z6892 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z934 u90 90),Z4600,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R (R Z5612 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7141,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5023 u76 76),Z1112,Z1112⟩,⟨(R Z1990 u110 110),Z5769,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2719 113),Z7525,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3866,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1394,(R Z5295 u124 124),Z1394,Z1394⟩,⟨Z2175,(R Z6773 u16 16),Z2175,Z2175⟩,⟨(R u24 Z2859 24),Z7833,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4429 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1605,(R (R Z5461 u29 29) u124 124),Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R (R Z6929 u16 16) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z989,Z4720,Z989,Z989⟩,⟨(R u43 Z1792 43),(R (R Z5631 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),(R Z7323 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1187 87),(R Z5053 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨Z2763,(R Z7704 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z449 65),(R Z4062 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1431,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1431,Z1431⟩,⟨(R u43 Z2222 43),Z6802,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7852 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z758,(R (R Z4449 u26 26) u90 90),Z758,Z758⟩,⟨Z1626,Z5493,Z1626,Z1626⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6992 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3238⟩,⟨⟨(R u24 Z1006 24),(R (R Z4941 u29 29) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1858,(R Z5653 u29 29),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R Z7371 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R Z4983 u26 26) u76 76) u90 90),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1889,(R Z5721 u29 29),Z1889,Z1889⟩,⟨Z2649,Z7402,Z2649,Z2649⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3793,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R (R Z5239 u26 26) u90 90),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2066,(R Z6599 u64 64),Z2066,Z2066⟩,⟨(R Z2809 u23 23),(R Z7765 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),Z4213,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1510,Z5402,Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z6869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R Z904 u26 26),(R Z4538 u29 29),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5599 u26 26) u29 29) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7032 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5007 u29 29) u76 76),Z1100,Z1100⟩,⟨Z1956,(R Z5746 u29 29),Z1956,Z1956⟩,⟨(R Z2680 u124 124),Z7456,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),Z3830,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1362,(R (R Z5265 u29 29) u124 124),Z1362,Z1362⟩,⟨(R Z2098 u72 72),(R Z6732 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2830,Z7791,Z2830,Z2830⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z4348,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1578,Z5447,Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z6908 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3067⟩,⟨⟨(R Z959 u23 23),Z4620,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1769,(R (R Z5617 u26 26) u90 90),Z1769,Z1769⟩,⟨Z2522,Z7161,Z2522,Z2522⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z5031 u76 76),Z1126,Z1126⟩,⟨(R (R Z1995 u70 70) u110 110),Z5785,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2731,Z7535,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z366 8),Z3875,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1408,Z5309,Z1408,Z1408⟩,⟨Z2196,(R Z6777 u16 16),Z2196,Z2196⟩,⟨Z2871,Z7837,Z2871,Z2871⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R (R Z4433 u26 26) u90 90),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u87 Z1609 87),Z5475,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6933 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 Z3163 62)⟩,⟨⟨Z993,(R Z4925 u76 76),Z993,Z993⟩,⟨(R u107 Z1815 107),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z7353 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1191 87),Z5199,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,(R Z5867 u124 124),Z2050,Z2050⟩,⟨Z2773,(R Z7740 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4071 u26 26) u76 76) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(R Z5363 u29 29),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2227 107),Z6839,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z775,(R (R Z4456 u26 26) u90 90),Z775,Z775⟩,⟨(R (R Z1648 u16 16) u64 64),Z5499,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2479,(R Z7001 u70 70),Z2479,Z2479⟩,Z3246⟩,⟨⟨Z1017,(R (R Z4949 u76 76) u124 124),Z1017,Z1017⟩,⟨Z1863,(R Z5658 u29 29),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7375 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1071 87),(R (R (R Z4987 u26 26) u76 76) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1904 45),(R Z5727 u29 29),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,Z7413,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),(R (R Z5243 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,Z6666,Z2076,Z2076⟩,⟨Z2815,Z7772,Z2815,Z2815⟩⟩,⟨⟨Z568,Z4220,Z568,Z568⟩,⟨Z1516,(R (R Z5431 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R Z6873 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z908 u26 26),Z4560,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5603 u26 26) u29 29) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7062 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z1104,(R Z5012 u76 76),Z1104,Z1104⟩,⟨Z1966,Z5755,Z1966,Z1966⟩,⟨(R u49 Z2692 49),(R Z7460 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3854,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6758,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7796 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4421 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1593 u23 23) u29 29),(R Z5451 u124 124),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2321 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3076⟩,⟨⟨(R u87 Z969 87),Z4648,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1775,(R (R Z5621 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2526 49),Z7261,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5041 u76 76),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2020,Z5792,Z2020,Z2020⟩,⟨(R u62 Z2743 62),(R Z7566 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1412,(R (R (R Z5341 u26 26) u29 29) u90 90),Z1412,Z1412⟩,⟨(R Z2203 u110 110),Z6784,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2878,(R Z7842 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z724,(R (R Z4438 u26 26) u90 90),Z724,Z724⟩,⟨(R u87 Z1613 87),Z5480,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6944 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z997,(R Z4929 u76 76),Z997,Z997⟩,⟨(R u107 Z1828 107),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7358 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3758,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5213,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨(R Z2782 u126 126),(R Z7747 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4080 u29 29) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5369 u29 29),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2232 107),Z6843,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z813,(R (R (R Z4460 u26 26) u90 90) u124 124),Z813,Z813⟩,⟨Z1658,(R Z5507 u124 124),Z1658,Z1658⟩,⟨(R Z2483 u110 110),(R Z7007 u70 70),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3261⟩,⟨⟨Z1024,(R (R Z4955 u29 29) u76 76),Z1024,Z1024⟩,⟨Z1875,Z5664,Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z7383 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1082 87),(R Z4996 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1925 109),(R Z5733 u29 29),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,(R Z7422 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5248,Z1296,Z1296⟩,⟨Z2081,(R Z6713 u70 70),Z2081,Z2081⟩,⟨Z2819,Z7778,Z2819,Z2819⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 Z1534 62),(R (R Z5435 u26 26) u90 90),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2273 107),(R Z6882 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z930 u90 90),(R Z4580 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1746,(R (R Z5608 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u113 Z2514 113),(R Z7094 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1108 24),(R Z5016 u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1970,Z5763,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z7478 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3861,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1387,Z5284,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2847 24),(R Z7822 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4425 u26 26) u29 29) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1601,(R Z5457 u29 29),Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R (R Z6925 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u87 Z979 87),Z4692,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,(R (R Z5626 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z7301 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1146 u70 70),(R Z5046 u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2035,Z5818,Z2035,Z2035⟩,⟨Z2750,Z7601,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,(R (R Z5345 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u43 Z2212 43),Z6796,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),(R Z7847 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4445 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R Z5485 u124 124),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6961 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3211⟩,⟨⟨(R u24 Z1001 24),(R Z4933 u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1849,(R (R Z5646 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z7364 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3762,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5217,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u8 Z2058 8),(R Z6262 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2787,Z7755,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z521 43),(R Z4108 u76 76),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1494,Z5374,Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z6849,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u62 Z2947 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1667,(R (R Z5590 u26 26) u90 90),Z1667,Z1667⟩,⟨(R u49 Z2490 49),(R Z7016 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3299⟩,⟨⟨Z1035,(R Z4961 u76 76),Z1035,Z1035⟩,⟨Z1879,Z5694,Z1879,Z1879⟩,⟨Z2633,(R (R Z7387 u16 16) u64 64),Z2633,Z2633⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u88 88),(R (R (R (R Z4980 u26 26) u29 29) u76 76) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1886,(R Z5716 u29 29),Z1886,Z1886⟩,⟨Z2646,(R (R Z7394 u16 16) u64 64),Z2646,Z2646⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3769,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R (R Z5236 u26 26) u29 29) u90 90),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2063,Z6578,Z2063,Z2063⟩,⟨Z2795,(R Z7762 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4202 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,Z5385,Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z6857,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4526 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1675 u88 88),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2497 49),(R Z7025 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1097 24),(R (R Z5004 u29 29) u76 76),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1949,(R (R Z5740 u29 29) u124 124),Z1949,Z1949⟩,⟨Z2677,Z7448,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z251 8),Z3826,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1306,(R Z5262 u29 29),Z1306,Z1306⟩,⟨Z2092,(R Z6725 u70 70),Z2092,Z2092⟩,⟨Z2827,(R Z7786 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z618,(R (R Z4319 u26 26) u90 90),Z618,Z618⟩,⟨(R u78 Z1559 78),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2308 45),(R Z6895 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨Z1755,(R (R Z5613 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z7144 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R Z5025 u76 76),Z1113,Z1113⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5771 u124 124),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2720 113),Z7526,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3868,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5297,Z1395,Z1395⟩,⟨Z2176,(R Z6774 u16 16),Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z7834,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4430 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u87 Z1606 87),(R Z5463 u29 29),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6930 u16 16) u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u24 Z990 24),(R Z4921 u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u43 Z1801 43),(R (R Z5632 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),(R Z7326 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1188 87),(R (R Z5055 u76 76) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,Z5843,Z2047,Z2047⟩,⟨Z2764,Z7733,Z2764,Z2764⟩⟩,⟨⟨Z459,(R Z4064 u76 76),Z459,Z459⟩,⟨Z1432,(R (R Z5351 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u43 Z2223 43),Z6809,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z772,(R (R Z4450 u26 26) u90 90),Z772,Z772⟩,⟨(R u24 Z1627 24),Z5494,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6993 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3239⟩,⟨⟨(R u24 Z1007 24),(R Z4942 u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1859,(R Z5654 u29 29),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7372 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1065 u23 23),(R (R (R Z4984 u26 26) u76 76) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1890,(R (R Z5722 u29 29) u124 124),Z1890,Z1890⟩,⟨Z2650,Z7405,Z2650,Z2650⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1254,(R (R Z5240 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u8 Z2067 8),(R Z6600 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2810 u23 23),Z7766,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z4214,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨(R u43 Z2248 43),Z6870,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z905 u26 26),(R Z4540 u29 29),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5600 u26 26) u29 29) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R (R Z5008 u29 29) u76 76),Z1101,Z1101⟩,⟨Z1959,(R Z5749 u29 29),Z1959,Z1959⟩,⟨Z2681,Z7457,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1365,(R Z5267 u29 29),Z1365,Z1365⟩,⟨(R Z2099 u72 72),Z6738,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2831 87),Z7792,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4356,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1579,Z5448,Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R Z6913 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z960,Z4632,Z960,Z960⟩,⟨Z1771,(R (R Z5618 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z7162 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R Z5033 u76 76) u124 124),Z1128,Z1128⟩,⟨Z1996,(R Z5787 u124 124),Z1996,Z1996⟩,⟨Z2734,(R Z7538 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3876,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1409,(R (R Z5314 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2197,(R (R Z6778 u16 16) u64 64),Z2197,Z2197⟩,⟨Z2872,Z7838,Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R Z4434 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1610,Z5476,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6936 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u24 Z994 24),(R (R Z4926 u29 29) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u107 Z1818 107),(R (R Z5637 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7354 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1192 87),(R (R Z5209 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,Z6005,Z2051,Z2051⟩,⟨Z2776,Z7742,Z2776,Z2776⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R (R Z4072 u26 26) u76 76) u90 90),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1444,(R Z5365 u29 29),Z1444,Z1444⟩,⟨(R u107 Z2228 107),Z6840,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z776,(R (R (R Z4457 u26 26) u90 90) u124 124),Z776,Z776⟩,⟨Z1652,(R Z5500 u124 124),Z1652,Z1652⟩,⟨Z2480,(R Z7002 u70 70),Z2480,Z2480⟩,Z3252⟩,⟨⟨Z1018,(R Z4951 u76 76),Z1018,Z1018⟩,⟨Z1864,(R Z5659 u29 29),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1072 87),(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1905 45),(R Z5728 u29 29),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,Z7414,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2077,(R Z6669 u64 64),Z2077,Z2077⟩,⟨Z2816,(R Z7775 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z573,Z4224,Z573,Z573⟩,⟨Z1517,(R (R (R Z5432 u26 26) u29 29) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2252 43),Z6874,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z921,Z4568,Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5604 u26 26) u29 29) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7066 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z5013 u76 76),Z1105,Z1105⟩,⟨Z1967,(R Z5758 u124 124),Z1967,Z1967⟩,⟨(R u49 Z2693 49),Z7464,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3858,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1383,(R Z5274 u124 124),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,Z7806,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4422 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1594 u23 23) u29 29),Z5453,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2322 109),(R (R Z6922 u16 16) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z970,Z4676,Z970,Z970⟩,⟨Z1778,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R Z7289 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R Z5042 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2021,Z5798,Z2021,Z2021⟩,⟨(R u62 Z2745 62),Z7584,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1413,(R (R Z5342 u26 26) u90 90),Z1413,Z1413⟩,⟨(R Z2204 u110 110),Z6787,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2880,Z7843,Z2880,Z2880⟩⟩,⟨⟨Z736,(R (R Z4440 u26 26) u90 90),Z736,Z736⟩,⟨Z1614,Z5481,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6945 u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z998,(R Z4930 u76 76),Z998,Z998⟩,⟨Z1833,(R (R Z5642 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2575,(R Z7360 u16 16),Z2575,Z2575⟩,Z3460⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3759,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5214,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2055,(R Z6066 u70 70),Z2055,Z2055⟩,⟨(R Z2784 u126 126),Z7750,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4084 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5370 u29 29) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2233 107),Z6844,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z819 78),(R (R Z4466 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1661,(R (R (R Z5587 u26 26) u29 29) u90 90),Z1661,Z1661⟩,⟨(R Z2484 u110 110),(R (R Z7008 u64 64) u70 70),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3262⟩,⟨⟨Z1029,(R Z4958 u76 76),Z1029,Z1029⟩,⟨Z1876,Z5671,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z7384 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1083 87),(R (R Z4999 u76 76) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1930 109),(R Z5734 u29 29),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z7440,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),(R Z5255 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,(R (R Z6715 u16 16) u70 70),Z2083,Z2083⟩,⟨(R u87 Z2820 87),(R Z7781 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4264 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R Z5436 u26 26) u90 90),(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,⟨(R u45 Z2299 45),(R Z6883 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z931 u90 90),Z4586,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1748,(R (R Z5609 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2515 113),Z7129,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1109 24),(R (R Z5018 u76 76) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1972,Z5764,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7484,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3862,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1388,(R Z5289 u124 124),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2850 24),(R Z7826 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4426 u26 26) u29 29) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,(R Z5458 u29 29),Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R (R Z6926 u16 16) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u87 Z980 87),Z4696,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,(R (R Z5627 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5048 u76 76) u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R u62 Z2751 62),(R Z7604 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R Z5346 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u43 Z2213 43),Z6797,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),(R Z7848 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4446 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),Z5487,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,(R Z6962 u70 70),Z2435,Z2435⟩,Z3226⟩,⟨⟨(R u24 Z1002 24),(R (R Z4934 u76 76) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1850,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R Z7366 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5218,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2059 8),(R Z6285 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2789,Z7756,Z2789,Z2789⟩⟩,⟨⟨(R u43 Z522 43),(R Z4118 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,Z5377,Z1497,Z1497⟩,⟨(R u107 Z2240 107),Z6850,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2949⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4480,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1670,(R (R Z5591 u26 26) u90 90),Z1670,Z1670⟩,⟨(R u49 Z2491 49),(R Z7018 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3300⟩,⟨⟨(R Z1036 u88 88),(R Z4962 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1882,(R Z5709 u29 29),Z1882,Z1882⟩,⟨Z2636,(R Z7388 u16 16),Z2636,Z2636⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4981 u26 26) u76 76) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1887,(R Z5718 u29 29),Z1887,Z1887⟩,⟨Z2647,(R (R Z7397 u16 16) u64 64),Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3773,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5237 u26 26) u90 90),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u8 Z2064 8),(R Z6597 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2801,Z7763,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4203 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1507,(R Z5387 u124 124),Z1507,Z1507⟩,⟨(R u43 Z2245 43),(R Z6862 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4528 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1676 u88 88),(R (R Z5597 u26 26) u90 90),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2499 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1098 24),(R (R Z5005 u29 29) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1950,(R Z5743 u29 29),Z1950,Z1950⟩,⟨(R Z2678 u124 124),Z7449,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z260 8),Z3828,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1360,(R Z5263 u29 29),Z1360,Z1360⟩,⟨Z2096,(R Z6729 u70 70),Z2096,Z2096⟩,⟨(R u87 Z2828 87),Z7787,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4320 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5442 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2309 45),(R (R Z6900 u64 64) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z957 u23 23),Z4608,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1756,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z7151 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5026 u76 76) u124 124),Z1114,Z1114⟩,⟨(R (R Z1993 u70 70) u110 110),Z5773,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2725 113),Z7527,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3873,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1399,Z5302,Z1399,Z1399⟩,⟨Z2177,(R Z6775 u16 16),Z2177,Z2177⟩,⟨Z2868,Z7835,Z2868,Z2868⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4431 u26 26) u90 90),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u87 Z1607 87),Z5473,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z991,(R Z4922 u76 76),Z991,Z991⟩,⟨(R u43 Z1802 43),(R (R Z5633 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),(R Z7328 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1189 87),(R (R Z5195 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,(R Z5854 u124 124),Z2048,Z2048⟩,⟨Z2770,Z7736,Z2770,Z2770⟩⟩,⟨⟨Z463,(R (R (R Z4069 u26 26) u76 76) u90 90),Z463,Z463⟩,⟨Z1433,Z5356,Z1433,Z1433⟩,⟨(R u43 Z2224 43),Z6812,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u49 Z2908 49)⟩,⟨⟨Z773,(R (R Z4452 u26 26) u90 90),Z773,Z773⟩,⟨(R u24 Z1630 24),Z5495,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6995 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3242⟩,⟨⟨(R u24 Z1008 24),(R Z4944 u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1861,(R Z5655 u29 29),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z7373 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1067 u29 29),(R (R (R Z4985 u26 26) u76 76) u90 90),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1892 45),(R Z5724 u29 29),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z7406,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5241 u26 26) u90 90),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u8 Z2068 8),Z6606,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2811 u23 23),(R Z7768 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z559 u76 76),Z4215,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1514,Z5407,Z1514,Z1514⟩,⟨(R u43 Z2249 43),Z6871,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2999⟩,⟨⟨Z906,(R (R Z4544 u29 29) u124 124),Z906,Z906⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5601 u26 26) u29 29) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R (R Z5009 u29 29) u76 76) u124 124),Z1102,Z1102⟩,⟨Z1962,(R (R Z5751 u29 29) u124 124),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z7458,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3835,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1371,Z5268,Z1371,Z1371⟩,⟨(R Z2100 u72 72),Z6742,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7793 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4366,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,Z5449,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R (R Z6917 u16 16) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u87 Z967 87),Z4636,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1772,(R (R Z5619 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R Z7171 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3376⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3677,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1130,(R Z5036 u76 76),Z1130,Z1130⟩,⟨Z2017,Z5789,Z2017,Z2017⟩,⟨(R u62 Z2736 62),Z7552,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3878,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1410,(R Z5324 u124 124),Z1410,Z1410⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,⟨Z2874,(R Z7839 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4436 u26 26) u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1611,Z5477,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6937 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u24 Z995 24),(R Z4927 u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u107 Z1819 107),(R (R Z5638 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7356 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R u87 Z1193 87),Z5210,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z2779,Z7743,Z2779,Z2779⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4077 u29 29) u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5366 u29 29),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),Z6841,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1655,(R Z5503 u124 124),Z1655,Z1655⟩,⟨Z2481,(R Z7003 u70 70),Z2481,Z2481⟩,Z3258⟩,⟨⟨Z1019,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1019,Z1019⟩,⟨Z1866,(R (R Z5660 u29 29) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z7381 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3599,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨(R u109 Z1918 109),(R Z5731 u29 29),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,Z7415,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,(R (R Z5246 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2078,(R Z6672 u64 64),Z2078,Z2078⟩,⟨(R u87 Z2817 87),Z7776,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨Z1518,(R (R Z5433 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R Z6877 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z922,Z4572,Z922,Z922⟩,⟨Z1731,(R (R (R (R Z5605 u26 26) u29 29) u90 90) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1106 24),(R Z5014 u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1968,Z5760,Z1968,Z1968⟩,⟨(R u49 Z2694 49),(R Z7467 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3859,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1384,Z5276,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z7807 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4423 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,(R Z5455 u29 29),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z6923 u16 16) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z971,Z4680,Z971,Z971⟩,⟨Z1779,(R (R Z5624 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z7298 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5043 u76 76),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2025,Z5806,Z2025,Z2025⟩,⟨(R u62 Z2748 62),Z7593,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R (R Z5343 u26 26) u90 90),Z1419,Z1419⟩,⟨Z2205,Z6788,Z2205,Z2205⟩,⟨Z2883,Z7844,Z2883,Z2883⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4442 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),Z5483,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6950 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u62 Z3183 62)⟩,⟨⟨Z999,(R Z4931 u76 76),Z999,Z999⟩,⟨Z1837,(R (R Z5643 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3760,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5215,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u8 Z2056 8),(R (R Z6098 u64 64) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2785 u126 126),(R Z7753 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,(R Z4100 u76 76),Z512,Z512⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5372 u29 29),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z6846,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2942⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4468 u26 26) u90 90),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1663,(R (R Z5588 u26 26) u90 90),Z1663,Z1663⟩,⟨(R Z2485 u110 110),(R Z7014 u70 70),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3263⟩,⟨⟨Z1030,(R Z4959 u76 76),Z1030,Z1030⟩,⟨Z1877,(R Z5684 u124 124),Z1877,Z1877⟩,⟨Z2626,(R Z7385 u16 16),Z2626,Z2626⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R Z5001 u76 76),Z1093,Z1093⟩,⟨(R u109 Z1931 109),(R (R Z5735 u29 29) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,Z7444,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),Z3820,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),(R Z5258 u29 29),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R Z6718 u70 70),Z2086,Z2086⟩,⟨Z2821,Z7782,Z2821,Z2821⟩⟩,⟨⟨Z589,Z4276,Z589,Z589⟩,⟨Z1547,(R (R Z5437 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u45 Z2300 45),(R (R Z6885 u16 16) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z932,Z4588,Z932,Z932⟩,⟨Z1749,(R (R Z5610 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1110 24),(R Z5020 u76 76),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1975,Z5767,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7485 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3863,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2853 24),(R Z7831 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4427 u26 26) u29 29) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1603 87),(R Z5459 u29 29),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6927 u16 16) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u109 Z3143 109)⟩,⟨⟨Z982,(R Z4700 u124 124),Z982,Z982⟩,⟨Z1784,(R (R Z5628 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z7314 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1185 87),(R Z5050 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,Z5828,Z2043,Z2043⟩,⟨(R u62 Z2754 62),Z7608,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,(R (R Z5347 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u43 Z2214 43),Z6800,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u88 88),(R Z7850 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z750,(R (R Z4447 u26 26) u90 90),Z750,Z750⟩,⟨Z1621,Z5489,Z1621,Z1621⟩,⟨(R Z2456 u64 64),(R Z6967 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1003,(R Z4936 u76 76),Z1003,Z1003⟩,⟨Z1853,(R (R Z5649 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z7369 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3467⟩⟩,⟨⟨⟨Z177,Z3764,Z177,Z177⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5219 u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2060,(R Z6286 u16 16),Z2060,Z2060⟩,⟨Z2790,Z7757,Z2790,Z2790⟩⟩,⟨⟨(R u43 Z525 43),(R Z4120 u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,⟨(R u107 Z2241 107),Z6851,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 Z2957 62)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1672 u88 88),(R (R Z5592 u26 26) u90 90),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2492 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3310⟩,⟨⟨(R Z1037 u88 88),(R (R Z4963 u76 76) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1883,(R Z5711 u29 29),Z1883,Z1883⟩,⟨Z2640,(R Z7390 u16 16),Z2640,Z2640⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R (R Z4982 u26 26) u76 76) u90 90),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1888,(R Z5720 u29 29),Z1888,Z1888⟩,⟨Z2648,Z7401,Z2648,Z2648⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3774,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5238 u26 26) u90 90),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2065 8),(R Z6598 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2804,Z7764,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4204 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6863,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z883,(R Z4532 u29 29),Z883,Z883⟩,⟨(R Z1677 u88 88),(R (R (R Z5598 u26 26) u29 29) u90 90),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1099 24),(R (R Z5006 u29 29) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1955,(R (R Z5744 u29 29) u124 124),Z1955,Z1955⟩,⟨(R Z2679 u124 124),Z7453,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3829,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1361,(R Z5264 u29 29),Z1361,Z1361⟩,⟨(R Z2097 u72 72),(R (R Z6730 u64 64) u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2829 87),(R Z7790 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4340,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R Z5443 u29 29),Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z6904 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3061⟩,⟨⟨(R Z958 u23 23),(R Z4612 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1768,(R (R Z5616 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z7157 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5028 u76 76),Z1115,Z1115⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5776 u124 124),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),Z7534,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3874,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1407,Z5306,Z1407,Z1407⟩,⟨Z2178,(R Z6776 u16 16),Z2178,Z2178⟩,⟨Z2869,(R Z7836 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4432 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1608,Z5474,Z1608,Z1608⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6932 u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R Z3153 u126 126)⟩,⟨⟨Z992,(R (R (R Z4924 u26 26) u76 76) u90 90),Z992,Z992⟩,⟨Z1807,(R (R Z5634 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),(R Z5197 u29 29),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z5856,Z2049,Z2049⟩,⟨Z2772,Z7737,Z2772,Z2772⟩⟩,⟨⟨Z474,(R (R (R Z4070 u26 26) u76 76) u90 90),Z474,Z474⟩,⟨(R Z1434 u26 26),(R Z5360 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2225 43),Z6833,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2916⟩,⟨⟨Z774,(R (R Z4454 u26 26) u90 90),Z774,Z774⟩,⟨(R u24 Z1636 24),(R Z5496 u124 124),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2478,(R Z6997 u70 70),Z2478,Z2478⟩,Z3244⟩,⟨⟨Z1009,(R Z4945 u76 76),Z1009,Z1009⟩,⟨Z1862,(R Z5656 u29 29),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z7374 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1070 87),(R (R (R Z4986 u26 26) u76 76) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1898 45),(R Z5725 u29 29),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,Z7412,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z199 1),Z3799,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5242 u26 26) u90 90),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u8 Z2069 8),(R Z6649 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2812 u23 23),Z7770,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z567,Z4216,Z567,Z567⟩,⟨Z1515,Z5408,Z1515,Z1515⟩,⟨(R u43 Z2250 43),Z6872,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z907 u26 26),Z4556,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5602 u26 26) u29 29) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5011 u29 29) u76 76),Z1103,Z1103⟩,⟨Z1964,Z5753,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7459,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3840,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1374,Z5270,Z1374,Z1374⟩,⟨(R Z2101 u72 72),(R Z6747 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R Z7795 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4368,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,Z5450,Z1591,Z1591⟩,⟨(R u109 Z2320 109),(R (R Z6918 u16 16) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u87 Z968 87),(R Z4640 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1774,(R (R Z5620 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R Z7172 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1139,(R (R Z5039 u76 76) u124 124),Z1139,Z1139⟩,⟨Z2018,Z5791,Z2018,Z2018⟩,⟨(R u62 Z2742 62),(R Z7556 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3879,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1411,(R (R Z5340 u26 26) u90 90),Z1411,Z1411⟩,⟨(R Z2202 u110 110),Z6783,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2877,(R Z7841 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R Z4437 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨(R u87 Z1612 87),(R Z5478 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6942 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R u24 Z996 24),(R Z4928 u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u107 Z1827 107),(R (R Z5639 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7357 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u87 Z1194 87),(R Z5211 u29 29),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2053 8),Z6007,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2781 u126 126),Z7745,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4079 u29 29) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5368 u29 29),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2230 107),Z6842,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1657,Z5505,Z1657,Z1657⟩,⟨(R Z2482 u110 110),(R Z7005 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3260⟩,⟨⟨Z1023,(R Z4954 u76 76),Z1023,Z1023⟩,⟨Z1867,(R Z5662 u29 29),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z4991 u29 29) u76 76),Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R Z5732 u29 29),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z7419,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1293,(R Z5247 u29 29),Z1293,Z1293⟩,⟨Z2080,(R Z6697 u64 64),Z2080,Z2080⟩,⟨Z2818,Z7777,Z2818,Z2818⟩⟩,⟨⟨(R Z586 u16 16),Z4236,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1519,(R (R Z5434 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z6880 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z925,Z4576,Z925,Z925⟩,⟨Z1742,(R (R (R Z5607 u26 26) u29 29) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z7081 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),(R Z5015 u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z5761,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3860,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2844 24),(R Z7817 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4424 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1600 87),(R Z5456 u29 29),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨Z972,(R Z4684 u124 124),Z972,Z972⟩,⟨Z1780,(R (R Z5625 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R Z7299 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5044 u76 76) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R u62 Z2749 62),Z7597,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u1 Z417 1),Z3883,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1420,(R (R Z5344 u26 26) u90 90),Z1420,Z1420⟩,⟨(R Z2206 u110 110),Z6789,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2888 u88 88),(R Z7845 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4444 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),Z5484,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6958 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u24 Z1000 24),(R Z4932 u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1840,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2578 49),(R Z7362 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3761,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5216,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2057,(R Z6166 u64 64),Z2057,Z2057⟩,⟨(R Z2786 u126 126),Z7754,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4104 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1493,Z5373,Z1493,Z1493⟩,⟨(R u107 Z2238 107),(R Z6847 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2946⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4472 u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1664,(R (R Z5589 u26 26) u90 90),Z1664,Z1664⟩,⟨Z2486,(R (R Z7015 u64 64) u70 70),Z2486,Z2486⟩,Z3298⟩,⟨⟨Z1031,(R Z4960 u76 76),Z1031,Z1031⟩,⟨Z1878,Z5689,Z1878,Z1878⟩,⟨Z2628,(R Z7386 u16 16),Z2628,Z2628⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z5002 u29 29) u76 76),Z1095,Z1095⟩,⟨Z1939,(R Z5738 u29 29),Z1939,Z1939⟩,⟨(R Z2675 u124 124),Z7445,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),(R Z5259 u29 29),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R Z6721 u70 70),Z2087,Z2087⟩,⟨(R u87 Z2822 87),Z7783,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4317 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z5438 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2301 45),(R Z6891 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z933 u90 90),Z4592,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1753,(R (R Z5611 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z7139,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),(R Z5022 u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1981,Z5768,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z7522,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3864,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1391,Z5292,Z1391,Z1391⟩,⟨Z2155,(R Z6772 u16 16),Z2155,Z2155⟩,⟨(R u24 Z2856 24),(R Z7832 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4428 u26 26) u29 29) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1604,(R Z5460 u29 29),Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R (R Z6928 u16 16) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z986,(R Z4712 u124 124),Z986,Z986⟩,⟨(R u43 Z1789 43),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1186 87),(R (R Z5051 u76 76) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,Z5831,Z2044,Z2044⟩,⟨Z2757,Z7628,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R (R Z5348 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2218 43),Z6801,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u88 88),(R Z7851 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z755,(R (R Z4448 u26 26) u90 90),Z755,Z755⟩,⟨Z1625,(R Z5491 u124 124),Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R (R Z6970 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1004,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1004,Z1004⟩,⟨Z1856,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R Z7370 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3488⟩⟩,⟨⟨⟨Z183,Z3765,Z183,Z183⟩,⟨(R u24 Z1216 24),Z5221,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2061,(R (R Z6289 u16 16) u64 64),Z2061,Z2061⟩,⟨Z2792,(R Z7758 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u43 Z530 43),Z4194,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1501,(R Z5379 u124 124),Z1501,Z1501⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,(R u62 Z2958 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4520 u29 29),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1673 u88 88),(R (R Z5593 u26 26) u90 90),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2495 49),(R Z7022 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z1038 u88 88),(R Z4965 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1884,(R Z5713 u29 29),Z1884,Z1884⟩,⟨Z2642,(R (R Z7391 u16 16) u64 64),Z2642,Z2642⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32505 ok32505)
