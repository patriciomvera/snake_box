import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 1008889885857677336) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 1144050653250650184) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 87970862792724) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 107212584845336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 13825064988) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 1071979316391034894) (lf 59928820162629) (lf 59928820162629)) (node (lf 15973843176) (lf 1098982773421408318) (lf 15973843176) (lf 15973843176))) (node (node (lf 44533509398543) (lf 1008906383028650038) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 1008898681950699560) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 122608700489796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 7231970447087142141994) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929301) (lf 8264952072126085890064) (lf 88520954929301) (lf 88520954929301)) (node (lf 855784546461073558) (lf 927841584031416374) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 882793497290637324) (lf 1728667) (lf 1728667)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 9372062965723380514840) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592305) (lf 136354475212896) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 7010609506107596963860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 10939269148) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 819741997492781086) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097464460) (lf 1004393987374891044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528306045013) (lf 855774093315014692) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 87970662170760) (lf 116559171977288) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339638579237) (lf 139649252048936) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 87970057420808) (lf 2023635) (lf 2023635)) (node (lf 9408965512754617893054) (lf 855787287454646320) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579275) (lf 9664200720) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 9371954895824997842998) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 846753699786522636) (lf 794719) (lf 794719)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 94562832187420) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 1062972116733624328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 93469226172458) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 89620801454110) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 10603724830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770998018190) (lf 1071979318001647654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1103514964915290292) (lf 8707709969688055742500) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325524299813) (lf 7822239241346715402292) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 8560036922513145774088) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 8781496953679609561138) (lf 3293449) (lf 3293449))) (node (node (lf 88521357582479) (lf 7526983234382605828120) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178115550791936065562) (lf 13825065018) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843877) (lf 8707718963693170966540) (lf 843877) (lf 843877)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 136347495383068) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 122604942393356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 97867272749106) (lf 15906726093) (lf 15906726093))) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228210703) (lf 819747495050919976) (lf 4228210703) (lf 4228210703)) (node (lf 1990867) (lf 14965932080) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 846767994779959334) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 918813493921284112) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 12080119860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007699) (lf 8560136001704948105224) (lf 1007699) (lf 1007699)) (node (lf 3408153) (lf 8781505966376422457404) (lf 3408153) (lf 3408153))) (node (node (lf 123156108083344) (lf 8264952076524132401176) (lf 123156108083344) (lf 123156108083344)) (node (lf 35738356244535) (lf 1008919572671742016) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852597349) (lf 846754799298150414) (lf 7852597349) (lf 7852597349)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 954846689523990552) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 123158993305676) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449944167) (lf 738671706507608084) (lf 7449944167) (lf 7449944167))) (node (node (lf 756688309946753156) (lf 954852741401444376) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538124898341) (lf 15033171996) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 122605479067668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1949928) (lf 1099005863165591656) (lf 1949928) (lf 1949928))) (node (node (lf 44533509398537) (lf 1597498) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 11274879016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 680007) (lf 1071986468652433516) (lf 680007) (lf 680007)) (node (lf 2089087) (lf 8781496949281563050026) (lf 2089087) (lf 2089087))) (node (node (lf 720660063086346376) (lf 819734301850910736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 12214288438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956932425629850) (lf 738667307924226060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999074) (lf 954849988058529820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362543153) (lf 1004379691844468744) (lf 4362543153) (lf 4362543153)) (node (lf 13282128667113555558440) (lf 882786896194338836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944059559947) (lf 112163272884252) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059301) (lf 9371765731446508404766) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 1004407181514620964) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724904574675183108148) (lf 1098968476816900132) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 954875282128011340) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 100067101294636) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023623) (lf 882793497022201864) (lf 2023623) (lf 2023623)) (node (lf 8120967233) (lf 1062952873400696880) (lf 8120967233) (lf 8120967233))) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 112155286831162) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 1062926485121531916) (lf 1843423) (lf 1843423)) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 1144008871808172060) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026932878448541828) (lf 87970326142988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 954870333990141982) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259883) (lf 112160789856286) (lf 4228259883) (lf 4228259883)) (node (lf 44535523155985) (lf 1004407181917274154) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800679) (lf 91263223595046) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593222676) (lf 98960341942324) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 846751500763267080) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 103359462211640) (lf 3293453) (lf 3293453))) (node (node (lf 8191075032088930599054) (lf 756688304577249304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026781) (lf 1144050653250650170) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 6936642382528994508814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 878288798419763216) (lf 40134926016521) (lf 40134926016521)) (node (lf 127554691580040) (lf 112155286831132) (lf 127554691580040) (lf 127554691580040)) (node (lf 99135754527523827993837576) (lf 1099000914021089292) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906480301) (lf 104464342564920) (lf 15906480301) (lf 15906480301))) (node (node (lf 711647915559436422) (lf 954870334929666092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 9150404808059149271080) (lf 7449403407) (lf 7449403407)) (node (lf 102762974726248130400632900) (lf 134155384815664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121032761) (lf 9002857875967457067046) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 711647910256951312) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319459988) (lf 112162266251316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007643) (lf 8560145008904202862600) (lf 1007643) (lf 1007643)) (node (lf 3375389) (lf 8707746011679214305340) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 7822239225953552613400) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 1117009263874179136) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 846754799298215950) (lf 7315693637) (lf 7315693637)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 112160387203096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17047216286) (lf 123159127523406) (lf 17047216286) (lf 17047216286)) (node (lf 16040927463) (lf 846758097833033748) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 13087473688) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 756691603112132638) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 122606956314666) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750792) (lf 123156241842240) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602810945683) (lf 8265069178910537269288) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 6936606350433440595976) (lf 581655) (lf 581655)) (node (lf 140204578889967) (lf 9003083058147849257002) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 972865490711134344) (lf 1008885487811117072) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524279136309) (lf 954863182198341686) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 9002749775282748817420) (lf 6510321693) (lf 6510321693)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 92363808899100) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1004396184519131144) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 90170691354660) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217707533) (lf 1335324) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884139) (lf 10603675678) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 1004396186532397094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706483601589) (lf 846766893926121508) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004497941) (lf 954876381639639118) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 11543314476) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 738665108900970504) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 1044939574134423600) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 83567178907672) (lf 1302559) (lf 1302559)) (node (lf 94300641436780481776877608) (lf 139646432968762) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1843297) (lf 1062926485121597452) (lf 1843297) (lf 1843297)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 12080021532) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 1004396184787566604) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 1098971778305130538) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 1171471) (lf 1171471)) (node (lf 3288653839) (lf 116558836432926) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 1099000916034355242) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 1044926379994775590) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 17047249022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1116991671687921716) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 846751500763332616) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 1098981670956531768) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140077751713934) (lf 92369177608216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 116553870278720) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 87970460336142) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 79791760605869320014209030) (lf 89620398440472) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7181131819) (lf 524316) (lf 7181131819) (lf 7181131819)) (node (lf 5302231115) (lf 1004396184921784334) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 855787294031331388) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477613) (lf 927833887450021928) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771093) (lf 130856849883192) (lf 134704738771093) (lf 134704738771093)) (node (lf 1121531563521933528) (lf 93463857463338) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6715326495144419672198) (lf 756683906128085008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 113261777895476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1071931485487497224) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 9003074060844199149628) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 9371765728147973521432) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 16643981376) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 846754800640425998) (lf 6778560549) (lf 6778560549)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 123159530176596) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 107213926793244) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 9371702681051725103134) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 122608298491966) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846315699) (lf 765702101975515172) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417992841) (lf 1335360) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089970077883973778) (lf 9371900844932887904296) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827033) (lf 6936615357632695353352) (lf 1827033) (lf 1827033)) (node (lf 1148555360443678942) (lf 107756703383600) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946378251) (lf 79169669562384) (lf 1946378251) (lf 1946378251)) (node (lf 31339772715033) (lf 112162400469046) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 6936741460621285212172) (lf 15101305045) (lf 15101305045)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 1008898681950502940) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 1004407179635572744) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899561) (lf 765703206855852070) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136398098442) (lf 819744752982736926) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 927828389891932190) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1004406082137194534) (lf 131405532684431) (lf 131405532684431)) (node (lf 134705544077493) (lf 7010609514903689986084) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 747672308155727880) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 1099009158747635760) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 1143997876691763224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94902964506261946789871642) (lf 1117004865827602490) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1013431976714764448) (lf 8560136003903971360780) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 1116992771199516700) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13893165191) (lf 1004406080392364044) (lf 13893165191) (lf 13893165191)) (node (lf 1639370194860933164) (lf 10738073648) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 5301854223) (lf 107213658587176) (lf 5301854223) (lf 5301854223)) (node (lf 7449485327) (lf 94569274638376) (lf 7449485327) (lf 7449485327)) (node (lf 696403) (lf 122608163455024) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 91264834273318) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579607) (lf 819734300642738192) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 918833285130879028) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 1044909887320424456) (lf 1007709) (lf 1007709)) (node (lf 3277077) (lf 7231979464182001549372) (lf 3277077) (lf 3277077))) (node (node (lf 123705863905425) (lf 810731500105793560) (lf 123705863905425) (lf 123705863905425)) (node (lf 1548468) (lf 927853678659469376) (lf 1548468) (lf 1548468)) (node (lf 1990851) (lf 6936723447322287325198) (lf 1990851) (lf 1990851)) (lf 3408201))) (node (node (node (lf 84122371432581) (lf 819744752580083736) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 139646433034268) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 1004407180038225934) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 1062952876890751036) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 107214598111286) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 92363809095720) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834406084) (lf 1071979319478042684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708339416) (lf 6936777505910978658346) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573011789929414664) (lf 8264898028930557345808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 136351522422836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 6936615359831718608908) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 9003083069142965534782) (lf 3440927) (lf 3440927))) (node (node (lf 88255274378863047984037892) (lf 83567716073496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 13825065032) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 738678309751390228) (lf 15638241445) (lf 15638241445)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 1116976278525181976) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 17046683720) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 846764700808478740) (lf 16443547813) (lf 16443547813))) (node (node (lf 756683911430455428) (lf 918823944382414872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350187) (lf 1117009263874179100) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 1004393986301149204) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973843176) (lf 107762877595716) (lf 15973843176) (lf 15973843176))) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1116985074618204200) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 1062972120760156228) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 846770193803214890) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954929289) (lf 98965710602256) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220161190) (lf 954863182198292534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 87970326118412) (lf 2056395) (lf 2056395)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738222010417) (lf 9372063005305799114848) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 7231970434992514236436) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 13086752796) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 819741997895434270) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970472097415308) (lf 1004396186398179364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528305913909) (lf 90165322580004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662154376) (lf 116561319460936) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339638579221) (lf 810742494819418156) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827015) (lf 801728703729385480) (lf 1827015) (lf 1827015)) (node (lf 8523817057) (lf 882808885621522480) (lf 8523817057) (lf 8523817057))) (node (node (lf 86871821664394) (lf 9664266256) (lf 86871821664394) (lf 86871821664394)) (node (lf 66524816023605) (lf 136351656640566) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 855760899175481356) (lf 778319) (lf 778319)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 918828887084204060) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 1071979315988381704) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 801734202898137130) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 107212987498526) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 1144001175226941470) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 122606955397162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027413064843444) (lf 9002857874867945439268) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 99516071190661) (lf 16643981347) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299797) (lf 8264961099116549947444) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 6936741458422261956616) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 9002857882564526833714) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282391) (lf 7600770210677578252312) (lf 105014166282391) (lf 105014166282391)) (node (lf 1548349) (lf 14227767354) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 882782498147827724) (lf 876645) (lf 876645)) (lf 3506497))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 92919873962120) (lf 475164) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729796874249) (lf 1044957718492545036) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 846774597218435122) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124972175) (lf 13087604776) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600043) (lf 819747495453573160) (lf 7449600043) (lf 7449600043)) (node (lf 1728659) (lf 127558314950704) (lf 1728659) (lf 1728659)) (node (lf 8121131113) (lf 8560136018197622521894) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268893319) (lf 1116971880478375952) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319574676) (lf 954862082686779444) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 679963) (lf 8707709954294892953608) (lf 679963) (lf 679963)) (node (lf 3424537) (lf 9002866895261339729980) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 9150395792063801491480) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 1117005965339246656) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 78070694674446) (lf 7047258181) (lf 7047258181)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 1008889885857742872) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819284126) (lf 136353133035596) (lf 12819284126) (lf 12819284126)) (node (lf 7047274535) (lf 6936714443421567451156) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 954870333587488792) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 16643981340) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 1062972117538930708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1933544) (lf 747687701318516772) (lf 1933544) (lf 1933544))) (node (node (lf 10035244958226898321416) (lf 112163272884288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 7600977385056530694184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 679959) (lf 1099008066416705644) (lf 679959) (lf 679959)) (node (lf 8523800687) (lf 9002857878166480322602) (lf 8523800687) (lf 8523800687))) (node (node (lf 7969714099905612644488) (lf 8264961079325340647440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 1144014369366425654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 6936714439023520940044) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 10603446300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11806208975238779568176) (lf 1004380791356112904) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282196222757367775272) (lf 765702107344224292) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 15944059559941) (lf 116559171977244) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 86865714036766) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 1044925280483434532) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724918087123332661300) (lf 801730897383931940) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 1116987273641410604) (lf 64325524299827) (lf 64325524299827)) (node (lf 1630359) (lf 87970057682952) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 1071960072789655600) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 123154966773776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524816023593) (lf 116553870213178) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 1098955282677366796) (lf 1827023) (lf 1827023)) (lf 3178809))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 98959939239964) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276495052932) (lf 122606285062156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 93469226434602) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 1008913529518686238) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288686607) (lf 9371864810638310735902) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412361) (lf 1004410480452206634) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 846767993437683750) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 1144050655733727352) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 98960878813236) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368537) (lf 74772159791112) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 1044938474622779448) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104918) (lf 756688305114120216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 17046683706) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 765699907113009166) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 878301992559493136) (lf 40134926082057) (lf 40134926082057)) (node (lf 127554691563656) (lf 113254932676636) (lf 127554691563656) (lf 127554691563656)) (node (lf 99135754527527676485877768) (lf 122606285078542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1067481769849749676) (lf 107762877497400) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600770206283894702214) (lf 11544059948) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449600015) (lf 100066832859176) (lf 7449600015) (lf 7449600015)) (node (lf 102762089264516544363790356) (lf 122608163455032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 93462246850602) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 882780299124572168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391773) (lf 1044938474622943292) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 14227767360) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693605) (lf 78070694739982) (lf 7315693605) (lf 7315693605)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 9371864807339775852568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796011678) (lf 9371954909019137376334) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577798375) (lf 855765297221992468) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 89620801110044) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 7600815249972386922526) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 14966587440) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846332147) (lf 765702099828031524) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605734408) (lf 123158389325888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 819754100241744018) (lf 9150512894450206359592) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974871) (lf 630578719991365640) (lf 974871) (lf 974871)) (node (lf 140204578889919) (lf 846774590507466800) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972865490711117960) (lf 1116971880478621712) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35737953558569) (lf 1116992771199598646) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 6936723446222775697420) (lf 6241820749) (lf 6241820749)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 918826688060915740) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 122604673695752) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 846766900637040676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217805837) (lf 548892) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 1144001175226892318) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 122606686961702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205973) (lf 90165322645540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 13826023502) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288981) (lf 6936714436824497684488) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1062953972912341040) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 954846689523630104) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638710399027) (lf 136347495497786) (lf 34638710399027) (lf 34638710399027)) (node (lf 12986944728738600517712) (lf 7010609501709550452748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 100059450884124) (lf 57728186064937) (lf 57728186064937)) (node (lf 4899528711) (lf 122604942131212) (lf 4899528711) (lf 4899528711)) (node (lf 16846250155) (lf 10737877040) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080514063) (lf 1144021518340046878) (lf 2080514063) (lf 2080514063)) (node (lf 7449485351) (lf 123155906297886) (lf 7449485351) (lf 7449485351)) (node (lf 44535388905489) (lf 122607492284464) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130743) (lf 6936777503711955402790) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250813060) (lf 684626312492679184) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 12080070708) (lf 134702322573477) (lf 134702322573477)) (node (lf 1117015867454554264) (lf 855758700152291336) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3490065) (lf 882809985133166648) (lf 3490065) (lf 3490065))) (node (node (lf 88521357598865) (lf 9371702677753190219800) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221912093) (lf 123151745351744) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 738668407435853838) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 79791760605869320014209028) (lf 107212584484888) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884532266470469812234) (lf 139646432968732) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 122605076348942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718443) (lf 882808891795603516) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394254614662) (lf 13087703092) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288702993) (lf 1008898681950650408) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206597) (lf 1004407183125233724) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905708437736) (lf 1044928579018031146) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1253401) (lf 756683906530738192) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1098953083654373384) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 882809985938522174) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 83567179153432) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 1144050653250650176) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 8560136005003482988558) (lf 15906709733) (lf 15906709733)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 3691323431) (lf 9371900836136794882072) (lf 3691323431) (lf 3691323431)) (node (lf 4362592317) (lf 9371954912317672259668) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 846758097833099284) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 100066497314844) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350157) (lf 94568603549726) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464516) (lf 10738098256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056519836713138) (lf 8560054952304818077732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 548928) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 123156577386536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 639585919246123016) (lf 1777863) (lf 1777863)) (node (lf 1148555360443547838) (lf 5369167920) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3959660571) (lf 918813493921579024) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136297) (lf 113261912113206) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 7010528436916257636364) (lf 15101305037) (lf 15101305037)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1116985074618007580) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412128261) (lf 116007604191240) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712016041) (lf 91270202982438) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000834017453136196747268) (lf 878301993499017246) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 954849988058808350) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770998051014) (lf 1004407181648838694) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498644) (lf 7231970443788607258660) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840614172431630340) (lf 15033172003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 136350985551916) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 747672308692598792) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 846774590507515954) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 6641539518842936737816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665770) (lf 13690830906) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764448) (lf 8707709956493916209164) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 12214255644) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177349128326) (lf 950363984375562252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429720636300764741676) (lf 127554087092272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 918841537642201128) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210727) (lf 8264952085320225423400) (lf 4228210727) (lf 4228210727)) (node (lf 942163) (lf 122608297689136) (lf 942163) (lf 942163)) (node (lf 17114783927) (lf 1044926379994841126) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691192343) (lf 79168729743376) (lf 3691192343) (lf 3691192343)) (node (lf 134702859460757) (lf 954862082686713908) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 7010609499510527197192) (lf 761883) (lf 761883)) (node (lf 3293461) (lf 855787288662622268) (lf 3293461) (lf 3293461))) (node (node (lf 88521290481808) (lf 810731500642664472) (lf 88521290481808) (lf 88521290481808)) (node (lf 1548460) (lf 1008918473160097856) (lf 1548460) (lf 1548460)) (node (lf 8929278100447367282850) (lf 765690005736996878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424585))) (node (node (node (lf 92918464454789) (lf 89620398735384) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 13690830876) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 122605076611086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718415) (lf 1071960076145508412) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361898509) (lf 918841538581725238) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 918826688061112360) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 122608297836606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905574121688) (lf 846770192461004842) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560988180) (lf 92368640737296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 139650057355316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 639588118269378572) (lf 1826971) (lf 1826971)) (lf 3473695)) (node (node (lf 88255274414891845003001860) (lf 918817891968090136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 14227767368) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 765699907515662356) (lf 16443613413) (lf 16443613413)) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 10201071640) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672799) (lf 113263388508236) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 1098966279941685268) (lf 15369543845) (lf 15369543845))) (node (node (lf 756688309476966532) (lf 918841536568459288) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055131661) (lf 14227767324) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 1004396185324437524) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843176) (lf 127554087092304) (lf 15973843176) (lf 15973843176))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 11274813480) (lf 32439284441139) (lf 32439284441139)) (node (lf 974937) (lf 1062977070374420584) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 8560136020396645777450) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954912905) (lf 9371756716550672252944) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 1008906378532044854) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1062937482385784844) (lf 1663131) (lf 1663131)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 127005875298439) (lf 819741997224149020) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 139653010145376) (lf 4362575929) (lf 4362575929)) (node (lf 66527500509225) (lf 9002857866071852417044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 10939334684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 9150404802561591132190) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 122606552743972) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316468) (lf 1044925280483147812) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 1335368) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 810742495222071340) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023647) (lf 87970057486344) (lf 2023647) (lf 2023647)) (node (lf 8523817025) (lf 103359462211632) (lf 8523817025) (lf 8523817025))) (node (node (lf 33537050976269) (lf 112159850332176) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339638497305) (lf 139650191573046) (lf 31339638497305) (lf 31339638497305)) (node (lf 1040479) (lf 76971183046668) (lf 1040479) (lf 1040479)) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 927836086473162780) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276964839618) (lf 1004380791624548364) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960523) (lf 93469226237994) (lf 7449960523) (lf 7449960523))) (node (node (lf 774698310208405636) (lf 918823944785068062) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 10603790366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 122606955462698) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 8707718976887310499876) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 16644333688) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 9150404814656219037748) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 765686708812726280) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 855787287454646328) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282383) (lf 86871619387416) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 15033172026) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 9003074034455920082956) (lf 942183) (lf 942183)) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 89619861569552) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691580068) (lf 139646432919580) (lf 127554691580068) (lf 127554691580068)) (node (lf 99135754527527676485877828) (lf 1062972117002059788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676941) (lf 1098976176351641650) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 107213926907948) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436175) (lf 819747495990444072) (lf 7449436175) (lf 7449436175)) (node (lf 1744981) (lf 129757338239024) (lf 1744981) (lf 1744981)) (node (lf 8121131065) (lf 8707709970787567370278) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282175639) (lf 9663905808) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 12080185396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007691) (lf 7231979435594699227144) (lf 1007691) (lf 1007691)) (node (lf 3473689) (lf 882808886426894396) (lf 3473689) (lf 3473689))) (node (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 13825065024) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258149) (lf 1044913185855242254) (lf 7047258149) (lf 7047258149)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 10201137176) (lf 125905692565637) (lf 125905692565637)) (node (lf 17047216310) (lf 139651667968076) (lf 17047216310) (lf 17047216310)) (node (lf 7449927751) (lf 9002749779680795328532) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 17046683676) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 122606553661476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 6936723459416915230756) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 116559171977280) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 112161460944936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778311) (lf 5239505895649074839560) (lf 778311) (lf 778311)) (node (lf 8523735103) (lf 8707718980185845383210) (lf 8523735103) (lf 8523735103))) (node (node (lf 972865490711134356) (lf 100065222246416) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953558581) (lf 100060390490166) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 8560027917512914272268) (lf 6510321749) (lf 6510321749)) (lf 3424553))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 819747494782369820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 1004392885984198664) (lf 565315) (lf 565315)) (node (lf 13282196222757233557544) (lf 90170691289124) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 24740957921293) (lf 116561319460892) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 954849988058759198) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1044957720103157796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320661) (lf 6936777502612443775012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 11543199788) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 1098966279136378888) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606860) (lf 136349106503696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524816023577) (lf 136347495432250) (lf 66524816023577) (lf 66524816023577)) (node (lf 2089183) (lf 846753699786588172) (lf 2089183) (lf 2089183)) (lf 3211577))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 98960341893148) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1004392886252634124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 1044928582776586282) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 10940039198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485355) (lf 113260301500446) (lf 7449485355) (lf 7449485355)) (node (lf 44535523123217) (lf 122606955659306) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 855775192826642470) (lf 16712130803) (lf 16712130803))) (node (node (lf 954846693886673028) (lf 1144050657881211000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995733) (lf 918833285130829876) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950553) (lf 1044909887320358920) (lf 16711950553) (lf 16711950553)) (node (lf 3408145) (lf 1062952873400696888) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 8264898033328603856920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 112155286896704) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 87970460073998) (lf 1925349) (lf 1925349)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 10939924496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 116553870213148) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1004392886386851854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 127554087092280) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 13087637548) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142112670088564097038) (lf 92363272175656) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 102762974726248130400632852) (lf 122608297689144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 846770192460939306) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224791) (lf 9371657637358869921808) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 7822347327737772490804) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827037) (lf 1044909887320621064) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 1062952873400860732) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 9150404799263056248856) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 1117015860944044096) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852564549) (lf 7010609502809062080526) (lf 7852564549) (lf 7852564549)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 7822347312344609701912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796011678) (lf 136353267253326) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257863) (lf 801722101290909716) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 107212987154460) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 8264898036627138740254) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 14966587448) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 6936741473815424745508) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 136352529055808) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177462849698) (lf 113260972589096) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 103367511432038938879508502) (lf 720654014831771656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204578824383) (lf 103358120001584) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2080612379) (lf 9664151568) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558553) (lf 12214337590) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 765688905688498188) (lf 6241820701) (lf 6241820701)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 927833887449874460) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 122604673761288) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 1044925284241702948) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000833945388945089052676) (lf 1597468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 86866250956830) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 122606687027238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641205941) (lf 1044925280483213348) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801155093) (lf 1117009268907638868) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286613) (lf 113261241024556) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385289) (lf 738665111048454152) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 1098982770468175920) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399830) (lf 1116976278524887064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064487979) (lf 589882) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890961569) (lf 7231970430594467725324) (lf 123709890961569) (lf 123709890961569)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 100059853537308) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 1004400582834143244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 103364830920752) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 810740302842593320) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259855) (lf 136350046027806) (lf 4228259855) (lf 4228259855)) (node (lf 53331750395921) (lf 14965735472) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783987) (lf 846767993437749286) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 1144013269854797876) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 882780298319167496) (lf 761939) (lf 761939)) (node (lf 3522833) (lf 1098982770468175928) (lf 3522833) (lf 3522833))) (node (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 136347495497792) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990891) (lf 6936714440123032567822) (lf 1990891) (lf 1990891)) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 94569476931722) (lf 136347495497756) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893214411) (lf 122605076414478) (lf 13893214411) (lf 13893214411)) (node (lf 16040943823) (lf 103364831084604) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 100066497347638) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 11274764328) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206549) (lf 1044957721713770556) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437720) (lf 1062942977795948586) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 31337759285257) (lf 7527028265980833103888) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 720654015100207116) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 8560172060188781084734) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 10201022488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341815) (lf 17046683712) (lf 4228341815) (lf 4228341815)) (node (lf 16443580645) (lf 8781496933888400261134) (lf 16443580645) (lf 16443580645)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 3691307015) (lf 123155503644696) (lf 3691307015) (lf 3691307015)) (node (lf 35738356228145) (lf 136353669906516) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 855765297222058004) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 107214597963804) (lf 11476787339) (lf 11476787339)) (node (lf 59927477755949) (lf 98966650126366) (lf 59927477755949) (lf 59927477755949)) (node (lf 990904631520952460) (lf 127558315409512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 8707628904894762926116) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 1597504) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 9371954888128416448552) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 666607517010395144) (lf 2023641) (lf 2023641)) (node (lf 1148555359906676926) (lf 127550328602672) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3959676955) (lf 927820693310537744) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136281) (lf 116560447045686) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832804045) (lf 8707628891700623392780) (lf 14832804045) (lf 14832804045)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 11274616860) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 122604673957896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 846768000148668454) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017453136398098436) (lf 89620801388574) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 846771849111306380) (lf 1008893184392560670) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 999912930287337614) (lf 1044957720237375526) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004498612) (lf 846766895268331556) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 6936723444023752441864) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 1098976173398360114) (lf 3547567) (lf 3547567))) (node (node (lf 88521357615247) (lf 711652308303462424) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 1144026463994478650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 9002857861673805905932) (lf 123709958095008) (lf 123709958095008)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 1144014369366392860) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 1004407179904008204) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639370194860736556) (lf 129753110380592) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 113809185431691) (lf 954855490918711336) (lf 113809185431691) (lf 113809185431691)) (node (lf 2886000655) (lf 98967321215016) (lf 2886000655) (lf 2886000655)) (node (lf 1745107) (lf 116011630624816) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 7010609516003201613862) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691241495) (lf 79169132396560) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 1008905279020466228) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 7231970428395444469768) (lf 1007711) (lf 1007711)) (node (lf 3326229) (lf 8560145037491505184828) (lf 3326229) (lf 3326229))) (node (node (lf 123156108132504) (lf 7527082313574408159256) (lf 123156108132504) (lf 123156108132504)) (node (lf 12685050028) (lf 1117004865827602496) (lf 12685050028) (lf 12685050028)) (node (lf 1876069) (lf 6936741461720796839950) (lf 1876069) (lf 1876069)) (lf 3457353))) (node (node (node (lf 92919001325701) (lf 107212584779800) (lf 92919001325701) (lf 92919001325701)) (node (lf 128654337392778) (lf 1144026463994478620) (lf 128654337392778) (lf 128654337392778)) (node (lf 1679437) (lf 1044957718626762766) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 1098981673909780540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 954863187500105782) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 927833887450071080) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1062972120357503038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 1062942977796014122) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 94567664025616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 100059853570102) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 765699906978791436) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 88255274414894044026257412) (lf 927825091357048856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 15033172040) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 87970862727188) (lf 15906676933) (lf 15906676933)) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 1143997876692058136) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 116561923440716) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 6567779561946705330196) (lf 1892455) (lf 1892455))) (node (node (lf 756688309946753158) (lf 927831143637172248) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59926672416811) (lf 1144030862041055260) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 122605479002132) (lf 59928551661581) (lf 59928551661581)) (node (lf 1949932) (lf 134151156957264) (lf 1949932) (lf 1949932))) (node (node (lf 44533509398541) (lf 1335354) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284424723) (lf 927833887450136616) (lf 32439284424723) (lf 32439284424723)) (node (lf 729111) (lf 1071984269629177960) (lf 729111) (lf 729111)) (node (lf 139654823035114) (lf 8707709972986590625834) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 119307817394313) (lf 819734301314039824) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 1116992771199549494) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 6272631652368769122316) (lf 2056347) (lf 2056347)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 86866250678300) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362575921) (lf 139654620758136) (lf 4362575921) (lf 4362575921)) (node (lf 13282196222757368004648) (lf 9002866873271107174420) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 13086818332) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 100066161770526) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139599) (lf 122606552809508) (lf 44535523139599) (lf 44535523139599)) (node (lf 112434528969722038816768052) (lf 1062939679261065252) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422773267) (lf 1597512) (lf 3422773267) (lf 3422773267)) (node (lf 33538661834789) (lf 98967589650476) (lf 33538661834789) (lf 33538661834789)) (node (lf 1826967) (lf 846764700003172360) (lf 1826967) (lf 1826967)) (node (lf 8523620417) (lf 1044938474622779440) (lf 8523620417) (lf 8523620417))) (node (node (lf 10478020865789331144716) (lf 113259361976336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524279119897) (lf 4832362554) (lf 66524279119897) (lf 66524279119897)) (node (lf 778271) (lf 1044912086343614476) (lf 778271) (lf 778271)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3342709) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 11543085084) (lf 26940786647049) (lf 26940786647049)) (node (lf 954875284410613892) (lf 1004384090159480844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181262891) (lf 846770199171924010) (lf 7181262891) (lf 7181262891))) (node (node (lf 918813498284261508) (lf 918841536971112478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686631) (lf 1144001175227007006) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412365) (lf 1004406082405629994) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 6936741474914936373286) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272277) (lf 74770549178376) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 882808885621522488) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 6715371531134182948888) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 16643981370) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 720657313769357326) (lf 942187) (lf 942187)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 107212047613968) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 4832362524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 1071979316256817164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676909) (lf 103364830920760) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955783) (lf 954857689941966892) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600039) (lf 8264961092519480180776) (lf 7449600039) (lf 7449600039)) (node (lf 64327135043605) (lf 130856849883184) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 8781496947082539794470) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546515) (lf 1143993478645252112) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1144013269854912564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 855758701360300040) (lf 614427) (lf 614427)) (node (lf 3522841) (lf 8560172059089269456956) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 819738699360550936) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 1008922871206674496) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852630117) (lf 6936777490517815869454) (lf 7852630117) (lf 7852630117)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1143997876692123672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796011678) (lf 116562057658446) (lf 139650796011678) (lf 139650796011678)) (node (lf 6912794663) (lf 6936723450620822208532) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 10939990040) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 756691602709479454) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 122606687879206) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 747687703466000420) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750796) (lf 116561319460928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 7822347321140702724136) (lf 133602945179827) (lf 133602945179827)) (node (lf 974919) (lf 630578717843881992) (lf 974919) (lf 974919)) (node (lf 115457101795695841518534718) (lf 9002866885365735079978) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972861642219094152) (lf 79169132642320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 918834384642506806) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 8707601870102859120652) (lf 6510321741) (lf 6510321741)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 92363272028188) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1004393985495842824) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 801730904363253796) (lf 16712016103) (lf 16712016103))) (node (node (lf 42333143965709) (lf 286748) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 1116979577060016158) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 1071979317867429924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641320629) (lf 9002812838871671652388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190509587) (lf 13691805772) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 11543248940) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 882809985133166640) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038557708) (lf 139647641436176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524279021593) (lf 524346) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826975) (lf 76971183112204) (lf 1826975) (lf 1826975)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 1116991671687872540) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1004393985764278284) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1062942981286101034) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 13087522846) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259879) (lf 9371873817837565493278) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412305) (lf 1071979318270083114) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114800375) (lf 91264834207782) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087250813074) (lf 17046986878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460787) (lf 927840484519788596) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272217) (lf 801715505831755784) (lf 15101272217) (lf 15101272217)) (node (lf 3440913) (lf 1071960072789655608) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843072142) (lf 9150341748868272947224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064438813) (lf 113254932742208) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 846764700405825550) (lf 1990885) (lf 1990885)) (lf 3260741))) (node (node (node (lf 79791760605869319544422404) (lf 13087408144) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3959791659) (lf 123151745286172) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1004393985898496014) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 134151156957240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394321764490) (lf 1116999922052169780) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328850567259275278) (lf 918826688061063208) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 134705007239381) (lf 127558314950712) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641238745) (lf 855777391849898026) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 6715371526736136437776) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 8265069185507607035956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 1062924286098538504) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 9003056046445689634876) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 15033172032) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 7231970431693979353102) (lf 7852564517) (lf 7852564517)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 113259898847256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260921) (lf 139651802185806) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257831) (lf 6936777493816350752788) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 94568939094044) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 92369580261406) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 116011094507580) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 7010528450110397169700) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417992845) (lf 524323) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 116559507521576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 639585917098639368) (lf 1777875) (lf 1777875)) (node (lf 140204310388927) (lf 104457765847088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946378259) (lf 1143993478645497872) (lf 1946378259) (lf 1946378259)) (node (lf 66524816023607) (lf 12214403126) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241755165) (lf 765688906225369100) (lf 6241755165) (lf 6241755165)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 954855485616750620) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1004406080123928584) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1098968479770247204) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017446539126980612) (lf 756694358199435294) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 918821190502973470) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 950362886608748582) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 1098968476816965668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509573) (lf 14228414548) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325524332597) (lf 116559775957036) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901717) (lf 8560027915313891016712) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 107757508788272) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 10200776728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576115755) (lf 139646433034298) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958095064) (lf 846753701128798220) (lf 123709958095064) (lf 123709958095064)) (lf 3178813))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 954863182198259740) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 122604942196748) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 104464342564912) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 92369915953192) (lf 5301739535) (lf 5301739535)) (node (lf 7449600049) (lf 139648580960286) (lf 7449600049) (lf 7449600049)) (node (lf 53331750363153) (lf 116011093688368) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 855775192826708006) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 9371630615761105649680) (lf 1677910035) (lf 1677910035)) (node (lf 103915996881045) (lf 98960878862388) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 74772159856648) (lf 761931) (lf 761931)) (node (lf 3178773) (lf 107757508788280) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954577) (lf 6715425574329711493144) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685050028) (lf 589888) (lf 12685050028) (lf 12685050028)) (node (lf 1925315) (lf 747675607227482126) (lf 1925315) (lf 1925315)) (lf 3375433))) (node (node (node (lf 92918464454791) (lf 756694357796782104) (lf 92918464454791) (lf 92918464454791)) (node (lf 128654404575394) (lf 589852) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772278987) (lf 1004406080526581774) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 1044938478381236284) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 107214597996598) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 1144006672785031208) (lf 3288670225) (lf 3288670225)) (node (lf 134704470204565) (lf 1062972120223285308) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933528) (lf 1098971775351783466) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330428896601853558792) (lf 7600815242275805528080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104703966975552176150) (lf 9371954894725486215220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 639588116121894924) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 1044939574134571070) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044227608610) (lf 1143997876692008984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148511) (lf 13690830920) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 855761999895183374) (lf 15638241477) (lf 15638241477)) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 136349643374616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 139652204838996) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 1098959680723943444) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 10939219996) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 9371756724247253647390) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 130856850292846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 64329148440629) (lf 846766893926055972) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 87970662170764) (lf 139651063988288) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538930286643) (lf 136350717116456) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777815) (lf 765699906710355976) (lf 1777815) (lf 1777815)) (node (lf 1148553160883421374) (lf 134148203675696) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579283) (lf 1116971880478670864) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 123157516910646) (lf 35737953542185) (lf 35737953542185)) (node (lf 123160135106764) (lf 76969572433932) (lf 123160135106764) (lf 123160135106764)) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 1144006672784883740) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 1044957718224109576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 855775199403425830) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 107212987432990) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 1116979577060065310) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978770998050958) (lf 1062972118746890278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1117027414004367540) (lf 8560136017098110894116) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 819754092523339828) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288921) (lf 747672310303211528) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 7010609522600271380530) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282395) (lf 711652308840333336) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550600218) (lf 1117005965339246650) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958062240) (lf 855760900383555596) (lf 123709958062240) (lf 123709958062240)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 4295442460) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1004410478438940684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639370194458083372) (lf 134151156957232) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 87420906365063) (lf 1008913530189774888) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436199) (lf 9371756729744811786280) (lf 7449436199) (lf 7449436199)) (node (lf 1728707) (lf 122608700391472) (lf 1728707) (lf 1728707)) (node (lf 9372063017957968363702) (lf 7231970444888118886438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691175943) (lf 79169669267472) (lf 3691175943) (lf 3691175943)) (node (lf 846776247694688404) (lf 1116991671687970868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680011) (lf 846751502105542664) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 8707718990081450033212) (lf 3375385) (lf 3375385))) (node (node (lf 123156108132496) (lf 7600869289869380583448) (lf 123156108132496) (lf 123156108132496)) (node (lf 1564735) (lf 13690830912) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 78069084061710) (lf 7315726437) (lf 7315726437)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 89620398800920) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 1117005965339246620) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1062972117136277518) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960233) (lf 1044939577892864062) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898505) (lf 954870335600754742) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 954855485616947240) (lf 35737416572945) (lf 35737416572945)) (node (lf 9002984002601856041108) (lf 1071979319612260414) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833451) (lf 7010609518202224869418) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560971784) (lf 810727102059282448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322663) (lf 100060390441014) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 87970325856268) (lf 2056403) (lf 2056403)) (lf 3522847)) (node (node (lf 99517413531813) (lf 954846689523925016) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 16643981384) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 801728704534691860) (lf 15906676901) (lf 15906676901)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p28411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113613f8d4b089a35bc14f82871a26124e6a280970419113613f88371a3a00940f584931a26010c10b8359069635cc6a78d57089a20ec23e84971ad617b439884409077010c06680970126351468d82cb1a95113627284e71ad610c424b844c888310b42f684e7088120de0f5804706ae085a249c27f1a960a1441b8d44891f124c2478588906f192c0f5827690631cac3cc830a8f9f214c3cc476782fa1cf639e87668f9b160c250475b8eb62112304c6410c1219642e4883110a6209a3e4c43108991d6602f852e8e931b9435247458f9e20ec4214731824a1a3c0f487c90f9e1cac39887990eb2210c18586a7073a04ea39ac05904550aa642a8794817702ec6a581eb0e6a34fc154822b002201647c58d1b05b235c239acd4b03d60b4c16883179ae2346c04e8f8a8553352c0f585d10c3609f46b8809d05b2346a106c1eb04e902ee6a28d4b1f660b2c05d80591a3502ee6a28d4b03d63ecc166822b0c3635c2012c1eb063a3f3401283170e8a09fc106821500160aa46b980bb1fa60ab415b8d4f1a8a0ed46af42a9863a0c5c0f5820d042a011c68e800b0e8a0cc41a18d4f1abe0c4c1548ff6841b1d143018d73041a344c15a8ff0841b1d1413f83170bfe1cd46b786031ae61d2410685dd0b960c747f48d6b085a07ac01884870cb620d439787cd08823ecc27284e70456347400981508e8b0c5c18e8d4b03d6084410785ff008635bc3a28836862f0c740f583171aae3ff46a78fcb1ae60cf47e343179aae3f946a78317063a07ac7f58d73067a34740948ff706253fae18b8fe51a9e0c740f586951fee0c527f2cfcd062e00946a283b51abe0adc7d98fdb84ba1a2a18bc2a91abe0c5c7ff8d4e90731ce441c43179fb604a418b4fdb863a07ac7f9478b90a61e2a7e6c31d03d6079c0f48d451a9e355c7e682a91abe0cd419b8d1d1ae604a47e94fcd83d2353c18e81eb1f9a3f1e68e804702523fe239ac0bb106e1cd46b94025863a352c0f58fe5004a09fc108820f0bfe010c6b78745853e344a012c31d1fca07ac01285ff0422085415b80471abe0c5e7f58d1c804b0c747f28fe91ad610b40f58d6f017635cc2f38749106e1cd46a28317042a009402180471a26347404784870e8a3f6c13943179fca02ec6b988370e6a35143a48d6f0bce0c747f48d6b03d6173c7e38d13056a357c19583431a9e34747fb83169f8f023c2438fc704e53fa60f5804b0c0a085241bc0bb1ae60c740f5820f008e3fa468e4749817635cc6b7831d03d618fc3218d450e6a083c00482788e6b0aa47f840bb9ade0c740f586030422085401280430096011c6898d6b1a3a02ec3218fec817735bc2f48487085a196c41a88370e5e1cd43e68749088204e405d808f1fdb3fb46a24fe59fca353c800827f1aae3ff618e81eb06460c9468e8ffd1ae540067f28d4f063a07ac7ff8d451f6609746ab8d6d063e0c8c1928d5f1a3a35cc0238603042e0ad415b8d131ade023c2ef864304e61e3c39588310cb611f42438fa91ad53ffe6ab831d03d60c7c19183251abe34746b982a91ffb011c30182169ff713c47fac52f0c3310cc02d84b90c32116a7f2c31d03d63f9468e804702523fd47fcc2170b9e0c627f8cff11abd3fde6a28ff71a953fd67fa8d451fca3474094831d1a9607ac1898ff79f660b241bd8d669feb3f9468e8129063a07ac1548d5f1fe73f4c6b98ff1866e355a7f7c16f07113f967f28d451f9a3fb61548d5f1fd70cd46ab4fcd83d60c747e64fe9867a355a7f2cfe51aae09fc13683351abe0ad415b8d131ade023c32182730f1e1cac4188fb304ba35b42ef8fe78cb611f42438fe31ad53f966ab833d1ae60c747e5c1eb1f953f160f5834b1f893f8e218804b0c0a11227f0c4e509ce35ac7efc431009618142254fdd8c9609ea3adc7350eb53f6e429878e9fb3004413c44a38a3e0e2224fc4a30ae2127a7ebc8170e911d1e3a38fd590921f327e9c69506313f460f5804b0c0a084a7e7c6e91aad1e1642487849f9b355c191833d1a9e35cc7e5c6030d2a0c6400582168e8b1d143e480bb027211027e4c65104f13f1e32d878f10a620c27e2c313062a002c2e782169f8716642a385b89f831d2c7dfc85b0ee903c628a8779109e201a077c0ef002203c24e3c3ab072e0eb44e34fbd87360ebc4f34fbb8d2a17d435d4fb9813a192c13e4fb78c36192433e4fb58b521c642c184ba8fbb20f43ee4fb39a7e352c1638d449f6316a426e85470a5d3e4e2d4854d0b75337e2d48f9299bb337c66e852e98b7316c62e852e9f5f0c6c2ea827c9f5b3e040e88fab8342008a7d4c43109ee18042264fa581a63e927d3c64f0c9a16227d2c0d7138518b640d862b90ae1fe22e0c62d0b8218aa7d1c59509d63e860d48f9f8ff63e76427876c9f3716440d485b31f331dac42b881a9f2f0f441d1842a8fe711c4245473b8e761fca7cac147031d3e4e23a84bc9f2316a42cd85b69f1f1a6418c4f8d9a72351c1208d4c9f17194413e4f8982fa3e1e3ba885b0ebd3e162a881909f071df4411885e8327066c1e683bc8313064c28f81889f03059c0cf81d09eff169c0ca89ec96bf0c141ba4b45860a0f141a349ed87d602624f1c9e3168a2e4c1c78b5e93c7280c4f6838d13c52d161d08395168902660ae81b4812b025404c8588862f04a418b4f7d83c607e27bdc041018d) (q (ReplayFast.packedGroup 6 0x1d527eecffb0e9d1fae42d87ea82ff07bc7ee417782fe141c0bb504b880640b22ddc5a903aa16ea824c6f11fee2c8a823c7a30f7541162b485590355410e7fd87bea083141c2828378a07f136429b81390d461654276503d815e1324087503b8c4a15040348451099a11aa81cc2f5206f0fa421550358a3e14b437a503385ea3c52806c539201940be0b085af03a607240c8818d01b640ba7c6c2f51ca53b4676882571f1940c610d82f71d9940be09e901aa05b086c1bc4793907a1e4a7cec13303551d8e7e7817a8293165c05787631f3a06a20a0c1490282008a815c19b079a04c40d55029815e06a2813c4750b110e0e09c85950d4630f21c0c3810a5a0e0a812c5950266056469f502382ca40862a5818ca03f16a42dd4d718aea15b46b8501d8b5216f280dc07900ea008a80cc375077a405e3d287b190ae1ec280ac4d9087213a23d1c85b0f4516ee2a785ba9007216c4018514a0271b5436c85daa0230c9c71847c58f8e1f1242ec85d0fe320f43f8500f80ce05f2806c13302f52d7e363839116bd402e1828192a0131b4c37a50078a2205e2802c5f90421400e29d84d70b65126626e84988eff1f1c3bf50019cce39f419d8e329fff1de41ba87a7909e1e9a7fec81d1ff7213c3b14fa98da21b342ed4841909221026b9c5a1033a16cc40c885b02b20fec6b947759f521dd27fcc7050e06176a7fbc4e10e061a6a7f9c5a109a216ca7f8c2e51e5513f626e859d09f93fb626e84fc9fd71f0c42281b69fcf39a42118e569fcb029c0d644f989ba13e2410c82310413f8609483129fb7066c1e481aa9fb306ac7e7c76b0ec13f360ca81590fa206d27e5cf8702f502260ac8d4a810f021c0038088964718d45914fc988120e127e3c6af0d6a176a7e2c133187b136461e4fc3860a3cfa7dac6731f6719dc2ed4faf8aa206327d4c85b103135ce3ba81b49ae305b40e548e58aa223920d0c1a101b607223fcc3a10ff134fe29c84d91a7d35be4108d6d90461f0a3fcc4d90a72056409a817b0ebe1d8442d88570eea1fe40da855b09d9216642d88589aaf03dc0d44d4b8b4e0f940ce81b49a8b1fe43ecc8570fb11fee42787fa9a7f13b40bd8d1d8ff2215c3b04d1b8ff2215c3bb4c3d89da2cae3fd884f0eda06aa592c6110e312c8e36785ad0c5e176c38286730e3123960b2818c908f13743598fa70bb52116411877c8ed7215c3b548438eea216c3dd483b82ca1b6c1c24831832a3dfc3e8c1ab0f6f1dd442d87688f5b16a47e147ab8d9e1e6e35b87998a921bd23c8c53f0b6507e601b81f88f1f0eb42a2817c8c3f025c7e4461d8c3e187429747398db61c6a397c04101990c5e04b80c483cf079c7d983171a36079c69f8d4b03e202747c582d31ae10c5e0f38d3f05a2352a0f3cd4b062e359c1bd81e684f7192c04b82b304f50c5e6a5831705923512154c2a90f050c5e6a581f105ae0b5418b472d81421622139c34f0de5033e0f882728197032c00480ce8e5715440c7468d8c3619447ec822c86ab07c41aa45e18c021af22e3c51b0a3a3ed21aac12906aa3f4a24cc59909f9124e0f8837b06363ebc2e980110459124600380e8889b205c3e843d5892212642c443b1885a139c21f41e783e2079c139c011003208b42e9831a83cf07c4139822d0026016418d8d1b0baa0b2c0f342738ba2186c13e8d71059a3512138c1e30bde0d040fb420d8c8219620f3c27d1a8902ee33185da805b01247d440258bc202ec226825d1ada355c1068d45005a08bc012849306d63fdc6a7873903ce0ed41388d5f056e0ad46b78d130bbe09cc1d887ad0e5a20cc7f342738176113412e8fcf1ad9079e39c820d09263fdc6a7844d1a8a352c1648d6706fe0df41b582cb1a360b346b880bb0bc207fc101825d1ada355c0f3802d045e009461d8c3d04e6171c32183091ade1e6415b82b90e56357c68987ab0f6e0ec41ea86e10dce06946b98d1d1ff61b0a139c739041a124c7fb8d4f06d602ec2f081ff0406113412e8d6d1aae35140f3802d045e009441882b91a26023c139878f0f221cac39787ab0f360ec418486e10dce1a3435e8d72906302ec7ed844c8e73352c2148d568df71ce442346f38de6147437d45e1841a35146a588451076357c2268d571a96210c6a7849306d6178421488e48bc308346a281e7004a0d5c1ac8d1d1ae6049434788310bc1239601680251649178605d844d1aae09746b686e70bc2009441f8fe10d4d210e1bd8fc49077113442188e51076359a249c44d041a35146a581eb092523961068d450592352a421c8431a9608346a28d4f076a0b246b380bb089a09741068d451a9607ac16682cb1ae2346c30d8059045a0dfc345802d11ca113430d80bb040e09746b68d5703d619242ed86e916561abc3794843841a351401680251086353c1da8b229087352c1068d45108621161648d669087113441dc20d1a8a352c0f5837b09270b341658d711a36186c02c822c889b3ecc106c44d1a9607ac106809d1a360b646b8865104ed0836106844d81760ab4249809d089a3f6c69f4493855a07ac7c58686889b352c1688d1a805b352c01685ff1ade0a1c6a285cd04fe07ac14f8d13012e09e2016c27f1a9607ac0168d5f05360a0c14e8d131a8a35bc04b8fdc805b09fc6a588371a3a113401680351a2635ac41d8d6f050e124a41dc4971075) (ReplayFast.packedGroup 6 0x11cc00246398c72176a88dc6050f9144661af8fbb06d1207e3f8881ea22f05840c85113a22613b288ad065222718ac888c81b0b65443e28884aea21b0fdc0ce90aea217159c0d9510980aa0992883c4090395441621b848aa2070ffc8425101808a112287fcffb10b543f631d86f2a1f7114406a90fb10b541b683684eca1f71f6c23550078fb6119a236c46d08d6139c8034fc982da1b6c7e450f9886e04b427d50f78a2205f287ac2230dba1882879c6db08121c82878c053010143be35b86f4a1db1c6c38c83df0cda06e425890eb8fe21dea874c5670915439e02080c4a1cb34740bb50e38dae0c3c34d50e18a2a1f7423550df8bb6437623b86750975436e01d8080a1b311b46a2cd4509d1216e3bc87ef10b5435e21b849e896f3e9c25b847aa1ab056c1ce817ca1a7114425750d1804a09aa867c03f088d43362fd86f6a19714ac25e50c981260332863c54d0b6d431628d85b6a18710e4832848921831f9c3fe508f8b2610e48479064a17f059c01150bd83ee1e244078626a177180422446c388ea12ea35fc6c30b9e1afa85cc54d0b7d0aa67be82a9060142de23884aea16b159c25750b382ce04aa858cd4508cd429e40187f6a13f165c099900d08723f12406c733101941b668e81789fdf08847f7506b8b32151c2db50598096181410b504b88e212b2801c59121593ff629486f89f9b01242244fc59a3a41927dec5290ded3eb632b86829f4717dc2224f9b8da61bda7cac3991ff935ce01d803f09f505be0b7805780ae14ba5a2c44309f1211e356884690b7168c853413f8a9604fa42bc55121252156834906c90a7165482c484f8b4e3f32426c5951f891cc61928730909316bc7d6483d89b23e8a419c5a11f3520be29a906a90531b2c82548278a7e35ca3fcc5a70ff1208e1c68b44902f0d0c84f48158b42400a0fcc5f103f11a360f7868c90270eac7de47c78a963e520dbc5a7036d0c2e0f4830a861307a4184430d83d20c3221ec42d087910fe216843e83ef078c0fb41fd83c607f2257c5a3095d13b626c84ec89d3136427441bb8b4e06ea0d9c5a7036506e62d381b88e1f169438744b58b4612d2259c5a3096512b62d184ac8963168c25841fb83c607ea0fac1e303e91e863e387a08fab208c3ea475390461d4a3b8c8230ee11cfe424873e8f9721543e5478390aa1e0a408c85510651f9e41e87e68ea320f43a847df909e1f7a3c6c84f0f192026427884c8f3b213c3ce480790ae201a3f1c8570fc51ee642d88088f5f216c3d744738f7211ca22ac7b908a9203e3dc882e8fa71ee43e94741902e1d022e4c853104e1722406c8290b9115ae40a856a9017204c2b54809901e15aa403c8110ad514564048514900b203428a47df900e14523eac80b0a291cde402851488e71f7c23944558faa1152002c7370009087e0f2821ea15f05740dac5a7036942b629f85b38b4216ca4f6c5a713d92c962d68b24a0e315448384fe183e23f82220c03508811cd60f687348c3f07bc30f4fb983de3ee27e9c1f11fa53e3e0f88f8e9f1707bc7c5421783d6085a10ac1eb042911162188444889710c4225469b89c21a6a095c4e3025508460f58210842707ac109420f83d6083a116c1ed045909d60f782748b7316a42dc422b83da08aa114c1ed0451089e0f682268a03137428044fb89ba13ea27fc4dd09fd11ee21a847a888f10c422344498862112225ec5ab097916fe2d485be88b710cc22d427d83de09f213bc1ef04ed09e60f78278897f16ac25f44bb8b5612ea260c5ab0981130e2d584c28e4316b439047198b5a1c6238ec5ad0e3934d60128d349a9f079c6a7431983e20c6218dc1f106350c4e0f88312862b07c418a50ab82ca3e120e7c5af039d07262d781c8839716bc0e541cd8b5e073238dc5ad0e351c7e2d6871e9fef1b547fb427b83de09ea7c0c5af1f0141ae269906aa1531c14381867716463f1c37941d18b5e0742853c1b30ace12ba7fec15b0f2314fc2d0817d1ffa1e42852c475094135c62048d70a147056c1bc4b258db22c92850c62308d9427e19e83451d61427637a86f921371ab4591413f831a064409f901a834316bc0d050998d9e1be23f4c8230fd1425e34e86f28fb311443f984670fb21f8a84ac165031d424e36786f50df21abc59150918d3a1bd2847cd4508c9423606d80df0045422e7ec8176a11311d42cd849aa10f051c81150858b4e05640da50838b2a04cc7ed50818996417a802c1eb20093e262a1806b1f111f6e42787da89d713640998fdb1f3e13aa83fc06b075241e283ec42b208605f26b6c54302f91df63be8d6d085541ee830842a9fd70bd42d18fea8ee71f1c3b950798b2a04cc0bb8fcf1fb541de3dd842aa0eb188c3444feb81b23faa839c35b031940e61c99038a0e31b4c37c506f8e020fe480545bd8b52075c2de506d8b5a19ec38c871d0db6102a835c62500d210e423647398b5e102439c50698b5e19ec07187190a521302833c7eb0fad419626c84eaa0c702bc0d645b78b5216da69fc1331a7d41863b587bc9fd73fac215505f88a211aa82ec7eb0e9540a62cb9028987b165461e505b8aa21bd282cc1391879415e36786f4a0ab04e40d550538ef21e9c1bc4733800a205c399505182b205ea827c0a7023902662d38405013141362d3840101311d363b5874c8fff208c3ff47558f8e))) (q (q (ReplayFast.packedGroup 6 0x327c66381df01863314666842324332c0457e84c715f5485e1688cb081d7014c07549758b5616a44bc8977098e25d27bcc4c71619327e66182ab18a5312e0ff8c4b0556324464982cd193e324c16582c718d6323c79cc61b0e693cd601781f49e1f16ac2d78f0e9e2316ac2d782c905aa333c6408f0f813a0164079437386e633bc66a8249194d3bde2a886f8995b0cd419c8ec286e70dcc671824d19490dce122825319590b8e1b98f351dee0b8c79c437386e63de41668f0e86e70b2416b8f1086e30dcc28983708e8f154404240b5813a09e2018c031087a1d1c05a4f7d80523df290ac05f00b212f2909c02f1ef93aae7f18449007e09aa220c02708be11040368e158fa61d0a495c92b1c2a0cfc755492b86520c9c7044929925624a401152118a5a1c6438d861b06fa08b21bbc039022a0dda907c67908ae12ea906c5f7007e112a752c551028e13f475284fea2c313248b050cd8be64332304c5df0c11140e28185110b661dd40da520b8d8e189437551cb8a9601e40a2818a9de7368474f82a51e513ad613b827d012e0b12752c6d302ca3a4637b818f1d1700fc2fb84489a730aac02180cc8807086c2018ed69a6f34e475a8e91047e34da69ccd390466092c6a04d399ab208d476d4d3189a2472a697cd31049208f412a8d2e9a6334c412782371a7134c67458d309b573aa41508daa9d37025c248c491018d369e6d38f051d7e0a047934da79b4e0a0c14a8e9a9b4f3a941448ef29b1b363475f8db9052e3c9a6c6d20b1b4e0a546c6520b85420a6c752520986d204a418d5207846e08f474f4dc1a40e4824786828f1b81482614882a71b35481e7af8eff052636ca902c5ff0425444e2999112a34314cc8d05203879a214a900c0af022547fe301821086931a8c1a451a7a34e1dda888cf9903591e863b59110869340fc09c88010f420d228fec65104ed3a2e1218e8aa3f7056c8eac53f23a93cf679e91fb1d5e0cf470351fb86760ce470c4f3d9e7a38541a28eaaa24f01040a841af8c36449a0d3c1a70ab606ba8fcc4b10aaf155c2d951f78e3a1c7c36c8ff881cf039c072802286ef024c06341e9812e031a0f2c1e503d20dda8fac77b0fe21de42d380d508a21f7c8f9c55f095d47c634a85fb0d7947be18a86990d2e1c6a8f6c6bd0c0213ea8f5c007018d05ae7c0816b03a221242c28459097905ae295816b097a47a623c8022a3cf0b1c1df41cd9b460694790416782ce0732846c26f1dd93eae3f88514839b42340b381cf039a05ac7d551e5a0261c7a03bc07b00ee008a8d7c043235d478e04980eca3c319ec23a8689097618c431b852922d91e4626b8790a3bf19ec34451dd901e1e228e5c43908a216348e551db8b06126a8ecc6010bb5038622c80e109793a5e14c8e9682cf067c0b381caa2b7456c21e51d784320de2859c19f2165463e055918e8e831d0441651d5826216443b1c7632055474e04b91d18072031a8e7c471096142fe0b590be8f3f04cc29c81950f3d28960ad8159144947361628fb90579472e3f990c10fca47263ed91c78dc611928e2c59b203943862d1845121c134fe2ca815b1a7d470e0ca9084a313151403390d49f9746240dd479f82ba3f2c857434789da1e7c1a351bda37a47148e18eed054236528e2c281052e0a546cc51c385120a2c6d051bda37a3a7c6c4828f1d2546f68de8d8705363a528e0c28105320a5478351bf85120a3479451bd850a0a0c6c551bb808e46e63018216a36f10041fa8403156546d60ac8fcb210946ce02487c88f23019c3c846138c2a184c29751b18b1a13b2505c5330a7214d450551af8bfe0ae410b51ad81c6072220ac5af0b5a10520bdc15b02f546ae21c9064a3531a8c4c147ff935e1c8c4d5479f8ffe1e7a80bc15b060a0fe4365906f202e0dd28c2c1312309469e3b581aca34b056488187790dca3fec80651a38ee21ed28d0c77522f1054e0328176829f054c005814ea33f01ac0cd908a906713540578832a1531b3c38d90a90e3d46760ca904ca3372c8c37951998c2e08b28cbc0090101465634e854d2011355e0ac81950a7204cc2ca906d09da1fdc4008fbf0ee6355c0d951938f721da2861c535218546460da8d1b09d9463e05780a9087a1f4c002518d808603128c5c65104f1462687584b2a30f15c42db5185871e05ea8c1c7a30ebd46067da8718a2ff01a4088517d886e12728bdc45101ae12ca8bcc58d0b6545de33d84baa2eb10e47b251738c223fe28b8c71b0e3e415c37c87050e0645be30885f50bb545b67fc8718a2d706748b4c3fb036d459e0218216a2cb3efc88151638bf619242ed510b81aa442c258516181aa04328afc0d50365440e0ce9102a2bb01947ca515b8fa61e228acc5fd0891455e2a78f90a29b1c6438d866d07be45342595155832a02628a9c1950369454622d852ea29f035486950c18b261fcc86084e8a29b1fd43bf81b6a2971da47df87eb221f443c0d951498fae11928a3c4391b8545167df81b6a287174c35e51418c02111289fc163010544f604980c4a277068409f5139832a06aa89bc4710f7144d60228446a2671544896852d031944c62c284a0a25f1144825512d8aa244ae31d86f8a253112c2fe84a0a24f016411650d188ba188c23090d0a24b1dd42d9512380fe0622890c6cf0e31447e03f8190a23b146c295818e88e7) (ReplayFast.packedGroup 6 0x324a158cce50562330a0fac02d03e6029c0fb82af058207d468485ad0b5e10443858cfd059e32fa0fac5ad0b5e0b5c0fa42af8b5a16bc15882af199e0b5c2088cc8855f16ac2d685af08223edc66482cf196107de0168a950592029c0f9826d05820b342d585ad19fe0b1c7db8cba83eb104467e4075952a336a016c07518a601d401685ab0b5e0abc6618a9519b60b8416d8c730bba32ca03ac02d00ea07d42d585ad0b5e10440fb82c905aa0b3c57742718b5a16bc106c3f107de0f8c55941f78b5616bc66482cb058e31e42ee8cba83eb148c29285ad0a4e16bc28c8c510592104462d4075855e01d44ba8c6680eb16b42d7870b0822313c1678c5c805b15ec03a827f063a16ac2d6802d041a07dc01481f50f12203c13882b3058a319c325867f18c6179433e860708463182159c075005a08340fb82710b5616bc04b82b301ea03f40778f8b19010ace13f802d041a07dc18e857b005207d43c0878b0f061e5403a827100c616ac2d685af05661944385867d0aee181c1338301056e2a4c209836b1072087e027821e95e316b42d4872515c31ca46124a93884e33ca211c4630c510ade2d685af07e20fbc54c42b384fe00b410681f7063a15ec01481f50f061e5467c8423060109c615f82bd0b5616bc159809301e603bc02c8117191e0b1c64841f7841a00b403a85ab0b5e07dc15f82bd0566024c13880f3186201641638c2e856716ac2d682b31f6e0adc63882c718dd0ade16592168567333c1658c8084e316ac2d78ae083ef083401681f70566319c61485ab0b5a16bc7db8c4f05a2311404e827083ef0834016857b00ea09fc18e82c5012e07dc3c18795056e25dc62184f71902108c1688cc10b5616bc18080d301ae2a4c12f86828847108c6784977812e3e2a27bc5ab0b5e09c215bc5ab0b5e33e461b870b19720b4463b827180a603ca0fbc1f704e217ac67b420d84fe15ec01682b715e20acc10684f684e3078c0fc81f503ee09c401985e50bd625da41cccb9084632d2320c419083a33aa27bc31d05a60b6427b8c7f0bd619040fb87891072196227bc5ab0b5e03bc7878115185d0836159831d09ee09fc2d585af05a60b6457e820d01de03d4180420d805207d43c48839041a31fa57ecafd18ee108c63a4afd8b5616bc07781171e1e323a578c02d056e16ac2d782cd05a60b64577ccb118e2177602c809301e513de0f1827f0f2e1e140fc81f503ee00a401985dd0bca17bc2f5897705660b346658c8519a2125c27b91b292ef25dc68242b7805a15ec13f8c59063a0adc577497585a60b646278f0f18890ade4ba81f50f061e5421382b692eb17bc63485e518c617c462f8029006630a44ba8c46856f16ac2d782b695df316418e85ab0b5e07dc3c18795084e0ade18082d901ea0ada106c5eb04192a562d685af082100b62bd807504fe0c742d585af18a6336454a82bf198600b43c4880f15de339c1728c73012603cc02c82df19652bbe2d585ad0b5e19fc3248fb70cfa338c65986070bca18a467082dd08c631cc6198ae1822a03ba54acc530af601d413f82b3063a33942f581f70f1220e475a863f0cb12a3e3858264814b16b42d78a8f014a2bda016c1e30a461494293851903f207d41388cdd006633a424b802d190d25de6208c8b1a16340c4bac4f72419236e2088ca88af701d42bd8c4d194616a42d78c8d03be045c65282cb18d915ee03a8c4d194a236c2bb8caf0af60b4c65048db8566236c342870b8b5616b438548db8b5616bc46d8c6d01de045c64648db99420b44652470b8ca2331a2bdcf0f18da32942bb82d9195d15de2d585ad0ca2184433e407583fe488c0ff8075055615dc0f585ab0e462c544718b1f0ce243bc3288c668aef16bc2d48a950b562c442d68b1d0ce203646338c450adb02747c542b781de3112052c40515c101d60ff870b00ea31642d585a918ae3184629842316022bf42658af880eb25d43858c4b03fe082c10481eb0af615dc2d485270b5e15b428c82b706960d641ab81dd03be31940958fed00ea046422580a518c2128462f80230902236a4bacc4b0b52149c2d7851912ea0d5c4b849758e1631440ff8c5912ea0d4462a83b515e925d662b8c290a4e14644ba8c4692e3063c0ee470b989607fc2d482b5193e1c2c66c897115de25dc66983b515e52bbe2d785a9152a16ac588811b12f20354639809301d525c638582b5193e312c0ff85ab0b5e2c1c4b8897702362a5c90e897a92e333642d58cd3076a486c5788971018633842638aee92ef30cc293851912ed25d60c78974960f1c2c62585ab0b5e31cc08b80ee92ef0d4466a818f190e25d60ba89d08e17312c666870b243e07fc4bb92211ef225d42d585af01de31ea4bbc5ab12ee030c08b8b0b18f613445835221818625ea7bcc1171ef231ea90fc1ff16251c2e6668c9f03fe487c91092230e162c4a877c5250a322c3e58786f8962716a458d4b0f8dea18bc7e3470b833a0ffc0db8fbf10321dec3f885ab244a1b143858b13161e135c5834b0f8b56149428c917921de2c3a912c19d07fe06dc3bf88610e020b343874ea58d6e3a92911c5ad164145e62999178a44307fc57a470b8a1e133c38584b2a43f07fc2d78a96a43b035458a521b8b5616bc54780d515e133361658c9e998f186c33e44418902110264fc2b5189607fc2d585a90b5e)) (q (ReplayFast.packedGroup 6 0x3cf470f83211c192a3e6978d36947345943fb49759d6a0afa320c5950c8125362d684df08661e0e36d8782923f3c8c6f782cb1e01245648a87290e4e253248ac9150e46247a4b8c4c522e9236e6cf8db1050e365a426c435086645da41cc58d222245e2407c19b0a451ffe2a484fa8f13154426f84330da61e0e0b2852e8f030f340cd81aa8e17400c7cc902a8c9b46840da4641827206548c845dd87a2177231cc16d071118ce0ff826a8bbb04e42ca88308af741ec84140dd81ba11e425e45778cda188c34143bb8b3213ea1dcc3bb0ad20ee2293c6330c71148e29c884c8a33184432685da89ef15343679170892702748c543b7800e0024079437397e619c45f1436d81ae2b32170c04324090b6e04b8274859f17e402182128567046c0ef42b18c2e08a20fbc6fb0f11033e59c8727167900b615981f7005a0ac429285a90a4e16bc28c81dd059e033a158c5ad16261c9c59040cf819e063a016c1f70b5216bc15881dd05b600b4293851906ae0adc0c742b18a4a146437c82b085af067484242cf8b5216bc0ef807f03b90b262a08d30856f17e4130803d0425033e1ad80ce8567324c2148c9484e30d7437a41f7856607da067c6f5056100b601685ad0b5e033c20882710a4a149c16d82b706960e12075c40707fa2aaa067c0cf06e600b411780eb056e0b5c16782c905c232d46608cb104a615dc65e42e185ae108c78840eb882a033e1b9802d01d60db411782d90596033c385861b198a08ac12880551861033e1178cf10926094406740eb805a0dcc17085270a4a0e1c1a8852306a60bdc1db80eb0a4a16b42d485190dea13dc2bd81a515162a343918a888af715ec65a8c570476046c61a457b84720944627811b185d148e6448239190513de2d685a90ffe26b2249cd0704a633c21b9ca9504e2336a158c5ad0b520ac45788c270e4e3082158c5ad0b522fd45f7872317e109c62d685af04e20ac41b944238c3608a2067c0cf18850ede647823919290db611785ab0b5e0db463980ef0e6a185c6718cd504ae30cc08c8c9286db08bc1b683b718fa185c115805518ea094461543b784a631d21b6c22f0b5616bc07787350c2e0db408c8c9d04a632521b6c3b706da30fa1dbc25504a233ba1b9c2710b5a16bc555840717610db6129825518690ade1178cdb19da08e41288253056e32ea1a6c03b01050b8616d802c814b185c05242db86e60d3417082db19a90d361b9822f194a329c11c82511942033c61642e1845e08c41228247196a033c61a42db8466092c11783731966033c61942d580aa08aa15bc229044e185c02a8c3e855f015411340eb99d633640758239197103ae1178cd919d609441298c3719ea033e02a808f8c2e08aa045c25f0d1101d67c1870e805b01d454a802d05c2190466c841719a900b658282b7011601d401680a70b5616a42d782c5057a0b5415781dd019e03ac03f8017003a008413180f30926023a16acc930b5a16bc2088fb919320b5463540cf8c9607c42d485af055e077403f826304d617cc30b85db061e033c13e408f811e0b6a075c67f151d023e04782d701d5023e0478cda85b7320467f82d519cd0ade15b8b05056e16a45f782b70b5a0b6c5fa42e78a762f4216dc2b70e462fc4292851922550ade03a82b7082a0b6c2d782e706130fcc1f683e715410b9e2d685af05ce2e2c1f28aa885cf16b42d783e107d62aca170c07505b72a4c66d42b78a4a149c54a8384856710942138cd4855f16a42d781de814b08ac00b85da811707fc582807503fe022c05283c903ef33ac2148cd8816f1c9c58d40a58b5a16a451c8727147d022e0ff85ad0b522bcc3938af680eb14942d685270b5e022c03a81ff06960d5c5828a95070a02dc05283e507ce2a6205bc5ab0b5a16a429385af0a3210440778c9903ba04640c7407580ea16b42d788db00ea329416482d7059e328c657870b1941022e04581ff06b22c4c58285190a4a1ca437a8b1e811701d46368ca50b5a16bc16a88da80eb02dc045827f005a07cc05382c100ea07dc157407580c60c7479a87810f9e16a429385af0a32330c03a82db12e2324a05bc08b063a09fc0168f350f021e2c05b85ab0b5a16bc2088cdb236e03ac67386510cfa1c2c303821f196503ae17582e718e63c3c65940b781160c7413f802d1e6a1e0c3ca85ad0b5e040c208830104e2023c67f8f8b0e16027465d82d118f1023e16c82d318f23c3c65d408b805a07cc053808f0cae0acc16080eb016e022c04685ad0b5e104427b8f8b18f20b5c64040eb81d62a5461c82d71f16310a075c5ad0b5e0274615841105aa30e205bc02d014e07cc0478657005e0c7413f8f350f0e3f5c16082b30b5a16bc075809d082202dc24282b705aa33ea15bc09d18f502de2d485af016e03d407c81df18d503ae18e8f350f0e3f5c01785ab0b5216bc15b80b701ea03e40ef80eb18d50ade23e8485090e340401f84490b9a09f2159c02d005e0c7413f8f350f0e3f5c0478c33056e0acc2428ce0856716a42d782b3016d0ade045808d09ee31ca158c3fb07fa2b0a0fac61b0455023e0fa8ce5005a07d4158808f063a09fc79a87871fae00bc29185250b52149c2d7851918660adc05b847d192607740ef807919c2120c8ac8cdc85b70c741ad834d19aa33a466983b706da1a3c18442b78b5216bc159c0f503be) (ReplayFast.packedGroup 6 0x45961c6842aa29f2fac3938c1ea0a71fac7df905298bb0bfc8bf4b458d6615245a24aa998ba2aa261cc1d7187130d62a08c34a29714cc8d850d58a66435261bc535186d311608a8c4499031954640446d8a8611b28a2c4cd23e9436629a90d8a13f14e484f506d8a7241b23ecc4c50fb1450e1a991398d2a1b027fec51b1ff91bde31a86f6a25f483401f844b0c021bda894cbd70e4e300a88fc3a1071e2e5288dcbf1222b1c9c6135113858631ec15e4d8b853e362a888c5fb0d81110e8dc8443042d35ee6bd81031bc517262e486a490530e64414510f8a9213f27cac06b1f29442e31a86f2a16b1fac7df80d5037206dc28890b4967f05640dc49e7967e27641c889e69977034c65d4c6d808631b2884c3fb16f9441e33d9062a20b19a4250410f85fa043a7b8cf711e160a1c796503b8c4a01a481d846b17ca113c8154c6383e2318a877c2610d1543ae5ce86a3168d43562c684e8a177119c847c063031d418e23a84bea04f16ac81350618fd63efc2b48565221d20ae06c89a68f971f2c415505381aa442c28884b2a00f0674803502d80c642522abc77b1f7e1fc440c8557095d207e312846a8ab71c6438d866d07be40b40db855b0ace16cc40f84b0a09711c406a910ea05b1dec7df87f1103247e2815c47522ed401e06991689fcf20545eb4f8388ae13020ddcf8303753f767fb8fb49f330f3c5974f87826613b27bcc0a70245025604a80cc81670f3c05946d98db21c6a3e4c5fd0f911fe635187f89e6b146c25e4f118c0a112a787c4fb21763fb2775c1f103da0e2a62ec3f318b93a160ca81312369352e7df8d4a9b630f4c0594d9f8cd20b126cbc451098a119a6a2c15d080240b269cc15d0802413410d90529a6f01040a64d319f9e4142684cd0902f934be2b98d0b88161c6a684c0630245341e26380d9239d341623891049a0701fc0914d018cf62f6267fc4d117a133f632b88db05260a7c77542ed8eee1dec3d8879307720bb41818219070d33ee83081ac99f305640ae89ee99ef02bc21c883c99eb2a1453b843914f533ce4d489a308722692678d129093933be135826302c64662676c07d028606222e4c5c9107d02ce2cb80b3035933a641d86fd06060ef2656ccad036d339e17c81108a031ae4221c4430a011a6e358869a99cb02b40d64ce380b203a2650c43919423372670c5c70cf615c42b984bb0a521c6266ec4c5225d336e1d691b48d87030c09145b98b3616e43614cd5a00e2072669c3d114c533468a287ba999b333425945e189f617847f64ccf81aa11c48a581ac999b1cec3e14ccb8a6e1a8c0ca813907a230f2664c39707460eb44eb4cc7898e42da660c3ab07462b72650cca11981331621c8cc099871d544004cc18a6e164c2744cb381aa11c46594c6d855631b265fc5fd088932ce0dc90eb196511ee32a847a997b13243f94cbb85f2043a65acf65090e36da659c4c9095d32c62698471229d12662a38498967f0e9c1ce8b3e995f1fec2744cad9f82043a654ce831f463a122e3c67b0b8e16da653c6db0e3132961f983eb1741328e1b485fb15e532863f887fc993f11c43f587b90a12412a64ec67b097d32662e6866704fa0b02649c06b02f932460218c6a9257172c8a147079ea20cfc75b45d992563ac479d832d1c35130e11684570c36130a2ebc5d90bae10d43834c8f800e0322646c05301d1012e025911a99173f740884c89808e0852643c1ff06d10d869048360990b024c0744c8382520c62113c2270452017430e4c81814609f263fc1eb03de0af263ec1ff058931ee2ff821498f3147428f83848443147c28e8387188e088263bc0d5095d31d650d8439141d1aee2e685d50d7505a61c0838902d20c62639c6db0e3d31c633880d7239d31be2ff821698db025c0644c6b8c060852110c221004531a6634826a85af0fec16b44a38a3a128a634d1090101319e06982f3021d31962c18718836706cc06884c28d7b180c35e4c6383d60d7a630c0d3036d0f2e1e58c5f84de0efa62ec3eb07ca2e2a554c30915522aca62dc007001203a262cc47101aa06cc62bd0eb095d1e3e1f2815905ae3e1c3c74c558c6218dc7fc4c539d4e30a477a4c5196c21a8c5f54c4f83fe098a626c43309be14ba625c0bf0182008a623c1f103da0e1a554c3e5155131160298039010522b626c8593100d22ae45588ad0045227644e889b004501ce6a2846480e3051c891400180e200040394c4382ca447a45dc36906be1a5418d48b9917222ec0114c41919a233c0114c3f87ce0f8452e45b98a3616e261cc5b90a36147c25e8585039130de2c991aa95530f841f38aa8814b07b40524c358736482a619c59720c530c60ad9184985f14d48474af18a8a2bc2616c58d222530ae19e8cac98530a048df4bf38a8a435222ac591227110be2178454883316b420c4bb180ba4842589c0971a712c462a6905683f305b488341e383c607e2585c5330b1a44521ddc54707752c1e1ae91ba87830c0c1e0826d05860d2c1604b01898212fc22c91e88db31b6436a8ff91f6a1c7257ec4cb08a212b225bc589013e12da579c36906be1a5435d4af18d8e0e74375419183a605840c881a120352bbe48e87291291106626f84330aa21b3c29744179fce105c20c8e5295873d346d684871e8d2a562a3859909f11c1e3838588926b14d42a089349527)))) (q (q (q (ReplayFast.packedGroup 6 0x1cba000c22f04fe020471586571afe35f40218e41053a391c6c28e510bce00d468f8dfb004e00047248fe31e2212542728443063a0d2c7218e45024a1a3c0ba813b0eae1d7410f86fb1c721a9c12e928a8003009c117827f010238ac32b8d7f1afa010c720829d1c8e361472885e709ce085c3e987431c8a05d439880011c8611841a58e4d0bf2459a10bc02704fe020471586571afe35f40218e41053a391c6c28e510bce0ec42308e4d0bf2085c722831d069605d43ad8e42806b0204715865704fe00f415b8e4d0bbe35fc7208d7d053a391c01a825b1c720b446e58115227900d613f803d1b0a394415b8e4d1fa2083c724831d06960d5c7218dfb1c8a1a3c01a86e70e8a1174725408185320a34720406f81020044062400180de000402680f5227a372a948c03f22b14a3e2ea86c0a51b1b9c7224e89a51a39bc3748e88a51b1b943718e6ca5171b9c726528984fe17fc33551b98f96170272ec5d50cd5393e13f80ca9b0b0d648dc4d7f9afe0a7c1498e409aff393c1428e5c9afb35fc6c282871af94a1e03f8f84a087410c2154c5f878e317a92cc3e5033a496293bd277186d4a160fc85870e714a0e0fc858721e51e7e1f583950f3d4a062ca813307ca0f24427527f80ce133408650bfa17e14ba592cb250c7949f622884cd096549ee2bf9120a0931b3c824527987a60bc421550658266419293bc7f70fd6337293ac5951f0d4586057904b0e964582887c6b7221d49ce01c808124e30044063526f899a434a936c597015e32f28c9c5a50b2a13640cd90830e02464a935cfbf22a549a62a8902ea4cf07647a1526580fa063a931c0d3080e06da7e0c0630e5532ee6308fc11975333e0ca80af0992333a930d04b0ed1497e1378e46a4bb01fc0c74c6187de318292dc42b1086022292cc3a1026a46d23a9c7530f85495e2fb86f09913180c644438183e207b41c051b18bc646c28ddc471237612ba92ad2330d01494e2689178a2731b4c2a890710dea17d489c5251875204cc03590e4a49f0fac1f28b869543005400d80ec8f070fbc1f483e31541058e2d6878280af058c02b524d85263a4a8d4c9ad235226a2628cc5117e1492e0b281610815042e0579029021640b6096902ca49319ec89052478da61e6a8ccc4d921061dcc4024f6f8ca647f438c4c299ede47046148eec9edf3a7c76082871d29190629c8159032a04e48f491b5066e190240bc6e91edd1c1e8cc88170e0d3dbe3728f6ea48b134c21c90d89a97141c6a58768a0ab165482a44b9897203ba921c5510d9e05842d781d5203e15bc2b985750a5e448430c81c8a48307547a150e188a2151487088050dd21cf4807523f8da60e1201dc8e5215600ec0a84edd84363b7291ec6c71a7148ee0a8818ea473066c1e78c5e98632d7c8c18c30a46f017c11541b987d210ac42181b8a46b153484c523396461c0c89052318f460dc23b1c13107421d8a857c38d0efa42ba917c6650bb5335629d8451099633542d94d739ae63c3a916c5f30de53e661e48f98a4571b3c38f4e058e521c9c59d912116790cf67028e031cfa0cf47334e05a456380419b8e04a4570cd41a18e6ea45317dc22552278902117c21e4f438a9e16fa3a2c4e707621d143534eaf8cd2127a70ccaef12810d16008800901050cc672a82311c790c9e19883451e860d041938e188663489c7578ec306623ab2757c32906863aba913ce071c160cac7064f43868a385c1978e24868b0d1419f832d1e85489607d8d7e86df0f24596403386de00cc01b8e2286df382c01a8eba86171a3c18541fb8bde0d1401981fa843f0dbc10f522382da46cc910c58703a1487e1f9884e82f70e540bd41b981b205740dc521d8cf6404c8b6521b8bee18f290bc1d9203d403e2a1900ea29704b48a5501b81c6406a908c05323c543968728c36a0971fac7df81952095315e06c83ef036e140c62b513f831a44fc0c442b5856a0b3a3adc12509ce1a3c09d875b0d51444e009801901d9396e004809d222538b62cb8c088f4314f42c887a108a91e2e135826500aa08b22e2ce5b1c59087e3c587cf043e17141854e158bc611840008e15087931ee63d82c3041d23be20c88eea41700f4904c5f90429481604e8274a4071a5418a501b82c206840e48121033e406a644c35d191147e604e827ca34b014c0408d8b801203b2150c2a11b1528e629c8595234a28e47c351ed8a9616748f684fc9de712ec25f845901d138d6008822a9c5b38b471882531c69382670483311d6d0a868fc82a1052a0a5c6dd42a1a3f236a41508ef2a3f30a8c15282991b41362e8fc8d8b1b120a9c7794d8b853a362a8fccea71b1e0a6c7604e5b9cb609241228e6c9cb7396c1268e52a2a318748a84cc99992278a8fac6cb06f1194e3298276a3d304c442751bf8b46163c89b44b188e2132406b84b12377417481e4c7598ea284a8dbc4dd09c21b02284c6c707363512254c5090952201a8d9c6db0e4130e636d827d0ca61c6242ec0e31872075c2b88575097a15a629581c88a2706e40db85110a26159c2b484b510ba1c3a8d8c461087946ae1bd81aea3430c4c18a80130ba608b28ccce1b1c3e0d0470451918336480a817d02f033e06428c5c6cf2259195632a8278a30b04cc8da45198bea14628bac133109d45c60ce83e5036d06ce0aa852b036545a60b286d3188d) (ReplayFast.packedGroup 6 0xad449c91e9025a443c479413b898e04ea810c54d1f21404634e8b10829710c400780210776052c54a4fcb8a921b4c6264eb78d6e13fa549c54b09f513fe2a584fe865b3cf45498323065a3ada7e1c261241539ae36985af02da31322bcc57f0af214ba693c53b210102d632580b498470f3c672470b8b221c2a570cae12236308a570cae117e902ee33380ba9a47180c8a14d1f812647ac8f143b59a3e348c1da8d269b17001c6c54c8f8126323c8f14deb88a210e42388d9720ce12ba662c7e7091520f60cd8543087202bc099883c9987051c8104b3ba38e331259bc6690d0d2cce699823b1d192cc60b09286965318ec3454a9b8fe2337241bc067106d172693a90650bda1722523c6d30df513fe0a384fe93ab051c887497da11e480237dc54d225512562649160819f033c37084950df62cba44bc0670a82056487d86e91cd51cbe2ca854321624192067c72f1676225c85c80ce912f033c475889703aa2752475c1d72171225e6f580cf0a9a3e445978b33148e2cc44be8b3700ce134c0998cc308524392397cb3b1536033c2a6872f11d5158e8a287df0ac6457a397cb29165e3f0c4ea8897019e41ac523872f166d3f0e067884512f920de1d088369c0b0e8409a90509bd741ac0674b35832a49848144b299662134c5238195015e32ec597482d8da644aa397c59502660fcc90f84251059125638488971676033c597849512fa499c4ea906b075a291c59b872f153616f40eb859b16511cbe1f7882c892b033c597849519c22cd406b82f91662133470287f50eaa291c81e8ce71666019c7c8854f13a9125624a8deb12f912560678495165e16f43978a9a9bd7033c24a8b310b6e153c28e871f203a03d46f54cad881231ca594c0cf0f5a2ccc59783ad165112562b98ca70e32147424a4b29995a2cdc21c8b30892b2ca4067859b166616646708b350b7e1254065897d0992033c2cd8b33165e3f0c1cb8a47015e36ba7e1c709112e2cea24acb2f019e499c0eb8495148d37ae59780cf19c22cd40ed897d038a13341ed80d71bd610946f84e8990061fdc6624e6b81aa1334228815921fe403a656ce6b228211142fb8e88967b05747e54ad9883632b2524c1ed03d60992522c3a30e81290e2ca8f9c9483165c0578195234e27b2473c82d084a1b9a44bc8e7112e292244cc0d71bbd225e0678b110a9a1b3c37c85f50b52226444b8f91041e18ec5919093148629045228ad923fe138426290109493239c52448ed838a03ba473c8e7019e1534475cf911665239e4738b3c91d314a436690de91cf033c10780cf0a9a1b3c37c8b11166a3f0c59884c511d61eac35788e911ce2c8a475c0cf0a9a1b3c37c863b15b22c442fa85a9236e47fc47688eb20233b3c3678ff91d662ec65d88fd18eb245427e1cb35019e2c442a686cf0df2188c34e859700e62cc27bdc39f206501ce29a8439098a11440394f1b872a34fa661c13300ce30dc66192009db3065429142b5832a11543db81b4819f0ad40678b2e9d9f1b4431786f89d673a3c78d8ed904623aca747cecf1d4608e47474ecf846609147674f11856e0092728c6d10d9a393634591630d1139267e781789053056c4144e3b871e47ea59ccd25055e38ea596ce612022399a593c0931ef50ad659c8b2f056a2c9c5964e058cda19ec8bd8b34965b1b3c59888eb11da1bcc82d92330c76275433d8ad907522cd417a8e04964f2ce459782b5166223ac4768b2d0dde48cc31d90930cf62b645938b3505ea0e7c702c4cb1e352cb659c8e49165e0ad45968b2f0d9e3bdc4ea86f90a361a7459888eb11da14cc72686af0d6a3ed4702858322ee2cd42658c2d0266291a726cb272322291a725cfb50d1139265978b3711d623b415a86cf0a924272722c591032a44948264e43872a38e2720d1c90fdd38e60ad8e2ba1063f3c8064dfb805646c26e5c07f03bd052e35b814a82e3005c0108171189936162a486f88967019c22880d7099a044482e84b29aff410c8074d7d8d9e48ac8b9871a9adb1b3c9198ef699a301ac6b648438856210c7bf4ccf9d96378416e8eec991714bc30c81d08fb310e43ec49cb8b5a108c93d822680930124223484583b242e23a9c753085520de09a90e4905b065429c91848fa72114886475da0de066c1e687b50ee241522e9c5d30c791d6e03487448eaf13548ae47458b2649123a1c06521151d06668842a8e631644098819b079a422a397d06b24ce27545968a4725022cda37dcb3d0e4a2cea373c59522e91a9e2cb8cce8c0b47bc2efc3e11f85171e29c92588b833f3c0bd4505832a46d224ac9d516522a6c3cf8b36889b168c266806721c1110e0338c8b201d10fe3389276876310ac6b7917886af41543b4876b0f461ebc3de837107720b1c21542b596721ca459d421f8a0a406210bc6ad1f69083e2e3867b02eb15cc890413b8b1e16ca026c04d08c201b43a085c0824b3bcc0774081897a19f201ac5f722010006000802784fe0f6a000c001050e0a4472a4001806a347c0408e2b0cae09fc6bf8e411afa0a740218e4700020ad47e8820f1c9a39241ab846104aa37ec722818902ea272a000c27f010238ac32b8d7f1afa010c720829d1c8e361472885e7006a347c1178001106e0d5c2fc86051c9a39242308027089a20b494685c0804f00ac230843f2362139423e81510032)) (q (ReplayFast.packedGroup 6 0x3efc16c9076a023298c1f185870b06404464e8a809ab7298c66983e308120f64382858702da07448fc8eff04de033c3fc8a8b116222d43818c7316463ed4333868a8ff3298c1f18cd307b2161c2b983a30e522a246708a77150240543fc840903f207542de89b712ca46940338d5a8ff328ac0779217136e41ac3fc8a84a02b298c1f185872022102451580d91bd140466f680d9145605b40e842439a92090c7934cd3878a334a7c3c55120113df61828f3a9ee30ab40674f6f84fe47f279ec0111f15137e27084df22dd3c7612d82d49dfb07140ee4eaf8412033a3e4c1ff019d00fe01f87c88c53179411b860b0c512b865708eae9de302ec1604edb808a48a26c7c2c1019d33f62ce84a0854f0a0c6dd429399fa0a4c6ca82911b410a4e15382931dd933f66d48ef5051e3ca246dccfd11b60a1477e4d879b0e0a5c14f82851d39361e6c38d8f050236726c3c2870532361a6e2c6bf1db63dc414d829d1b893b6e8d482fd18a12b863708ae118561c8c5f74ed18a6a4052764c12d186d3abe6158bf08eeb1dd48034e9989a6451a38bc5290e2e12ea706c571097530ae57087270e4a3082383cf57084a3d9219dc7071c1a30ac705833b1c493a265eb843917d51d4e3a98ce69cb71c945464e2d96e610e45b24e0d8e0e30ac19983371c1938561bd91a09057034c4154e09888a450492b4641830a49c486d450d8b2a1902254c50d095136c60158e149b3f024c72d4a57806e295a433c1b110cd01ce2c980728eaf163c3ab4d978a7241926c0c6db1edd35662f4922686df0f4c1b74d4d8a7249d223dc5911c590b8615c82e08147028c23d4655814619525a2c59d16892136426800e9a8f0be41798b2e9a8310b48c74cdb8a8a336a64fc5a3193d31662648c589a77164c86147598186367a20ac7b71865017620a822d00ba1d62672c25f05a932c636886171ded31366c286c08ec716443b14c4987a63392620c03922792d061508b31858a033a52bc5f122b6078a49ac045092e4562499c933126a3b4412982511a8124d64998d3b1d92095476d4933926624d411d823d1ab124d64998d4704863c72499c239048208fc6a649298b9a4a3a493c5eb1ef90e3e52b89e91682053c09883d11c35087e03f872a826f0f3418283f7033a05741c791e90a0a156410f40ab8b2a02ac09b81a8924703641f781b691ff07fc88c48fb8a6e13642d184511d1123e62a781da91df1b1c0ad880291bf14e42ca87770c5640447c348d9832a06da03ac4050d9601d48aa48cf8b36075c7c947ff8a7633743f587fe821b20943aa810c919718ec84b48c98a5a44b2007c00f1211231e099817a918724743938950911b16447ce4885899644920a5cf031de20a5474c400f923a052c499888d124e22d4007906b24ce230c4488939250224bc44288ce918741ac49a9267112241ac49c8597117310e4275400f801e41ac0cd83c910de30cc3b787e7127210e4936400f801e24ba456c3ad00ce422a455c3e318bd229e0618eae913b137c219854b02c512be262847108a2206441287eb0f8a337425782d9085522360a58e18911703648b548858b3616f243ac1d70f5921ce1dd8b071529219e2d881dc90c71024911400f8862003c21a801d0b363e442a38cf1093619a4062455788121ce40b692208297052c48e432f88a2132c2ab432d865a3cf4192832f1c111ffe40c813a8ec744948a945d7801e008400e8017188106060ea886282971d8c448814b0ffe16a43c48904829724cc3b1814b03021ffc44885d7204224ba2ebc36b033a27b443386fd0bae21a63678d0a90cf2114238819d0b461ddc3bd88ad124e1fc445a8cb10792165c4d484310776166409692171062219a3ffc7ff1281208e17f842a82971ffc3b189330296250445a886b03aa175c41188eb10dd208e0cd83c9001e0074411892f10c7166c80f482381ea168c23e84710b2e30cc05780c70ed231243dc479d815e36022ebc70112a1052e44688eb2042052c4398863110a220444583c9033630cc21c876f0fce49b20d1c1d31661060649987ff11961d8c43a8021001e005c00e85a90f1222e4370843109be408442288c7118621a40d188950b2e02bc1e4819b035a1db43b7879d0fce49b421c88c907762a543d68599025a051c34e81810bae208c47747ff913a233c44e88ab07ca067439388a711b21ffc4a848d98c9a055420c89508fff10640aa843309be15440b186cf07ca10c468589390ae61ffc45a812d07920ad2455c7631121227639389510ec62244435c16108311d8e499903310d625048198763116a0554393889d21061dac40d9179114f24cc2658926913b16bc4a886cf189a152449c4763916a2274499903310d6250429f87270b2225443b188a7127122a63b58db0914f1b3c3cd88f2913b24cc819886b0a7222d41e4819b0a46420c09985951c561a743b6876b09d60ea47fd881b0de605e431d88df11b2117c8bc486b82e6052c2a68e6b11d6408444e886b1246390c47c486b90d6056c1ca88a690d723fc435883d11f5229e0cd83c9001e008400e80171c5626a44948c331f9e403a44ec00f0042007400b889d1156219c45488a702b60e5429c900f00ce10e43b287dd8fba365a819c173119e40cc0a588b5250224e2819c0891f7e20641f281591266250429f813b125e22d41e492810b22) (ReplayFast.packedGroup 6 0xf342dd901f158238540b48527071e2fac09c8de69c2b2ebc18a8b95060a0fdc79f4d859b0a00745d74d859b0a385400e8bee9c4b11445fe4c8b8b0e15fc6454e15a0d623cc1e6813102e61c5400e814f1232247427b8de78d7e0f646288e249b0b23cc00e8d849b83432c0e84d858cf636143858bae9b0b2f9466dc4cb17ad23ce00e8b608eeb1dd418948478016020a189c5911029007600e8dc116ea0c4c38a88f111e61c0c3948de716f10c4e00e8b5307b2294466d89831b822dd41898a9d07ca0f2473881dd0e522de40b4855123162d1c56e89cb1db90c4e3948b790d9e2d4c1e488f111e61c0c59183130e2a10245a388471cce074c4f2815b1c5636145b9484791e223cc70a431396a60f8c479870311e22c8c0cd83c90e0a161c2b985ad1ce248ac0e986771f6a279477d81d11f02147c0b6831320921a74423852316e53bee08b91f90d1617fc4824dc1803a336c4c185730b7a007466d898316a629441e48a9d07ca2a74528926713ca41ac3738b7299b700745288b5307920f641f182f91e4200745288cdb16ea16445a98dc1153a401c77ccfbf103220545b24dc18e2a007466d8b7514a22d4c1e488f111e60f642048b470e522de46e08e671c2b0e546b689e49b83007447988f119b62dd43948b790e2a03d46b681e099b7007417c8b5307c603d452883c907b233845b88b6501ae133422891bb16d23e448e2854f1eb6076c20481d5168e27941ca815b08561efc7fd900f16c9330630e805c989b09f4482492b8e062c8a471c6cf0a9a2c442fa86f891c33ecc8f247f9a0d6053a35ec3df18e517861d08e1a82d31c0c36d852702ca3bac2bf85ad0aa21e2427b8169031e077c30e807f05a9149e0b28c830709146638188e5083b320c41d438f8a9617821c5c16103aa072a18cc6a7173500860988cda803b008438a801c804300840fc83d919a60c642148f2085cb1be477b854d03b907e61f783e3156100761ec8cd300420c6421481f90e061c14389801d23f23cac77682df1d963854789832506460c847968e111d3e2c1c35e820304ba313200ec40b07b21c0c3828f2b1bc20b941748eed1d9607bc61c827706f6088c00e8f130bb60c841018e9e86331c1478a838f1e9e1c542108f4483f300843fc8cd307b207e47bd8a9683f306540fc83e50e0a0c6417a838b1e8a1c547a7838f859a0b6477d91f91bd10e2e47088e30e060e8466089d10aa22c8c84c431983f21c0c18c839f0742330447188e113a21b3c2a886f920b614646b6431987ca1bf47a2874108561c543dd8f4f0f5e0b941df41f99ef62bd2010c3d90e061c142c381f9071e1b6c0b6840903a2149c2d891f9004207840718117001e241420e8c7b00160c641c58f3918e5107636d87030e0a1072482c2bd11b746f4067441d9dd60e241c282231906176c77c82c3019e3704149841d11b50086382838f0812161c0b681d123f21b6c77581f919a60f64381857303a624ac1c4838504463e3c6418019001600842ed8ef9120a1cac78e8f92920b24142a591ed1e1d241635f833b04062414067492b8db61c0c2bf85ad07120e1402c822b1f1e320c2e5861d001608542a8892b06753e5e29d8bfe9f270afc61480ce9df317fc2fd833a99830e7c6608b1e9b8b0e7c17f8f14920b09fc06291bd0bfe371414945278a4e0e3c204816d0db607e43fc8cd307b21c0c1f18bc503aa27d41d08131070a320c70d4527871e10242c3816d03a21b6c77581f90ff2334c1ec87030e0a15cc29389051f1e320c0108e21026204e450e8a1903ae151c7d884fb1fda444c22b91d8920b3f241c745278812161c0b681d10db607540e989ab05f20e144a08bc50db63bac38186fd0606320c0c98e210f6204e43de8c191f2e152c61085790c3235b21c7c1f90ff2334c1ec8703062a0e3c1ef87150e26149c77c838d120a2f140ea81d713ea26540ad82f922ca1efc7fd900f17693be666987f903f20e3c1ef87150e26149c381831507b21ca44828909120e379c5e34905860a40547a045278e061c1448189051df227bc0ea81d3173e26343948ba30aa23e4c1cf86f90a4e2baa7c9c2f90b2210ac3e18821102a2e5a77ccb8903360e8477c8b9f03ae263417c842b0f7a1dac82a906b17393be648289030e061ca45d18de796461a221c7c703062a07e466983d91bce3be466985df13de0e841c74ef98e060c542ef81d3131a0f8c17c8f209bcf2e241c68cd307b20e3e7a284211e2907e666983d90b0e07e41c78b89071a399a1c7c7030b0e07e418a87f919a60f64382838f1cc60c146f381c903961c5473d91f91c8e0b3472a4de782aa05844f783a123a90e3e3fc819b0e06161c0fc831519a60f642b98e63060a2e7c7c98ba307462e8c80f87ad13de0e3c87585229ab70ba416f8de723f23be23fcccd307b21c0c53187f9062a296c1f083051e7e1c547a08d5b1456398c80ac3e1060a3cfc0e28de705b20b948b283b920231ebc3dd4d5b94c60c141f08cd30dfa06741de87d38fa61ed23fcc3d90ae61fe45458d5b218e298c515819d07c6334c37e901101a206dc3bb87b1077a0c0c80a87151ce220ec0ee50158dfa298c1f18a2b033a334c80880d1036e1ddc3d883bf116222d46b689b703ba0e8473d82cd0e8140465158cd314c60f8c45888b520221c546b689b703ba0e8416b8dcf1cf6))) (q (q (ReplayFast.packedGroup 6 0x13e439c4a4f9a421b4c2d8914f1c3e24e47178bfb149e38544d4877515a205b42048c472151293e1ed8e61149e077420490a89cc30f6c0678e379b02497a717c3c917d5387e50c85b1029e00745b98739079a04c40ee8de787b2380a67ecbc3180e34845ce914f143233f44d4815b0b222fac1ca8de699fb38541ed80cf1c2a3e641fa8cfd0f621ef45f58df9872a49e267ec26f1bf21bf489091fd083a33f47814e158cd2229c061868b1fbe48346ffc9cf058137e61fa92389bcf1e445fd4dd796e62e7471d8a189b7b00748904dab88121b6c7f7816103a221242c0807d028644740b14da98cc248ba6cac5511d9e44b46ca4d9d8aca12d26cac22b05aa001c91d4d9187a22dca6c4c8a71fd21d626c3c2f5215d36160ac83ef22a5356e4538fdf0eb1348660e872917d533f62658bfa8657086c1954cfba1522362388c63b0e21225e2668896852b074c14a447788ee12fa660c54d21250dfe0ea8d710b750df61be837f1fa1322e2a781d502c2062a644c90711620f2448c4c83969e2d82635c6791f052d76021920896a707c40f58326969f29441e48b52870729344ec8b5916ba2d5c5ad8133067d05a61c18169136102de58280b71641275e3938b7a9297453c5f346df87260ea44eb4569858e0b2c6eb42978e4e1ca44a5429581c612fc26085850ad10a26005912685030a041448295052e36f2144cdab1e590a067618ea9053636420a5c14b0dbe0a2414046df969e3af2348c6910dbd174e2e785d298a7375474f82cb1d2930a628d851d0c41298678482d91bb90136015804c886b10d45304b5185a63b1a5a7c14b05063a8a140cf0305023c925a6ce331c8e2d2e1408e54886710cc21a84bb001d2ce606782a398520a8c59c8283053a3a7259ccea705223a4a151cc2923820a8c62942938526033a596cae909752c0e28d8fbc95d3124c32a84bc95c7164c7684aa58d0e18443454a61886612f40074a59969a2d3c0398b4a949f003400f814d18c528b66a68d1b2385273e08e82a78ada1a1a149c293139e28b414282a6945b273c783829b1b39273e14e829f050e3662005c01900160332470c2d11d8d0546006801f02a10d061a088e0854b038c25f428b9b0e0a2a146c275240a028605081c885170a2c14682a524990a366c4828d1b2923864708ea0938f1dac7f248f38aa21a7480446138c2618f2470cf33051a3bba1a9c165247d0d061a08ec505023c321a0c2871d2d0cfe21c84d116150cf608480fd1af50cae032839916710ca60ac853f0ec50c969418f39039d011e1928047067a0d5419f4047808e0c9619483251cc60d0419983371c5e3224732432586420c9418f83231cfa38cc6448e028653399c7308b2d06520cac7008c891cdd0d067308e63066a37fa19fc33f1cce38cc19c8e02867f0d04718833f1c010d0619983351bf10cf6800833d06820cdc718433d9cde0ccc71b4047808e0cf47e9800b06a5011e0238c830b9e085246cc6cf003a1c6a20ac41522a91fa62b987188d2f19a445380c30eb20b0c7ef8c8119f906ee25d84bd0cda03440dd870e862b0c54901869720b5052609981492019043608691788517361c7538ef5051636a23e9c0af0ee21fa48748c3286db034c1b647d19fa20e1a3d9ccfb08551e0e83d8c48878b1e0c1e883c514c11e0e52783c916a11d0e9278aa507c22aba200c7830e860fd42008aaa8e8744245514713945a0eac52c45218a423e9c7d44711a1fa394437c4499952a3f3424c46bd87a204e482a85f59f3e30da233c5430fb63fec87b846686a70d4c63540ed813a03b2293c5270202042468a45279a4203fc6e645199cb234ac0818d828a17142c4e489c7139d142e2858ae3073a2c0a285c395138e2ba2283c25d1e71141635c8fec89f31c0c38288e0894f1da4283926a874f04c41d287428723066c3e89006871f088c1c44383827204c44ff42b58a920e0c35986f08327132c7ca4169826a29b209bc3a7026a1a8c70f401d826e0074538413791e600745d783cd07b204dc15a816102d21c0c38286fd0afe16b46568315172a0c147a0838f07be1c4c0c98d5b0f663b4c3d38cc106e215441c88bf0871f23cc00e8baf02d20ad46568b95060a1c0c18a83cd07b248ac5f883911e750ad615a801d11e604dc5608bef0ae6485c4d0854f175e0f340ca90070eee1dac6198f9117bd0ad600e82b515810e0e2fb85f509f10ad60ca85910b4204dc0b488f3003a1c0c2c186fd0ae62ebc48c891d079a14141ef8d6d17e214f41c18beb071e04b422a87a1056a1da42858fbf0f72236425380d1097e2f92282c01d0dfa23cc5d78519172a05a4639413782d223cc00e85270e2204dc2c88baf15820f3471d91e90d7a2e5209bc71111e6149c0b4801d17de2b042b98137218e2fc209bcbaf026204dc5ca8545074e1af428247118a4e05a4479801d07b22ebc1e68cad175e1c0c18a8b95223e3df2293c01d140914661fb87d32015107633d8c0e82d3149c6c287110e2a23cc00e85870b5a2ebc5f78a05079a066c0b48ac102c2074420e8bf10a7a0e0c5f5854b19151076388857f0b5a15447fa416991e600745d783cd1b0a28142938bef07b21c5438181b11c2a10740b48518883b1c0c38a8baf079a38540cd857317e214f41c18beb083a0e3a293cd850e221c54479801d0e0615cc1ec8baf140a) (ReplayFast.packedGroup 6 0x3c810854d0d9e1bec84988c1116e4944462414d89ca05ec07a81e1029a053c00e88d922420f7c33d832b0362239c07789e502723e946e3432b81ea0784195928515f90cae07a81e111aa13b20a6c17b09ca0cac0a6884d1fd21a746ab8a1d13ea1dd4506414d865606c43678d0b0e0605ec0a6855b0d6a24ac440887711ed220607a8087155a078469289d1202201a4440492b8d6a18ec52488f7909a21e620584f88ab713944488fbc829b06c436784e525021e7c6ab869d029a1bcc68588f712550cae0bd80f503c2156c1958aad02f603d40f0855b065627ac50589ef0726274243bc879072621da505c2f91ca527ae0bd80f503c2156c87e863b0c0e27341ed8ef50cee1a224e6c4291ca9181e31d822f063a399c73683db06b209fc7188ef50bca181c85e455b89ca4a147f6432b82f603d40f0855b139a43f41e48b8906562bd24e6c3c90d3a2e242128d3e8ab714e42ad869d21fa27322adc5231f1e066c1ca8b8882f727ac0bd84e5029e23641ef81b103ba239c177801d224219ec3678a0b0ab604e46f3455b93c2277c4ed80d90996156a0bdc9eb11b205ec2048afd83ba271446ac4e5029e04cc70084291bf905ee4f5817a8dbf066c35e417b9e8205ec276cf4107b213b44f2838d13dd13b6272814f1c3604e44f2417b8266282c00e91210cf619b42ca86df0d3a13b461e87f71002159c0cd87eb0e7a05ec5c08b8515fa2dfa36fc6f321fa0074890867b001e13940a783d91afa392c5a986df11a927ae2728e2b13d621347f4869d0d6a1abc7d9900907922ab457a83a92049402627289eb109a3fa435786b50d3a282c0ca8ed9143a223c50690931f6a146c890858322ee285c197c0d9065e248a7d9c6cf0c761be4524851b1f6a43d47be49eba0121a747d98ed9109a06c4205888f21510d961b289eaa0231abc733835913a2223c59185c4a01306c436784e51a1621343818fbca0030bd40dc4fbd829a466a715c4e51c563ef47f6c84d1fd21a747e6cf7b1f993fa60a68fe58de618bc31a8b231ff2438a7e6c9c50a46066c5584fbd8816233442690a89c573ec47158fb387921394556836f18862e2470a839502b62eec84f8bb49f631b3c0b684091dd632b467d867b001d3eae05d86829f1f34fc291819b1711392e42686cf141609644e689f5111e27445068d7d07c60bd437883b10a36132c2688a1720562842715ca0b109a38ac35a86af1c9609644e689f5111e27bc4e88a0d1f6a424c17a83e30726448428d83b10b06132c8bb8a169c97213431d8a491c9538ae27286f321fa05346bec635141648cc6be867b07be09644e689ef13a2285c50682f50726132c1d849cd939a2bac5c4907f172d2736099839502f6056c7fd8e2b0f7e40e457a425984b228721b2c393139905360f8800d003e07ac0a6836487170e2c4e24f83827249da253c195094d3e0675a8f92894f415425388529efb3fe48904f7b87922ac202fc1610b5a017c1c44863803a1ce22c0c393071a2b6a02fc05f21e6218c2bf861d0e69017e20481610c363ce411581d100be16040b14f4f86e20b1c1dc4f4187a2320a0e4c5750391352e0ca85950356352c61e4f3f87922f12796c1330a720e540bd8ffb0f7e40da735c54d09ef1b3c0b684091cd63bac27b4c9b932a390c4c64c43879226525b9cbc1176a49dc5dd4259978a390c5cf41fd83fa096225bc59f096d2ab61e489f48f830f445ba479388e203648a6851121d90e2e5588e43154d0bbe1e889e4844316ec2ba838a8043307450c822117d6326c6218aad1db6338400783ad00c22f0c49b8ad1181e1e3c3e08d850042036403189a90ef62dcc3a087f10f260bd41788b17019e3c7427c840b189e08641118ff9194e2fec3368cdd05de301c13680c31cdd3c7633386370d152ab61f183ef1559326e64d8c1c9e2702bc3d94c9b94322fac1108c4300c2326c4d48bc30f830be467083ad07c610ac3e08751181e2fec06b8d7180ce13340884c9b99c215140eb85bd238a16fc2b98d71180e147438c866d181e2e745fd85a302b61b1c22884c519ba326c7d54e6f914e19a47374f0f8b4615148c484cd08a21d7c3f591f311dd3a161d08e8499db056c1ca83ed20f91d363a68c3298871c9460f42219a42306209ec0d724f901861e48bc28047074c621851b224601fc0b281a119da04f40b3822100460dec06f80609e0f066c1e481ac9df71d449004ef58c7607fc3c541e983d20afa76ec0bb0d0d1c462a68710967b114426280d91679327e2648c9e9db706540cd8aac9d8b33843538c0e9d871b2c69c4ea986523a9e2688bfa8167066c05946c18de61b3436043ff833a1c041ff81ba8db3035422884cd22991286345849b1db6128227cc4f90db13a8e0d381138e9a044a74ed01118bd3a563dd8305043648c2717c5af22d21e249344a4f9c5e293c8a78e951a4136566ca8013045538be5e18e2f149d3a5e33488a70186074c3424e2f9c5e2e748a78d211272462c5f583e1126e2c5c42b83932072086c5b987bb060a48c2300cfdf06d218045794e958db605942d6855122d21e248388d6d20ae424c31a867b236e3a4e89c87d08d0b1a147374e7d87b2011a342c123023e48342b686849cdf3f7c1604e658cd2229c906868a9cc31ebc8054cfd973a44345684c238336308a527ccfd1786293c6034e1f8812)) (q (ReplayFast.packedGroup 6 0x231a1d8c15b072a427a192c9c507522a5a0c4ccb105a9007e192857f24ce0ec400f8189078a007427285f715aa065430090550db61da438d8fbf07be1a122fbc189003a1ce42fb468598c246a425346018bba007c5d145f7803e0ec45e3887f06ae2e8a1d8c01f03122de21abc30506ad0e4622884c50fd642da1abc19b071a0f441ab437f8f021da43d187af1e9d0c960c4801f0b2a0c94342837f16f204e41e88ad507222f1a1bfc189003a1ce419286850312007c5bc83d105f223544608ba310fe0e341d843258312007400f832506fe2b545bc819507a2415442a87691f7e18021bfc18910c50c960c4801f064a2b545bc85dd17450c962bf801f178e06241ec83c502c2074c2728595051a3a5c5bc8c21181604e447a8780851b033c137828c831315fc2fb818906fe153c00f8879064a3e446708ad501a6065446f91710eee1dac6198c0a91bf2efc3538bb8864b15fc0c492670d0906260c4857f0bee007c2ca8879178e066c1f18c210a6623042d988191f7e1ebc8038ad5081233a439c41cf88e2131c62b402382ca1b6c623840908b6074c0e7832501c6003c0114189803e238c342818915aa237c60548f58ed6206c47a48df803e30842998bc707c6066c2ca8bff11ea134421c832f103a140c60a87db0cf641d42324685803e26b20c4c01f11c6237c0ca8bc703121da47df9171124603448838c148313007c6108533032a15fc43c8595035606240968bff065e3054815910702324472300c923182906262ca84e5035a06ac053812d1a06062403c86010cd21a14453460187b6180424f86650426328a471c57f0bee007c94281d313591ede0ca8f7f0f6e31222fbc01f10f2007c5d1857f0bee153c00f88e311ee26b456a8f911482302a47bd2410afd238e2fb92670afd231629a8cf690f30f245e345f791aa238c00f88c51c322e8c56a8945032a3dfc0ae83eb1f7e193440c88c1135a23d46058669114e1a2c2fb887891eb494c5ff48e3803e231406783d30e860f6c20588bb1e41237e00f8ad491af13540578838918b007c46288d510fe14cc2ca8ba3128a25245e3819b0792235c4d682f9118216cc41c83b11032029c05783930f5e1fac6058b1f0cd207fc16091e104da30545ff83bf01ae159486948d7803e2f1c1e4819b12922514299857f09ca13640e98e971816406c60a813b1032206c41291bf0ed61f148229039025a448c58f48d5803e3082462c01f1842033c1e9857f02c2007c5e383db033609bc14681d3135a02b441c88c189ae2ffa146c28d1c8d22ee17880ce916f018c10c8262910f11442628c2e90ff0f8c1f48b868287050c932457f803e15fc50f48779b5212822bfc01f10ee21fc2bf8ce1003e10240b692850e7232b40eb85870cda0744068888721061da43f58c15135a49f45ff488793262ecc5df82f924fa41746b8488183ae4a1243fc01f110e287a43bcad525022f1a2bfc01f143e15fc00f887707be239c56a487783ba21fc43b463987de1b9a2bfc01f143e007c2bf8409110115fe00f85ad09ca221c36d816d195a1ce42bf85870c720742443c01f11032204441c3951745220600f8ba31c722f1a43fc429083e395a43bce53084239a238fc1e1250918e62a98ff48bc316548068d1d1b2d15e613c80090425156e02980ec88b71b6c2048638841f0f6c78a41759bc23fc4776414d8d3a32bc3b6401f829a05d400f41c380720d14063417589ca49040ba801d224219cc10786cf0b5a116c6854175841e003c81092670d9e215c77b801b001a07ac0f781750385007e00f814c81433e2c2b680a089db0afc5ae82c2803f007c00e91210ce619ec36785ad09ca0a2c22dcef720b615440b2916909be3a4a145c6cf003a448433b86730cf623648c585510b5a342c925828b002a00340a8818f1f5e074c041428b9dee19fc31a905b0aa2137c14583d90a5e0d0479e845a87bb27347334341857e3244161428b87ba084419580cf0c3e0a8200fc84d10ae322414a828b0aa2462c0d8884d10ae240c0ae800d0b2a20c400f812d03be44fa00fc6cf1dee0a5414581b11a16213442b81ef03d6007c0ca859509ca0d0438f83df22a61ddc7df876b103206ac09688bb07b6385449e892524a624b21a0c1950e2a19fc1f7834122a6033c3bb89c705810cae15f8b38852b16b48b4878910ad0a2e272817b109a233442b417b8aa23b3c367918b10d6215c00a800d191205ec22d867b052a448438f80830b06445c0e284be82f721ac42b81ef03d6003400d81610d9e3bdc82d85510b5a14bc2bc856f0afa448433f84a10386074c0bd41c3818e0a2c6c7417ba0e6325a0a6c14d038605ec19582ef11b20f7c810820f0a9a2c4484c869d0c46129c4ed89df00e627720e1c17b0656007489086770ce619b446c9021041e153436785ad0df62c44471909902ea42e48db84ed11d6070c1ec852f08b6001c0088215018e09f44ba829289db26ec4df89c31f062702195c17b09ca053c0999021041e153458890990d3a188c6a688010ee6420c7a08a5907b217820bdc54d0d9e05ec2db85730e360f7c19588df238505ee0bd832b841e003c810854d16224264849869d0c46221c441807310fd05ee1958e6b02f505d633f8175218d0cae107800f0a9a1b3c37d8b1121261a746448d4d0a4620040cd87c511ae40e447a417b841e) (ReplayFast.packedGroup 6 0x15fa1e2c259000a007c1e284e30eba10b48108845148e3e1c838869d0c461ed40cd848b0bc20f942538b6715be1d6c5b545e1953e2b2c35e8ac6878b096400f80050aa21f443cf9021108a0f142f08165148e3e1c838869d0c461ed46a5812d031e018c6018c0d0e8a26ba23fc59509b210e476890d90fee20043dc877308fe06b23dacaf7176e2ef43ad89968bc340843e88ba5181a29044d743c5a04221145598acb12da2b1c0cd80af186617843b78a990ea20f123cfc01f000a09643e8802d0aa21654272879f0f6a1b4c8b481650f1230947c39071161e2f2c601869d0c46352c09688e5031e077c031811b225e1984606843909a24362330c661093d1f461e48bca8f6b165437f8f7f10623efc09687bb0c1e40e4590479f803e001456b475d8eba2b5a216c42d15ae06546128b7b0a660f4447988528f0301fc84a477182a215bc863475d974a17745bd442d95ae06542169021108a30344d7873d980602bc319c4d3197518067d48b0e885b2b5c2a88c25174a0fac7bf87770c563b3c3008b210726104c114842c8c0344b487e852d0d3a452c300460f919218062a8925d03be3eba2f0d02115962b1c21c8535108a25b426985511d9e234c468863b21fa3ff434e8fc721824374567457f80fe18ca201c6d10d9a02ea12cc5950afe17841f98601155a096436987d10a9a40842db8ecf0df21bd42b886230d3a129c4f289f51122223c5068a111f8e3b4403987f7142e3efc33a858122e10966002857f0bc2180400f84e5081e096481084030c1e19be8a0910b0889183e1f989ef141a28444e8843907263d4a201c54d1d9e18ec37d90fd14921b34201460187e61654099872725021e7c90f8a2d1712465479f45e18afe007c225457f803e001456b85e10bea40842bf45f58e4e2b4a2f0c00511963f322c0c0d1097d15fe4e28ac5152e4944564444b9446106e099841a887717745cf44038c7622447264357815e0ec2177c3e907c62e2a01dc58115ce0e7c5a14005800a490401d407983aa42e201dc005003e0bbc01d87270a662dec5e5919107c60d5c34e8f87174900ee2ca803b184a2f145ba83e702721d745cf86d305f201441cf912d163500ee2728941127a26ac0e9803b00f10bbe177872705de00140b08551003e16542728f3f07e210ec5e28941127a066c380844b019e100c3698ecf1f0e2c3c896869d0cc62ff429a8c3d025a1cac16a838706060d3c69183bd0f6a1dc478380a70589100e5cf840d1d9e3bd458d82290726100a225c19b1846468c62f443b800a250449e926913550bbe00285510b5e007c2ca82ef0da645a47178789184a2f2c4d7819b0792235c6068f8720e244b4587869d0c462c843308c0309ae01a441c90d9085f029c86b43c585fe065a177c00502c2154400f82ef17962e944a7895107920f8481789af081a3b3c1e28b2104520e4c216c21b1dad0f162a88ecf081a2f2c0cd84e50c76050c87e8ef50d6a0f6c067844b1eba3d640568c0308ba20e2177c01f184907966068727181106665d0821b1639054e45380ce800b1f44475801f000a054c4758199148e40842a686d30dea1be434e862312aa2844506875b13a10666810819914222ab42ca895513de27444fa80af07da0e4c17f819b0f6506660f282ee82a72ab4475902113ee284c4ab86010ede1d440a989f1148e274c17f8a0f032f134c034920082a7255c81086010eda1fec8108a130b2a283c0cc88cb1da10016810854d000a291c36990911a9a20043b9908317762ed49288af4800b007c0cb83c50d3a40840028f4102a5049e5dd8e431731001609390fd079200121e2cf1b1a9a20043b990831711065e810819685df408450882ef12aa28344f280af02720ec62fa81a683cb40842a6863b21fa1a7435a86f91d9e292450889551122283405785350872134c86088e9142d06664e98a1312ae16542728a0f18ea134c3e987c32071054e87e8004824f0c7487e812717322e5c9288aea824f169429c84d91e36056c1e283950d960fb42f0875f0ec23fec401842d0bda1e8c42c862b23ea07940938374800b04cc0028b99033202bc0d3876d1ff61fec61b8ae50752054a0ccc98924a225ba002c3c5072a0fb40028ffb161a26943df8822832f15fc5d24051879241ec3c040058a7204cc2d2859509b23c6c0ad83c5072a1b2c1f683b10bc21d7c3b0873d100a10b42f6843b0f4621643b5837523ea07940d590450d1e01443078199032e1c3c002880d0cde10ba3e8c01f0fa21c9c79f8a1d178a04cc29c819b187a1a745fe907f21fa2c6a3e8cbcb144630940cd83c90a461a7489490fd20fe2c8212cc72704b11bfe5d286858e4e2e7a322c7271439067e1ca839313a5064647984a6807705842d7855103a6064401d819f235918760a88386803334dc0208019018d049e30781268227044c61146018336420c6198a1289c70f241e88b548837239c20d81950b2a06ac3b68ffb0a72213c20f9050891726144b683e5094d11b6311846c861b165427280af1c5a122a0a8c52f0c3a48da093c68f0a7216942ca84d90b921a9437f883f0e1e1f3c322830d024e202a094ca9707262a9a03cc1610aa2445c7d7807902a210340b3403b82c215443698e2f11ca00ec27181290fa117de5958c3681e31b2c2d2915502ba03c22bfcc0d14460ec460143c58a72))))) (q (q (q (ReplayFast.packedGroup 6 0x1724182838d05f245943dd87c30f4620841b8881504362c222e4cadd16e2086c06b8e3d038a376223fcaf5178240e426780d719990f9e7a0899512f6260c1c98e9520710f2e38f87ab003a448433d800f0b910a2e3d5847e8347152435b81471d6e2754748417b800a307c002801f135217840d1836b079605ec14543cb949e02bc2c88061178628640cd83e1072a0be43d941a39f622e72050c9d5028e3adc3958e8b0de5007e475801f000a0f2c25787090b5e068c322816103a606841f380a10dfd0f9e0e98f4107b21c241b583ed081a39c20d1c4af034619121e5c005003e0f2c3938f3e87971c9c25785490bee0f643068bc516ea066c38083e702620e844168b1b05ea10ac02887bb08f61ebc6c483cb019d183638486ff178a2dd41ca90168bef12bc92385f688d310dc23445f7895e1adc38486ff21fa2c6c4149047207112be384805da29e306200fc8eb00ba007c00284af0fa23094461894f181a2f2c3068a230bee275c38584d1225117de51192470d6e1bfc87e819f0bee2c82306c16103a644ea303c4d11f2917de29f815b20721efc2facffb02fa01ac89444afa29e306a050d1690f1204fa02ec6cf003e3ec442684af09ba15243d5801d07b23d0446c91210cee017423f85c902c2074c71e80a10bdb391c1638e548b93152482b86b30b9111fe426854920ae1acc23f44af800a3ec46038061095e00741ec912118322f0c20e8dd7098e074c73a44af800a3ec45ce8061109a05ec2f08a1917860e5449b83e10bda17d458b90fd0d6a1abc3038ea721263ed40e290030a362fec26084af181d17d681c87c310423a9c80145eda45619b420e87ff17f517860028c18894f04c402841a382c2074c0a38fae82af0e541d48ae6803f001423e88cf02ae007c46787d104220f640d189d71796129c511816103a61a5c14644a78a920e843988e3b0dfe1b4c894806b22562c82108c7d1221e1adc4ea90fd248e04b451186ff072a30942c891291796467c59041a3919e30920abcfb1109a055c5a287ab003a0f647a09121094e17240b081a303a61a5c10880a10bbb391c7198b4b019d172600e91210a92415c3568fb511e2241c4478e3b1205129e46787ab168a213423fc01d2242152482b86ad127a3ed20abc8cf08fa04a65278c18803f293c60d40058252055c2a78f91000a499c00f89ad15aa302c0ca80af1976134c5ff430b8b2a17da0abc01f000a0c2c56a401f8252007c23f9241000a0fc42ca89ad178e055c50f813907420be4028448b80ce04cc22884cd0e5e3a8c21b80a7015a127c1dec669019d007e094800503ae471493385bf0a62007c0ab8bc718161b7c5ff401f800a007c2ca8bc91442303445c8c00861b10dc1864157800a2f1c50f8943128e055a185c41b143d055e721919307ce1c040cd83c921061da43d783bf0c8e148c1de868f0eda1fec42c85950a7213ac2f685a50d4a172441f86c90f9e1c3c185860d02ae466223fc005003e309a23bc535098a37aa21dc59b220910b62628eb2878b3b2464543b18b4644da186c46f093509660ca819b155d064633a8476829b10a47a24129803e30ac002c00504b20f14094819120420ec41f9814d07a2129c34e8f87032a17745cc86bd172d05361d884e5061a05345a3430d87e6211481086cb1efe05745b489830eee1f8c3bc81950b4a13645b2853509a645143ef830d16e2113c2b281bb88de06ea1d8c3b115390536523913902990ec61e88139108a4084564896b015e0ec45624191878a001412c81290bea1c9c1f987c1085a06445ba442d88762dd220bcdcb212905362a88ecf02ca1b4c6ca838682530f142d28259000a007c20b9021108a04a40ca83f3029a05945238f8720e21a74311842d09160f243808d4b025a1cac03185e1134a11fc4d145e19f0e1b4c0b282ff08220e141a78f20891726545da875b177510b62ca897b15ea2c3458480af1da23e7c783414d803e001412c83c5082e04a40ca9021108a1654272840f029a08bc21683c909161bec379869d2282178433046fb87e6139431a84450bc226345cb82ff08723cba2f0c3f3032a0e4c20a8cf31ea5122e810848b173110b65c48995176a2eec7bf82ff00d2134c77d877a829b007c0028259078a105c0948195108a40840a6897b15d62bd458683c9082905360ca85511d9e408442285950c761bec87e86cd0d3a1ad40a683c90e0217842168661931a2e5c6198f9f1da110b60ca842d00ea1054067866d10da21bc7d545e1973224b4497842d00ea176c067866d0cc61a0a0a6c59517122ed45dd8f7f1a363b42094d021108a04a45238f8720e21a743118a97159225ac3ad8ac4825340842ca8aa9029a08bc5588ac912d604a40cd83c905fe3c4a0a6d0210b2a2ac454b8ac912d62b140cd83c921fa30cc29a84390299105e12c83c5000a105c2f087270da60654016878902ca45a42d2855109ca3cfc5e287011f0e41c4587869d0c462ff46a5812d11ca1cac0ef8063023644bc23f86611811178600285f5078915fe5238771070d122e7bf87790f4e1b2c8108b0d07263512216c1951efe1edc3bb88a91349105e1e2801f000a0964245842d03be104c20b442d84b200141e2848b06de17d42168727032a2e7c58d86cb072634e2245c5f50b2a1c9c5cf8f7f10623efc09687bb0c1e40e458d442d8c76) (q (ReplayFast.packedGroup 6 0x11e0ca8b9d14321b2c1ca8d3921fa2c5a01dc54d20d605c4030803b105a011c50d8b1907de361417a83a90ef9011e2a6906b0b6e15cc0c8806100761b4c0b880472042301c670884d22421c6c33683df033e051450c419f8cee19cc670854d105a408460386b50d5e3f1c84c80a503d624c446e842d124100ee8358c1f032205c42a685b70ae641ac0239021180e338401d884d224219b43398677033e06540a289e914122cf450a419f9f8e00540f6801b03de23f4444893101e60e5406c81b90ad2376a0c8c54d20d6415c60f4171a0d62b420b7cad107e6286458b8bfb02b2470c1d48f88828b065484291e90ef62d8c54d8b6c808f162c2db403b87ca0fac5c1402d803e001402381df005a1b4c01d819f042213742a4817103220a2c10b88e52156051439389d7105a2c84041839f192a05ba10bc1950a92164439389d7144620b427183a71641064601d819f042215240c8817183be36f433d83d91e8203bc0b88dcf06da260a108c19f1352293c26a80af1db632ec568419f80761b4c0ef8c1909ba1524569821116ea30940cf8a1d11ca42ac4168b1b073e325402b834c84231f040ef8dbd0cf60f6407781711b9e0db44c04171905a39f20abc0d31b9d00ee01d8157248e05c20c8c727135d05c60ca89a90322293a0abd24715a100ee9238c18805b011c00f8005005a084401d859102ae0f444c18b471df23dfa0abc03b0b2208440ca815707961c9c4eb86ff135e0fac41890af025a0bfc3078b20807708440ca81570f8200ec65286ff13562dd417c90ae8077462c6de88d9007619ec1ef831502e20be40ccc0d30e8105c64c58d8712f1055e0ab8211033216443938171174a138c4eb8a2307d647a20b8c8d902e20f7c4788295111d06664d581990dfe24040b841998f820fac7bf87770ef23efc3b58ffb0f7628741ca8b75085604c40d3810302ed05c62a485ad0d9e36f482b8171033108460ab8ad30a921c9c56b85d7119a1b3c6de905703330c9410b41579b22055c5684191815e135465d4157935230645278a41173901e61f58842808f007c03c815703320a2c1d080470e4e0fcc369832502ca0d948b481950a921f041088b751f0e3b3c58d82f50d5a176c1cf874101a203640c88c10808f1b4c0cc832502ca0d948b48195008e152427183e70422275c7c38ecf1642300c35685db073e0fbc17a853b0e820cbc0688191182d0f9e02384e302ca1b4c0ca854909ba2ddc1f78211163a0e7c17a874101b2304c2d5815108220e221d0c28b003e01e40ab8199008e10741d083e708fd0e860ca84e308aa0e84612441d803e01e4145815703321074896847f8e4e065401d8b1b1d862e7a20ec28b032a055c00f8079008e138c20e845588aa275c37f83eb1b0e2c8222acca517422ddc6c38b1c883b007c03c8157225a06621f3c7270c76292487e89411ca10e862968591043e04b441886fe86cb003c2d58fca864b152435986f68517007c03c804715a61c9c00f8ad68333011c0cc828b0e4e0a2c2718a230a7e275c09883a11a621152145cc25143a067e1f9819e8333011c0cc4227898a434a108c5491059073e1ec8e66833f2dd41458e848333073c569415780f2491c016c079005a028635b80a0805b01e435b801f008e00b40ab87270dfe43f45908a2302ba3dfc0cf853f0bea1de20abc047039d00b600f81dd00f21adc01680470a9213745698195194a104c37f90fd044e055c71f81990d9634e458d415782ae0d92023c549109a1eac1f3804722d23e1c84d9070808f3d041ec882d11b20f7c6de867b03ba11fc2c88211032a011c56e89e5083a2dc2108c9c5153a2a5c5588325042111fe1ec8f4103ba20b41ef8ad3032a011c4f08adb16de10761d48fea87cf1eac1e5c01d10d10c5601d8b4315b640045b7429587a247a20e7c72715ad028681a80a080f3007c00281cf18321644527914f00f236f20e7c01f000a073c60c8315052a453a18acc19149e2b445e18a1907ca3aa20e7cc190b22293c5e1914f127233f449b8fbf10ae206450c8ea72159068e10582c080f32b4403c841c82f73f1c87e4079832a073a00fc17b00f205ec0d1801e84230bd4253401f800a007c0bd8061135228645e1819b05f20f8c8108c070b2e02bc3d9839507522e745238b1683471664863417b82f61c9c002801f02f612bc2a487091e7e068c10883d913561bfc4168b751b8a2c6a108c1a3248e1a120d1cf3f0e120dac108840d03460f645e28b75062a177a0d1c1a304233cfc1b589ab04221adc50e90fd1636019417f8ced0517150c5fe42118c1a28720d1c161014101461c683e122ca01443dd85591cc105ee00f817b0a92068c3e8828b04220f2c1f383d90dfe26bc4eb882d1b8a2c821f3cea50dfd0f2e108816102f6068c3e8836b01422f2c5bd83d9060a0e3418a8f3a81431adc0504211851616440bd81a30fa2152400f8211135e1bfc511882d248e2f2c5bd8b2103360e9a108c28b02f6068c00f89af14462f2c71d8b7b04221adc87e8c0d0eae2c82145c17b184a068e2a484dd003e16bc367828b0796058429781a3089e3d0400e83e71f62462c89088d90cda19ec1ef898d168e2bac5cd82f9073e133c06b8ccd08550f9e36783cb02c2068c00e8f4107b2152426e85af0a5e113c2c8836b2316448446c89cb0cda19ec1ef83e708fe) (ReplayFast.packedGroup 6 0x654002819918660eac586438d800a274455683ef075606620b7c1b101ea3384077882b1b9a076c2a78f9102de10946ef416f87de06c40028199072e05ba0ccc19503310dfe1a4832508360654511854f1f221cf4606436d815e3a621a4c32506920dfc17c8f7b1562066c1c6854f1f220db43a68ac8871b165400289c5026622b4562437f85f249041bf83c307920dbc6448f41155a24241c68b89081231cc70f8673073f199c1058974871b33845e080d7000a3c3c5da437f800a1654670800f06fe0e7c0b686db081231cc39c8eeb0cda19dc2b986fd0b061c0c1d0819b071a04cc8418191115a1da421b8bf9193e0d345fb438d801e41ac43b838c874327d45e08bb50266122c5b9439f800a2e244f783e3075a15ea1bfcce10b2a00141cb8f2d13ea285c1f1819b01ae10ac3c187b30f76033c05380af0fd60dfa1c6ca17096228421b2cce11f222f041b28bba86ff284421d8a0d08de49ba1b6cce11f222b34564836581ae40f21a6cda909350d2656b87d1069249045114349800a0c942ca81331796066c4568c02868f04b40318c8a864b41ac00f8021064a499c4d44325a0d6007c010854f064a06547c88c1f180e33840578c0f0d4e0354264842715b10cbe2378580864b41ac00f832500410c668358319040e001400f802124ce26a4392906b003e0c6410380210a9e0f447c88c1f1d8a301a0e4c1c90b750cb693389ae86330c6400283a307a20c74835801f0d7e0f6419686a31ea10cb68358325a4822b4218cc00507460f44835801f004214dc2ca81390d460d241a3830303e60c740a786bf06590c5649180d902e305c43bd42e59a0a0eea15ec4c916690a9601c8640852f065462c429588662c02145ccd3169d096608b913c832316540c842278992412a10bc115188108462ca8d96805700ac6ac4207999600120fcc7290009007e370801e839b19dc339867b001e176a0dcc67b054a160c42a41a38da223a20d0c43324a9067e2a288ee832314e427541718fe205120b7caa706322e620abc725000900ee82c8872800b001400f803b183904fe0ae8fff1efd04f636a8d0a80c317047ed4051858a0af4331827c807741ac01d40478ce204f201dc01f1842007c0028d210322007c88d819b0792018409f81610a9600ec00f805102de230417c8047181630cc3b7875112f9011e00f804710fe0144030803b027e05840b78ba305f2055c5bc894515de0f242a585910b3a13ec5ff8437102a20943e29039163e1f1c8f0806319aa30520abc3c90b22007c8b287c31042055a0b7c01f1359014600f80470b220184096814716f201445d141678a0a176a023c01f00c2011c09f4157902a2ffa023c047223504fe00f803b027e1d0c56a8ba3135a05744608f970ec504fe00f88790076077c030854b09ba421c1ec819f0db6058c00e8ad50e3226b425c8156807705c400f8bc700c2059c0e981611986007c09f806102ce074c43c854b00760f647f08e6316f20c145d1416780c2152c0c8816f033e213400f887904b204fc205859100c22e8c4a289ed106213e47df812d0f7640e458f807f02ce49741038cee82cf0f643028b78827f007c0028d2100c205940d181d3239604fc42686db08123bac0b3413f80c2068c0e981650342007c48a8297027d068e00f8ad5003e018426e854b033e058c22786db0b5a09640b281b9028e49740a88389028e152c92e85ad09ba068c2b987150a0a184c34441b9803e018426e854b033e058c22786db04b200740d1c855182a03640dc914c833f007c88a4191803e2f1a0b8c005003e34820b7c01f15a905162388226828333bc92e40e39c8e0b1c71e406180c2007c615408983363a7493c4061803e287c0a2853f003e0184426819f04b207742c88ad5128a02240fc81590eee1de47df81710ed63fec3dd8819035a029c071842b07522c7c1088c150cf6215462a868881c710a46844089978e022456a406180c21b6c002801f004210240b68eeb1c32387c9428cad0e722f1c0f08587003a0f8c0e880df01b6045c2b68141034605bc70983db0399018600f887f00c205c403081dd003e051443f8ad5143e2e8c0c8815923860ca429f87791f7e3fec3dd817d1bf2018c06781230186302c2688bfe80c30514030801f10fe038c43c89ad143e0644460842b1ade400a071c01f05f226b2030c01f028a21fc0cf80610b22007c5e38a1f174606440cd853f02b610ac3d987bf014e3fec0be80630322047409181c51e2d018600f8ba30852007c42681450b2225145e38a1f0a7e056c0d184f9042e038c0e28c150422206c40e876b1ff63c1c0308f78842f051400f8a1f0a7e164410b8211182a32742c19068842f10a400f881b103a1dac7fd8f0700c2413a108c5b30373132c5ff41a385ea22ec78e8b1e833f007c43c41919106287a0b8c145003e2b5450f89ad11820ca20b7c6670345051600f8c2080c3018c0be854317fd017e78e80ce80a30c141c683e307920dfc0284047995a218c36d816508123bac26e854b02c6253402f86191b5500ee0b081d3031900b636783250d6e1ab4023401f800a007c016906b0075011e367801d230100ee01d88452042301c4d480af15a206543198bfa80771534835803b008e20b40b74047807641ac5688195008e2e7450c86cb072a34e458b863b127224dc85c8e5105c9))) (q (q (ReplayFast.packedGroup 6 0x83c318863701760c1e0e6868685fb067c0388005075a1b8c78f801f00be00143948207173e0bb45ba807107c22b840cd83c9075a0be417a89ab043a06e46088bfd0b46056c363854508a20bf45f9875f0f461ebc40183790ac2479a17ec4510b46188c0318463041e08641bc87a50f521ec439d87d50ac2157c1df82cd0959067e00f805f000a1ca41038b9f05da2dd403881731c8600841f0815b0d8e24f470c8ae103360f242a283ad0d3a1ae427c840b05fa1bac42588510f461ebc3e2837908560b1c17c83bf135615742b081b9033e2ff42288c1085fb007c02f8ae1000a1ca449e8207173e0bb45ba807102e6390c01086b10d72073483a42ed87c201c40ad80050a8a30c210ec05f1635083e0ff8266840f001402f8729178907de0fb86a880e307e403841fd98aa18dc0e687208333152c20b902280e30014392807100be3cfa09fcb1b247a2e7a038c13f00e2066402f81b503fa059436d8c47040e083c0ca89ab05e20bd40678b1b00fe1f1c10e42dd88d213fa103c19902ca1b6c623805f000a083c0ca89ab07de2f141038b1b00fe1f1c146821d843a2ff2146c3db019e3604846421d928207fc1358c5510aa30440b783151811081e1d5874101a203646088c9d0cf631920fec13f00e2066402f800503fa083c1f789ab173e0bc417a86c7072e05747bf80cf16361de40ff807f0f4e475c13141fd80be07f209fc071027e06d20fec20f00f22e7a09fc05f027e083c4d581fd032a00740cc805f16ea081c17882f51832033c58d854b0f0204b41ec869708f606ac3b488551f7e248c60841fd832a007402f800516ea0e8c1f7874101b22154608413f841e001402f821d07de2e7c363813f16ea0c145e2407180be3cfc107828d00e2017c07a81df033207f40b29087000a017c0ca8c25178a0fbc60c82f918c2034c36d85950eee1d04176876b075609b41378c331e0e2c6c0678c09014e07fc33482c083fb017c0fe8b9e851b001402f820f032a1f045ba83ef05f2034c522420f80be01c456941fd85f201e2038c0050e4a01c20afcd4901ee3782038c1f900e206640af816103a6017c13f83d307b60a345e2415f836a01c413f815f07b6102417883d3041e107c790415f80be0bc41e9800503fa0b744c5899102be0e5c0cd80890ab21eca16ec10b00be0b7400241fd80be07f2107c2f107a609fc1074217842e024c8c6826285bb0e5c5cf41fd815a26aa0afc3e91315042e1e9805f173e2f141f0819b01121564085407183f201c40af81b50332102441d830f0702116c011816100be007c0678e19195a1ce470f86770cf6161c10581d10ada01640fe41678e0a15cc44e854b028e059a0fec00f23c63bc20afc07110c602a602f8c2480e3066405481d3019e057c002805f1e7e2e7c5e28397033607f403f807122461b0c60c812d17fa0c2c60441fd9f1a2c6a0afc1d302bd073e6508e4119b9057e002805f043a1f040e740a98332017c0da80a9173d04a606b83bf0aca49ba054c2dd000a0e5c02f801f1e7e38645e289ab127a0fa40cd82f908561eec3de87bf0f461dac31588090f1a30cc60480a91636394c78b91e1038a226460840a9800a017c604839707d21b1c0af82f9033624fc49d831d043641041b88307063204a42ca80ab1e0e02a4399878705fa1b8c35081fc85fb165436382fc8633152c0a384fd17fa1a7461a42fd986a13a437585e31a810b7602f87c1000a0e5c00f8e1916ea2f144d5893d07d20c140cd82f908561eec3de87a30f5e1fac3b58b5f06e2402c1dc8c330a22086c16e82df0aca302458d84b523c2304210ec3a3072e2d0a0dac05f003e30aa0afc21d02bd066602f80050e5228720afc15f06f1064623a867c824f16542cb8c0680f300141cb80788093433c0248c8a82170bf43c1405f800a1c9402f92670216049c02f832d032a153c6708f91134e269418a89a2824f017c0859267248225aa02fc325024e0fbc4738325024e112c6708195142e017c50883151419017e1928595024e27d40ca844b19c2285c49187770ed63c1c0538fbf0f760364556805f0db60fbc085819120d63e4428f819908520bb4136826f1cde033a0cccaad06322794192810b024e06440ca906b0e8249e417a80cf13a207fc0b7405f824e0fbc192844b032a06c40028cf9081606d420d87791f7e223c44889ef0f4e1eec27c83970a1249e402f89d0832325549408994824f0c9400281990692049c44089c515623dec09983ad0336420c0c883e30ed610dc3de9279019e229c564830b1589049e1a48199064a0e2c0eb91c510ba0c9483585bd0b7e15cc28e87190cda00141b28133024e2dcc1e4819b1c860c2c5cb4365942e28345088ca1087213143718ca8869306640858325000a2554437886d132a25ac62183ad193641e484183e300c61dac3de92790856033c17a87391c3e25ec62a820304d506660858325135e2b5c5118bcb03ae04cc841876d0ff647146018c37181905be3348e65018637fa085c349064a0dfc17c800507de16540b786db083606540d880f50a6e0c64670884d01de20ac0db87770ef61dac31587511892033c0cc822f1b9a076c2a7816502163e446238ddf16d2301437486e503fe37942748dd318aa1b6452b419981ea3384415819507de06dc3bd87510eee1dac1c6854f1f2206641e483648333) (ReplayFast.packedGroup 6 0x3fe423d848b05260e347ef80a2891719dc33d800f0c6a3fe4591863b0ce610b45ae90e310ae26dc51e8a5b07323c52220d12917f908d611a8d4882bf057c6d044299e4e090478a441d81fe37821c5cdc905a2383a0c3c9b900ce29e20c1c187030614ba1b7c1eb03de3e4a0dace791ce6120473a414d83d61802070c0110012021206fc36f0716053406f90210a9a499c83585b70d1615c431a8445036a28f417a8a6714d226c4536806b087225c46ae8a6b007a038404241b5829a037c810838b20d61a2c31a84450a9a16dc2b88aa521720dbc3438f93168207bc328811b036a19ec1f58247146228d45198971146d06d651e867d048e038411540df86de0e2c0a68687074606d434581eb109a19dc33d86cf0ce616b431a8b2309f23fe427080df071a3f7c20e40df83d6213433b86351ff22c8c3398293085a2d741678fdd21c60c44211840b1896037c1f3441d883a028e24f859f01450e363568798836b0e8c34386731f01028e05181b4871712bc1b7cb290299080e1e9838c829b053423f82018d0e0f44345414d88fe053414982010d1609844e742018d0e11fc0a682930ada12b4345906b04c23f7c1bf849f12ba10a41c5414d8d0e11fc20e814d0d1609741f3811706dd053634382010cf6003c23f814d06de1a1c20e867b11da1a2c12e83e6829b07ac27c814d0406351c4ae4201845e12b423f8a7108520bc417c80cf091608040ff92670d1641ac914826104ba1afc0a78d511c363d447a68f491daa3d1c0278440895f12bc17c8964895f28bc17b895c895b29c454587291511129e5458a8d0e4a29c2245c96312ce1c944ae447f8d0e11ee7c986511f0109261248231047a3afa124ce8d04923b8a234cf03058e3b8222ac8bb1a8e2682225c6511c6a09f21d3c3a70872252a21ecdef05a23b7a216c1eb1f8e3242210c5af217d107e4618940883b0aac30f441b826a380a20bc07920e20f2a1f7c2f30659000608b8000865b0cb44d043ed9b021a321f5c67b001e19dc33985ad039a404c7fc84e117610fa673b823d1c790f9e1f38ddd058e37621f3c2cb11c10f4e08481031b6d0f4630885f90c7902062b6865119020202175c2eb1abe040468c43cb84ca186c3c5407980f209aa18cc3cb05ea0c621e5c9a105ee02e20f2c4851e4902f60f28bde81730c6458240038172000c05e43c98e0a3fe48f2822308150efe5928ae08773146c28e862122d90eae04e8ce2839307540e443a7a2522f4a1d1ca7107432a243938a8c80db01b477382d11be90e3e7748edf09ce383a1c6cd11020e00921bfc37f1a2203e468c438b9b5a3544561810312c10a4e161829286ff03f40818d78829b10840a643758106021c2a8805686e3153437c436f87ba29c2164cbef17e22fac5eb8be505922f7a12ac25504763b8a1b2c2391aa10d261288ed486330c6458f432d935a1ca44d54325864a35841288f4a864b09541298d5086331ca458d430d9a860b2c68c430394c20b341658df485fb08e475842479666091c1188d3c85db046c72a42d98be200dc21e87cb0c5101b616982d91bb100a67b68ec1021200a4036845f006a3da2175c10901fa37c214cc1171c790a367468ecb05323b9210ecf2b05d63c8210cc61119c902362408a568063023407d845d0906178c018420b841630fc53283ed14a5082e52f8a7307f229520cfc19f040f0f8c1f88a64839305840e441fb92a627e403489c883f307e406980d9133907e64b480d7157107de53e843914f107463258c81036b1cb413e419f94be0ff4539410b800a165c5ef408989b20844186856a8003000473c406f807201ba03cc03918d101c60998e0280cb173c72e406196b210e45ab405f880e143200fc01f12e601ac4cc401f80ce019457c400580c20dbc0fc8061000a017c038817303620774067801f173e06d45e283db1c6d007e0028061019e0bc403c400583f2017c5698061000a017c00f80cf07a60224067872915c22f14178828c8113018406780050e5201c42a283ad00be007c570810b178a2e7c4d5808907c61b1c0ad81b90aba158493c8c1106321eea0abc6dd071d04fe2318f2481130f8c044406183f20182054c2d5023901860308071000a0eb40b9805f003e04fc1e480a9036a1b6c70c8157127a0f8c0ee8ad30c7236143c780211f7e018c3dd842b05ea2c6c0ff8c4f1cd209ac1bd8c550c6e1a6c0e68ca682af1b6c656840902da1ce4942867b1dd6161c0f0800f09f2074408b820b01b63262054c071027e055c03080050a8a017c054801d0e722dd41f18e8515a504fe02f8bc480c3081c002805f0e522e7c1f0893d003e3864570819b00e20eb40b9819f00c207742058ad31d0213e409f86e30c6e39fa030c05f000a1ca45fe800500be1ca45cf82fd00e20eb410383c903360f841768b75003e08642159039043a2b8417c89ab037230441928af103fe067c721815b0d8e24f470c854508a20cb42b09019060607dc2aa806083ef136c1a48cab0bde07dc0fd43499fee18c431b8fdd1db90cb62d187370a2a1f543d887f10f520de416382d305a236741df43258b46056c363854510961e8c3d78379058e0efc2b083199c4a200a10cc19f003e017c03880050e52081c5cf82ed16ea0f840ad86c7127a386457083ad0f761efc3d18ffb06ea0de45f983030432086c0318ff7043a)) (q (ReplayFast.packedGroup 6 0x47dc806d04ad0a666f080fb1e490a366d081011b6d094e15685ff04a5098e008919684af3b2c79582e91bc109560af8ecb1d3e136c7934253842600240bf4249820e03e46f842479b42364c1688d78848b05a41c14235846a091479283d31abd091608281071a9108d66d083d31a2105d611a8174847b00f42ff81eb04261d1c20186f881bf037c11e8eca84873c8c2418f24847b037c11e4241850a350a11fc043057244f211ec2551a7908d611a8ee7058e3c2211ac2cd16a1080e1018d491b420414792423189761c5c22b916c80571a2400085dd0866198c01584ad000a246210ccbd3098a2f8210bc63b0d1100ae809802a83cb17ec91641b585ea0bdc4d041759d963bb416f8f2a82bf092476592071e4d028e11a82471d95013e08b804e811b0c0c0ba404f80b20714642404d864a3c9c78a82571a910006000868a800f35246f08f151e463c9c374804c80030004343800704ba11ea003c687014600140008f39000e086408e808c800f0004343861b03da013c339884d011e0ac422580071f2648242fc8ff9039a438c21683d0809f1a1c4bb804f00021a1c79c80a3000a3e4c1678b5d0562057c0618ae1248e440405e83a7123d057e00086870c360b5479c80a3000a02dc4d082eb088201a46a440c585d608fc6a4408d806a2682027c63515c100de8388086802f41c4658822c80031a2c000863b002d000600b804f000243bc5a040018d16013c01c80011dca3b2c0518005002e08bc13086371d1a0a342f580cf011a03d406182a9089200dc76f408d8002005c02782611f26025c01c836f018e386457091e108fe3b82027c0011a7a3b9476580a3000a005c117808d1682364c081829f06021e54408804f08fa121c7f18ede811b005c0008d3d1d96098c0468ee102120a64196408d80023b2c6ec82cb1d8e025c1558274809f19742e1865e806b0dfc0af402b98aa1c62000c0011682005c877802b00020792015c68b00022d0400b863b04c22d04014c24504060cb2000c68b002e031400080c300523f8c155827f01ea028c002822f04c200d408b8e5506021e5c3ca8fd51022013c73c82c71e0200ac781404f9ac6350c6ae80250c8617a4240865a806b000410b80298d16031400080c304fe005c07a80a3000a08bc01a81b5022a023418087970f0a3f5439f8231009e00a44938ebd00563aea0dac0c50002030c00b803504fe028c002823d023606d45ef423d806a03d40518005045e023418087970f0a1cfc118804f0052249c1688dd4846308c4699408d9e523a7c6a48f251e46117c046400185b6033c062800104650316345836f002e18ec11e8043018a0aac1208093018e386457091e108fe3c0c1638f248483005c02180c5042f0aac11940c5842e031404b8232847b005c31d836f1f26025c11e91d11c322b848f0847f1e4a48441688df0847f1074792423d84c6005a11cc461237237ea118c1e31ab9005e00b823084670f9c6674231814608760028b0483cb273c14940df848608f411d8d60802f1a2c0f2801701be08747e185f9007a3b94051800504620a4c6c986871dc2194424282fd0466127c21884ff029908ce5e68bdb088a132c6804231823638f210ecb411d1a046c19841e581be3b2c1a48d3c81bf08fc00b823103ca08f411c8f4b1d620adc10e80df007a3f0c15b85f919d60dbc05180050466247412084ff24523f8c37a859d09c614843434241893e2b0c5ef423386de028c00286af0d6e48347328ac304650876155811507cd07961188e9f1e2a09047938fc30bf23ca41b780a3000a087448e82ed052636840f2849f09fe1a1c328860083cb07945ef4233817a242c591421d85da037a00bc233043a10a469e803d197232dc7658ee506de3b541298ee30bf20adc7e1827f063a0c64370808701060dd405080170dda3ea49068ee90c7e179c32c883510821d24355868f071e0d447694319843a0c647654429843a0d2476542fd8bf22a9431e421d8466028c00282fd047e141410e8239007a020c0298dad1bd203e44d0421d852608fc1b7842919ae336401e85f901060dd400b80530da61b3c7d48de10ca2103410e4505846608fc282823d04723d2c16782ab188a0f9a282c429059e0aac6228cce86cb26840348bd681bf028c0028aa50d16486c06f849f17bd0bf61008232848b35247928da1020a0cb211fc23f04760d9211fcd49047e3c52119c2331d963a341228ed4846708c417e8e9e846308cc1188f14846b091c11a8e9e89ff15247ef44eb8ae61f32273c16913b1138e2ba9130899f16b401e83748897186c22540ed80b203b223fc32d06730ce426b84cd18210ce619c8bcf099e2f4a19ccbff0e522ff2191c3231ece118c6ae432388ba117c6b043219af237646f984db1ba9093e1268ead0646382a126c3210672385a125c24b1d7e34cc12b8eb08497093c125824d1ac1093e7a5824f1aa1037e06f8f6d08fe36ea26dc60b0bca189c8ee92128973194c38e44b58872017223fc4831ed1111657080bd0c6a112406fccb5090a12046da40a38d16028c83580df08fe408431a844519ea3c8a23fc68701be028c23f906b1e4a0f441308fdf1a923c8c22f8a768963396c545448b934226b439289ae81470e8c051868a871b077472a40a3895a1a1c33b867306de19ec00786cf01be335c66c86351646) (ReplayFast.packedGroup 6 0xb54157861b006e2b840468345187100de01880110096015404782af000e00da025c0110062097c34480070002012c1968ae1049219ec13d83391e4a3c0c1658df080970004018801104be096c3248007079641c420b8263189900d62e580da8023012c0188001000e00d4062897b011a192c129824b011e004413e404b806a001c000867f018a013201ac001006a09ec046800700960314196404b8062186c0008649006a001c0f6867f086a05ec8d78416806b001c01a832d042e00d4003803103da0004324861b065a19fc21a817b01be012c06783ed237a4164065404b806a001c19680df0d9e000421a867f0062186c0f680bb053e09ac00080070cd20ab40258cf3123d037e00084350cfe00c430d80070882037c22a8d49027e3c9a06fc441006207b40008669080602ec05e829f096a32fc15840cb8196247c86889a28197037c793408b8bfe0ae433540718572032a026c04d12f5001e003808b00e20002054c21d1479001e000800701160b84018861b0cfe0b5412580b9000219fc00380310c360b54090842320e202a42ab81dc8153000404580070062186c16a867f05c2092c05b408b8116001c01880a90d11036e2e8866a8193090468840a98c2e02a2045c0070062186c054407b800a0e82019c21909a2131c5e74007800200cc003807184f60232019c0070062022c08e4007800219fc117803100e2001c1e5826b00fe01ec01980cf07da095c06440338aae0004018843501ea07b413f86670cd213e41f5929106f6154c08f8fdd09e209ec08d803318a6247c1c683dd0be20aa203dc0010cfe001c135807f00e20f2c2ab80310c36192421a81ed02f643f472686ad01b6033c1f6807a81b70004334811f0236053c1ee82451c05001e000803100e216b433f861b0c9210d411780f503da17fc12d80db039a13e47fc811d024207fc270861f0cd611f424b83d5123e001c0df830d03ba05cc6d880df9be60b2c7824071800219fc018861b0c9210d40f68fb715c205ec87e81e51f523ff437c8ef701b6393434a86ad097a037428f826b0b0a01c403b40db84b646bc08e40c9a37a096c08e407b83ba2d32038c14f025501b628d8529219900c6000806d00e219ec018807b0192036c3338665191d036e038806d0cf601ec064800100622a8413d884d01c613e2064c001019201ee018807100da19ec03d80db120a156c000806d01b619fc0af824904ca05d206dc07b006201c4000806d109a19ec33f864903d617fc0e6901309f2138406f88ed01b6133c10940db80e207ac000806d109a17fc27c80df006219ec4768649202601ec33f828d01b6033c1f78e5481b7000403680710cf600c40f5884d0bfe13e406f88ed07ba15b433480db17be0adc26484d517c1037e000806d0556033c8fe824680f70004036867f046a037c03d826702eb00c44bd407b800201b40188071109a19ec0f585ff09f201ec2b680e391da0b1a06dc1eb109a17fc27c867b01de071c0e684e10c92404c33b8ff90cfe16b4334832d053e12da03dc0010bfe01b432482eb04660ab42bc4031800205d4071806d0062036c000807b02ea01c4036884d0cfe00c4029823d0232084e13b80b8806305d403d8071000201b433f8213120a057c018817f0022002405c8747213100c6000806d042624140f7867f02be05d403d8071109a19dc33d864904fe199c33480bb05a202e4809921905b21b8414f800504aa0c8401f843d05be00c46c94213800205d403d85ff007a0aac109417582ea085408b807100da000413d807b05c219fc06f867b0cda17743348b1b161a2c543ff8b08842b00040648175800201b433f80df00f601c442686770cf6192408e812301b607ac2ff90131ff213e40e283b7042a02e47e38fe51a15038e08a80c880f70004036807b04f609a408a823280f701b40ba807b01b715b4482407b82ea01c4000806d109a19dc32481eb0bfe404c7fc81cd09c20bac03f807b0232186416d849318de05ec07180db00ee1084188869b0aa50b6e000806d07ba17fc33f8669055a3aac5ef82b704860b6c2418e7285d7000403682698cfe09a20bac00100da19fc132806d000219240ba82ab00010b467928df105a23b8216fc2d106410b667938ee305a237ca167c11524210b1e2f68e3c81c7038c1c642b788d23c9208fc1dd023d0a666318fc6851b099477b803d21e109e67b58d5f08c23d92124c28d04920a6212ac2551b4109de1f48e54848f091c66782851d8e0b446ee417584ee08ca0a5cf05050a36e2064c27b046501c6000806d0cfe09e403886670cd22b8420f80bd056e014c0ba81eb05720ab411e84030df23aac2208549048612d476f82c71e0101c613c800100da19fc3248493059e03240f585ff007a31bc1098ae1083e43f43008b070d6e154402e90f102320e8c00280711409032606789051b4e052c04981150072032422a847d092e3b2c74f8f2308ba0b6216dcd93058e3662167c00100da0ade33f80df04d202da121c2431b410ac66ae8f6708c63d9213cc00102ea09e4155c2ad046509e600081750bfe07ac03684350c922b847d4823304f215e4004912d18de43f43cd8b0700ba0e8c0028a0502660aaa0bac00100da19fc132817485570e2c708429f8a921ab4378428d851a35e212bc11b169905d603680010cfe057c05b406d82ea)))) (q (q (q (ReplayFast.packedGroup 6 0x41ac475800517d6013c06f869d1a9a20043b98133000a0f0c29181a70336048407540df809e0f0c87e8005003e04cc0c480df06ae43944b98399130d037e00280df171a02bc08f4189800a2f7a039c1b70a9a1b4c37c86f5069e0d6c0398165212a061e1c3825f031101ce0db80c9030e013c369854d0dea0d3c34e86f90c46491c00285a90b6e291c2b78571037e21ec43e89bd13fe27ec4fc8b0f032a2b8c03987f713fa3efc33a81b30c3906fe923854d0da60f0c37a869d000a2fac0028ed91581061e0db86d30a9a1bd41a786d302da15342d4857e81932a340648a70821f0e640358829230605f2064c0c924ce26dc08783c3036e013c53d8187144a0c240df8a5b14c628ac3658395221a1de47df877f0f4e1eec43091f508560b4c38741878a9a41ac3698a470dea1a744db8a850a7229dc5158a3d15c605641d4806b0ece2002087c1b711d60322026c535009902c606a90b50e9602c408740c9951a2594064823f036e15340278a71136e490451583f304822a0483585b714ee2a1467a857109a60f64531818714b6103c365815d1ee60ffc2948e08830f3e1c0b2818706b63f02120c3f30a9a132406a81af0e9629dc2288c5d196628f40ae882d14b5082e2a182408193259411f81b70a9a013c1e1906b019229b453384d300ce10e40c3820b081a07de6b390cf1ee5061e36986f90dea188c34e8744819305cc0c380c90495061e0b98a65150e29e40c381f714ba056c1ca815f201e0bfc3b08a3f0c5643f434e8ae283ef2a1c0fb81730a9a1b4c5238e09147e021c1d48d5481932a140b9854d0b5214e453b84d300ce0be46768a5b0da605b452380870191092e0ed90b8837f1c0453141b7837e129c00281b720d62fa20dbc4a7000a06fc0db899f009e2f749338a0307862f540998005049621745f1837324ed092e1858195157d091e0ca830a848b1394002813309cd090e3368fac837f129c0028bf5094e00140db848b24ce41ac003804f02162f7c5028133037e30dc3fb8baf09b200140cd870114720ec4560885d17c909062c9813508723f14702423f809e29ea0dbc1b702562fc20dbc12b036e2fd211ec1851ae506de83586c50b4a04ac11e804f078629c40938bdf175e2fac5eb8e8924821c040cd84d909a62b0404f86a70fa630cc5f2885f0ed21c3c7df87b90cda0cbc0db423d82562814095804f175e2f7c11c8a71107a06fa11cd06b000d08d622885410b4e0574363856310b5013e8ab804e845b0014502417982f23b6210eca8b000a2fc2027c04f20d6084a10cca81000a2f9210bcac1042b001451542139c2a0f6a0f3c3c90771071e5f88be5112e2b020dfcbd718061c945ff404fa042013a0d7d0530e1a42d20d5cf910a36337c835859b203a11d42508c5b0cd209646784105832a056408241798dca023a0afc39502b60f846bf407988a2019c266872e809f01e4670815f00f2166c8e2906b17e2001c0ed83db14e228144d08baf17ca2f5c0cd85a301ae013c78786fd02eb1ce45ca415f80f233840028f910a620f6c334815f14ea258c4da8a7f00ce133406b8ce70e961d3c3f587db24fa15dc82f415f878604fa0a5ce1f195a155c22d8f1d1e7104fe0028a6314ee26dc4b28a8100ce0eb426683e305f2035c3a9407982562fd4095906b00f2001a08fc15b023d04ae00284b080f3166c03c8a04824302bc5d4411f8a7204cc72481a6822714e40998178820b14e452181331c9102b6056811281e72aec0028a2881d7263c002895a81c72ad40028a2681bf2664002895e81b7279c4f140cb82e6204c1cc8b92809f0f0c26c85950266013c0d582bb0ed21db43dc87fb08de45f410840c99876079c30e409f81d62fd204dcbeb17ae10e45ef408f82b206542ca81331fb24032027c04f1f39023636390a281130c3c1c2407994e2165409985a507860f6c5d786690e02066c0d5804f8eda1dcc3fd8088809b164c3ec404b9d0e397c0848d2c806f04040838d0c806304146bb402b83362eba014c8130a15005e00289b6800f008453640018062001c0008f3900b2023c34440118b1e181a000c031000e07b400080170022096c7dc8905059e2b8470c91e106ed004600b8031000e01640f68001002200a47dc8905190a478c5708e190cf632b411685cb23ee013c7238e55059a39ea014c011002e001c01880011f722414049811715c200a434485f3005500a602c8029035d004600b8031000e000412e80110572024c8c6809300b2045c34481af15c200a6942867b01e5004600b802900620974344801715c200c40f680010bfe386427c85ad01ea001c026825d045e016432481af235619ec0e687151fba048c70f80f309c2027c04d85890096033c335803708fa123c0088efd029605cc6d88db5050a3c02025c1ff0d7e13bc27a87811df900467938f150dd2004200bc031000e016431d804b04b6005c046811500f102360008031000e012c12d8fb91209012e31d8689009618ec1358007000208fc046404b8c7609ac87e800103ca00c40f6804b235e1a24357861b039a107c726408d809618ec1358007006206bc11a882d134613fc02ac32304f1012e31d804b0d11013615680b4809718ec1358031000e016400b90fd035e048c41685491a463bf463c403781923522008cd491e4e3c8c1218238800f004400380310096) (ReplayFast.packedGroup 6 0x102467d40f3804600144db807d14b606e410c87ab150a16340798a3d032629da079c005150a16340ff863b04d629dc109806319ea335203ec111004701f4011884d1232215a00ad18b0aa20584435818d031e215c0e98015001a020a03fc53305cd00ae1ad905a804701fc011800f078600ac0798bed1222244c5008fe5248e050434e812917cd041636d8fe5206a311a079c02b00fe008c1e180f3175a491c0a08a5f13e62bb45558bab020a2e9a079c02b00fe008c1e183db02922fc448e891914e205440a592470d3a03ca0a4c00f140621f443d89c902a2424c0a583590dde07742e240f381e6203c0a4900282a3491c7f4414999fe293a079c81910363efc3b5805905ae03ca082c06b0209050622d8cad1e72155a015c00f17de281403e807f078603ac5ca8a7102b61eac5f5802b039d01fe0a0807d00fe048e87e8a4921321abc35a884d039a048a03fc07d028201fc1398fc8828318ec03e4129957a3b64537412383ce448203fc23900fe01f43d58bab13e62df40ad863b21fa1a741ac858d14be029e135813300c641b203fc07d140a1eac87e869d14e20f0c0cd852317d501f60118bf080b3066c44640238dc204440078bef0e5229c45d78023042e048c370802714e2033c011821700fa029c5ca800f00fe04a45ef80c30cd2084c275868b028e01641df4129960a2f5c3128baf07f6066c2c8853d0786134428187a10b6604b440e87db048e3a24232407f923224740ff814100fe09ac62a8bd7194e215433682190ffe05bc5ef40a7975e246448e836b221a102c3bc87a70a12052203ecbaf0046085c538819b0b22003c1e18a0503ba0b5c41381590eee1de43b58ffb035a029c03e812393421dd45eb407d9232247429e812300c605f41d78b0517ae132c2688be523c22f7a011ca71004e033c5d7819b0b22246448e83c302c604a45ca84090046116c41d89a1069605445f588d717be2f5c26b8815107220640538cad0aae19a43d78f3908121b6c7f7883b061e05840fe826b05820f0403e86fd109215b4879412982c605845388027019e2ebc2c883c302ce26840b58beb1fce033c4d08a710336235c5ef83f50d8e164429e8819103620743d187af0fd61dac3ed81ad014e04a4582839b04360de42888bd706ca135c40f41298cd229c40cd8919123a07fc5eb91e105820864136812882d729c42c88fe7028e29c45d7819b0b220f0c40d881d0ed61f6c0d68c33014e2f7c29e859d17ae135c0eb8be50cd242920b3c163004e033c29e824117d606e474b821917be04ec263881b103a18ac3ed8bd71d12114459d416394e216440078a0502c626840f09285172a056c1ce879117ad058e48c891d004e033c0dc821902c6052c5ca4163940a29c45d783f5073a058c582821b011a1ea4410816682c7058c0b3ccdb2005058e01380cf03fe0e740ad8baf07ea1b1c40c881d0f463fec1bc88b717e505060a3854b03fe01fc0cc814082a310241c086db02c216b426e854b02a2088c204883b061e1b6c0b085ad09ba152c0b381631fa2050c879861902d5091e0b286db0b5a13742a58163212a18742278063069e0b72120c1d302c2330a11fc1c717dd08e60078bee83af152c2ce84fb17ae10dc22890ba839f40347e7888c838f00145444111800a04420b9c4091dd6387a088c00f0959023e0ad86c7089901ce0a380598b3a1402027c5730db1003e1ec8111000a003c48c81c6801f08740888005004e2cbc03983c300b2003c0b981cf009d003e002906b00422814670800f000a1b9c04783df075e24640a4c4f91e3a2c1202cc0592482085a02cc111000a08e40888005140a013c10b8111026601cc67080590b7a075c2df85730a3a1c643368005043249dc5eb4059822200140138b2f00b204440028baf03362e540a489a0839f33840028219140a1a9c93389a08293056c1ce8148838f01cc0dfcce1001e3302027c111000a013c5ef41b383662f5a088c11107b106de1f2925a836726840e38a04834f10e429a8451039d04fe3898393072e28ea090d1fd0971047e17a8a3c822304440398ce1047e298c5408a7714e2067418a4111822201cc67087ad047e013c06f8cf5150229dc2628e82822304440eb8a2a8223048408880730a9a228c4509092822301cc090854d023e07540888073246a15341e18ce10c76003c257909310e22194452889b02be227a088c54d09ee01ca076c0d709920e745f9875f0eca1e8c3f58751011a473c169811080b301cc670800f08b61ce4656855703da186c02c80ed0e6a1c0c8f181ff1de104865158a8b03aa01cc1e18a7119c204fa08fc8951126424a071c3910fc103263fe8567198901ce064800500e62fd206fcfa3197e1a2a039c3d9019206dc03980df2482013c1e188450312038c0ca8005134210545ca40e3800a2b0206fc073019206dc06f8005009e0f0c8358a05000a038c0798bd1121a2e44487815922aa150c388877915fe3fec1cc8c9281c700140998121034e056c08f88bd117e038c84f83990e222a420d3c0051546091c5c64121800a2e3c55b811f880a1b9a075cb0507322e5206fc073009e032400281b70a9a23ac83580df13f221ec43e89ff12a627ec21c8535015e134c075863b21fa1a7435a86f92182068c4fe40eb93f227ec4a984d313fe10e404389c900d2344c89a8d6a81bf)) (q (ReplayFast.packedGroup 6 0x15cc8ed416f96c20014528416b82d624720b6c45d1ad105ae00288b482af109c000414397562e9c21c8ba882733d5471383351ec504be34f860882530a3c777411185420c5c151410f82b6043a05cc0b9238504362ec816b066a0c7c70340f38b2a40fc09c8fa081831b0437c40b982b21de47fd811280a3005400482090182014200dc01b001a07ac0f78c7f018e19a415f40ab8cd2166c2508687154a193c0c840a181aa08d2048c49b04f61272039c3551fa6063c009c013108d015e929862d15c500ce09c833e802300145d780110b6203ac00a8c89000100462d880eb039e00cc00880a10b62001402b809101560cb470c80150a9613740b085af0b22135c189881b104a1f8c3aa807317be02bc0798157017207fc0a1814a81e7195c3318667091a404c238852f17ca115c90e4073828e152c039866909fa1ac418340ab814238642a5902e8123004401985b101d602260508ae0806716c401980ea80ff49dc2bb888680af04a47cc80008067073c02b86e10b6200540008f9900660cb40028beb0a7a066c00884d70626206c40e862b0fb601fc5ef882f10662b8c05c812d02d901fe3708ae11c320054334903b017207fc03f86bb12e901fe334801502c207fc044816f0baa25d2019c5b115c200145f580150002071c0dc8bdf05923a2401981a51615015e088821d000a2fac07a819b002205842d781cf0626206c40e876b0c561f6c048818900fe40a4571812d0d3a015a048c5b1002a00040e78313103216440cd85a109b20014008816102e62fd438087b910361dac055885909ae3e6423e866901222e5436583f90e1e03cc086812d161610bc0d4410d81ea16c400a8001002205842d7872b00ae018c34e810d034a30b2079c66d01a212ac8318be480af43f402b4091862620743ed84d70a6600442a880051236245c48e86d31f0e41c44168b0f0d3a188c582863f185a01a409781a5021a11ac693809101e504462d880150002004400281111341055e17b819680ff001403f819b002205842a8818910663a245eb812d21aa1354395869d00c642847cd40898812022400a81ff02ae069c0cc41738832215a0b6c69d02c5052e0f482c480af15443958149029600f404180130636138436680568223001410e8c89079a15445b0891d205d00462d8801101d5026602180c6804f009c04c40eb800a04fc000808d990601d61e68bae802300442d881e100ea4a140468591065a048410e822d073a056c3c881ce811b01d404687ab03ad02361168133000a16440e7808d134101d62d88ae10b62001450289a100ea1644075914f0d6e43f405b844109ae45745ca40eb80ea16c42c8800502661104046c4d700ce2054616881d0d3a3fec87e80eb02ed01d62c885b1248e0174220813309ae019c40a8c2d103a1a743ed8ffb08da1bca008c1bb022221340b68011038e06e4116800517be16c40028033200620643f587a3002a00040d38c89039e048427c83df043a023403a8be482db05b436d81a702e5071e33480c3114e1a2c55281c72435044600885b115c1004611680150b6200040dd85af00221b3c4268c89022206240e9879b03af00145f541d382660cfc0e7c00517ad044600a86690186229c088868b058648344e74011845a06ec2d785b1000a230c48c81cf229e1adc92390fd016e044405e844100222e52090c005172904462a484dd02222cdc5a2859d02423e9c58741cf802a16c427281331ab602f419f8440838f005463e41bb800a2cbc00a85b1000206b600283cf175d069e00a85cd073d06662ed8ff92366194432482be8327152c11e4187898a069a058c4c9016105f611b84da82df00541b0408d873a0232065c3a90195036e66480da82d70ccc1264167800a081a0b1c015190d057e08d82a482a300541b3414b802a0d8a0a4c01506d1050600a835e827f00541ec4129802a0f5a091c01511fd0486292852081e3005457940a7800a04fa04cc3cf000101f66c0840b024101d60a282e90ffd00560078015047d008e3809103033a1ddc3d888aa802b0054011805997ea001454640238e4e01f402c85a1002a003c5388baf1582027c20885910e02066c57080a100462fac5ca84d90a661b2c0ae809901e201d43bb844f0952201c0dd821880fb048c5d7807d00b2154400a8027019e247448c8b95081a49a41fe89a11d9e3bd41149031160901f603e80598e4e01645028a710b2214fc00a800f15c228145ca815b025218ec87e869d0d6e0d640538bea82532e540ad8b05021e2f5a02cc05902471c8c10e4059940a29c4369805917be048c3cd8bea824704cc19f8bd680b3005402c924717d501665d78a710786139402c876b103644a4801821309ae2682088c6690186138a03ec16100f903ce229847281131b5c044407d9f0e41c4369835b069e061c39540239f0e0d3c1a94015802a003c0e38022802b01f40118005002a21344588856802b0f6c03e80150046003c0ee8005116222d4079802b020a424c51e83590dde1712079c023000a01f400a89b714c628ac0ce815907ca22d445886cf0f56342c54287030c9a2c8c53b84d10d1619a453d402b8c76048a00ac07d01e61b3c015801481e70f6c011800514c6003c01180f303c200144db896502224a1452d4111804600141e182f902be29da079c07d0046001445888b501e6) (ReplayFast.packedGroup 6 0x12cc221866d02b632b452d408f80f2001404d8964802f01e47c8854f002d01e603c902117e101e604780f300f203a48108f910a9e41ac010859519c22f5c5f28baf00ce133417980ac80f303cc07490211f22153c835808f0042026c2cd8ce1077a04245eb8be500f2035c21b8f0f02e605d2079c09b134103a67c8854f1409023e7c8854f136e026c8e28f910a9e41ac2cd8ce12042003c084895d000e299c535806709b2133452f808f038a46946b38d4f0766357a047c557011e295204dc09b14e241ac00780610222166c7c8854f0b7a41ac04d9021000e03a45028179158103a6810821c8137408410e800f20d601842cd85bd1f22153c10a8005136e0eb40888a6305e206da030c1531fbe092a025d0210255007e00f81fa806f00248358003006e42e42a6902103aa053c02585291c1201840b480e9013638a2074c9a101872f7c2698bd680c3053c526897f16b62d645ab8061048a134c714404b801200dc85c90c70ae215bc2a685a903de097c25e81c10a5e068c0f486350d1500de004906b000649040a780070d7e2d8410e813714090026004859b02110026001800920d62faa004c037001100c60dc86f2801300c4004800319c2085c5f88a7117ea2f7c4d080af01a6101c8388bd70826134c6fb8e9b1b7d00de272800319c214dc10b8a7117ea2f7c4d0810b032a02bc079926316c21ddc3bc877b0ed618ac3ed8751205204b474484e90d3a2f5c269882f18ce058c58240318062000c0ed90b90f5a00244d08037009604242df805b8ae23cd2025c1db134202741d58491191a1464499828e806f00dc04e83ab191a083c35f8c51009500de01b91d303a6016c6ba81071b99016e0809224806f149c72c8dd101fa34aa018c1db049a097c009c51b0b7d002600780130062002404e8c5b029619fc09240098012047c25e40098a56004c018800f006e052c0048b3123a2146c02085bf031e076a01bc67f02f900c60f182288027016c2fc8c6d19c207bc01880c3007a3f0c01b83d100260a52061cc6d000600944d0403783de15340be865103fd00c631d8261091600960188025006e03ea02dc09d00b5000e0018291013a030c07f805b81d2016c86e91f8841700144b24125824a047e2b881098b6e23e480e40c38186000c04e859b08ea09d40bf90a481ff047c084906b0006499c07f8fb90c6a15340618291000a003c59886870ca20534117821714ee26dc542820b14a108be0028a7a823f000c04e823c8213000c04e8109048e05fc340410982123dc434541098186000c00782888187000c08480c30006027414884750ada3bca061c1170186091c2dc410980060a4404e8491022e338485c812a8007000c1268f6f097d000e1488ce1041a000c09540fb81f6345a001d0c70ae20a64835902101be42e437084590a520a44670800f053a047c1178a470c762ca420984c31ee209ec0018108823f0a7c002811e853f00144db8a3d19ea0ea478c429da0d6408400281d9225a12bc4b280df000a29ec53b8cf509a63cda14cc4bd0ae2431c07f4277948e09da148c0ff218e15c4907906b21720754810854d10ba001467081ef151a25944db8a8514f60fc414884bf097a194453b8cf50a52019c41b84d31c1229446b5817b010d0a468108a7b217207544db885d12ca41ac0e28a7719ea019c26981f681ff3384095403181fe00c2147caf909a62bea114c00f0542033c72780452111078e32585f30469000e2138db31eb23ae40018f5a82fb130425f851b230d00de01b833d004900de19e803682d718440b541099e62368c750817d1d9900be4d489990872266a001c107005e17c424181e305521e1c0028fd7000503ee08080fb1a1d03fe07f8228806335ec084803083a739646c180f91ba101fe2388d3b0cae01fa039c6db0b5a05940cb918b0aa2074c84c86731f0e137c039861c850f292c0028b4884530cf46bd80f71b4906b60d682291e660a0c7864229853a08a20d6cf5f1dfe0a1c7904111835a0442146c043007a0472088c11114e10a167908db3050a3bfa13fc35d1a4642ca088c3c714c5019613f8064819f09fc088401b8036033a028c051019d0a268e680ce815702ac067414b8296033a01ac27f006901f613f807c80df09fc037427984fe439a01dc27f0075083e10780ce82c7058c06742779dea033a0f4c1e9019d05fe13f817e84eb10ec067427389da033a136c341019d025613f809484d309fc864426584fe0a22005c27f0015098e13f8ae884bf09fc596425d84fe463212dc697019d048e09180ce817702ec067425984fe401205ac27f0169095e13f8f1084ab09fc8ff424f9b3e033a126c27f0ca9092e3ac80ce848f09fc249424184fe44f211ec27f04e908e615c80ce846f198c067423584fe19aa066c27f019908c633380ce817f02fc06740c38186033a114c2911ddd088e4ac830512b505ae328819881cf05ac073410582d6041210dc16b0461084e0b58298829b05ac0a6420982d647da103c16b1ef907fe0b5860082f705ac0bd41fd82d60d32016c16b005907a60b5840283cf05ac58741e182d633ea05dc16b017501de0b58076834705ac0d141d382d635b20e3c16b10ad06ee0b59092837305ac7e341a982d62c8a0d3c16b1ff106660b585da832f246400288b0821b0434127419183de07ac63f88da82e7))) (q (q (ReplayFast.packedGroup 6 0x19b404b89b6831703a400281750dc212b20c0c26b030a01d20bfc181175d03a60748bee82eb00140bf8175151505fe0bf8181800a298a0bfc005151600140bf8fb114b505fe0bf8137832e04da0bfc5b102e600040ab83c70f5600144db815b072a023c542858d0f22082c0b6866f19ea3c6209bc1c702e50496099807c823f049408f845f026d05e60f4837082a305cc0b780f520d6008c0b4414d829a054437840c19f860302011c02300b1005e00b8058827304e419b83431c3905d6002801d151105ce00e813e82e32fbc5028329158104fe01d800080ab04fc02a402d827e00b205ac13f0169018609f8060818b04fc06240c9827e03220b6c13f04b505ae09f81ac803704fc00d4157827e055a09cc13f0271059e09f8190819704fc0654161827e080a0a9c13f0491054609f8272829b04fc136414b827e0a020a2c13f0769050609f824e827b04fc6c640ab827e02aa09bc13f1e4504d609f8f64825f04fc7b04129827e3882092c13f1e49047e09f8d48821f04fc6f6410d827e3bfa084c13f1e89041e2a7818a813f059c04f4103827e0dec01641018e0604f2079c20b1341028e09f80a281ab2f644cd8bdd156e2f3444b89fa812f0be4259403b99060a2c01d4075827e0352032c13f0525017e50286451445010637f8b94800304fc000403b80ea29c201ac21700b2005c5f58a7100be2812007c03b001a065c007804100ca00d404b85fd0332192c49a8904812f003402080650076003c04b890501e641ac88840f3801a2a54132810080170034005409781e60102022c845029d010601d800f06562d0404b8041008a040a04bc097001a0332081c03b001e0eec08089290d162a9431a8091005900ee01d825904aa1bca01dc03b0a9a18ec060860321f903ce325800d01e5040600780d481ff01ec56040f9827e00740008c8903c103a60088a7081c303846b38f7308c23dda070c0e11aca118c7ba40e188be05b2064c28501d203e2046c08d07e20bba061ca83000a2fa205fc0050746005c54640ad99c20862039c4c900e502364f983fd140d01f60578597118a30dc21c80c880e7165c05782bd044e04b43f082e4805b00b40a0816e80971b4c1b8402f8b06483c0d3402d821a176200ec02d020205bc046801d001a1b3c2a6800f1c12012c4d4807310c6490c82b8955029e480c09a8e171c46088c002802e809715340808dbd0ce623640468ce1001e16b493388eb2172012c2db882d0ade0df4056823300fa09f405f80e1023902b608b83b723f202b2039c10111b2023400e840b00e605bc007895520d6076c0a7841b135102360618005011a030c0028919037d012e367804a818722c453881bf0515012e4758d2f218d0076025801d0a9a32240dd828a8097007400286cf0a9a00340168e0919c2003c53b821914f62a1467a8593009500760068ce10d9e03fc080801d042e030c5388be517be06543c941018a9a065c0dd40ff805a00349218a05175e2fac538808f107a2f7a016c00d0d9e166415a8499032e00b2025c04b1e4503f64ff8005136503a6074812881f7192411a40f9850a03a46d140f7827e2412079c1e5046903a614d82831b35038e0a38a9281ab052419d816e819f192c94440cb902e3d2c3718f5080db00347274069a492160c33d9177034201b403440b5884a0002050c4cd014102c62a1810e815b31ec48240ab9d6a0caa053c117164d026e0f7816a812307c434a819880f3173c0a640698436082200ac0150425012e26484390096040c07e80e30fe5005e835800514ee0034117870902560014542854d0046134c07a8005001a10e403c88b1002e086485c8091218e076c4db857100ce0fc40fb81c5097a05f4294867503cd005e29a84390046005c34e8ae30ffa01bc3ee4017894a001401190fd147a01a400b847680f3001452884390046134c0028837136e22bc459807901222a0404d821703aa07240b080d108ee018c7c2409b88e214d421c859309a60fcc63b81af01aa02c43fa87d70fc21fdc3bf846509122b8c097851281231534011800d001e431c9208571012214a47048706812303d425e8c5b088e0be479b4079800a113c288850f08a2086486392410ae2085c1ff8a6280df1ff43f387f70fd610e42c98cbd01ee0512011c00512ca499c03c854d11d616dc2b8906b000a01bc90789b7042e2a140ac8a632206008c2e3877914a23fec13b8a3d0752334453b406f8e1223ac1069267001a02440028a7b136e2a0404780d900dd0246475821480f31c24095406f82e22cfa025c47701f20132006c09b0096268400691c4802f035c10c400d802e01e40c0800d001e044407a824900de0312006c00d002f3e4400b85470155003607a800d0482003c04880cf016a46f2048c0f500f200341208181001e044487882028053142c05380290196280a006c079037a071400680f51b150036835807901ca11d490780f5002e166c810800f015a0034074825d04f2011404881fd09c2044481386990d260544193828704de3c2c77f816718a103a623a859b001e429424e817f1fbe46f2056c4750b360904678407980f203d40d5408f839e29da03cd0210b3616dc2a780f50366012e00b804a803f021c07781f9003e345200bcf91238a153c04d81db20420874047801700f2001467083ad14ee086426680d705f2) (ReplayFast.packedGroup 6 0x3c23c801501e600641308099004900662fc863d07a2185426040158016003c2c1857d001a3f8c04785f9218e33842d4885d18d618f4130828d023a2c4c04a87c90076104404f811f021a0b2c087400fa18a12f2005c0030012407400581170ada0192005c0090b6e153c80e800d0006076c072856d01320192004c68700070024001867f000e05f40e28ce108210026001867f011e00348358cbf19c2002c2b8920f0976116400c8009001e005400d803b0c7602a4115802d01e621740a8809f0251006e001906b002a1afc33f817d19c23ee40958c5105c5005600180150c76002400580190cfe05f483585f319c200340788123019e0814134801b0042217407940158012002c00c80030cfe15c425d8529241e001c2da808f001a41ac65f817d0be6338431e80a90dea005401482370222047c17d80f310ba045c04f80c8805b047c05182fb04720582007c00900160064001867f0ae212ec29580070b6a063a004c00b0ae2483c001867f02fa41ac2f980090c7a00b400780450ff205049208ef2805b000c006867f02fa001c0538571097614a42da802904e203da014c0030cfe3ee40be40098006003433f817d000e029c670800910ba499c3fc8fb9004303dc04f80c90f91002600680030cfe05f400380a70016006407980212482002407b801b00760582010c0f30006003433f817d000e029c005801920d6053c7dc801b81ee058408887c88033000c33f857109761164003817d20d6046400d8019030a436a00cc261003201d200dc0030cfe05f40068377000e04642b884bb08b2020c043803d2482002407b40198c7609847dd802c8017000c33f800702fa17cc2db851b0a9e437400580530232021c86d863104c201d4048802c8017000c33f85b70a3612ec2c190dd0a9e147c28e8517218e001c0be85f319c216a40e8800b10ba045c04f80f70192006401d87c90ba602a4052838900523b5c78b823b1aa50066001867f011e00348358cbf023e04bc166810c801716dc2a790c720d63384079808f001a129c0108189002608b2003c5bf203a146c706400380061a2400c85710016001c90a826b03e9002e00c85730006006c00586890cf21924047800d20d632fc02a8ce10bfe022c0cc82350822103401d885d21c63abc13f80f301ce009200cc00b19c2104400c901d0016000c006885d038a03cc03880248033000c83586890b6e146c2a7800b0cf23384003808119c2003407b8411081a217400c8102803707b40f580068017002c34486790006023c006906b197e015464481110175002e006800320d632fc04780e10d123384005809f0aea1384835808f19c200342d4924110ba03cc01b86190072072c2da852f0dae067c046801b031100e628f81c10b7d00de2ba85711b81002e006800320d632fc04780e10b6e153c005885d01e63384006819f031208b400dc1d70027134c092400b801a000c8358cbf011e0384670809e800f2a3c13380a88007000c003801b03d608e4170806d001601dc08d801301b9001e01c800d046201b408d85bf019a146c06e4003801a012c02d8237046241ac01f808f014202e404380f700061a2433c816720d603cc006803702f6001c538836d17bd02e62a78f430b6e06142b88075005a483c04840a180b6012c0798ce10b5207ac01e86890cf202ec27080a10a9e49047a185b7030a02e402986190106060c3e486cd0dae1a440b7821d0826100409c80ca817315c401e8153097a116404180ad8f9200ea050c03d01e6021c87887c90076054a02dc05b001a03ec344405b8d1217ec2ff805a8097012c2ff85fb04621a2402dc0f7027a052c13186e316060872025cce100b61a2432480170d1219e442e926703d60664835806319c2012c2a680790181016e835800d10ba499c0318ce100b604640be816701ee1924001823502f2012a02dc85d24ce41ac67090b901ee000c025c007042e01642038a710172281200dc01b022a046c2df805b2039006e006806d046e1a2433c80a11e86070c00d815f079606040cc802d00960c3c8f840a1801a49ca04bc53b0b1e3fca03fc0050959013e8358ce114e20124047804f00fe076c56082190a9e03cc0068127003a025c0618c070142125415e902d1721025e079800d012e2f7a03fca71003a023c9338021001a02b45ef926700fe04cc502407f898a01fa027cce114e20074047804f24ce008410c800d17be16fc28e901d0ae61c643369267003a01bc93b81331405013e0248ac119c208640798a71001a049c00e808f009e2fa404b8bdc809f023c2288a7101e6065400681270092028444b804f092a0a5c15e809700c60554096810701f9013e0798ce1001a007404780d5171e407c36d804e812f02bc11384390fc232f2037c5bf030e147480e866d0fd1012604b818b19c20034037801d011e2fc45ef82190a82168c228906b17d63a240c3866d195a2e5436380d1140a07540e492670092347c3ce89a081a313640ad90a70421025e538806f8316023c002806f14b6220404b896480df00140ba808f031601bc4db8ce10432003453d817f07c21b1c0ad80d110ea259403380ec81a3023c22885a314f613142a08a8519ea136447d88030dc64522037cce10432003453d81d50392499c3d680d112ca2a1423b806300de0f1204bc409000a338465682210432)) (q (ReplayFast.packedGroup 5 0x2400a8157016a01240ee8e52802b0024007808f02e61eac07c80010222065c02481dd140a06ec01580a900d6005437986af0d6a00640e68c2908160dec112801b00d2007a00dc06100a21a0c2e2866f0e8e094c6948145028500660b986f30d6a00c43398206802b05cc37781a9020a0402007c137001308fc04780010012134426b80bd01e604440b640098012017c0078089027d003e00780ff00220e8a007c00900be017400780b722f220943aa88191f7e2b842a88001002a0e8c8ce80411f0e41c40b2869d0c5e30b402b812d034a02f40c6818f00c2046c03182d504ae3a3c6d7401581e606d4069917e801f2b8487e912d0d3a14b4616812d2266087c1d1801103bd002629d8ae1001202dc1d1807b0022400c560881b1c8a18ac020882d21fa152434e8d4d00b9002603d8ae100120104035800f215a207400a816f248e01747fd83a30022044c0ac8ac0802b3fec03583a502ee04c41d1400f8b220e8a004c0b100b1001e003800914e208645d78bef01d2003c23e808f09a200540758ac117de006c43380190a96051c7f1909500ea13cc0c9401b9582421c1fd81708033219c2a5814701c642542b88119193900565388baf17de023c04b881b0ed602cc268847d01d22fac74480df0066015c19f81351d063cdc0b7869d025a06940b181491b863d5c05481f30566094469a400980060862003c007110203a2003ca71175e066c560800717be00345f7853d0b220024442808e800f2b040278a710b2e2fbc29e8006801f2f7c0068a71175e009c0b6400991162eba003c13b1032206c3f584c701b2341c66390610951000e0048003000e19d4055400b94e22f7c0098a04800f002c079800f000e000c01282a700c9002e0078007001616640018ce110ba499c00c8065023a027411e87c900290066933800b10ba001c2cc800319c201943458687040217e404d86750a9a01e400ac03502dd003e0058571002a12f422c800e802b014c007c03d000643bc04292670105001e006800b0ae2001c1bb84bd0a36003c08d85be801f0034003800321de070a003c00d0086003c42e801504d2045c85c800319c2001c7a185bf0d16080428387c90822027c251803b01b6042200ac00f001a2c4c0058571097e499c25e852b0a3619d442e80f5241e16642b7800319c216a43458411013e05ac00a816f0ff200ec0118169025100560f585f9002a0662007c00d1626010c72780c70126003a00ac0790f92184a007c00b0ae212f4294852b0a3612fc33a80f3018a483c2b781eb00061a2c2fc8199001e18ec03c814c801f17e42d480ad0c25002e00580030d15002e863800d0016) (ReplayFast.packedGroup 4 0x9000e0004008800b00b2000c10c8005001a2f7c47580f3099202bc06b8c710fda1fd43f1875524da023c74485990b7649fc502400b8016003c0794007800e003e0048005001e2fbc0088003043241ac5f5805924ce2814099906b17d600345ef843f011d001e079800700170024002800f17de00345ef80030432085c11380730fc23a249364007801200140078bef01e6001c2cc8beb011e0024002800f17de00345ef800304321324057804d00160d1c03e4007801200140078bef002200345ef8003043203cc26480af0216087402c85bb140a023c2a2806700262fac003905f0fae1fac02340078a8e019c26484710c461ba400387ef0fca3374121848c802300040048005009d002653880bf0012003c544801d0006003410e821914f6023c3d6806f150900260048a71001e2a240ec81d501e6085c17c80d30006003410c80ef14f613246f1400f8b620002004c00114e2005c0248217036207745388a63033a000c006821914f60c5404740079ff6119c87c8176800308fc0078007095a000400880f315822ebc3ba808e800f003c03f40018012001c024800f095a001410e8001191208fc09080150a7a085c10c8baf02ba0fdc3b184cb011d001e00784ad000a08740038008802b19ec8ef88550d0e17cc017400f801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28411 : (runProg 6 (evenMask 217) (s28411,get4 s28411 0) p28411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [17, 51] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h96 h100 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R Z5016 u96 96),Z921,Z921⟩,⟨(R u23 Z1589 23),(R Z5815 u100 100),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2556 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4088 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1096,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7375 u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z363,Z4494,Z363,Z363⟩,⟨(R Z1227 u56 56),(R Z5377 u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2206,(R Z6632 u104 104),Z2206,Z2206⟩,⟨(R u45 Z3121 45),Z7598,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z592,Z4833,Z592,Z592⟩,⟨(R Z1407 u92 92),(R Z5656 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6925 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5055,Z970,Z970⟩,⟨(R u64 Z1634 64),(R (R Z5866 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,Z7257,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4150 u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R Z5247 u93 93),Z1112,Z1112⟩,⟨(R Z1993 u104 104),Z6296,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2960,(R Z7426 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4598 u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1309,(R (R Z5417 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u107 Z2233 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3263,(R Z7652 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4866 u62 62) u96 96) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,Z5701,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6973 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R (R Z5093 u78 78) u100 100),Z998,Z998⟩,⟨Z1756,Z6016,Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,(R Z4218 u100 100),Z285,Z285⟩,⟨(R Z1144 u88 88),(R (R (R Z5275 u62 62) u96 96) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2047 u104 104),Z6392,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2997 u126 126),Z7457,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R (R Z4704 u62 62) u126 126),Z495,Z495⟩,⟨Z1325,Z5592,Z1325,Z1325⟩,⟨(R u43 Z2250 43),Z6801,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3357,Z7702,Z3357,Z3357⟩⟩,⟨⟨Z755,Z4929,Z755,Z755⟩,⟨Z1491,(R (R (R Z5736 u62 62) u93 93) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2490 49),Z7012,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1031,(R (R Z5145 u78 78) u93 93),Z1031,Z1031⟩,⟨Z1853,(R Z6080 u104 104),Z1853,Z1853⟩,⟨(R u120 Z2763 120),(R (R Z7343 u16 16) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z333,(R (R Z4306 u62 62) u126 126),Z333,Z333⟩,⟨(R u23 Z1162 23),(R Z5352 u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6472 u88 88) u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,(R Z7533 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z545 107),(R Z4760 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1355 u92 92),(R (R (R Z5615 u62 62) u96 96) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2307 45),Z6851,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3433,Z7773,Z3433,Z3433⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4986,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1573,(R Z5769 u96 96),Z1573,Z1573⟩,⟨(R u49 Z2524 49),(R Z7109 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5023 u100 100),Z926,Z926⟩,⟨Z1617,(R (R Z5830 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2576 49),(R Z7192 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z193 u100 100),Z4098,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1100,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1100,Z1100⟩,⟨Z1964,(R Z6196 u92 92),Z1964,Z1964⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7390 u16 16),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z372,(R (R (R Z4548 u62 62) u93 93) u126 126),Z372,Z372⟩,⟨Z1276,(R (R (R Z5388 u62 62) u100 100) u126 126),Z1276,Z1276⟩,⟨(R u43 Z2216 43),Z6692,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3211,Z7602,Z3211,Z3211⟩⟩,⟨⟨(R Z612 u92 92),(R Z4840 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R (R Z5661 u62 62) u93 93) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6934 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u87 87),(R Z5067 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1643 64),Z5956,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2651 u56 56),(R Z7272 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z249,(R Z4160 u78 78),Z249,Z249⟩,⟨Z1126,Z5257,Z1126,Z1126⟩,⟨Z2008,Z6320,Z2008,Z2008⟩,⟨(R Z2971 u62 62),(R Z7432 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4626,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,(R (R Z5452 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u107 Z2238 107),(R Z6772 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3283 64),(R Z7656 u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4892 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R Z5709 u93 93) u96 96),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6978 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R Z5101 u78 78),Z1002,Z1002⟩,⟨(R Z1780 u100 100),(R Z6037 u16 16),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,Z4232,Z296,Z296⟩,⟨(R u23 Z1150 23),(R (R Z5290 u62 62) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2053,Z6420,Z2053,Z2053⟩,⟨(R u43 Z3016 43),(R (R Z7502 u88 88) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z505,(R (R Z4724 u62 62) u126 126),Z505,Z505⟩,⟨Z1333,(R (R Z5598 u93 93) u96 96),Z1333,Z1333⟩,⟨(R u107 Z2271 107),(R Z6820 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3378,(R (R Z7735 u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z772,(R Z4942 u96 96),Z772,Z772⟩,⟨Z1522,(R Z5751 u93 93),Z1522,Z1522⟩,⟨(R u49 Z2505 49),Z7044,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5149 u78 78) u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1861,Z6096,Z1861,Z1861⟩,⟨(R u120 Z2776 120),(R (R Z7354 u16 16) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4348,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),Z5360,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2176,(R Z6488 u88 88),Z2176,Z2176⟩,⟨(R u64 Z3070 64),Z7537,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4774 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1359 u92 92),(R (R Z5630 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2311 45),Z6858,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4996,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1577 23),(R Z5776 u96 96),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2528 49),(R Z7128 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,(R (R Z5034 u62 62) u126 126),Z931,Z931⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5845 u62 62) u126 126),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2602 113),(R Z7229 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4116 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1104,(R Z5198 u96 96),Z1104,Z1104⟩,⟨Z1979,(R Z6244 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2921 113),Z7406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4570 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1290,Z5398,Z1290,Z1290⟩,⟨(R u43 Z2223 43),Z6722,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3248,Z7630,Z3248,Z3248⟩⟩,⟨⟨(R Z616 u92 92),(R Z4854 u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1417,(R Z5666 u96 96),Z1417,Z1417⟩,⟨(R u45 Z2333 45),Z6944,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z5079 u78 78) u100 100),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5980,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2661 120),(R (R Z7297 u16 16) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z263,(R (R (R Z4182 u62 62) u78 78) u126 126),Z263,Z263⟩,⟨Z1130,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1130,Z1130⟩,⟨Z2020,Z6352,Z2020,Z2020⟩,⟨Z2982,(R Z7444 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z471,Z4650,Z471,Z471⟩,⟨Z1317,(R (R (R Z5479 u62 62) u100 100) u126 126),Z1317,Z1317⟩,⟨Z2242,(R Z6781 u88 88),Z2242,Z2242⟩,⟨Z3324,(R Z7662 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z724,(R (R Z4911 u78 78) u96 96),Z724,Z724⟩,⟨Z1435,(R (R Z5716 u93 93) u96 96),Z1435,Z1435⟩,⟨Z2435,(R Z6997 u92 92),Z2435,Z2435⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z6052,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),(R Z7330 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R u23 Z1154 23),(R (R Z5301 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,Z6444,Z2060,Z2060⟩,⟨(R u107 Z3033 107),(R Z7507 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4732 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R Z5605 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2278 107),(R Z6839 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3395,(R Z7739 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z776,(R (R Z4950 u62 62) u126 126),Z776,Z776⟩,⟨Z1531,(R (R Z5755 u96 96) u100 100),Z1531,Z1531⟩,⟨(R u113 Z2511 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨Z166,(R Z4050 u78 78),Z166,Z166⟩,⟨(R u23 Z1057 23),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u45 Z1892 45),Z6120,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u23 Z2807 23),(R Z7362 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4462 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1203 23),(R Z5366 u93 93),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2197,(R Z6560 u92 92),Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R (R Z7572 u88 88) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z559,(R Z4788 u93 93),Z559,Z559⟩,⟨Z1381,(R (R Z5636 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R Z6871 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,Z7792,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5001,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1581 23),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2532 49),(R Z7139 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5045 u62 62) u126 126),Z936,Z936⟩,⟨Z1627,(R (R Z5855 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2613 113),Z7246,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4132 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨Z1989,(R Z6264 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2937 113),(R Z7417 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z384,(R (R (R Z4582 u62 62) u96 96) u126 126),Z384,Z384⟩,⟨(R Z1305 u93 93),Z5407,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2227 107),Z6739,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3258 u128 128),(R (R Z7645 u88 88) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4859 u96 96) u100 100),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1421,(R (R Z5685 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u109 Z2356 109),Z6962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z994,(R Z5083 u78 78),Z994,Z994⟩,⟨Z1742,Z6000,Z1742,Z1742⟩,⟨Z2669,(R Z7307 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z271,Z4206,Z271,Z271⟩,⟨Z1140,(R Z5270 u96 96),Z1140,Z1140⟩,⟨Z2041,Z6368,Z2041,Z2041⟩,⟨Z2992,Z7453,Z2992,Z2992⟩⟩,⟨⟨Z478,(R (R Z4688 u62 62) u126 126),Z478,Z478⟩,⟨Z1321,(R (R Z5501 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z6794 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3328,(R Z7685 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u16 16),(R Z4920 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1487,(R Z5729 u93 93),Z1487,Z1487⟩,⟨(R Z2483 u104 104),Z7004,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1011,(R Z5135 u78 78),Z1011,Z1011⟩,⟨(R u107 Z1828 107),Z6068,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R Z7337 u16 16) u88 88) u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4280 u100 100),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1158 23),(R (R Z5325 u62 62) u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6460 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7525 u92 92) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4756 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1351,(R Z5609 u96 96),Z1351,Z1351⟩,⟨(R u45 Z2300 45),(R Z6843 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨Z821,(R Z4981 u96 96),Z821,Z821⟩,⟨(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126),(R Z5761 u96 96),(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126)⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3653⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,⟨(R Z1091 u87 87),(R (R Z5164 u78 78) u100 100),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z6140,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2819 120),(R Z7366 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z356,(R Z4480 u100 100),Z356,Z356⟩,⟨(R u23 Z1209 23),(R (R Z5373 u96 96) u100 100),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2202,Z6592,Z2202,Z2202⟩,⟨(R (R Z3103 u92 92) u128 128),Z7579,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4794,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R Z5650 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6892,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,Z7815,Z3463,Z3463⟩⟩,⟨⟨Z906,(R (R Z5012 u96 96) u100 100),Z906,Z906⟩,⟨Z1585,(R (R (R Z5800 u62 62) u100 100) u126 126),Z1585,Z1585⟩,⟨(R u113 Z2552 113),(R Z7173 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5018 u96 96),Z922,Z922⟩,⟨(R u23 Z1590 23),(R (R (R Z5816 u62 62) u100 100) u126 126),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2557 113),(R Z7179 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4090,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1097,(R Z5180 u78 78),Z1097,Z1097⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7377 u16 16) u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(R (R Z4506 u62 62) u126 126),Z365,Z365⟩,⟨Z1254,(R Z5379 u96 96),Z1254,Z1254⟩,⟨(R u43 Z2212 43),Z6640,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),(R Z7599 u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z596,(R (R Z4836 u62 62) u126 126),Z596,Z596⟩,⟨(R Z1408 u92 92),(R Z5657 u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z6926 u16 16) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5056 u62 62) u126 126),Z971,Z971⟩,⟨Z1636,Z5867,Z1636,Z1636⟩,⟨Z2628,Z7258,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4152 u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1113,(R Z5248 u96 96),Z1113,Z1113⟩,⟨(R Z1995 u104 104),Z6300,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2962,(R (R Z7428 u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4600 u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1310,(R Z5432 u93 93),Z1310,Z1310⟩,⟨(R u107 Z2235 107),(R Z6768 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3270 64),(R Z7653 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4874 u62 62) u100 100) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1426,(R (R Z5705 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6974 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5094 u78 78),Z999,Z999⟩,⟨Z1774,Z6020,Z1774,Z1774⟩,⟨(R u49 Z2688 49),(R Z7321 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,(R Z4220 u100 100),Z289,Z289⟩,⟨(R Z1145 u88 88),(R Z5276 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R Z6404 u88 88),Z2048,Z2048⟩,⟨(R Z2998 u126 126),Z7459,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z499,(R (R Z4721 u62 62) u126 126),Z499,Z499⟩,⟨Z1326,Z5593,Z1326,Z1326⟩,⟨(R u43 Z2251 43),Z6809,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3359,Z7703,Z3359,Z3359⟩⟩,⟨⟨Z756,Z4930,Z756,Z756⟩,⟨Z1519,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2491 49),(R Z7016 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨(R u120 Z2764 120),(R Z7344 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z335,(R (R Z4308 u62 62) u126 126),Z335,Z335⟩,⟨(R u23 Z1163 23),(R Z5353 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3063 64),Z7534,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4765 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1356 u92 92),(R Z5619 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2308 45),Z6852,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3434,Z7774,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4988,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1574 23),(R Z5771 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2525 49),(R (R Z7112 u88 88) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z5024 u100 100),Z927,Z927⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z5835 u62 62) u126 126),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2579 49),Z7193,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1101,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1965,Z6220,Z1965,Z1965⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z7399 u88 88),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4560 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1278,Z5390,Z1278,Z1278⟩,⟨(R u43 Z2218 43),Z6696,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3216 64),Z7603,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z613,Z4844,Z613,Z613⟩,⟨Z1412,(R Z5662 u93 93),Z1412,Z1412⟩,⟨Z2329,Z6937,Z2329,Z2329⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u87 87),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1646 u16 16),Z5960,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2653 u56 56),(R Z7294 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z258,(R Z4166 u78 78),Z258,Z258⟩,⟨Z1127,(R (R Z5258 u93 93) u96 96),Z1127,Z1127⟩,⟨Z2012,Z6329,Z2012,Z2012⟩,⟨(R Z2972 u62 62),(R Z7434 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨Z1314,(R Z5461 u93 93),Z1314,Z1314⟩,⟨(R u107 Z2239 107),(R (R Z6773 u16 16) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,(R Z7657 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4896 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1431,(R (R Z5711 u93 93) u96 96),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6980 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,(R (R Z5116 u78 78) u93 93),Z1003,Z1003⟩,⟨(R Z1781 u100 100),(R Z6040 u16 16),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2714 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4236,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1151 23),Z5291,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2054,Z6424,Z2054,Z2054⟩,⟨(R u43 Z3018 43),(R Z7503 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z506 u78 78),Z4726,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1338,(R (R Z5599 u93 93) u100 100),Z1338,Z1338⟩,⟨(R u107 Z2272 107),(R (R Z6823 u88 88) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3392,(R Z7736 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z773,(R Z4943 u100 100),Z773,Z773⟩,⟨Z1524,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1524,Z1524⟩,⟨(R u113 Z2506 113),(R Z7055 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5150 u78 78) u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1862,(R Z6108 u16 16),Z1862,Z1862⟩,⟨(R Z2785 u126 126),(R (R Z7355 u16 16) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z348,(R (R Z4362 u62 62) u126 126),Z348,Z348⟩,⟨(R u23 Z1168 23),(R (R Z5361 u62 62) u126 126),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2177,(R Z6536 u92 92),Z2177,Z2177⟩,⟨Z3076,(R (R Z7568 u88 88) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4782 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z5631,Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z6863 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R Z7782 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4997,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1578,Z1578⟩,⟨(R u49 Z2529 49),(R (R Z7131 u92 92) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5035,Z932,Z932⟩,⟨(R (R Z1623 u87 87) u96 96),Z5846,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2603 113),(R Z7230 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4122 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,Z5201,Z1105,Z1105⟩,⟨Z1986,(R (R Z6248 u16 16) u88 88),Z1986,Z1986⟩,⟨(R u113 Z2924 113),(R Z7411 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4572 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1301 u93 93),Z5400,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2224 43),(R Z6725 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3250,(R Z7634 u88 88),Z3250,Z3250⟩⟩,⟨⟨(R Z617 u92 92),(R Z4856 u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1418,(R Z5669 u96 96),Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6950,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R Z5080 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,(R Z7298 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z267,(R (R (R Z4183 u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1131,(R Z5267 u93 93),Z1131,Z1131⟩,⟨Z2021,(R Z6356 u88 88),Z2021,Z2021⟩,⟨Z2986,(R (R Z7447 u92 92) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z472,(R (R Z4668 u62 62) u126 126),Z472,Z472⟩,⟨Z1318,(R (R Z5486 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u43 Z2243 43),Z6784,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3325,(R Z7663 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R Z4915 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,(R (R Z5722 u93 93) u100 100),Z1467,Z1467⟩,⟨(R Z2457 u16 16),Z7001,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,(R (R Z5127 u78 78) u93 93),Z1007,Z1007⟩,⟨(R u43 Z1793 43),(R Z6056 u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2725 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4252,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),(R (R Z5305 u62 62) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2062,(R Z6452 u88 88),Z2062,Z2062⟩,⟨(R u107 Z3035 107),Z7513,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4741 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,(R (R (R Z5606 u62 62) u93 93) u126 126),Z1342,Z1342⟩,⟨(R Z2294 u100 100),(R Z6840 u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3397,(R Z7741 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z808,Z4951,Z808,Z808⟩,⟨Z1533,(R (R Z5756 u96 96) u100 100),Z1533,Z1533⟩,⟨(R u113 Z2512 113),(R Z7070 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨Z167,(R Z4052 u78 78),Z167,Z167⟩,⟨Z1067,(R (R Z5156 u78 78) u96 96),Z1067,Z1067⟩,⟨Z1913,(R Z6124 u88 88),Z1913,Z1913⟩,⟨(R u120 Z2815 120),(R Z7363 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4464 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1204 23),(R Z5368 u93 93),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2198,Z6572,Z2198,Z2198⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7573 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z565,(R Z4789 u96 96),Z565,Z565⟩,⟨Z1382,(R (R Z5641 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z6872 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R Z7797 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z883,(R (R Z5002 u93 93) u96 96),Z883,Z883⟩,⟨Z1582,(R Z5787 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2549 113),Z7140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z941 23),Z5046,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u64 Z1629 64),Z5856,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2614 113),(R Z7248 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4142 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1109,(R (R Z5220 u62 62) u126 126),Z1109,Z1109⟩,⟨(R Z1990 u104 104),(R (R Z6269 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2942,Z7418,Z2942,Z2942⟩⟩,⟨⟨Z390,(R (R (R Z4583 u62 62) u96 96) u126 126),Z390,Z390⟩,⟨(R Z1306 u93 93),(R (R Z5410 u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2228 107),(R Z6742 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3260 u128 128),(R (R (R Z7646 u88 88) u92 92) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4860 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1422,(R (R Z5691 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u109 Z2357 109),Z6963,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,(R Z5085 u78 78),Z995,Z995⟩,⟨Z1749,(R Z6006 u104 104),Z1749,Z1749⟩,⟨(R u120 Z2672 120),(R (R Z7310 u16 16) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z272,Z4208,Z272,Z272⟩,⟨Z1141,(R Z5271 u96 96),Z1141,Z1141⟩,⟨(R Z2043 u104 104),Z6372,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2993 u126 126),Z7454,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z483,(R (R Z4701 u62 62) u126 126),Z483,Z483⟩,⟨Z1322,(R (R Z5506 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u43 Z2247 43),(R Z6796 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3337,(R Z7688 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z750,Z4924,Z750,Z750⟩,⟨Z1488,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1488,Z1488⟩,⟨(R Z2484 u128 128),Z7005,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨(R Z1833 u100 100),Z6070,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R Z2757 u56 56),(R (R Z7338 u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4284,Z328,Z328⟩,⟨(R u23 Z1159 23),Z5347,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6464 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3044 107),(R Z7526 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4757 u78 78) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1352,(R Z5611 u96 96),Z1352,Z1352⟩,⟨(R u45 Z2301 45),Z6848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3418,(R Z7770 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z4982 u100 100),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126),(R Z5763 u96 96),(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126)⟩,⟨(R u113 Z2521 113),(R Z7097 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3654⟩⟩,⟨⟨⟨Z179,(R Z4082 u96 96),Z179,Z179⟩,⟨(R Z1093 u93 93),(R (R (R Z5170 u62 62) u78 78) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1939,(R Z6148 u104 104),Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R Z7367 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z357,Z4484,Z357,Z357⟩,⟨Z1213,(R Z5374 u96 96),Z1213,Z1213⟩,⟨Z2203,(R Z6608 u104 104),Z2203,Z2203⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7588 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4797 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(R (R Z5652 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2321 109),(R Z6895 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3464⟩,⟨⟨Z907,(R Z5013 u96 96),Z907,Z907⟩,⟨(R u23 Z1586 23),(R (R (R Z5805 u62 62) u100 100) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2553 113),(R Z7175 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R (R (R Z5019 u62 62) u96 96) u126 126),Z923,Z923⟩,⟨Z1591,(R (R Z5821 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u113 Z2558 113),(R Z7186 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u100 100),Z4092,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1098,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1098,Z1098⟩,⟨Z1959,Z6184,Z1959,Z1959⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z7383 u16 16) u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z366,(R (R Z4508 u62 62) u126 126),Z366,Z366⟩,⟨Z1255,(R (R (R Z5380 u62 62) u96 96) u126 126),Z1255,Z1255⟩,⟨(R u43 Z2213 43),Z6676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),Z7600,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z602,Z4837,Z602,Z602⟩,⟨(R Z1409 u92 92),(R Z5658 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6928 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z982,(R Z5061 u78 78),Z982,Z982⟩,⟨(R u64 Z1638 64),(R (R Z5868 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2648,Z7263,Z2648,Z2648⟩⟩,⟨⟨Z244,(R (R Z4154 u78 78) u100 100),Z244,Z244⟩,⟨Z1114,Z5255,Z1114,Z1114⟩,⟨Z1996,(R Z6304 u88 88),Z1996,Z1996⟩,⟨(R Z2968 u62 62),(R Z7429 u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4614 u62 62) u100 100) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5433 u96 96),Z1311,Z1311⟩,⟨(R u107 Z2236 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3271 64),(R (R Z7654 u88 88) u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z688,(R (R Z4881 u62 62) u126 126),Z688,Z688⟩,⟨Z1427,(R (R Z5707 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6976 u88 88) u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,(R Z5095 u78 78),Z1000,Z1000⟩,⟨(R Z1778 u100 100),Z6032,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u49 Z2693 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4222,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R (R (R Z5283 u62 62) u100 100) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,(R Z6412 u92 92),Z2050,Z2050⟩,⟨(R u43 Z3005 43),Z7464,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z500,(R (R Z4722 u62 62) u126 126),Z500,Z500⟩,⟨Z1327,Z5595,Z1327,Z1327⟩,⟨(R u43 Z2252 43),(R Z6812 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3372,(R Z7733 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4935 u62 62) u126 126),Z758,Z758⟩,⟨Z1520,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1520,Z1520⟩,⟨(R u49 Z2496 49),Z7032,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩⟩,⟨⟨⟨Z158,(R Z3978 u78 78),Z158,Z158⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5147 u78 78) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1858,Z6088,Z1858,Z1858⟩,⟨(R u120 Z2772 120),(R Z7351 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z341,(R Z4328 u93 93),Z341,Z341⟩,⟨(R u23 Z1164 23),(R Z5354 u100 100),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2155,(R Z6480 u88 88),Z2155,Z2155⟩,⟨(R u64 Z3065 64),Z7535,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1357 u92 92),(R (R (R Z5623 u62 62) u100 100) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2309 45),Z6856,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3436,(R Z7776 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4989 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1575,Z1575⟩,⟨(R u49 Z2526 49),(R Z7113 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R (R (R Z5027 u62 62) u100 100) u126 126),Z928,Z928⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5837 u62 62) u126 126),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2587 49),Z7200,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4104,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1102,Z1102⟩,⟨Z1967,(R Z6236 u16 16),Z1967,Z1967⟩,⟨Z2893,Z7402,Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),(R Z4566 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R Z5395 u62 62) u126 126),Z1279,Z1279⟩,⟨(R u43 Z2219 43),Z6713,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u64 Z3220 64),Z7608,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4847 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1414,(R (R Z5663 u96 96) u100 100),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6941,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z988 u87 87),(R Z5076 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5972,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2654 u56 56),(R (R Z7295 u16 16) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z261,(R Z4168 u78 78),Z261,Z261⟩,⟨Z1128,(R Z5262 u93 93),Z1128,Z1128⟩,⟨Z2017,Z6332,Z2017,Z2017⟩,⟨Z2975,Z7435,Z2975,Z2975⟩⟩,⟨⟨Z459,(R (R Z4642 u62 62) u126 126),Z459,Z459⟩,⟨Z1315,(R (R (R Z5462 u62 62) u93 93) u126 126),Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R Z6777 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,(R Z7658 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4901 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1432,(R (R Z5714 u93 93) u96 96),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6992 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R (R Z5117 u78 78) u96 96),Z1004,Z1004⟩,⟨Z1782,Z6044,Z1782,Z1782⟩,⟨(R u113 Z2718 113),(R Z7327 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4246 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z5296 u62 62) u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2056,(R Z6428 u104 104),Z2056,Z2056⟩,⟨(R u107 Z3028 107),(R Z7504 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4728,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R Z5600 u93 93),Z1339,Z1339⟩,⟨(R u107 Z2274 107),(R Z6824 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3393,(R Z7737 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z774,Z4947,Z774,Z774⟩,⟨Z1525,(R (R Z5753 u96 96) u100 100),Z1525,Z1525⟩,⟨(R u113 Z2507 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩⟩,⟨⟨⟨Z164,(R (R Z4042 u62 62) u126 126),Z164,Z164⟩,⟨Z1042,(R (R Z5151 u78 78) u96 96),Z1042,Z1042⟩,⟨Z1863,Z6112,Z1863,Z1863⟩,⟨Z2787,(R (R Z7357 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4364 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1169 23),(R (R Z5363 u93 93) u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2178,(R Z6540 u92 92),Z2178,Z2178⟩,⟨Z3080,(R Z7569 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z557 107),Z4783,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,Z5632,Z1361,Z1361⟩,⟨(R u109 Z2313 109),(R Z6869 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,(R Z7783 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4999,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R Z5780 u96 96),Z1579,Z1579⟩,⟨(R u49 Z2530 49),Z7137,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z5036,Z933,Z933⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5850 u62 62) u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2604 113),(R Z7238 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1106,Z5203,Z1106,Z1106⟩,⟨Z1987,(R (R Z6256 u16 16) u92 92),Z1987,Z1987⟩,⟨(R u113 Z2928 113),Z7414,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4580 u96 96),Z380,Z380⟩,⟨(R Z1302 u93 93),(R (R Z5401 u62 62) u126 126),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2225 43),(R Z6732 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3252,(R (R Z7643 u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4857 u62 62) u93 93) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1419,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R Z6959 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R Z5081 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5992 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2665 120),(R Z7302 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z269,(R (R (R Z4184 u62 62) u78 78) u126 126),Z269,Z269⟩,⟨Z1138,(R (R Z5268 u96 96) u100 100),Z1138,Z1138⟩,⟨Z2022,(R Z6364 u92 92),Z2022,Z2022⟩,⟨Z2987,(R Z7448 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z475,Z4684,Z475,Z475⟩,⟨Z1319,(R (R Z5492 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u43 Z2244 43),(R Z6787 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3326,(R Z7665 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z747 u16 16),(R Z4918 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1471,(R (R (R (R Z5723 u62 62) u93 93) u100 100) u126 126),Z1471,Z1471⟩,⟨Z2474,Z7002,Z2474,Z2474⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z5128 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1807,Z6060,Z1807,Z1807⟩,⟨(R u113 Z2726 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4262,Z309,Z309⟩,⟨(R u23 Z1156 23),(R (R Z5310 u62 62) u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2064,(R (R Z6456 u88 88) u92 92),Z2064,Z2064⟩,⟨(R u107 Z3037 107),(R Z7522 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,(R (R Z4749 u62 62) u126 126),Z512,Z512⟩,⟨Z1343,(R Z5607 u93 93),Z1343,Z1343⟩,⟨(R u45 Z2298 45),(R Z6841 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3399,(R Z7746 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z810,(R (R Z4964 u62 62) u126 126),Z810,Z810⟩,⟨Z1540,(R (R Z5758 u96 96) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2515 113),Z7073,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5162 u78 78) u100 100),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1918 109),(R Z6132 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2816 120),(R (R Z7364 u16 16) u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z353,(R Z4470 u93 93),Z353,Z353⟩,⟨(R u23 Z1206 23),(R (R (R Z5371 u62 62) u93 93) u126 126),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2200,Z6584,Z2200,Z2200⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7574 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z579,Z4791,Z579,Z579⟩,⟨Z1383,(R (R Z5645 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z6885 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z7798,Z3460,Z3460⟩⟩,⟨⟨Z904,(R (R (R Z5010 u62 62) u93 93) u126 126),Z904,Z904⟩,⟨(R u23 Z1583 23),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2550 113),Z7142,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z953 23),(R (R Z5049 u62 62) u126 126),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1630,(R (R Z5860 u62 62) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2616 113),(R Z7249 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4144 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1110,(R (R Z5245 u62 62) u126 126),Z1110,Z1110⟩,⟨(R Z1991 u104 104),(R Z6276 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2946,Z7419,Z2946,Z2946⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4584 u62 62) u96 96) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,Z5411,Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R Z6758 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3261 u128 128),(R (R Z7647 u88 88) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4861 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1423,(R (R Z5696 u62 62) u126 126),Z1423,Z1423⟩,⟨(R u109 Z2360 109),Z6967,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,(R (R (R Z5086 u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1754,(R Z6008 u104 104),Z1754,Z1754⟩,⟨(R Z2678 u100 100),(R Z7311 u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z273,(R Z4214 u96 96),Z273,Z273⟩,⟨(R Z1142 u88 88),(R Z5272 u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2044 u104 104),Z6384,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2994 u126 126),(R Z7455 u104 104),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z488,(R (R Z4702 u62 62) u126 126),Z488,Z488⟩,⟨Z1323,(R (R Z5508 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2248 43),Z6797,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3339,(R Z7695 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z752,(R Z4927 u96 96),Z752,Z752⟩,⟨Z1489,(R Z5731 u93 93),Z1489,Z1489⟩,⟨(R (R Z2485 u104 104) u128 128),Z7007,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R Z5137 u78 78),Z1019,Z1019⟩,⟨Z1849,Z6072,Z1849,Z1849⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7339 u16 16) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z330,Z4290,Z330,Z330⟩,⟨(R u23 Z1160 23),(R (R Z5350 u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6466 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),Z7531,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4758 u78 78) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1353,(R Z5612 u96 96),Z1353,Z1353⟩,⟨(R u45 Z2304 45),Z6849,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3420,Z7771,Z3420,Z3420⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4983,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5765 u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2522,Z7098,Z2522,Z2522⟩,Z3656⟩⟩,⟨⟨⟨Z181,(R Z4084 u96 96),Z181,Z181⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5171 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1943,Z6152,Z1943,Z1943⟩,⟨(R Z2839 u87 87),(R Z7368 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,Z4490,Z359,Z359⟩,⟨Z1215,(R Z5375 u96 96),Z1215,Z1215⟩,⟨Z2204,Z6616,Z2204,Z2204⟩,⟨Z3105,(R Z7593 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4811 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,(R (R Z5653 u93 93) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z6919 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨Z908,(R Z5014 u96 96),Z908,Z908⟩,⟨(R u23 Z1587 23),(R (R (R Z5809 u62 62) u100 100) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2554 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5020 u96 96),Z924,Z924⟩,⟨(R u23 Z1592 23),(R (R Z5826 u62 62) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2575,Z7191,Z2575,Z2575⟩⟩,⟨⟨(R Z192 u100 100),Z4094,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1099,(R Z5182 u78 78),Z1099,Z1099⟩,⟨Z1962,(R Z6188 u88 88),Z1962,Z1962⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R Z7386 u16 16) u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z369,(R (R (R Z4546 u62 62) u93 93) u126 126),Z369,Z369⟩,⟨Z1266,(R Z5383 u100 100),Z1266,Z1266⟩,⟨(R u43 Z2214 43),Z6680,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7601,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z609,(R Z4839 u96 96),Z609,Z609⟩,⟨(R Z1410 u92 92),(R Z5660 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),Z6933,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u87 87),(R (R Z5064 u78 78) u100 100),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1640 64),(R (R Z5872 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2650 u56 56),Z7270,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4156 u78 78) u100 100),Z247,Z247⟩,⟨Z1115,(R (R Z5256 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2000,(R Z6312 u92 92),Z2000,Z2000⟩,⟨Z2970,(R Z7430 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4616 u62 62) u100 100) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1312,(R (R Z5441 u62 62) u126 126),Z1312,Z1312⟩,⟨(R u107 Z2237 107),(R Z6770 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3274 64),(R Z7655 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4887 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1429,(R (R (R Z5708 u93 93) u96 96) u100 100),Z1429,Z1429⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6977 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨(R Z1779 u100 100),Z6036,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u49 Z2700 49),(R Z7323 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4224,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1149 23),(R Z5284 u100 100),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,Z6416,Z2051,Z2051⟩,⟨(R u43 Z3009 43),Z7492,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z501,(R (R Z4723 u62 62) u126 126),Z501,Z501⟩,⟨Z1330,(R (R Z5596 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u107 Z2269 107),(R (R Z6819 u88 88) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,(R Z7734 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z764,Z4940,Z764,Z764⟩,⟨Z1521,(R (R (R Z5750 u62 62) u93 93) u126 126),Z1521,Z1521⟩,⟨(R u49 Z2499 49),(R Z7037 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3620⟩⟩,⟨⟨⟨Z159,(R Z3980 u78 78),Z159,Z159⟩,⟨(R Z1038 u88 88),(R (R (R Z5148 u78 78) u96 96) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,Z6092,Z1859,Z1859⟩,⟨(R u120 Z2773 120),(R (R Z7353 u16 16) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z344,Z4346,Z344,Z344⟩,⟨(R u23 Z1166 23),Z5358,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2175,(R Z6484 u88 88),Z2175,Z2175⟩,⟨Z3067,Z7536,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z551 107),(R Z4767 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1358,(R Z5624 u100 100),Z1358,Z1358⟩,⟨(R u45 Z2310 45),(R Z6857 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4992 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,(R Z5774 u96 96),Z1576,Z1576⟩,⟨(R u49 Z2527 49),Z7119,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R Z5028 u100 100),Z930,Z930⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5841 u62 62) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2591 49),Z7206,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4114 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1103,(R Z5197 u93 93),Z1103,Z1103⟩,⟨Z1975,(R Z6240 u16 16),Z1975,Z1975⟩,⟨(R u49 Z2902 49),(R Z7405 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4568 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,Z5397,Z1284,Z1284⟩,⟨(R u43 Z2222 43),(R Z6719 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3237,Z7610,Z3237,Z3237⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4849 u93 93) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R Z5664 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6942,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R Z5078 u78 78) u96 96),Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5976,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 Z2659 120),(R Z7296 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z262,(R (R (R Z4181 u62 62) u78 78) u126 126),Z262,Z262⟩,⟨Z1129,(R Z5265 u93 93),Z1129,Z1129⟩,⟨Z2018,Z6340,Z2018,Z2018⟩,⟨Z2976,Z7442,Z2976,Z2976⟩⟩,⟨⟨Z466,(R (R Z4644 u62 62) u126 126),Z466,Z466⟩,⟨Z1316,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R Z7660 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4903 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1433,(R (R (R (R Z5715 u62 62) u93 93) u96 96) u126 126),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6995 u92 92) u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z5124 u78 78),Z1005,Z1005⟩,⟨Z1784,Z6048,Z1784,Z1784⟩,⟨(R u113 Z2719 113),(R Z7328 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4248 u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1153 23),Z5297,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2058,Z6440,Z2058,Z2058⟩,⟨(R u107 Z3031 107),(R (R Z7506 u88 88) u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4730 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R Z5601 u93 93),Z1340,Z1340⟩,⟨(R u107 Z2275 107),(R Z6833 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3394,(R Z7738 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z775,Z4949,Z775,Z775⟩,⟨Z1527,(R (R Z5754 u96 96) u100 100),Z1527,Z1527⟩,⟨(R u113 Z2508 113),(R Z7059 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩⟩,⟨⟨⟨Z165,(R (R Z4044 u62 62) u126 126),Z165,Z165⟩,⟨(R u23 Z1044 23),(R (R Z5152 u78 78) u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,Z6116,Z1890,Z1890⟩,⟨Z2801,(R (R Z7360 u16 16) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z350 u87 87),Z4460,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1174 23),(R Z5365 u93 93),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2193,(R Z6552 u92 92),Z2193,Z2193⟩,⟨Z3092,(R Z7570 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z558 107),Z4787,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,Z5633,Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R Z6870 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,Z7789,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5000 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1580 23),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2531 49),Z7138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z5040 u62 62) u126 126),Z934,Z934⟩,⟨Z1626,(R (R Z5852 u62 62) u126 126),Z1626,Z1626⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R (R Z5206 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1988,(R Z6258 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2934 113),Z7415,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z381,(R (R (R Z4581 u62 62) u96 96) u126 126),Z381,Z381⟩,⟨Z1304,(R (R Z5406 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R Z6736 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,(R (R Z7644 u88 88) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u45 Z625 45),(R Z4858 u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1420,(R (R (R Z5678 u62 62) u100 100) u126 126),Z1420,Z1420⟩,⟨(R u45 Z2338 45),(R Z6961 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z5082 u78 78),Z993,Z993⟩,⟨Z1731,Z5996,Z1731,Z1731⟩,⟨(R u120 Z2667 120),(R Z7305 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z270,Z4190,Z270,Z270⟩,⟨Z1139,(R Z5269 u96 96),Z1139,Z1139⟩,⟨Z2038,Z6366,Z2038,Z2038⟩,⟨Z2988,(R Z7451 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z477,(R (R Z4686 u62 62) u126 126),Z477,Z477⟩,⟨Z1320,(R (R Z5497 u62 62) u126 126),Z1320,Z1320⟩,⟨(R u43 Z2245 43),Z6788,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3327,(R (R Z7667 u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4919 u62 62) u78 78) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,(R (R Z5724 u93 93) u100 100),Z1477,Z1477⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7003 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1009,(R Z5132 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R Z6064 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2734,(R (R Z7335 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z310 23),(R Z4270 u93 93),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1157 23),(R (R Z5312 u62 62) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2067,(R Z6458 u88 88),Z2067,Z2067⟩,⟨(R u107 Z3041 107),(R Z7523 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4750,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1350,(R (R Z5608 u96 96) u100 100),Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R (R Z6842 u92 92) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3412,(R (R Z7748 u92 92) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z812,Z4979,Z812,Z812⟩,⟨(R (R (R Z1567 u93 93) u96 96) u126 126),(R (R (R (R Z5759 u62 62) u96 96) u100 100) u126 126),(R (R (R Z1567 u93 93) u96 96) u126 126),(R (R (R Z1567 u93 93) u96 96) u126 126)⟩,⟨(R u113 Z2516 113),(R Z7085 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3652⟩⟩,⟨⟨⟨Z173,Z4058,Z173,Z173⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R (R Z5163 u62 62) u78 78) u100 100) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),Z6136,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2818 120),(R Z7365 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z354,(R Z4472 u93 93),Z354,Z354⟩,⟨(R u23 Z1207 23),(R Z5372 u93 93),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2201,Z6588,Z2201,Z2201⟩,⟨(R Z3102 u92 92),(R Z7576 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z586 u16 16),Z4792,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1384,Z5646,Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R Z6889 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R Z7803 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z905,(R Z5011 u93 93),Z905,Z905⟩,⟨Z1584,(R (R (R Z5794 u62 62) u100 100) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2551 113),(R Z7146 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R Z5054 u62 62) u126 126),Z960,Z960⟩,⟨(R u64 Z1632 64),(R (R Z5862 u62 62) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2617 113),(R Z7255 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4146 u78 78) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,Z5246,Z1111,Z1111⟩,⟨(R Z1992 u104 104),(R Z6284 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2956,(R Z7425 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4588 u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1308,(R (R Z5415 u62 62) u126 126),Z1308,Z1308⟩,⟨(R u107 Z2230 107),(R Z6766 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3262 u128 128),(R (R Z7650 u88 88) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4865 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,(R (R Z5700 u62 62) u126 126),Z1424,Z1424⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6972 u88 88) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z5087 u78 78),Z997,Z997⟩,⟨Z1755,Z6012,Z1755,Z1755⟩,⟨Z2681,(R Z7312 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z276,(R Z4216 u96 96),Z276,Z276⟩,⟨(R Z1143 u88 88),(R Z5274 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2046 u104 104),Z6388,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2995 u126 126),Z7456,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z489,(R (R Z4703 u62 62) u126 126),Z489,Z489⟩,⟨Z1324,(R Z5588 u96 96),Z1324,Z1324⟩,⟨(R u43 Z2249 43),(R Z6800 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7697,Z3353,Z3353⟩⟩,⟨⟨Z753,(R Z4928 u100 100),Z753,Z753⟩,⟨Z1490,(R Z5735 u93 93),Z1490,Z1490⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7010 u104 104),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R (R (R Z5138 u78 78) u93 93) u96 96),Z1025,Z1025⟩,⟨Z1850,Z6076,Z1850,Z1850⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7341 u16 16) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z331,Z4296,Z331,Z331⟩,⟨(R u23 Z1161 23),Z5351,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6468 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3047,Z7532,Z3047,Z3047⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4759 u78 78) u100 100),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1354 u92 92),(R Z5614 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6850 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z7772,Z3432,Z3432⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4984,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1572,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2523 49),(R (R Z7108 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3670⟩⟩,⟨⟨⟨Z184,(R Z4086 u100 100),Z184,Z184⟩,⟨Z1095,(R Z5175 u78 78),Z1095,Z1095⟩,⟨Z1947,Z6156,Z1947,Z1947⟩,⟨(R u120 Z2867 120),(R Z7372 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,Z4492,Z360,Z360⟩,⟨Z1218,(R Z5376 u96 96),Z1218,Z1218⟩,⟨Z2205,Z6620,Z2205,Z2205⟩,⟨(R u45 Z3119 45),Z7597,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4828 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1404,(R (R Z5654 u93 93) u100 100),Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩,⟨⟨Z920,(R Z5015 u96 96),Z920,Z920⟩,⟨Z1588,(R (R (R Z5814 u62 62) u100 100) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R Z7177 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28411 ok28411)
