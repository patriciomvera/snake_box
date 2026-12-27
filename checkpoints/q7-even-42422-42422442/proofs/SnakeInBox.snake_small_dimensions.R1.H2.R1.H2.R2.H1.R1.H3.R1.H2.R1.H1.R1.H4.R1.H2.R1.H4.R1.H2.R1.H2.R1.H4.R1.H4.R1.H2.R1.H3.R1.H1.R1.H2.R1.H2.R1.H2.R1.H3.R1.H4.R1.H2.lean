import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s27128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080976073842098252) (lf 57349) (lf 57349)) (node (lf 33538393350157) (lf 1062965521677123622) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 8781496937186935144468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949)) (node (node (lf 109962438189188) (lf 1080977171541786702) (lf 109962438189188) (lf 109962438189188)) (node (lf 837769598262853778) (lf 6567680476157833232392) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 7231916403891613597738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577896691)) (node (node (lf 10671546515) (lf 17047142526) (lf 10671546515) (lf 10671546515)) (node (lf 8389107757) (lf 8707502790911056789516) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 8560172059089269456956) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 95119098552453) (lf 131955220676686) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 7674584203072756809742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443613413) (lf 3490133))) (node (node (node (lf 1597579) (lf 11275583518) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1004417077924724784) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 7231916400593078714404) (lf 113813078204559) (lf 113813078204559)) (lf 110620845065368920025317422)) (node (node (lf 5167489035) (lf 139649520484396) (lf 5167489035) (lf 5167489035)) (node (lf 499733) (lf 8781388844198808289288) (lf 499733) (lf 499733)) (node (lf 581655) (lf 7674701312056231444522) (lf 581655) (lf 581655)) (lf 16577880247)) (node (node (lf 1269899) (lf 9371954898024021098554) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 8781388846397831544844) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 8707908145663846449220) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 819747502366670982) (lf 950356287525617672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668906181) (lf 7231916388498450808846) (lf 128107668906181) (lf 128107668906181)) (lf 16040911047) (lf 3178861))) (node (node (node (lf 13221568645) (lf 1144019869072605214) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060971) (lf 1044951124644003900) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 8781496945983028166692) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 113810124955783) (lf 927853678659469358) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974220161190) (lf 9002803816279254106120) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 7674692308155511570480) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675347548)) (node (node (lf 1810621) (lf 1080977173152399438) (lf 1810621) (lf 1810621)) (node (lf 1614019) (lf 6567833600744187363340) (lf 1614019) (lf 1614019)) (lf 876645) (lf 3326247)) (node (node (lf 8560081976655523119240) (lf 950362884863918092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 8781587005880947834894) (lf 13758980235) (lf 13758980235)) (lf 1080992019110461640) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1376302) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 1099008066416705644) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579145) (lf 6936768496512700645414) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 1225023080049508360) (lf 12483739706) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015911276699) (lf 8560226073697495678984) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827037) (lf 8707908134668730171440) (lf 1827037) (lf 1827037)) (lf 140204578889919)) (node (node (lf 105014032031887) (lf 116561655005256) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 8781496932788888633356) (lf 125908377247941) (lf 125908377247941)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 8633913990596238000266) (lf 950356288330924052) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 8707628896098669903892) (lf 130306155323595) (lf 130306155323595)) (lf 16040943787) (lf 1080971124496269356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13826023502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 950357389318963242) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898083468) (lf 9002947938064399990804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994218402152652)) (node (node (lf 2885804043) (lf 17047027838) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 8559928836122088685576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 8781442906086034505770) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 12282159239) (lf 12886425658) (lf 12282159239) (lf 12282159239)) (node (lf 12685107373) (lf 6567707499954620760076) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 8707800054874742849596) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 131955623329876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 6494001589552452780046) (lf 57729259970569) (lf 57729259970569)) (lf 16443547813) (lf 3375457))) (node (node (node (lf 1089541) (lf 10603577374) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 1062972119417978928) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 8781442902787499622436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192090831)) (node (node (lf 13758472331) (lf 105565598990382) (lf 13758472331) (lf 13758472331)) (node (lf 958485) (lf 6494019600652427411464) (lf 958485) (lf 958485)) (node (lf 1777863) (lf 8707746001783609655338) (lf 1777863) (lf 1777863)) (lf 1144050111280365750)) (node (node (lf 12550660251) (lf 927851487286640712) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 7674593209172499939340) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 8781713156148537688168) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 97318121824421) (lf 950373879711924232) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311039013001) (lf 8781442890692871716878) (lf 119311039013001) (lf 119311039013001)) (lf 9076870068535266164902) (lf 3342701))) (node (node (node (lf 11074183301) (lf 113260301500446) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994319) (lf 1071972722408276028) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965261) (lf 7674728330355460833316) (lf 7583965261) (lf 7583965261)) (lf 62129856913489)) (node (node (lf 113260302033034) (lf 1008919572671741998) (lf 113260302033034) (lf 113260302033034)) (node (lf 9076653868811560468630) (lf 7231970428395444469768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729161) (lf 9002857881465015205936) (lf 729161) (lf 729161)) (lf 14020088509751603462204)) (node (node (lf 990895282450497676) (lf 14228652116) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 46734412161093) (lf 7674638245168773726220) (lf 46734412161093) (lf 46734412161093)) (lf 1925349) (lf 3309867)) (node (node (lf 1400875) (lf 1062965519932293132) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 6272631656766815633428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080992019110232232) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 113262583939150) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132503030833321) (lf 6493884492663606050824) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 7010609516003201613862) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16175194289)) (node (node (lf 10134659219) (lf 139650863120510) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 8707908112678497615880) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 7010609522600271380530) (lf 1810587) (lf 1810587)) (lf 17114734817)) (node (node (lf 1843393) (lf 139651399532616) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 7674728317161321299980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3227973)) (node (node (lf 33538393350187) (lf 1062965520469164052) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871693) (lf 7010555462912068419604) (lf 130305886871693) (lf 130305886871693)) (lf 1941613) (lf 1597622)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1044951123436044330) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 6567806592340562624548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080994217999302828)) (node (node (lf 13624254603) (lf 12886310956) (lf 13624254603) (lf 13624254603)) (node (lf 958515) (lf 9002677715489687502856) (lf 958515) (lf 958515)) (node (lf 9003002017000365523092) (lf 9002812842170206535722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549)) (node (node (lf 729109) (lf 900822188377571386) (lf 729109) (lf 729109)) (node (lf 34638576082975) (lf 9002677717688710758412) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843421) (lf 8781695117560772362300) (lf 1843421) (lf 1843421)) (lf 3326221)) (node (node (lf 1324083581831888902) (lf 131956428636256) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912455614661) (lf 8707610878401625505806) (lf 114912455614661) (lf 114912455614661)) (lf 7449944167) (lf 3490145))) (node (node (node (lf 2483134469) (lf 864793393640194078) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 1099000916437008432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 8707664933691781955620) (lf 1712209) (lf 1712209)) (lf 140203773485263)) (node (node (lf 918828891447050372) (lf 113262583201838) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852040213) (lf 8560054936911655288840) (lf 7852040213) (lf 7852040213)) (node (lf 2023635) (lf 8781713122063677227050) (lf 2023635) (lf 2023635)) (lf 8523833403)) (node (node (lf 1269901) (lf 927853686309896268) (lf 1269901) (lf 1269901)) (node (lf 12953575601) (lf 6936741460621285212172) (lf 12953575601) (lf 12953575601)) (lf 1585320401457315920) (lf 3195173)) (node (node (lf 128104984289447) (lf 950340894631034892) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 8560136005003482988558) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1621353597059760200) (lf 3408241))) (node (node (node (lf 1105927) (lf 9371954882630858309662) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 950373883738456132) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096337) (lf 8781587017975575740452) (lf 7584096337) (lf 7584096337)) (lf 62129722695729)) (node (node (lf 5435940877) (lf 15033172014) (lf 5435940877) (lf 5435940877)) (node (lf 33539064487979) (lf 8781496930589865377800) (lf 33539064487979) (lf 33539064487979)) (node (lf 123159866671304) (lf 7674728336952530599984) (lf 123159866671304) (lf 123159866671304)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399822) (lf 123158188228704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 9002803818478277361676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925351) (lf 3211569)) (node (node (lf 90068884478223274941366282) (lf 950352989393338382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 7674584206371291693076) (lf 44535388872717) (lf 44535388872717)) (lf 7315742763) (lf 3506559))) (node (node (node (lf 73733) (lf 1573032) (lf 73733) (lf 73733)) (node (lf 131954281685164) (lf 7674476113383164837896) (lf 131954281685164) (lf 131954281685164)) (node (lf 696403) (lf 8707709970787567370278) (lf 696403) (lf 696403)) (lf 16175177937)) (node (node (lf 1220629) (lf 13691699276) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 9003083039456151584776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 9002857882564526833714) (lf 1728715) (lf 1728715)) (lf 17047617728)) (node (node (lf 352291) (lf 8855446073854818779212) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 8781587004781436207116) (lf 5302198343) (lf 5302198343)) (lf 7315693605) (lf 3490125)) (node (node (lf 24741897609229) (lf 1004399484933111844) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 6936777493816350752788) (lf 130306960662733) (lf 130306960662733)) (lf 62129722466349) (lf 102265521143866)))) (node (node (node (node (lf 1335431) (lf 1597564) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1004406082808283184) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 8707628904894762926116) (lf 114912858300559) (lf 114912858300559)) (lf 62129856700463)) (node (node (lf 11476885643) (lf 8265096202707324796972) (lf 11476885643) (lf 11476885643)) (node (lf 3422855189) (lf 7231862342004387381256) (lf 3422855189) (lf 3422855189)) (node (lf 680007) (lf 8560136020396645777450) (lf 680007) (lf 680007)) (lf 134706416615636)) (node (node (lf 2080595979) (lf 116560715481146) (lf 2080595979) (lf 2080595979)) (node (lf 1432213954964701230) (lf 7010501415318493364236) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 794719) (lf 7674728344649111994430) (lf 794719) (lf 794719)) (lf 3490065)) (node (node (lf 100616656707719) (lf 17046683772) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 8560054940210190172174) (lf 128106595147913) (lf 128106595147913)) (lf 16577798375) (lf 3178857))) (node (node (node (lf 4630814725) (lf 918839887703670814) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 1098994319501459506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 7231970443788607258660) (lf 5436465225) (lf 5436465225)) (lf 1080995317913796814)) (node (node (lf 5301985295) (lf 1572910) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 7674638242969750470664) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 8707664940288851722288) (lf 2023623) (lf 2023623)) (lf 16846315707)) (node (node (lf 1548437) (lf 112163071950924) (lf 1548437) (lf 1548437)) (node (lf 12953559217) (lf 8560054939110678544396) (lf 12953559217) (lf 12953559217)) (lf 15101272273) (lf 3162407)) (node (node (lf 128104447385737) (lf 1004396184787566604) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 7674701296663068655630) (lf 1663051) (lf 1663051)) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 1062977069569114216) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 8781713118765142343716) (lf 123709085573321) (lf 123709085573321)) (lf 13577312604388730732592)) (node (node (lf 3288440841) (lf 1015854) (lf 3288440841) (lf 3288440841)) (node (lf 94905178124558541550665754) (lf 8560145008904202862600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 8560226095687728234544) (lf 1007691) (lf 1007691)) (lf 17114816703)) (node (node (lf 10671579279) (lf 1572988) (lf 10671579279) (lf 10671579279)) (node (lf 112713432342661) (lf 7231970430594467725324) (lf 112713432342661) (lf 112713432342661)) (lf 1925315) (lf 3391803)) (node (node (lf 129205167038635) (lf 950373880114577422) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827885064449117683724) (lf 6494019607249497178132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906726091) (lf 11275624494))) (node (node (node (lf 92368171745412) (lf 13423149128) (lf 92368171745412) (lf 92368171745412)) (node (lf 102816619585683) (lf 6051171642093026263048) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 8781713119864653971494) (lf 1728659) (lf 1728659)) (lf 132506789224625)) (node (node (lf 116558232961156) (lf 14228570196) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 6936615359831718608908) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8707718990081450033212) (lf 1663131) (lf 1663131)) (lf 16107962560)) (node (node (lf 1400995) (lf 116562057658446) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 8781316789903305113614) (lf 13490512007) (lf 13490512007)) (lf 15906709733) (lf 3539279)) (node (node (lf 59926403964941) (lf 1062972118612672548) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 7231970434992514236436) (lf 121509793800333) (lf 121509793800333)) (lf 110016824868412175078228012) (lf 1597632))))) (node (node (node (node (node (lf 90119) (lf 13691805772) (lf 90119) (lf 90119)) (node (lf 59927477755949) (lf 1098994318696153126) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707800064226900869260) (lf 9002857866071852417044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823917)) (node (node (lf 1138699) (lf 14228455508) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 6936615357632695353352) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307415701) (lf 7674638261661448142890) (lf 119311307415701) (lf 119311307415701)) (lf 16846332147)) (node (node (lf 12282159251) (lf 900825491073204282) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064114732) (lf 8781289767206029213708) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321741) (lf 8707746011679214305340) (lf 6510321741) (lf 6510321741)) (lf 3227907)) (node (node (lf 125905692598437) (lf 13825441870) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 8560027918612425900046) (lf 1646665) (lf 1646665)) (lf 15906676933) (lf 3391835))) (node (node (node (lf 1335443) (lf 94568603549726) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1044951123838697520) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717199) (lf 7674638258362913259556) (lf 131405532717199) (lf 131405532717199)) (lf 110621361578709332567638062)) (node (node (lf 5167751181) (lf 102266795671598) (lf 5167751181) (lf 5167751181)) (node (lf 958525) (lf 6272640657369000624136) (lf 958525) (lf 958525)) (node (lf 974871) (lf 8707718980185845383210) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 1532059) (lf 131953878499386) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 9002749775282748817420) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 8707908152260916215888) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 1035927981128999074) (lf 1004399483054063624) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119310502109321) (lf 7674638246268285353998) (lf 119310502109321) (lf 119310502109321)) (lf 16040911015) (lf 3195245))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (node (lf 34637904994343) (lf 1044957721713770556) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448841) (lf 9002857874867945439268) (lf 5436448841) (lf 5436448841)) (lf 62129856946281)) (node (node (lf 86871016292486) (lf 1008918473160097838) (lf 86871016292486) (lf 86871016292486)) (node (lf 1107989974220161174) (lf 6936777487219280986120) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729173) (lf 8560136023695180660784) (lf 729173) (lf 729173)) (lf 14020088513050675347516)) (node (node (lf 12684796045) (lf 13825998926) (lf 12684796045) (lf 12684796045)) (node (lf 1630403) (lf 6936768482219049484300) (lf 1630403) (lf 1630403)) (lf 876647) (lf 3162411)) (node (node (lf 1044928033423917192) (lf 1004406080392364044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772278987) (lf 8707908115977032499214) (lf 15772278987) (lf 15772278987)) (lf 1080992019110461608) (lf 3391869))) (node (node (node (lf 13355835527) (lf 12886393000) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 5239505895649074839560) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 7674638259462424887334) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 1225023082331226124) (lf 102266796212282) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 138001528610995) (lf 8707800026287440527368) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810643) (lf 8781695110963702595632) (lf 1810643) (lf 1810643)) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 123158724870216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 9002857861673805905932) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3547567)) (node (node (lf 1053944578863022218) (lf 950362885400789012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 9002776801278559600660) (lf 114912724082829) (lf 114912724082829)) (lf 16846250155) (lf 107213927448620)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 950362886877184042) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 6936723459416915230756) (lf 1695823) (lf 1695823)) (lf 1080994218402152620)) (node (node (lf 9597722763) (lf 11543101484) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 8707502788712033533960) (lf 499763) (lf 499763)) (node (lf 9003002018649834406084) (lf 9002803834970951778346) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315699)) (node (node (lf 819742003734659206) (lf 105565599531066) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 6936642381429482881036) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 8781587031169715273788) (lf 8389369933) (lf 8389369933)) (lf 3178765)) (node (node (lf 1026913085091496068) (lf 1080980467123880020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 6936723447322287325198) (lf 57729796874249) (lf 57729796874249)) (lf 15369543845) (lf 3408225))) (node (node (node (lf 872488965) (lf 86869740470302) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 1071972721602969648) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 9002803831672416895012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783)) (node (node (lf 11610988677) (lf 1008908577555300398) (lf 11610988677) (lf 11610988677)) (node (lf 4093943829) (lf 6936741458422261956616) (lf 4093943829) (lf 4093943829)) (node (lf 2023641) (lf 8560226092389193351210) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 12550627475) (lf 1008916280579457096) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287689374) (lf 8560036924712169029644) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 12986944728738600517712) (lf 3490079)) (node (node (lf 92919941079177) (lf 1004417075240370184) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 9002803819577788989454) (lf 128107132035209) (lf 128107132035209)) (lf 1908841) (lf 3162479))) (node (node (node (lf 13221666949) (lf 927828392979054622) (lf 13221666949) (lf 13221666949)) (node (lf 61027123601455) (lf 1098994320172548156) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192777) (lf 8560172045895129923620) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913457)) (node (node (lf 113260302033030) (lf 13825065006) (lf 113260302033030) (lf 113260302033030)) (node (lf 1531963) (lf 7674692286165279014920) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 7674701315354766327856) (lf 15101272277) (lf 15101272277)) (lf 2089087)) (node (node (lf 1302559) (lf 116561118462036) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 8560081960708442816524) (lf 42336097181701) (lf 42336097181701)) (lf 1990885) (lf 3326251)) (node (node (lf 32438747504683) (lf 1062972117002059788) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 6493992585651732906004) (lf 1679437) (lf 1679437)) (lf 1080992018976014504) (lf 3359103))) (node (node (node (lf 1122313) (lf 116561118822484) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 6936606350433440595976) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670284) (lf 7231970444888118886438) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 918844287360794696) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 8781695088973470040072) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 7674692309255023198258) (lf 1827019) (lf 1827019)) (lf 17114734785)) (node (node (lf 15033958558) (lf 8265069198701746569292) (lf 15033958558) (lf 15033958558)) (node (lf 8412670170696942895236) (lf 8707745985290935238668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149) (lf 3342661)) (node (node (lf 26941055131661) (lf 950352990869733412) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 7674638249566820237332) (lf 121510062301381) (lf 121510062301381)) (lf 62129722712141) (lf 12482723875)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1062965521945559082) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 6936741473815424745508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 10403045515) (lf 109962706092076) (lf 10403045515) (lf 10403045515)) (node (lf 4094058533) (lf 6272631650169745866760) (lf 4094058533) (lf 4094058533)) (node (lf 729159) (lf 7010609518202224869418) (lf 729159) (lf 729159)) (lf 134706416615636)) (node (node (lf 1261056275651919880) (lf 112162668904506) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823216705583) (lf 6272631652368769122316) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 8781713131959281877052) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 1324114368627269666) (lf 15033401440) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128106595147973) (lf 6494019603950962294798) (lf 128106595147973) (lf 128106595147973)) (lf 7047274535) (lf 3514795))) (node (node (node (lf 4630618117) (lf 8264979101420431556638) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 950362887414054962) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 8781451909986754379812) (lf 5436465229) (lf 5436465229)) (lf 140203773452495)) (node (node (lf 1171471) (lf 116561118134318) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 8707628889501600137224) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 9003074050948594499626) (lf 1728663) (lf 1728663)) (lf 17114816755)) (node (node (lf 1548443) (lf 1008918479602712652) (lf 1548443) (lf 1548443)) (node (lf 12953575601) (lf 7010528436916257636364) (lf 12953575601) (lf 12953575601)) (lf 15101305049) (lf 3227941)) (node (node (lf 128104447402121) (lf 950349690724188172) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 8707709957593427836942) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789404873) (lf 3457393))) (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1062965523690389572) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858317001) (lf 9002947946860493013028) (lf 114912858317001) (lf 114912858317001)) (lf 62129722499121)) (node (node (lf 3288457225) (lf 1144037459110920238) (lf 3288457225) (lf 3288457225)) (node (lf 34638576115755) (lf 9002857859474782650376) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 8560172052492199690288) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777367054) (lf 16107700336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 6936777489418304241676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990887) (lf 3326257)) (node (node (lf 90068884532266470469812234) (lf 950356287928270862) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 8707601874500905631764) (lf 59928820162573) (lf 59928820162573)) (lf 7449960491) (lf 3539327))) (node (node (node (lf 598025) (lf 12886278268) (lf 598025) (lf 598025)) (node (lf 131954281685160) (lf 8707493781512778776584) (lf 131954281685160) (lf 131954281685160)) (node (lf 1745107) (lf 8781496947082539794470) (lf 1745107) (lf 1745107)) (lf 16175177905)) (node (node (lf 696341) (lf 112162400862284) (lf 696341) (lf 696341)) (node (lf 9224227824150619963546) (lf 6051171644292049518604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 7674701316454277955634) (lf 2056403) (lf 2056403)) (lf 17047486656)) (node (node (lf 417827) (lf 123158993305676) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 8707908114877520871436) (lf 5302181895) (lf 5302181895)) (lf 7852564549) (lf 3359055)) (node (node (lf 59926403964965) (lf 950362886474530852) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 7674647256766074994708) (lf 121510062301325) (lf 121510062301325)) (lf 68726792233005) (lf 113262583898190)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 950363986791481392) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 8781415881189735350308) (lf 114912858267791) (lf 114912858267791)) (lf 69826438094895)) (node (node (lf 13624500363) (lf 116559775957036) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 7674584199774221926408) (lf 7852154917) (lf 7852154917)) (node (lf 974931) (lf 8707709972986590625834) (lf 974931) (lf 974931)) (lf 134706416615636)) (node (node (lf 3959676955) (lf 954865383906115642) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405495) (lf 7674584201973245181964) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 8560172060188781084734) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 127005875314855) (lf 950337595827666952) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013061) (lf 8707628892800135020558) (lf 119311039013061) (lf 119311039013061)) (lf 15638257863) (lf 3211625))) (node (node (node (lf 9463472261) (lf 927847086958428190) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 950367286131720252) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 7674692301558441803812) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374734)) (node (node (lf 43433863667727) (lf 12885917742) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 8560081958509419560968) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 9002812845468741419056) (lf 1630359) (lf 1630359)) (lf 16846250171)) (node (node (lf 1810581) (lf 1144026468424073292) (lf 1810581) (lf 1810581)) (node (lf 1581245) (lf 8707628891700623392780) (lf 1581245) (lf 1581245)) (lf 1843417) (lf 3211559)) (node (node (lf 128104984289417) (lf 950356287794053132) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302231115) (lf 7674728318260832927758) (lf 5302231115) (lf 5302231115)) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 11208302727) (lf 12886278190) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 1062977070374420584) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595529) (lf 9003074047650059616292) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107241)) (node (node (lf 5435924489) (lf 17046683694) (lf 5435924489) (lf 5435924489)) (node (lf 105016045559987) (lf 7674728314962298044424) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 8707800048277673082928) (lf 614427) (lf 614427)) (lf 17114783983)) (node (node (lf 10671546511) (lf 17047224446) (lf 10671546511) (lf 10671546511)) (node (lf 125908377215173) (lf 7674692288364302270476) (lf 125908377215173) (lf 125908377215173)) (lf 1925283) (lf 3506491)) (node (node (lf 837764100167843978) (lf 1004417075643023374) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 6567806583544469602324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059) (lf 12886278307))) (node (node (node (lf 109960357789828) (lf 1008918477992099916) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213631667) (lf 6124958618387998687240) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 6567833617236861780010) (lf 1744981) (lf 1744981)) (lf 16174948529)) (node (node (lf 188435) (lf 15033876576) (lf 188435) (lf 188435)) (node (lf 4094124077) (lf 7010402336126691033100) (lf 4094124077) (lf 4094124077)) (node (lf 2056347) (lf 8781505966376422457404) (lf 2056347) (lf 2056347)) (lf 3162371)) (node (node (lf 1466531) (lf 8855446074954330406990) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 6272631653468280750094) (lf 15503843527) (lf 15503843527)) (lf 16443580645) (lf 3375445)) (node (node (lf 33538393350181) (lf 950352991003951142) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 7674692292762348781588) (lf 130305886822541) (lf 130305886822541)) (lf 132507057873101) (lf 13087801468))))) (node (node (node (node (node (lf 155655) (lf 112163273277516) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 950356289807319082) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 9002866873271107174420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057627309)) (node (node (lf 1006739467) (lf 15033761888) (lf 1006739467) (lf 1006739467)) (node (lf 1089971177395601554) (lf 7010402333927667777544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771093) (lf 8560081977201117233194) (lf 134704738771093) (lf 134704738771093)) (lf 16443662515)) (node (node (lf 10671546503) (lf 918839889582719034) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187757) (lf 6272559594774731063308) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389402717) (lf 8781532987974186729532) (lf 8389402717) (lf 8389402717)) (lf 3252619)) (node (node (lf 774711505958748292) (lf 139651802185806) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 8707601871202370748430) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901) (lf 3539291))) (node (node (node (lf 1597587) (lf 105563719843870) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 1044957720908464176) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 8560081973902582349860) (lf 131405532684431) (lf 131405532684431)) (lf 110621361578709332299202606)) (node (node (lf 9887797121270128132100) (lf 12886392878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 303125) (lf 6936723444023752441864) (lf 303125) (lf 303125)) (node (lf 1777875) (lf 7674728333653995716650) (lf 1777875) (lf 1777875)) (lf 17114783927)) (node (node (lf 10671579283) (lf 12483264570) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 6494001588452941152268) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 8781695128555888640080) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 1035920284480454790) (lf 950362884595482632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 8560081961807954444302) (lf 128106595131529) (lf 128106595131529)) (lf 16577781927) (lf 3244397))) (node (node (node (lf 11074117765) (lf 112160789856286) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 1062965523153518652) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 7674701308757696561188) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257)) (node (node (lf 927828394254614662) (lf 13690830894) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107986125593821334) (lf 7674647250169005228040) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 8707709976285125509168) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675216444)) (node (node (lf 14832279693) (lf 113262583578702) (lf 14832279693) (lf 14832279693)) (node (lf 1663171) (lf 7010555458514021908492) (lf 1663171) (lf 1663171)) (lf 106994141370981130044981282) (lf 3195179)) (node (node (lf 1044931881915957384) (lf 950367282910494732) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893197963) (lf 8781695092272004923406) (lf 13893197963) (lf 13893197963)) (lf 8855486620552901755048) (lf 3416479))) (node (node (node (lf 11208417415) (lf 109964049055816) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 6051162634893771505672) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 8707655927592038826022) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074417)) (node (node (lf 1225023082331226120) (lf 112163072426060) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015911211163) (lf 8781587002582412951560) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 8781713125362212110384) (lf 1810635) (lf 1810635)) (lf 140204310388927)) (node (node (lf 1581215) (lf 131954818023496) (lf 1581215) (lf 1581215)) (node (lf 8412670172896167502018) (lf 7674701295563557027852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315726437) (lf 3178821)) (node (node (lf 1417261) (lf 950367283447365652) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 6567833605142233874452) (lf 130305886871749) (lf 130305886871749)) (lf 15772246187) (lf 1597486)))) (node (node (node (node (lf 1138821) (lf 116561319788628) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 1004406082405629994) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028331806735) (lf 7674593222366639472676) (lf 61028331806735) (lf 61028331806735)) (lf 1080994218401956012)) (node (node (lf 10403029131) (lf 12215222316) (lf 10403029131) (lf 10403029131)) (node (lf 417829) (lf 8781289765007005958152) (lf 417829) (lf 417829)) (node (lf 8117540287063797563540) (lf 6936777505910978658346) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 188437) (lf 1144019870951653434) (lf 188437) (lf 188437)) (node (lf 105565801365676) (lf 8559955859918876213260) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305045) (lf 9002947960054632546364) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 1026915284114751620) (lf 14228095060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 7674593210272011567118) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9003074085041038983332) (lf 3440993))) (node (node (node (lf 2483101701) (lf 105565331374110) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1071979318672736304) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 6936777502612443775012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063)) (node (node (lf 13758472325) (lf 12482723886) (lf 13758472325) (lf 13758472325)) (node (lf 7852236837) (lf 7231889363602151653384) (lf 7852236837) (lf 7852236837)) (node (lf 1777815) (lf 8707800044979138199594) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 12550627467) (lf 1080973874617516104) (lf 12550627467) (lf 12550627467)) (node (lf 1144019871287656606) (lf 6494019602851450667020) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 12986944728738600517712) (lf 3522847)) (node (node (lf 128104447402149) (lf 1062965519663857672) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 7231970431693979353102) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1621357445551800420) (lf 3244399))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 1099000917242314812) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 8560226089090658467876) (lf 6510223433) (lf 6510223433)) (lf 62129856716849)) (node (node (lf 1006739465) (lf 113258019799086) (lf 1006739465) (lf 1006739465)) (node (lf 34638710399027) (lf 8560136001704948105224) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 8707718983484380266544) (lf 14564368585) (lf 14564368585)) (lf 14093884496544902529118)) (node (node (lf 10551960965571011592206) (lf 1080987068757049440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734143692805) (lf 8707655913298387664908) (lf 46734143692805) (lf 46734143692805)) (lf 1876163) (lf 3391789)) (node (node (lf 90067113590792198824411146) (lf 1098994316951322636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 6567779561946705330196) (lf 42336231399437) (lf 42336231399437)) (lf 1925227) (lf 3383707))) (node (node (node (lf 73735) (lf 123158188589152) (lf 73735) (lf 73735)) (node (lf 132504104607913) (lf 7010393326728413020168) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 7674692302657953431590) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16175177961)) (node (node (lf 12013723795) (lf 13423263816) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 8781713103371979554824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 8707709977384637136946) (lf 2056415) (lf 2056415)) (lf 16175079617)) (node (node (lf 303139) (lf 8855365009061525962828) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 8560226075896518934540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852630117) (lf 3424585)) (node (node (lf 59926672416811) (lf 1004396186398179364) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 8707655917696434176020) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930637) (lf 12482797626)))) (node (node (node (node (lf 1138823) (lf 131954482577520) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 1098994318964588586) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 7674611236765148987428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799)) (node (node (lf 11476787339) (lf 112161729380396) (lf 11476787339) (lf 11476787339)) (node (lf 4094058517) (lf 6493992579054663139336) (lf 4094058517) (lf 4094058517)) (node (lf 974937) (lf 7231970447087142141994) (lf 974937) (lf 974937)) (lf 16443654372)) (node (node (lf 1269787) (lf 918836586887086138) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 6493992581253686394892) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 9003074060844199149628) (lf 1810645) (lf 1810645)) (lf 3375377)) (node (node (lf 10847144907794593103878) (lf 139653010145376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 6936741461720796839950) (lf 110514274869385) (lf 110514274869385)) (lf 7449927719) (lf 3539297))) (node (node (node (lf 2483200005) (lf 102265185058846) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 950367285460631602) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 9002812838871671652388) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742)) (node (node (lf 3154370575) (lf 123158187999278) (lf 3154370575) (lf 3154370575)) (node (lf 105015642841239) (lf 6936768480020026228744) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 6936777509209513541680) (lf 1827015) (lf 1827015)) (lf 17114816747)) (node (node (lf 10403094669) (lf 1080976073640771660) (lf 10403094669) (lf 10403094669)) (node (lf 1581247) (lf 7231889365801174908940) (lf 1581247) (lf 1581247)) (lf 15101305041) (lf 3309861)) (node (node (lf 97318121808009) (lf 1004392886252634124) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 8781496933888400261134) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1080950780309930014) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585067) (lf 1098994320709419076) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573325) (lf 8707908128071660404772) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665)) (node (node (lf 5435940873) (lf 16107044910) (lf 5435940873) (lf 5435940873)) (node (lf 94902964506261946789871642) (lf 7231979435594699227144) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007709) (lf 8707746005082144538672) (lf 1007709) (lf 1007709)) (lf 17114816759)) (node (node (lf 86441664369572064459407374) (lf 131954281250928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 9002812825677532119052) (lf 117111747322053) (lf 117111747322053)) (lf 1892515) (lf 3227955)) (node (node (lf 90068884532267569981440010) (lf 1004399483456716814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 9002749779680795328532) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235) (lf 10940039198))) (node (node (node (lf 110512261111943) (lf 918844286421270600) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 8781280757807751200776) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9002947947960004640806) (lf 1728707) (lf 1728707)) (lf 16175145169)) (node (node (lf 14295408787) (lf 1080977172481310798) (lf 14295408787) (lf 14295408787)) (node (lf 9224218816401005428890) (lf 6272532573176966791180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 8707718984583891894322) (lf 1728667) (lf 1728667)) (lf 139654084690112)) (node (node (lf 1351843) (lf 13691224140) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 9003056020057410568204) (lf 13893181639) (lf 13893181639)) (lf 7852564517) (lf 3457359)) (node (node (lf 33538124898317) (lf 1004406082002976804) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 9002812830075578630164) (lf 130306155323533) (lf 130306155323533)) (lf 110016824881924623630630956) (lf 123158188548192)))) (node (node (node (node (lf 1204363) (lf 92369580310558) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 950367285326413872) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 6567833613938326896676) (lf 131405666967695) (lf 131405666967695)) (lf 110621361578709332567834702)) (node (node (lf 7453250302387237781643) (lf 123156845821996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852154901) (lf 8560027915313891016712) (lf 7852154901) (lf 7852154901)) (node (lf 778263) (lf 8781496949281563050026) (lf 778263) (lf 778263)) (lf 16443539668)) (node (node (lf 1302683) (lf 123157785346106) (lf 1302683) (lf 1302683)) (node (lf 140200686117051) (lf 8560027917512914272268) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 8560226103384309628990) (lf 1040479) (lf 1040479)) (lf 3375385)) (node (node (lf 127004935774343) (lf 950340894362599432) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 8781415869095107444750) (lf 128107132035269) (lf 128107132035269)) (lf 15638257831) (lf 3228009))) (node (node (node (lf 10000343173) (lf 1080969474289303582) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994347) (lf 950373883201585212) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510223439) (lf 8560136017098110894116) (lf 6510223439) (lf 6510223439)) (lf 1144046262788341966)) (node (node (lf 81605370723245044522893318) (lf 139650862661678) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135802505322663) (lf 8707655911099364409352) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 7010609521500759752752) (lf 2023575) (lf 2023575)) (lf 1144052310303654074)) (node (node (lf 1548429) (lf 954876383585796174) (lf 1548429) (lf 1548429)) (node (lf 1581233) (lf 8781415867995595816972) (lf 1581233) (lf 1581233)) (lf 1843409) (lf 3227943)) (node (node (lf 792726454291169416) (lf 1004399483322499084) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893214411) (lf 8560226076996030562318) (lf 13893214411) (lf 13893214411)) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 13355786375) (lf 112161460944942) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 1099005866588143720) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353743) (lf 6494019617145101828134) (lf 132506252353743) (lf 132506252353743)) (lf 16175194349)) (node (node (lf 5436219405) (lf 139646433460270) (lf 5436219405) (lf 5436219405)) (node (lf 103916399648939) (lf 8707745983091911983112) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007643) (lf 8781587024572645507120) (lf 1007643) (lf 1007643)) (lf 17114783935)) (node (node (lf 12819095703) (lf 139650862661756) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 8560136003903971360780) (lf 117111478853765) (lf 117111478853765)) (lf 1990851) (lf 3195197)) (node (node (lf 1053944578930204834) (lf 1098994317085540366) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114897932) (lf 6936741465019331723284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846282987) (lf 1376419))) (node (node (node (lf 900812293645844612) (lf 13691584588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133602945163411) (lf 6272532570977943535624) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 6936768498711723900970) (lf 64327135043605) (lf 64327135043605)) (lf 8892402629997261095088)) (node (node (lf 253975) (lf 16107618416) (lf 253975) (lf 253975)) (node (lf 8389107771) (lf 7674485122781442850828) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956932425629850) (lf 9002866895261339729980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 1351717) (lf 123159127523406) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 6493992582353198022670) (lf 13893165191) (lf 13893165191)) (lf 15638241477) (lf 3391829)) (node (node (lf 26941055082509) (lf 950362886608748582) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 8560136008302017871892) (lf 130306960629901) (lf 130306960629901)) (lf 132507057873069) (lf 13423370312))))) (node (node (node (node (node (lf 548871) (lf 13825761358) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1004399485335765034) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 8707800032884510294036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307497500845)) (node (node (lf 2885787659) (lf 16107503728) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 7674485120582419595272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206549) (lf 8707655929791062081578) (lf 134705007206549) (lf 134705007206549)) (lf 16846348531)) (node (node (lf 12282224791) (lf 954868686601748538) (lf 12282224791) (lf 12282224791)) (node (lf 12953559227) (lf 6493920523659648335884) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 8560226102284798001212) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1026915284316102818) (lf 123159530176596) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 8781388847497343172622) (lf 44535120437257) (lf 44535120437257)) (lf 16443547845) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 1008893184392413214) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1062965522348212272) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 8707655926492527198244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735787)) (node (node (lf 11610988683) (lf 1490990) (lf 11610988683) (lf 11610988683)) (node (lf 958501) (lf 7674593206973476683784) (lf 958501) (lf 958501)) (node (lf 1827033) (lf 8560172049193664806954) (lf 1827033) (lf 1827033)) (lf 16577781943)) (node (node (lf 10671579275) (lf 139650460008506) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 6936723446222775697420) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 8781713142954398154832) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 1035927981061849222) (lf 1004406080123928584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 8707655914397899292686) (lf 128107668971721) (lf 128107668971721)) (lf 15503777959) (lf 3309933))) (node (node (node (lf 13221601413) (lf 8265069173412979130398) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1062972120223285308) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 8707718976887310499876) (lf 6510223437) (lf 6510223437)) (lf 62129856946225)) (node (node (lf 113259295359110) (lf 112158508154926) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107989974220062870) (lf 7010609499510527197192) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794713) (lf 8781496952580097933360) (lf 794713) (lf 794713)) (lf 14020088513050138345532)) (node (node (lf 14832607381) (lf 1144027567935701070) (lf 14832607381) (lf 14832607381)) (node (lf 1613893) (lf 7231916387398939181068) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 3244331)) (node (node (lf 1044931881915941000) (lf 950373879980359692) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772246155) (lf 8781713106670514438158) (lf 15772246155) (lf 15772246155)) (lf 1049465172316979368) (lf 3441021))) (node (node (node (lf 13356032135) (lf 112163072311372) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660497452) (lf 6272523563778688778248) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1008921229322191048) (lf 8781442903887011250214) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16175194321)) (node (node (lf 1225023082331209736) (lf 1573046) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 138001528610987) (lf 9002947931467330224136) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 9003074054247129382960) (lf 2056413) (lf 2056413)) (lf 9408965512754617893054)) (node (node (lf 1843359) (lf 13422788680) (lf 1843359) (lf 1843359)) (node (lf 7822338331541218279556) (lf 8707718963693170966540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852597349) (lf 3195205)) (node (node (lf 26941055131685) (lf 1044951121959649300) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 6936768486617095995412) (lf 112713566560397) (lf 112713566560397)) (lf 9224444023324234301610) (lf 102266796531770)))) (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 950367284923760682) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100948774286038799349235726) (lf 6494019616045590200356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1067481769849749676)) (node (node (lf 11476770955) (lf 102266124582956) (lf 11476770955) (lf 11476770955)) (node (lf 417813) (lf 7674512142180183867400) (lf 417813) (lf 417813)) (node (lf 9003002018649834406036) (lf 8707664936990316838954) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 172041) (lf 109963645616186) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 8707529812508821061644) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8707908141265799938108) (lf 15101305037) (lf 15101305037)) (lf 3293453)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 8560036925811680657422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1892455) (lf 3473761))) (node (node (node (lf 4630585349) (lf 12215107614) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1098994319367241776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 7674647265562168016932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759)) (node (node (lf 13758734477) (lf 112163071557678) (lf 13758734477) (lf 13758734477)) (node (lf 7852236821) (lf 7674611221371986198536) (lf 7852236821) (lf 7852236821)) (node (lf 1728711) (lf 8707908131370195288106) (lf 1728711) (lf 1728711)) (lf 8389615675)) (node (node (lf 1269909) (lf 13423345736) (lf 1269909) (lf 1269909)) (node (lf 12953575613) (lf 6567806579146423091212) (lf 12953575613) (lf 12953575613)) (lf 1585320401457348696) (lf 3178789)) (node (node (lf 97318121824393) (lf 1098994316682887176) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 7674692289463813898254) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13282160193960349040712) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770743847) (lf 950373883335802942) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965257) (lf 8707800041680603316260) (lf 7583965257) (lf 7583965257)) (lf 62129722695761)) (node (node (lf 3288457229) (lf 14227767342) (lf 3288457229) (lf 3288457229)) (node (lf 34638710399019) (lf 8707709954294892953608) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272265) (lf 9002866888664269963312) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399830) (lf 15033958496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 8781442889593360089100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876131) (lf 3178801)) (node (node (lf 90068884532267570048622626) (lf 950340894765252622) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928820162629) (lf 6936714443421567451156) (lf 59928820162629) (lf 59928820162629)) (lf 7449976939) (lf 3408255))) (node (node (node (lf 4899020807) (lf 131954281611376) (lf 4899020807) (lf 4899020807)) (node (lf 105564995944616) (lf 7231754255613330292744) (lf 105564995944616) (lf 105564995944616)) (node (lf 1080987069898653896) (lf 8560136018197622521894) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 109963377606728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 9003074032256896827400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 8781496953679609561138) (lf 1826971) (lf 1826971)) (lf 17047617760)) (node (node (lf 319523) (lf 116561923440716) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8707800028486463782924) (lf 1630279) (lf 1630279)) (lf 7315693637) (lf 3391821)) (node (node (lf 33538124898341) (lf 950356289404665892) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 9002803822876323872788) (lf 114912724033677) (lf 114912724033677)) (lf 68727060930605) (lf 13087752250)))) (node (node (node (node (lf 1204359) (lf 1335420) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 950362887279837232) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 8560054952304818077732) (lf 131405666967755) (lf 131405666967755)) (lf 69826572574767)) (node (node (lf 13624270987) (lf 113261241024556) (lf 13624270987) (lf 13624270987)) (node (lf 7852236851) (lf 6936714436824497684488) (lf 7852236851) (lf 7852236851)) (node (lf 729111) (lf 7674692304856976687146) (lf 729111) (lf 729111)) (lf 16443654356)) (node (node (lf 2080595987) (lf 113262180548666) (lf 2080595987) (lf 2080595987)) (node (lf 69823216607263) (lf 6936714439023520940044) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810637) (lf 9003083068043453907004) (lf 1810637) (lf 1810637)) (lf 3457297)) (node (node (lf 1324114368157466630) (lf 16107143280) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107132035271) (lf 7674611224670521081870) (lf 128107132035271) (lf 128107132035271)) (lf 16040927463) (lf 3162467))) (node (node (node (lf 4630683653) (lf 837756400431480862) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1062965522482430002) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 7010609514903689986084) (lf 62127843434569) (lf 62127843434569)) (lf 1144046262788374758)) (node (node (lf 5301854223) (lf 131954281152558) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322675) (lf 7231916385199915925512) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826967) (lf 7674647272159237783600) (lf 1826967) (lf 1826967)) (lf 17114816699)) (node (node (lf 1220749) (lf 13691781196) (lf 1220749) (lf 1220749)) (node (lf 12953559217) (lf 7674611223571009454092) (lf 12953559217) (lf 12953559217)) (lf 1843421) (lf 3326245)) (node (node (lf 128104984289445) (lf 950352989259120652) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 9002857862773317533710) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108608430249) (lf 3506545))) (node (node (node (lf 9597689991) (lf 10604216350) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 1062965524495695952) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595533) (lf 8781695104366632828964) (lf 132505178595533) (lf 132505178595533)) (lf 13577312605488510795824)) (node (node (lf 5436219407) (lf 131949717749806) (lf 5436219407) (lf 5436219407)) (node (lf 94905178124558541550665770) (lf 7674701293364533772296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761883) (lf 8781532981377116962864) (lf 761883) (lf 761883)) (lf 17114816751)) (node (node (lf 10671579287) (lf 1144046259633373296) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 7010609501709550452748) (lf 125907840344261) (lf 125907840344261)) (lf 1990891) (lf 3359035)) (node (node (lf 102815948431499) (lf 950362884998135822) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 6936723450620822208532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846266603) (lf 13087522846))) (node (node (node (lf 110512261111941) (lf 1008916278968844360) (lf 110512261111941) (lf 110512261111941)) (node (lf 11289920815357025861650) (lf 9002641686692668473352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990867) (lf 8707908129171172032550) (lf 1990867) (lf 1990867)) (lf 16175145137)) (node (node (lf 14295408773) (lf 13825917006) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 6493893502061884063756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 7674701321951836094524) (lf 2056395) (lf 2056395)) (lf 139654084690112)) (node (node (lf 1368227) (lf 139651667968076) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 9003074034455920082956) (lf 15503794375) (lf 15503794375)) (lf 6778560549) (lf 3490127)) (node (node (lf 59927477723179) (lf 1062965521542905892) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 7010609506107596963860) (lf 130306960629957) (lf 130306960629957)) (lf 110016382146554406048989228) (lf 1573027)))) (node (node (node (node (lf 1335435) (lf 927833892818894878) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 950373882396278832) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717255) (lf 6936768495413189017636) (lf 131405532717255) (lf 131405532717255)) (lf 110621361578709332567834670)) (node (node (lf 1155085) (lf 11543740460) (lf 1155085) (lf 1155085)) (node (lf 499749) (lf 8707601867903835865096) (lf 499749) (lf 499749)) (node (lf 974919) (lf 9002857878166480322602) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 1269907) (lf 1008908579434659898) (lf 1269907) (lf 1269907)) (node (lf 140200686117047) (lf 8707601870102859120652) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 8707800059272789360708) (lf 778271) (lf 778271)) (lf 3408153)) (node (node (lf 127005875298439) (lf 950352988990685192) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455598217) (lf 6936768483318561112078) (lf 114912455598217) (lf 114912455598217)) (lf 16577847527) (lf 3342697))) (node (node (node (lf 11074084997) (lf 12886196254) (lf 11074084997) (lf 11074084997)) (node (lf 26941189349391) (lf 1004417078730031164) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965263) (lf 8707709969688055742500) (lf 7583965263) (lf 7583965263)) (lf 1144045712696983758)) (node (node (lf 113810124955787) (lf 13422362670) (lf 113810124955787) (lf 113810124955787)) (node (lf 855784546461073558) (lf 8781442887394336833544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 7231970450385677025328) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329366077)) (node (node (lf 1810573) (lf 1008919579114340430) (lf 1810573) (lf 1810573)) (node (lf 565315) (lf 9002776796880513089548) (lf 565315) (lf 565315)) (lf 843877) (lf 3309863)) (node (node (lf 1044931881915957412) (lf 950357387305697292) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772262603) (lf 8707800029585975410702) (lf 15772262603) (lf 15772262603)) (lf 132506789159081) (lf 3219847))) (node (node (node (lf 10134610055) (lf 113260972589102) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 1099008065611399276) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 6936741474914936373286) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107185)) (node (node (lf 5436219401) (lf 105565600006202) (lf 5436219401) (lf 5436219401)) (node (lf 105015911276715) (lf 9002893888271801679880) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 9002947953457562779696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114718399)) (node (node (lf 12819095695) (lf 8855355999663247949896) (lf 12819095695) (lf 12819095695)) (node (lf 125907571875973) (lf 8707709956493916209164) (lf 125907571875973) (lf 125907571875973)) (lf 1990819) (lf 3244351)) (node (node (lf 1053936882281627786) (lf 950352989795991572) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082885) (lf 7674611227969055965204) (lf 114912724082885) (lf 114912724082885)) (lf 16040943819) (lf 918841537910636588))) (node (node (node (lf 109962438189190) (lf 1008919577503727694) (lf 109962438189190) (lf 109962438189190)) (node (lf 133603213598867) (lf 6493893499862860808200) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 7010555475006696325162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771)) (node (node (lf 188423) (lf 1491068) (lf 188423) (lf 188423)) (node (lf 68723570860077) (lf 8559928838321111941132) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 7674728343549600366652) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 10773348923200854310916) (lf 9371954909019137376334) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777927) (lf 6936714440123032567822) (lf 15503777927) (lf 15503777927)) (lf 15638241445) (lf 3424597)) (node (node (lf 59926672416805) (lf 1004406082137194534) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 8707709960891962720276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307900154029) (lf 109964250021960))))))
set_option maxRecDepth 524288 in
private def p27128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379412c8a8f000e11ee1848aca800f2b8c0c181e503aa2ae41518ae704ce19043288d3515c2165c0d68aa71a7636240c88193070611ec2448001000e14fc1a88ada839b07940ea81cd157108f6557823d157137966ef8aaf03ca096454780eb03aa2ae40ba8dab05022b9c1518acb045208ac5388ae3010e17440e987430e8a1bf4380874f0e76051c11ec5cb047a0acc56b414781d605d4143868b0aba01240ea8ab9028e06b4570865104cd051e4d489ab154e06440288055004e2a1c04b8093028e13f26efc259151e03ac0ba82171596377c6e0cdab1b81377e10b8acb03060b7c17582e903ae07646ef86851b81378e1338de18e721ef43a74ddf959637046eec1751a5a03ac02489a91356371c1a284fd090e1a6a6e3c561004e067c2b080270d4e151608482c684b309645578dc5042e060c2a24dc582ea37142a4854b0b122b9c1578acb05ba0a1c00e81e09b8b05d40c6800d001e3714143855703c137160ba818d008a03c416e82e915960abc5738d890a2a05226d4c04514e200340ea8ab902ea08041028acb15c60b746e34d9982ea1624342818d001e0a122a2cacb055e151212ccd9904b107360e681cf14e217441168ae29b33060c154854595ce1026342869484b30a841548acb04b22b9a0e6c08703d6073212cc1d5157205d42c48685031a003c0098029008a01346d58a7115b60b6c04381eb15ae08f40e687430e8a1bf4380874f0e76096455381ad15c2099c6ca86410ca20f2c6e242598326163c2ca8d950ac22b941ea85d515c507560ba854508122a3c1478d9905420aa46d48ac5155e2b2c57381a9036e05c42c48aa715c206342c9800f008a36ac53882cb05b62b5c12c819303aa376e39d8dd98f7e1d126d6c1a902ea37640c485470a9236b26ecc00b001a06942a881de9b5315146d1cda315b605d40c38da90309375e2ed81de83ab021c0ea85cd0ba617445728ae30cbe182a12cc24f04b22aba6eac6730c15374e0ba800d0319364e09182f084b3096c12c8d929ba305d40c64dcf9b7e1c2a6e6c341009a162c1b44dcb8dbe1bda6e4c341009a162c1b54dc78bb607826e2c60d15c5370e0ba857f030d36fe3de8742881315140ba804908122b8c2c2818c8813102409b8a70881315140ba84091b322aba6d6c1a5002a077a204c1f9013e17a4024854502ea06342c58adb07aa2254201c40909ca100a2a2c1750446087c110821115c62b2c5388aaf1b5a151456d858b1b722a3c6df8dc31b7636f26e1c4891b830a8c5734dbd868236f41b64dbf81d60a2c5624dbd804e145c1e084049b77005c07c4db985422b2a6dbcd6102911e9e05287a70e1f1e1c3874db5899a36ce28a848e9b63074c3cbc7970e8536be3868d978f721da22a2c22114e200cc1118ae307aa15bc19f821f159608445578dad010e17440b881e502ea15140c5854b0b122b9c35f85f90f421e9437e87050e861da40e9835305960b4423e8ac51b2e2a3a2a2c22114e200cc1118ae307aa087c1088aaf010e07940ba81a9036e2a9c57085930a8a1e5e37e8d948a8b2b8c538856f067e021c2e8817115961ce43a187971b1a07440e98545150e093c16582d10cfe2b5c5628287002e00740af80c29b5b021c2e8817103ca05d40078029009a012456d8a8f067e15bc1ea80a50e161c3437e87050e861da40e9835305960b4423e8ac515ce36ae34282869b530124547804514e200a4006833f02ea15242b185850b122b8c57383d508fa0d4c3b487050e1a077c5578da7810e07e40524da582ea06126d1c175009a162c0c44da18f4a1cce3dc87329b3b179404d81e09b3336646ce8a8e9b3f0b745654d9d85420a3c1548acb158a2b9c16e8d9b8b121a14143800f03193666024818d0a96162457382a305222b2c56282dd1b2f03ac1434d958e1602926c9ca8715ca364604a8d8f8bc2077a308c5f70e861ef43d0460d8c1a15243084d8d82e2015412881948e2b1c54065c7cd0e45032606480150195362e42980b71301362634286989b0f05ec08f8123050d361602985930329360e0908d81813613f26bfc6850af61a4a6bec09709f935ee04a85db03c5172e5538ab904762aba2e4c5cb0a8e17226bcc67b04e535de2908473099612fa6bac52108aa0ef42144d518a4635426b9c5e10c7135c60bd82df050e155c0ee4d6f8bc6077a6b6c5dd0c6935ae17a83b78d761ae42b043b1876e12a41d84d69868212242c3836c9acf05d42c5818c9acb1b7437b45dd8bbe177427e4d63878613f42ee842e9ac3047c09080269abf1e2c6aec7c50ef9049e093809c9ab71f143c54d5982ea05dc0e147778a4a12fc36a84fc8dc3149425f86e109f91c2638487769aaf133c22c83751a9e354c1da83c30b2e16fc31b449d894612743674d558a460dd41de84530851354e29084591aa30dd42164d4f86ea148422c84289a9b0ef41ff4d4b8d6e1a2c143463d8bc2078a31dc63d0aa218ea6a4c6a50655351e3678d458e561e4c3e842ef83b6077c09185e30bca13f2176c2ef09f60bb26a1c5d10be9350600681de9a7f040409281629a7b060c2de81be9a7715ec2e04d398c9219146874d378a321304280852e9a6b2b945718647157134ce28c8451098e14c2295c5030a32111c048c4c70a550236046809109f934c62ad85491a5f01240c64d2d81d60a12695c16d02fd) (q (ReplayFast.packedGroup 6 0x1c8e29787890f9a1c8c3e58df69c031e246ffc7cd0f9537f615081129bf7131c2974df986ea0ed23e1c7c50f851df626184710a0203cc3be4d5f8f021e4c3e486c48eff1eec3bf477d8902357c69b471f8efa1f1438f4df7829e128c3674d5b9ab61f0a6fac68f0d891cae3c9872a9be71ab43624df1878e13f20bfc03902fd37be2668515091937b628983550919353e1e28d4e9bd7023c6c745a78b4e169425f4de98bc218da39cc5870e71379604c84fc9bbf165c0e14ddd800a2a6c14f8a8f9596001454d82a5151d37162eb8d2e9b83176c0ee4db98aae182a337c66f0af216740d885c2857705ec15d4db18baa08da6d5c5d304ae02240e84da98b3a06c40b94da38186367e02f84be9b37165c31b4d71811209440e84d69812a077a6a1cdbf0e5d35060bd8685050934d60bd868b050934c60c2872e9a5f0fa41fe84fc95b7160434a4ac5855a0ac45658a8f82722a3a553c3e709f91ea61fc84fc8f4f17442fc479d8b3215823cbc21303c11d4632187508ebb0de40134755810e02923a8c5cf0be91d1632085c28e87133425f473989121a72383c04b1ad11c063dc879c8dff175430546fd825a04ac01346fb8dc618da33fc7470e7a36322e6c6fb001111ee2cb866108f5172e37f80088ae7161430544878c9616b2242c5e309f90fde3dc87a486db0d041fd836c87030cfc2b9847d06a50c0e0ba8d2e84ef0fdc1f284fc84b313dc202418b82ea15fc0c5423d8b0a07560ba818a839b018c25f418d86820db20c3c5970b8905ce03081a4828f1624003c175030d00160ba8173000a0b2c0a3818d03ca07340c5800f03aa2b9c0038dab043608ac5628aaf05a22b2a0eac14702ea07340c58049151e01145388029001e06340f2870515b605cc00282cb03aa0a741578ac515960a0410b822b047a2abc57185cd010e0f543cb81d0839b06342c48ae7039a29c41148276839b06340f281470b0a073455781d5157215fc5708ae30ca217342b1870515b600cc04383d50f4e17da0c6cda3028f05cc00282cb02ea051c12c8ac504922b9c154818c849305d46cd418d951e0124075818d0a960a1a0a3c249158a05cc00282cb02ea051c571822b15960a841518a8f15ce0aee0758daa828f09245628303155e07940b98005059607540ba85d1090a2b2c1148a71010e0aec57382a9151e03ac140823d03a21d0c3a286fd0e021d3c39d8146857709245628183081109261488ae7051e2a3c0b981e50606001455782d1159608a4538808704562b8c2e882d315ae06040c181d5157205d44d489ab0702121c0d68ae10aca19442fb87a10dfa1d0c0e8823f04822a1c57280610b46069c15d82bd0491121e55785d1154e172c0e887430e8a1bf438087a10e761a540c985530aae14fc2ca85f7090e2b92181c217159612141818ac48c231c1c3d44485890a03ac1508a8e890b05cc00282cb02ea37020c2c7bd0e7105ce0ba817102e62abc5628185090a060c10b8acb05420a8c5478ae701d636ac34281d703b20b7c17582e91bb912160b98ac502e22abc0ba8dc5151e0124075818d0a9616241438ae705ba09da0c2c171155e05d40c281cd0b0a086c0c3418582e62b140b88aaf02ea07946d48184839b001c33f848515cd00160ea8ab902ea00140e681e5030e06142c2804515c6081453841cd800a05d40e68585030e062c115804915962a3c157829515ce102456241cd800a1c1456d817515c6001c57385cd0cfe121455781cd031600a40228a71010e0f546d841cd800a001c573867f090a2abc2e68ae30ada1c1456d81d5157205d42a5857f15c219443088a7104522b2c14b82af0d7e2b145478d431a5a1e8411e86fd0e860732308c08707aa18440e9470582ea01342c5818a8cff001c5738175030a01241548a8e8b9b001c5738ae302ea17342e88aaf090a35040c24485842e09de1518aca800f2b8c0ea81750b12061c0c58029008a01340248a7115b62a3c13b80070ba22abc10b8db884ef2b8c55c86410ca234d457085970b85001e571856f07aa0cfc2fb87a50e0a1da40798352800b075455c8007158a12141458291060609645658ae7155e07940c1822b039a2b8c3a187450e8e1bf438087050e9e1cec3aa826703aa2ae43288ae1035a1a54553867f04ee00140c8473d8e0a1cf2242c007158a12140f2825982ea0a3c1488a8f04b22b9a242c007158a075455c817506062abc2e581ad15c20a2c147829115962a3c57380490b120634114822b14e22b8c04385650ca217440e987430dfa1e842fb838187960f546b48ada860705d4145828f05222b2c5478ae7042e096602485890319092634e8485091212fc1d8834300c610942d08380800f075455c817504b22a3c02480eb000e34c40c6854b0afe16142c48d2d050e2b845718ae70ca21d44181823d03be35c404a8ad704922a1a3a8c1ed0406367c557430384ce1d3c3a886fd0e021d0c3ae8ddf155e0b7456586bf0605377e2e881ce890f190423dc6df0c6d001e6f28259151e05d40038d2d0d0a2b9c151847a800f37946ef8aaf0306079412c8a8f01d601240ea8ab9135226ac11e81cd0e861bf4385874f000e08ac1168acb14e20a8c0438ae704ce190407c8489090e048c56d8033014a0f2c6f3c6090ecb175c2ec84fc800f377c55781d5047a07343a287010e761d0c37e87650e9e) (ReplayFast.packedGroup 6 0x3b760228dd09db716dc2de85609d3f17542b048999136227c44c8e9e8f971abc3e54e9f9d3e227276bc00d1dad3b6635b82f09daf145c0548db69b2b021405245cd8b9a3652757c0b71d5e104208ac0e1029a027c08a81489dab145c27e4ea782363a9a6e2c3bf0a2e10041ff81311b89226626184c711313a7e74f8d368ed71dac39b4ed38c6618c42b04ed18b060da2759ceb3029934ee2bd8d3b1d9f154c34a4ecd8782101a765c6830d293b2635b86e69d8f3a940a44ec589720ed2761c375084d0f6e26c83da9d83011c1b34ebf89f2101275ec0470b0e0daa75dc501098211041a48e549caf395c238451b86e2146a6a6c4571a993ae619186e69d6f09ec3464eb58b160632759c4a1081d3ac6209841109423abe26d814c9d5b0dd423546cd9bfe1dcc35686150d9a127c2094eab80b606fa754c5970c713a9e18a8d469d4b011c1b44ea38d1634b2750c08b0161398e22d8e628e3f03cc38f8e949d3f1e2c6ae8e958a123a5274ec1070d4a0c9c1614e9b89ee101a74cc19b0d4e16a274bc04100f53a56079869108e13a4e35283270dcd3a4602b807a9d1f03f428dc0b70a353a363ba87288103017c0404e8b8d5a1b32744c0b301c13a1e020803b08053a1626c86cc9d0702340584e818ac239fe1e18629084d39f62e785650b5e39ee2fb8e798f0e1e6a73bc0b5062e054c6a2851c9ceb04a40b14e73807a01ea738c03b080139be2a986929cc302a47304e6d812a363a735c3471cd312841c64e67807602c400a807a9ccb177421183c89cc70dd42144e618782100272fc5810c1539761df84fc8f3f04243cf4e5b8e56054a72cc0cb0f1214ba23fc47f1caf35743c5852e9cab11fc6ae878b0a591c2638487b69ca704040134e518bda195a721c4c703a138562c383688d3b0ef421346978d3a152c34b4dc189b6103a6dec56b1a5535c608080ee9acf177431c4d638afa0da238fc71f022515160cc85448f9b01346b347c58f1a07423dfc78903a11ef602583688f730f8427e47b58d5a37da3d7c37507591eae01e804109191e8e02e84be8f3f040c0134797809636f228dc51b1c850bbe0bc82ee8f27148c6b1451988b63852048c519012105fe2bb817e8ea315943a846cf82f23702298c1790f2d12060b78d7082a3147c0a8419182de06420e8c5190a6106560b78194832705bc0c9417182e207420e9c17103a5073e0b881ce869f0cfc1a74351867e0d421a9c33f06a5103e28d840e88e311c4240451d8a3a1b3a0aac51f02a9053628f814c82a7147c0a946d18a3a1b42366c51d0d99105628d84148827146c20944118a36104238cc7930e3100263dc80088b971efc2e547678f7e1d9a398c7bf0e611e1e3df87a28e2f1ed438b47038f8a1c0a3b7c7c50edd1d363e2874c8eaf1f343ab47618ec21eba3c2c7610f3d1dae3b0876a8e271e1c38945cd8f7a17323c1c7bd0f55137e3c284de8e071e0c26f40098e060022717c6b1023638ba727c593032f05bc0cb4e4d8af61a520a7c51f029d392e263852d8a3214b2724c01d050d122e266851309151b4e28e86d29c0705ec7014def88e637ba1c0c037070136ae0b88daa9ad305e46b4417382ee05ca6f5c1791bd535ee0bc8d7a9c8f168c6b94d6f82f235ba6a5c17b1a9518f60bc863c86cb0d041b2436b86820daa346c4770d1903be23c80ee831305d40c441a782ee069a0edc17903b506960bb81a4834705dc0d141a182ee0682248c47309211236239848c87930d141e4436786820d9a1b4c34106d110a6291842883c705e40f141dd82f207720f0c17903c1077e0bc81de8857148c21544278a46109a216c523085910be291842e8dcf14943734a9b800a2a6a143c17b050d0a260bd8288850b05ec142428182f60a02141c17b050534b60bd8d2c9c5b0c847164e118d3e38426d4c1771b5136760bc8d9c9b5b08446d64d3f8a4e34fa722c0410801058e29381629c87053426d840e9c830ef42024e3f807601e271ec57b0d26154c2e14e3b8a460dd425f47698642041c16143f787ee1da23b8c7930ee117162bf85c48a5f14642974e398a1e11541ff4e3589f2179a6a3c51f01fa053a3ddc4351c691db63dd876c8e471c8c24b84951a8d38de23c84be88ff11c423f4e3586e20e3a6fdc51f1bf5363e0bc8d8e9c2b0dd470a47818f261e023b1c0e70e371d8c38d47738f9a1dca6ebc1791bad122e239848a9bdb11cc6f647b38f6a1eca719cc5d1712095c6334d918d4a36447064e3188b635426c8c6b7064604a46c88e2c9c5f0c546a3c51d1a8d38b629381070252058a715c3bd09f9380605681488583146428286ad1c010afe15f84bd0581351e6a3814e9c53139c27482f09c4f10740644db588e636d23acc7c50eb1389601d80b09c471a7c35185609b6711cc6d947758f6a1dd2700c6cf1c0214ba6c8cd9105e537de28e83171bed388615481129c3f11dc27e4e1d88f211cc07c4e1b80e6044a6fdcdfb01fa1e540a7872d8ec61cb270cc78d0e431eec3904e178a22382a70ac62f084d384e35a86b30ac1384623b86b30d19383e12b8cc69c1b149435b83250dcd123e2398513091d382e239848e89170d542454e098a3237ea703c5790c153816239848a8f231e4c3c84e0381d60a02040c379097d01fe03f800b0101024622680909bef185c36847238a3a1c8a3e5c2fd0d89))) (q (q (ReplayFast.packedGroup 6 0x147626586c885b30b643ad87590e561f3c28e4f53885a10ac1be8f528e8711cc3a14eff89fa399604b8e6498b701cc77f4801868215742a6851520151f8e6568cdb03d234223f0c7e1054634541538c3e8fbf1f7c3f188050be220523f0cc5b053e3452238c69108e11f7e3ef85ed0be61f823efc8010bde1f7a808c30702460c7476c4e3986820d1471c500f89961434702500d869217cc5b5500b8d2a3812804c6bd09f9401e6918cd90c8e3492802cf71051a2f527c1c1b503113e067c18f808a3b046c0a7c3150a3a128c0a7417d82fa3dd41048f7e85cb0b9427e50039f1208c2800c1b71fe93fee28a848c9ff3041c1634cef821612fa619cc33051a0a2c6204c3398660a7c6774531811e14c2728c4491ca11ebe22d87ae8d93143424642d789120daa16ac2d709ba0b52361c2651ff1135636184d50d913fe62f786569fd3135426e8dfa93e31f4c36849ed93e23fa450681fb13d93fa60f48ffa93e328644f881ef140d28a60058015016127e67fc89f903f6082451449f993e2080c4fc436d808e160c1b64f7b8a4614847bd49cb816e2322425c0b9109526d67f489c3136a08244e54fff82f605e417a4f11811e3c427fec5e70ac136160b78d849ff7079c4fa4ff9948e28640ff89f49ef301147bc4ff7811e076a7fac57f008a06227f9c32d05e13fc67f889bd138607ec4da4ff19fe227c410089f49fe307f41038a189fdf149c0b54d478236351a7f6c57f037200fc0c44fe99fd2082c1038a469fd71e0c3cc4fe993ea08344fc4fe7875601f27f2c31511bd3f8e2e8817092bb257430d89448347168c0d141a180c20682486c31712193f8605b88b09fbf173c2fb4fd38b3a3f4a7eec05b03493f6e02d859d0349207e05c80b5103d3f6632582669faf14143914fd58a4a148437a4fd3834a006c2b04fd186560b0a7e7c0531f793f360d7805b0b4606927e5c053032d3f2629185250c75276e291852701be276a7e3c5d302e13f163258fc38b2216ba7e0c05504ba3ef27dfc2531f7b16540ca4fbb8bfe15827dcc08b018936ae6c68ddb1b553ede04a863c9f6b10f4228888093b703244ed4eed89823bb240ec81d016e217a7d9c5af1f631e143a04faf80ae03127d6c5230a4a3eae320863a9f53168c0b94fa785420a946214fa5805a34aa7d1c06700c210a27d0c5850436183a7cfc5db042a35a27cec5711f3636866d085f69f3700c46954f99873e37325f9c61b0da110d61b88435081d10ee30c843b08212f465e88bf3054a30ba5e8c28d051e2f427cbc5d50c113e56316837b084d3e4e28983bd08ae18041b083fe9f230e942be804106d53e3e26281d09ebf01847af4f8d8a2e02bc0a44f8b9686307c1058cc49f1307740f1808f04713e1e0f1822e8b830e0c2e04f859856081c5a84c25984a326461e81e71985309661281e903f6305a612cc2503de321258ecb1d187a2d740fe8cc2963b3e145a581fb16393e16103820118493e0e7c18c3b03e22d6a7c1c1f503de2c6a7c0cc97166e081c60a4f759f023dd459881f3162d3dd60fc8f749f032d7c61f81f119353dfe7bf81f5040e30627bfcb3b03de2c7a7bec1f91a1105660ac809301853dee1fa846a9ef316140c44f7798762d6c0fe8cc09eeb082c6094c318bc2077260ec1b51b4930466088c1d1972079c6184c1d83da07cc60e4c11991e31ec0ff8c109ee716141814f719ee230d41548bcc9ee30a9c1528bf4800f16140034f6f8822134c2964f0d8b7e3c327b4c4bb020204147b484289edb140c2964f6b81823da605f80269ecf1a3c2454f6582ee05d40e04f63809201342464f618a9218e27afc1a70d46168c3734f5d8a2a38127adc4cd1e19083e13285ef041d3d6634a858709193d5e2df83b49eab169c0d34f53878a009a6f6c4cd1bd93d462ec83c89e9f13341da4f4d81de009a021c043008e1232751c2f31d460bb278ec0451e393d2e04580c687b71b0405183da9e931e1439b4f4789ee0ffa34cc5570d31395e2808e569ae31dac1a74125824a35c27a2c41d08d53d0e1dd84109e8309845a14e53820a394a79fc69111fd3cf62f686af0d8d3cee03583ae9abf047c1e484fc88e3357c2384f3983b63cb23e3c7330e191dfe26185090d223a543bf87c70f953cde31780c69e6b17cc3634f33845e35ec11c4f2d9e5a3cd47998c7d040e2cb279ac1e703fa07ec5984f3383de07c45a14f2d9e5a307c58a81f5181d3cb67968b130402304a798c1e703fe07ec64d4f2f83de07cc6624f2d83d607a458b4f2b81d2042a794ccc916a207d46454dbb801636ea793c0491e4b16246e84f23801a007407c4f2180960632283c50708e10e5e1d38397097d3c7e2cd8599097d3c762c2822d1ba13c6e07580f89e331a246964f1785e235bc1764f15801a077a789c0fd105d3c4610e8dd69e1f07642b04f0d86ea116c1da4f0b82463b62784c35d01ee37ba779cef307593c1e30885f69e0b003403d4f03812a009a780c075004d3bfe13180e49dfb107423645738bb615ca77dc08f03bd3be622b842a9def016c71f4ef59a5a0a140a4801d001e02c2779c04103193bc61a284fc9ddf0c5c7704eed8a0214b2775c62f084d2266448816911311b4e6a286d29dd3098c05a80e49dcf1a443e54ee5897a058a771cdfd1be53b8605a81529dbf179404d81de8e47046c18a86b10e45) (ReplayFast.packedGroup 6 0x1814202498b9a6e0744228898aa2531134228892ca24f168431c5125880e100c1de846ca247345464f81ed1991242e17d890aa243048c0a4511f877a10aa88ec45103a142f609190bca2370bfc2f786af2233141486391179ab61b1a88ac3bd1f7a10ba284c6af0bde142247ac451087a23d2857c43d215d444e0a5816aa2230ef422b84049df30ef477c4f9388e6148c1de84571f2a3e4a715c5231c553ace21e80b70ee6032c26e84d91d6543e61de845321f1443e29486eea21b03c46dd8f2301d6044c013806b009206f2885c51709f204c42035109897201a2883c5af069e1d9c3cd510584c63942755cdef1d554206840835b1bdd4406785827b0d6e3ae4352851702460bcc7ff852508e640dc27e8345077a391c16384ad0212407c8214eaf887a3aba758c0b71d6142b628b8525077a3b4c88090aca05f40bc0895103816a316a880c517015e181c11c858b080d39167228148a1ff0ef42298ec2a1fb0ef43198e1ea163148c7ca8e1e9f273e4c85850fb88ae0ef47ca852306ea39fc70f860106ae353270fc561076e387a87cc51706aa37b409b8400a1ef1e2472550c5823643127b7c72901961dd43c48f6ea14b429420050f584f203ba879c61b116d43c61bd84bea1df012c1d750ed8b060632875c1231ffd3ae63528eb885af012c16b4199833201a2225c44b03a138563b087409c17123470a8e0aa1d301246d250e782f605e417650e580922482871c5830b0238123bcc7790e5a0532870c5830c15437e2a8860a9c8b145c27c8e451ac143762ad860aa1a30c04868450985fe1b1a238c50908e1367e0318d9e9bf714146fd50db8cee1be2488c057004d1c0e48887031229436638a80e4919b02dc46640e7889a039a86bc361092143560eb82f4a1a702341e450d18bde1352867c0610185013e1ae87ab00863d8c02742f79ad20bda739cdbb1ce53ef625784fc8e7b1cf47de50819e12420480f50cd8d2e432627b84e71d960d8486450cb8c0a02bc20250c98b020ffa863c5050a5d431607e814ca18718bc85d50b7a16e13f2860c219209942fe0f28e82a17b0c240a450bb8d4a0c8c76450b98b060d92843cdcd210e0da285bc6b7206e42d617990b38bca0f22858c3b709f942be05b80e2a15b17846c08deb03be11cc79181489c2f132c70b50ab949628bc1018a5ea153133c1ba8459075d1d761a1875ca10f160c11847098892098c38450258996010c8434ef388b20dd42678ef3204d246e2c1857907591c0e1a4891a8933029c3cf43bb8a3e0eec05b8433204a053424c87030e49429e18888bc9c771a9428885211c760dd422c81090f3e35841e284fd0dae109a238c0f308e136066c082ee9e6b142c79a509f89ce427a852c4f90291428e1bf85a8a143048427e509f89f6052284ec04512413b3e2a38ecea1031e7c840509b8a9a157434a509989e210ba804c55d0ab20d148045097801602c284ac42f0cce10a2849c08b211d424611087cea11f015c061508d858e0afc35082869d6b013475a508b80920752844c08b0185415e07582869d8f14542488db520ae3b1a843c4cb1c2e385428e5085826a13f2841c09b03c542061bc8742a0ff176c0f0507d82ea05e4117507b82f609e46e343dd8c821bba1ecc3d909a60f7283ccf1d0291358e1ce8d62a0ef162c181507582461adc1795073816a098c07150718b061764304506f8bb6078a836c04901f141ae25584ad058541a61bc80750765419e2a485570d29419605b840ea0c7015c03c5061857e0b1c0818286a06b06fc81a81c6a0bf084c826505d8b0e011c0c642b5856e0ad425f505b894e13f282cc6852071415e2c08583092141562a585570c11414e1bc83b49e1b133478650518d3e34b2827c5851ba1413604780b0a083075c17949218b120752455c921062a0c5c4554921a0822482825c515206336d481846938b021a4a824c37d085d411e28a84fca08b148c1ba8742a08714547accf591b65410618888d29d573aac0e348dd862223726a3c3111a8d40fe6ad87ca9e6b1abc79a503d8bfa1582755ceab00f53cd617f8f349dc303f47704ead87663ab41d84f218b063c8281dc05b00f91d8e3ca84470ec540e62c48694a06f149435b8d8105e540d602d81a687b71f0c3b7850b0be60f6a819cecb0d2a09ec17850319b9a1242817c0fd01e2043c08a502d89ba05427a1c0fd1c5d1c2630c8f430e12195a815c4490c323d0c3848e509e8718647a15029801600340615027899e11646fc5025877602dc0a68e8d081d408e29e8cdaa0430a1c164501f81ea03dc0134f01899e11641ba83ad076a0104780501d8a7a330280dc53d1a1140662da85bb1c25405e6138e55190d33d65d98b8503de2e6a647cc8f194633d41688cf8991f405c64d82cd191d405e16982cf19d9357e00e84791abd2d465a8847d160d40562a485510b8d404e09083c50139402e0bd817705893f4e2588477050e0b127d3ccbf199211f45f34fa1876a0ebc2be818c8d33152434c4f9d8d4a1a7c1424f3d82ee3f4a797c20b1f393cae2858f3c8e3f130c38f4e6589ca39924edc0d313b53a562ed8fa09cc30aa47d34e5583ce3cba16bc58705ad307602c8f2a8f9f00fc60e475b812a076a3acc5171cc114662618e9482ff149428c416d82da05fa395c6890aae154c31c868b0dcd1b2626085011ca9)) (q (ReplayFast.packedGroup 6 0x3f423080e50a5a10f44c18807113614644bc40e5898e141487d8817113501c608d80fd00e10246282809080e3221c0a6406d801203f40a9814b0a5205ac10786eb00e2390c3c480cb1a8e01b2038c451089a2592036c33b067a0cd42638e430f161e343e1872100da229c35288bf11b201cc28286af02261424078888b015e3e3484f81210dce18f4363823480db1bac46a4009841e249428280e50fda1fac26380fd02a61b2c0a5852902d6145c1e586eb06760d8c49187890f2a1e3c22880cb0e361ecc00489171aaa43fc0598613029a40bc36188ad0232045c03682630b9900263c487730196114449285050fda1fac26380fd0a2e02dc28d8e8f1fd2053481783730232045c03880090ebe0c62072c0fd02a6052c294816b041e145c48788ed089a02443c4878d0f2a032c390871b130203c4375892311f20454072830b04ca223a47cc0b51159226e1aa8f091bda13343ac80f101ea1d7479d81128d9b141481f90c689af0c5c26b46c59c4237ca24ec5050f161f0c36043639a66248a0a7c11b1bfe032c358814e82a7054c87d83630939054e10781530d9a226c87c83630f121b14699896486c7083c06583631a8e3a9c46d46cd816e10f47218789019623e449289270d9a248a0a9c20f02a643ec247c48f093b1e24704448f81960d8c6a3872311b50d8e49289270d5a1274456415382a6083c87c836301961e24362896712d23f5c487436382a643e40a5852902d6083c247844d06760d8a247c9691d4e243a1b1c20f02a643e42398457077a148c28b8e430f1a1c841b184fb2012123c078813701ee03d420285fb0d7a157c4c090c5016619747a9498191da03f42638112891f115c86484fb0a2e3e340a4848f015a12a48248e7f0d7a1a2c5e8436388e60ef422b85171c5604840988401080a0d8c2fd860503c2413c7c0888f1d4e22820a9c20f113610f47218789019623e44938153115923e605b90c491db01cc487489b922e26147eb8982912f149487e4887816e02d446544d78196221c24e4493816e10f428d81d109ae134c24981511d1a4192449c095219d1de624b8778910f02d4816488389ae392a3bcc0b70ef210423a6c62f1f791b162268f8e8a3710f47258dc10f11112e33a866d0805103e302846108090dbe09183091f19054e26380fd062e186c05d8152841f131c07e840f06de083c28b81230a361adc2928ef10a52052c0b58307063a3ffc78582f31316263419e878901e6032c3b98e571e7e3ae413d8613215a3abc4c144358e5634b2207c0fd0a361adc28b81230a4a11cc27e83bd07720dbc1078529029605ac183831d1e1623b44c18789016e032c3b98eaf086a184c4b391011d9241446f6436f8a3614a40a586eb02d5083e2828e090f16357428c878d0e421d3426380fd0a2e048c28d86b70a4a3bc4294814b02d60c1c18e8fff1e160bcc0e486eb067a0dbc4c4840f041e23e44418eb904f644348568e46841f145c0a48f8d013e083c44d440f8a0a38243c58d5d0a32146c0a5852902d61bac183831d06de262409186b705e60cf4785830111323e340eb80eb1b76233c07c80c3016a098c14f804916f90dbe78585051c121adc29281230a2e11cc27e83b9077a0dbc207844b0d6e145c091852508e613f41de85051c121e2c3e187890ee6032c07e8137015e0f9c246849109561a3c76490d10c263abc44b440f8f161f0c3c487730a0a052c6c589811d6610d43628f6712c90dbe35b85170246149423984fd077a3c2c2828e090f1a1c8426380fd1bfa0dbc207844b829203ac880844b1a82122a207c137015e37b4449436f80d61adc28b81230a4a11cc27e83bd077e0ee47858fff0f121dcc778814b1b162604039843d081e221c4b2836f0e563b6c1aa84cd0765435e2c4869a893b37fc0658317093a3bba70cc205162d23de075906c91eb386408948ed9a66265a225c4c711da23dc47a8073089602dc817507b85b60b1a824cf2521ae37427f4c773019602ec0a684db0875146e28d910e8d8f17a4360c6c105461b1a7c9c27b20f534de35686c691270c046fe80731125258622889808a37048c28b851b098e03f446c881713322064777831701963fa43c487d11a6e07444c1844d12c1146e0a5852902d60c1c26390c70f16357428c89010636439c26390c70f2a1c6c3c4877301960c1c07e81230a2e052c7c9840b2092032405b843d205e146c89d8461067a42ba89dc8bf1dde25a2857cafd01b22e8a824c09f026e10f48244f93829642bc1de84571dc23e4c4c78eef119d42be4658eef130941263b980cb1b82146c8578eaf0496233c6f688be9203131c86389010f1121e603988789cb711e423b828497e7149435b8ef1080a10042c18e1e8fa32fcc3e880bb1cb53dbe1de904882a73dbc0a950fb8a0a14044c6498ba18e262a817c0fd0f2a1c6c3c687210f12032c8174961a1f63e4c4b04ee1803600841a180c3085137063b980cb016e054c0a884a11b8124060658901114e0c5c770513981fa054a7dec523077a115c7de869ca26f12942538d80a26716e489950c1808a430246fc31111bd44d635b81230a4a0bcc6c08deb09623b2272cc5031cb2351a2e6c0e301ca00ac2e64fe1816a3f82899c5b30ac144c61e0809ca25f18142028403077e420c11b823504d21c12778c4751de144b63178ef8a257) (ReplayFast.packedGroup 6 0x2e481550498a264122384c0b90e1140de09690369fa712cc7e94ed7803e3b5a770cee106c54096286902486a700e41a941158d7204527f1c5170a2a06327a7c0871b5d35c62bb8d7102d93b56023836d07f63d3c7684dfb8ae234aa6f0c23f01123f8a584cb1105222c2265cc5711f490a6665c8c2705322fb263ccde118f209345c84de1848e09145e34b25964a2d3c12e8af698cb3194672825d174d206e083908c9013099c6f081928fa30c5c3e847e981462dba3f2c41121ed054605d815089ff1adc292834508ea048c76a4363a1f2008400d80c706c61f5c6fd87ef1c5a1fa21b1c8091bf61fbc40881d10fca048c21e85250d6e3bc427f8e4b0f120d8c30990bb0fd11f9640d861b0fc937ee3fc90fb21f2204440c811b1bf60c443f250fb82ca1f5a87cc1690ff1438664e8c8903f6306a86fcc97190607ec60a50d1899a3d72802c10712c93dc628e8f27201d25e619389789c8f132c4004985a00a0a447b8417d82fa26123b9c7730546391a1ddc0fd0775432e0638964a00b3dc414790048e4b06e4392494789e613b425f47bb898a1eea45ec30705d918964a386191179188e31185430c49432610f8146a07b180c81e50c58d4a1bda856c7651c0d425e10882709b1316246c44ee782be423a3c8c5050f223b9a361c00b0d85420e04590971e95395e72b82f49d0713f41f18e82a0e309ec1614e1b82d22242294c4c91c35055607e80b50a520552832cf631e494146202904181161d7a38acec3012e423a294c7150a5140fe34f82828a3700bc28d502f863e0b1a816cc61173e094463e500988b63b0a7ffc5530b8d3cbe1e98f2e82c315a41c28649220d024e0b080931ffb1d7c0644fe987de358a7efc4290c7d3f5e2be8ea49b1b164c6c64fb18b2216bc3cc818504a636126c6c5af1f623632553c047154e3a0a7c1c1e51f053ece33d86f89107164c1c4802f0ade220c6c285f11f653e3e02281e51b493e2e0f287cc9f0715fc76e4f8183ca00fc6d24f7f83ca1f3a6dac04706d236d40c64f75807e3e0a7b6d0670c1d0c0e2c28303209537de2ab860e9a8b0e0c03d4471898611c22efc5df1a8a37da1a8c57706a21dae3b5816c9ecf01840634f3f9ca612fa1ecc0a30be60f6279dc0571c7d177e05a8151862e0542073c07301cd0f262ef83c88c77107431d4f3582f605dc15f451b8ad2146a784c1290d6e0c9417940038b2a174c1298002994b06547d885ac97772ef4543838917752abe6528389155d31261c48c488c1315e43044ef58a46145c88a4eed9cb634b434584fc9dcb006400f80c69d730f040634dcf814a373c0b84eb788ee0a1a437c26510dd3ace42b869110993ac62ab82889d5f149436b808d082e13f26d7cdaf01493a9e0fc8c0e9d1f151c86f4e8d8d32397a742c9590d222522451c2d3049e228a732c4bf0bba449a20bc5dd082e0f2272ec67b04e1395e09182e71b0134e672b8d391a0e190c6844e579a1634443278d129cab395c7988e5518f9395e60f8c3f03da304a723c291054e30b270cc1b71b8537d601386fd208137ce3148ec29b8310fc1b14d8b82be03226c3c02d1f9634c46954d5b843e1f3a6a0c2dd050d33c62b8820b1f35316e12386208583131c1604441898a110479a86b19ab63db216cc6b102360c5416c4c359cba15820d2c455223d05ce0b9842a80cf019c0d24bf988ee3b4a5fac0e901f1286e36f8a1a8cff3b9437346018c021582240c67f09012f4636f863a856316740b942ad88ea11dc27884f31ff90aae2be836a852f17440e94293852e0aac14d82ad05262fd214bc2970562310c14e8c2c85630a541578c34852f2f345e7829717a90a6e1558bf10536300a155c2b105560a64678498b802a003403c49859eea3dfc10681f7162500de3228fde806b00dc01a803917f100de5e7803718711d26389874893031d043a58003832a000c0b84979820e104c27d816292cf015c7a54965823a058a4b0c021002602c24a6c01f002202c2495c5871d49249e1e1842e922f005c00e80c6921f1c140ea857f076523e66fa8e1691db08f411a8da48f231f243c88eec917f145c1de84572195226e2b285930716193c2d748838ad236141a787670e75205e04a81e28d870034063463d8d8618f2403c32502521fb635b8525216d0e3e24b84a1071d1fae09486b71c1a39b4179404f899a013a3bcc5e303c11dce3b98c35053e33c23b9c28b051a310a208c7731bfe10423afc42708560df40614725807e062a363c055048a0652361c6c30d8e07ec0fe8b5e8d8f1b0c5a682071f151b0e104820b03fe2d0a31ec63d0d862c541068f8a8d87080c70c463d984e2c7c1008c3e8b9b178c0ee4529889e316a209c6a50dcd10462098411093e3a120e8c43d06c61e2444181d08a370e241a7450985be18f2269c21b209d124e1408283002e154c0d3443ba25224ac227894c86e7176c6b443638ee6032c75841d19c9607442698778863310f46e087890925046600c801f0185045e27c8e64822b1a8475b411387ca41c2072c5e5210501c66c38ef480db43842004009898e03f40a9814b0a5205ac004811b00da01c487c8d550dd602cc0a680cb0f12262a038c00900e20394089843d12c1044e06587890e521dd472584d30a0a265c4c180b708762362072c00900e2032c3c487270e421c946ae806d098e)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc0db82712052362c11b85790a7e05ac097813b026e38741988273036e09c411b85790a4613f46f3845508f63b843af837b003e0eda29fc15f06620cb409790291b160d1427b83c50786108487582f50f3e1e74075816b1aee03e2155c083025e04dc1988273036e09c46c583230d6e0aac11b82f50a7e0ef41e186088a7f04bc09d85231dd90aae1d38083027604dc198827304e2057c8148d8b042a025406180630a8616dc371847309e20aac29f84268dc7362c198815f0c61150e0af80950186018c198827103b2085435b90eb1b16020c09d812f074e04dc139854309e218c61cb816a8aeb06dc2bd8772872f017c031853b072d150e29186b71de2109c70f857d0b7a14fe20385098a7a11ba1d3c083025e04ec09b833104e606dc1388d8b0a46057c71384230b2e3b841d3853f0dc618c48758e1f0af215ec11b80950a121dca29fc6371bd236c21d3c15f1c4e3b846c58423010604bc09d8137066209cc0db82710a460ca419585331f6e14fc3718237201613f42bc8bf881070cc46c5815f074e12bc278816b0106074c1954083874e13cc27a833104e2138c0a4821305ea09cc04181b708e6150a1d3c33102be05ac29d83a68a8735fc29ace61053e0a8c5ea43a782be40a4288829b0186017c031801b00320cc413981b704e2362c29184bf1e3e14cc09190bd04260e5c19682b51ad615ec14943978a461b7425f429b802a007c010808b1b6d074e36f81cf8a7a109a041c1d3039e362c0af83970106410414d4083874e074c0af833101060b2c19581cf1b16148c371854309f90e9e29a81d3074e0cc413981b704e204fc28b82371f2e0a6a2a1c33102be020c165832b039e0e5c36f80928a7f12ec36f8426872f074c04182cb039e0cc41388d8b0a46057c713841b0536022c0578131027e030c02f83968a6b074c198815f01060b2c19481cf074e09cc0db82711b16148c2a6854f0af208dc04580ab015e04c409f80c30df61e7c031839683a70cc40af808305960ca46d48ed681070e9c1988273037609c40f28da903a6020c4fe8a0b0aea2692041c1d30c26020c14dc3a7066209cc0db8271046e15e40e78d8b02be0a6c29a85231bce14e6288816a8a6b073c1d3833104e606dc1388237053615e46c5852302be145c2ff8e2b08f60d0c1bd80630186007c70f8e13065511ee1989101084d0a6e19880930a7a436a041c1d30c26073c041833104e609c46c5852302be022c061875f0032006c031805f015e04c409f84fd026e0e5c17186b90d763b6c69d829a872f0ca419586a50dc20e5c29c846e83a714d423d833102be0cac1d3808304e606ec13881e51b521b7c64e8ad118e62d8404386e50e763f2c29f85431f4a350c0e9447b866209c41d3853504e606dc11b815f1b16148c0e7816b0246144423d8a4909fa0b8c619447b8baa11ea29ac1370106057c045813f039e362c098873d1c4e1bec15289e2839f0e9c041833104e606dc0dd827103ca36a46c5852302be13c41de8419078a108421180c300a2017c29a85e9046e04dc67882cb039e1cf61528c00839f173c5eb8aa51556073c129873d0e8d2f5e2b88fa50e5e06146df8bd70006043c5ee4bd7854a2f5a678c33106520cac35284bf0a76436a29ac33104e606ec138853505960ca419586a5097e14ec0b5453583ca14d41138c9b18e22b3c68985758ba6094c0e78ddb1f9d14d60f285350aea33c45528fbf155533c66788b271662094c7e74cf199e2036c64b4cf1810e358c06d8c6c8dcb1cc46ec8fa50a82074a29ac73b0a6a15d66858ad101b62d8229acdd90a6a2a9455585d3039d14d6398816d1bb23e942a085750a6a074c0e78087164d14d664f8c950e0e0a945ee41cf84a6073a1d3c083066209cc0db81bb04e207946d48d8b02be085410983a70a6a1b94072842305be33c46a4c28d19d933c62b8912719e2443439783d3030a3522893cb2714d62d8488ac5951b0d44362b88cf10e5e1cdc0c286111a9200dc6194d499a1631b456585951f951b9604a875f0a1244541468a328a6b057c198853d02d514ce6a48328874f057c04a83311b1613941d3875f0a6a05aa1d3c4e302be0254061805f00c60cc46c585230b2e37a437284bf0a6605aa041c33104e606dc0dd8a97010630ec88683a6a22b148c211910f85ca3eda886c33104e606dc0dd8a97026e043c5e74d6582be0cc40b546fb8a461d7c2cb84fd0bba1bea1d3c0db162d020e54b8da918160cc40af8e270cf2310413881e5074e030c04180951826358e2e9825322190e9e19886791b1627d44f98d63074e11646b280809ac7002c198867904e2057c7138c411b162a5c6d48c0b1ac614f40f2846f0a2e02bc8928b171f3e304c2e98253010e44367e78ddb02e1358e6b1910188aa05aa172c2e705c91e76350879c89270acc2494b5196a22d1a76cc1291db1233605a88cca1fb059c06150fb87122b8a7b3c1651dc139e6045841d1ecd1d462b285910ea239e42d7502b8cd63d123f5c3250fd53f4e131902a9ae300e46b84ee7812a3b9a1a8c03906a13b5e23c8fd28aef008476b43538aee0d4a6f0c1ed1bc115ce10d85729be70f0c6f950f98d023932770c3451dc1045e2788116a00308848004f79845a3de2859c09b216538e671c8362a1ef098444848978c62225a71dc4cf1c75371e79a8dc6a057) (ReplayFast.packedGroup 6 0x309e6428b4b03ea330a60cccbf168e07d46404c0f83d6080464c4be5a1be07a46114b3f992e079c6604b3b86860d142138362940f39545038b3b03d2080c60c4b3b984e07dc6074a079caa3cc410490168c7f178431f49c3811e0782455c42710a339b476f842883133c540c445f98bf222ac413831310a126f679489bd16c607ac64f49bd840207a459f49b993720a841478cb493732f9c1458be48a7f14fc50c89bd03ea281a29fc53f141a08044dc453f83d607a44e145398a723a9c59d81eb0a7d2cee7538c9b04022cea753c203040a07b45984bcb9f7e2f2a6d2c24518bd09f62af86a1004e09f434648338aa61a9c81045f9915620ca198c3310bf132460f58bef97ca0a445f74be3807e06ac6d24bdb97b62f8c1478c9097b70aa41488bda999f0aa46674dd383ba076c2a48dd29b3741947024b2d8baa196c6cd45f98bf22cb41058ea6965b2c540f98b2c9f7f3c840f68bd29c9315242a58e4903c13d562c48edc9e5707cc5f64f2197c22f640ff8bc89dff097c06f80d3215d39be2a38e6e9a6b048c1794ce98d661a043734bf785da34d417942bb986e33a415382a519fa0aec5fb4ce9986e0a346744eed8f1214aa2fcc331184e321c0f88b4c87ef15bc73083f70bf13b860ef8edf03ba04b427e48df914a237c4164ed983ba40dc0ef4ed79dfe058a75bd00f0f7a385a74fc3251db139f602b841d1af539862b78033069d37a63218e7c9af7025406346658cca19ac1da4ca58cd21b9a234c41d08d12b0e5638aab05a62b0a358c1cf20ae1dca222c4450d623caa619c19b058d14b688b852c8b5b15942e785ad163f3fac30f4a5d80aa164c1228ca494af132c7ac4a1580c23d52509c049031501b6036860c8acf11e475b42ab8ace0aac52b4a11859635ea507c2051489282e4f48a5f08fa294a4e8c24713a128262b786470b9e0f542fb4a058d7e297223ac17908ee11d42ed85850ac127ae12181928e8f11cc25784a521da42e402083b48acf0f443a344878b22159c24349df83563f724e8c595032526de29e86f2933f1afc4d247cf84823f1a0cbc7cf163e27ac0cb8a0513be26dc4cf8a0f09e2138c2c28a13080e08141ea887d030622523e7cb1f13d627443e789fb142a00fc0ea81ab14160a4450449fb88ee11cc86b49df827a27424cfcb1f13d627442c589fb08e62c7c4f58dc90f9e0e7c75a89d109e2138c202822b0f991f3e4e88b1f13d604e44ef87cf136e01141148f25055228523e7c7cf133d282e23b8479096212cc143907b050927ee02282291ba127465058197140a2c7c4f589d1136e27ec6f480d9133d27ee50584f51866274658f89eb008a11cc23c80f90542277a3e7c19701b228120cbcb1f13d611dc23c8197043e282c3e78287051628223e7c7cf133e2c7c4f58197044226dc10f84f509e6274417941978f9e267c58f89eb032e3c9c73041978f9e2c7c4f58a151d3e3b5c0d481b713f628442b390771422164c4cf8053141e0e242d88799030a065a76bcb1f21d227aa74fc7cf133e398608789de8f9f2c7c4f587cf163e27ac6f484f509c6088410f81489bd300fc70e4ddb8b261b1a6ecc53d1e8936c62b58d658b2616ba6a1c38300fd34ee1238fce9807165c6014cf189ea30ce2718148980711dc23a85791d3d197e32f8bf98baa18e258fc29f054a2c7c5054bd788ee11e416d8286963f04e44ef49d1819a03644e880831409244601d847508f2022c4884b13962627dc0fb89ea962708240f78a1294a3278c08789a48e9b129482d46218b2a3f042a1ce150c4114fe0f48b5e8a7314e429f8b2d03ee2d0a29fc20d03f231f229ccb4d190e07d46624331866207f410281eb18310cc61988b1f03ce2cea198c1ed03fe2c4a049cdcd21ca3812041cd8b0662024c04190ff0cd21b7c37840839b16024c1ba85390106057c8148523066205ac22c90270a760eb42a180572126418c0da86690dbe0564138832b217a0c2429f891b1e4211cc6f3409381262f5a155c3d514a1024e29c8d8b06620aac37986f90db21b7c1de867b01261d32155cd8b077a14e4198815f08aa0aac37886730cd24142155c6df0126362c36c85350dbe057c29e842709e20aaa5ebcd650a7a057c19890291d2224bc49b844317ab01cc6ee495f87163ec23cec07300091d1e1e98a528e7b022c867453982be0cc429c46fb889a11444af46e588e6411a371c15f02d5006e00d8021018518c60e782db1309182603988428a7f0cc4138815f046e224c29f457581fa01cc38f45439d8637e41e2908e8a7f0cc41398271010608dc77381c28a6b148c257842109f911ee04a80c2874f145c20240838cee020a1cbc137039f14d47308bcf054e300a041c33104e2020c18481ce85cf005c00e80c285570e5c0e9c3c50185073e198815f1b160cac0e7816b055612bc0e942ab82be362c1988083039e0cac2918133028211ea0e7c15f06620cac6c584f1078a18c40614083866209cc0db82711b52362c291815f010604dc09d812f074e0aac19482e7046e15e40e784f1077a379a0e7c32b025e04ec0b5853f095e073a29fc52308f71b6427e42e7825e04ec291809503c603942f18ed709f90aae041812f02760cc413982711b52057c6c5852305560cb423d8179012a0b9c16f81d901863bc402f82c50aea1e7223dc15f06620aac1d38083026e)) (q (ReplayFast.packedGroup 6 0x12fa8d8c0ed050133fe6838acb071233fa8d6d1b1235a46ca8dac1eb16b53d060518f40a14b145c85251b1a3622be28d9cb9f01a233028d8cb4301ae2d6a782c0151e0946be20c90b2a35b03740678bae9c8b145c7224e25811e38928d5c9f3142e07f44e051a996162d6423e8b62a2df45bc55a8b4301b633028d3cb0b051e2d4a8d2d0ff0189468e0a4811d02d546860d6857f0b8545e634090389c1f08647fb41a38346327e64f8e0e9efb458c7be8ab4875706b41d5803f207545b61268a828b8716742e1513b83ca077a884d16d227540b625e91089cf72ecc0f68b949137159444d85d11cf53df68bc8cc09bc7325c7be8b5a9b2f0e0c23747a380b21e8a122c2451bc6376a11dc23b20590e066cb838084b3139c12c4e9b89ce3a6a75fc4e91d7d300623e8c008f530f9c3d441878afe061a7a5c3791e95467e6368c9704a6342a6d1cf3f1b4546761538d0ca337162c02681d504d237428cccc4103e632728cbc0611e9546568ca8d0107162b228cac385070e2b328c9c443088e21da8c4d1891a1d464654b8acf03e62aaa8c7cbf1185a0a3c5e74bf1851a0a945f85181a30234228c6cbb315f2082c5bf518b84162d5a8bfd17f18e1462661e81f3193120ae466882aa30f2dfc0f98b94810302047a551859a1230ec1058b5aa30728f48b05181992e07cc61d517f981607cc62f4ea98bc23aa28bec1310bba3692049c4cb012536be1ea8daea27744ec5a1517981aa2e7a8b7d17922dd07760f281dca1ef43dc42d517b8aee0dbc0f14f3f8a4e3cfa869ce5302c5369609f90d322c108ee6d28b9504762e2a6d2c23f1b4945e606f80d916b545de2cb857f0b8d3f7e7db85e101ca3f7a8bac6e50d2d458e8b18acb01ae2a0a812c13720490a26175868b051145ce3cf82c4a2e302bc7fa512b8b2a44aa8b3c095039b03148b381cca2df29ac06e8004a2db45b453580cf150545b606980d915f145ae06c8b5ea2d3173c310516780be03124f1ca4b147611f44f140039b7e000a8b2cd3b048e378a64fcc9f048208fc5da50cf8b2216546374da18ae2368465c44858eb635a4867812909090da61c18368a2c7037c0698bae8a8716542a18fcea2c304fc09884fc8eab07c43aa515f8bc20d3a440c88108a221fa7cdc7550f8f1f1c7cd4efb8a2e38aa3aac0310ea90d3e1098efa832b145c17740018f321e6c0c28767032a00041a7515d843237aa783c03f00b606ac03c407d80ae01f22e2c3ab0b89198e2e8823b1e0e26022e2c6630b89456e0308d7aa2b308ec6d8c56b0b2636c43cc879b030a1cc40ca80011a55455e39b87851f85455601d8fe68df7111c37d51538476164c2d787851301385669d8e1518b53f0e3218fc2a2a3084404a82eea29f08447364daf806636bc1a7504f83ca413a2e2c597037217128a6c1e50c193a962c18ea4a297059c06450b78d6e42da7f0c38308cd25fe20e8d7291a7079405846198bc6205a30ac6190c2e185230cc97f0c32234a283cfe1107602e441244c381e6130c28351498bb603946f281e29a6f142c69b4f2b81ca12126dcc54b1b713c862f186bc97972f2c79081e71e5539a603984c90eda1c84734514783ca09c28a2c6ad08e1185630a88c89bef152c6fb46d3862e054430d86d29a93352461f495592aa17bc2f8893892ab25542f98934849f093c63e514389ae22e2573c2631c5d2b1654d8ac515cd43ce87986170c2a22c2879d0f3128144761db911c9cd339a429447698d4209ec3b44e8188b63a04822514192a617b449b4c338d4e30ca76bc5271dad40d60c19034a27f40642dd86270dcd44f60c18238a2772ad40668b9ea257065470a861ea2533b4411c51278c020ffa88ecf0f05e51d46321875098b7165462d441789e2105a7a9cb3b1ea540be19d8e2e8537003414d4fe98d4a40ba016c02d1b7939861ea8e608aef00542bb4df3808e3fa2315c45b1be5045e27581168c4f18ac313862f06c6158220bc4e5082d440e22791029edb16047b64de98b2237a288bc6a71d011d763ae83b4857f066c15f4e8189721a847404621881a0974310510d825a0f0470f51018f9a3dc2443c887105202e442450f184ee403a7c2c62903b23e12876c5230d4e43c2871ce2b1acd437e03184251af530d61db8c34a1ab11cc8718de69f0f17fc7c3507b8eca182a7dfc50f1f7d019e03382c6a0ef13d40b1506584ba38ca6b6c5a11ad9416e22a869c80cf12fc2d380669e333c6425f505182121e7c37e90d4a08f1a444c94fbb8c0e3eea820c5f10bde25d281ac5470b7640d281bc50f2043115472050178d4a1adc1918ca49fff34fc1424ff98d4a0c9c7fc4feb9fd63832707cb9f1c1e31f27f5c325097a39d27e5c3e307e613f20b0c59102c13f1e2a985570c713efe231912a9f0b0f0c2f345558aaa156c31c4f6389ee13e41784ef18c92330a717c3351de114b628286af05fa14b224bc14f0f12447424b84951c5d3cc627384f708013bc619e8cbc8c0317ec3004eb987de08e2490cff70c79024e7b18093124240c2615c50f1c551dae75c84fc86a71dac1a9418b808a062a5f2c3630a463bc2591cb2317ca07ec0fe8b6297cb3e146644b23988630ac1008b22967f437c5f281ef167d2f965f28c3a8d531a043544f298a963ffa78ac1ef19013a9e55a81ef1551395625484ab0b51327e64e824d1729) (ReplayFast.packedGroup 6 0x54e0a984178dd60024222831f0a0a38243c480cb082e248c6a388d4882f1414704878b0f861e2406584c708a2105c456877f1189105e07e80b51a8e053448984dd114d0c7e28a847306160c74375831f0d4a149409186b7060a42ec85b86e517ca18cc20b88f1021215147f490451fba1bec43c8ddc888b00242828e090f1e1ecc3c58d5d098e0c7437584452176184c28c898912de441446744458a322624222891891e3145418f8f35060a23c480f80ab217923c618f830b20221adc13c8df491c311cc18586eb063e149409190110d6e0c1483a836f217613fc0ec80f708e2151c7c9431d82d20c72453c5ed0d8120be223844d11d50c760b288fb063a23fc480882e886b02bc72d8f8c863b23ec47f831d098e431c3c480cb11c220ba18ec8ff02461bac18e9011086a131c78990c70f12032c41788a711fa23c405a85ed029a137424e4e5b8c0a3afa470ce8111c1130e75988450986213221ace5b0d6e145c1b78e2b086939664ba8857124a396446c501da08e261a795cf2b03c5406e3278cc2a00b1dcc70181cea0073d8c74b82ec9fff01d4829412d825a0d0e1db86fd004e0bc413f911c80370d0c1a2836300364252752d13d1d493f96161811495cf2644427891d11a20c445734313862640bc36882d58522090416a4b3b8b7643e48388b3a9f873fe47ded0bb1f5238b2182c305063a1adc71a4f858a0614044b74a578a92060c52b477f8bda14b2222c77f05fa261c222896e9eb313e42748401045a0ffa7a7c4cf1f413ae61f68eb897ef307425f412d825a00745fb4eed89ae3bb271ac021002a003400e8df48587439c0c1818120b245e4765905105852cee87386750cc219b42da8b3b0ac244741db81d91c693cf62bf8f3c9e870a143b94ea5a1ce08d411c81d703b206042b0879f186537d68738df491eb131c07e88f51c113a5e1ff8f11080121261028cc08c6b175431a47e5905221643f288489d03351c4534c07a07a23a46034e718972383271dc32121cd370613288b68fcb02e43f24d7584c6216a69fc43d128134de3218cdc9857039427e469f89561a7c7ac4c099a7e0a1a603c1830ac12fde0eb8bf697e3113473447e5887a186c3f24a919b9a44a20d1c1a30475295e301900288ab143c22a46258c8218924afc64912bd28260f391588b5b16442d649558266406a049c50d012524f614f8bf09263079487b48f98aca3f0a0ccc109033123a635d8f84905b04cc37c47c9840a282220bc4eb082d1eae1fd8ea48f03007c88645ad8c8616b22aec1f91e9d09f62ae827c87ef0f541fb46c58a1a295a306c133203917ce28b8fbc8be310f449844d597da335423e8ce688e3145c87143bb864e401217cce2d1ffd09c674b8e70829f01746ba413389aa144419d813300d6053c13882f901fa17cc4a989370a161fdc3fc871f129211cc26587ab0be22424357811b0776239c4a186a51c7611c22f9c14f11f117c6184833b112218342f84271829e144419d81330de217cc26587ab04e201ec0d286a511cd17ce17c80fd09aa0cec099806b0e3e252217cc167067620fa138c1391bd9053e26a833b026601ac17c86e902ce09c44ad883f01fa24dc28585f31212053c7a1871d0f82125436245f3867624dc17c8309112217cc69b91430f8109c637484d506760be4138895b228a25220a7c14f121117c629e813d0a39135619d895888e3069403d42718266132c09c8e171ff6410c6f682711d2d1156810865d20b509c634081a580b201746bb41338266069419d8952826704e4099813d0a7614f419d8511034a148417c845512b209c41849141126e24f422490d51059115623881390266059c09e853d067614440d2852105f2239c4aa830908aa42ec4488613107e13542398e170bba17c226ace85152217bc26a87c10f9237043c088e892ab25542398c2a92ab24f4548482d95c6043c6034271912218344aa889104ca09c44164a919d0a1a5c4a580f316222a4406d8c08927b2424833894891f30cec37848e98a3224f2312d0f30c4920b666d8b4d01b62af2238c33b08e118e631c88e88fd30c548e046399fca20b22f8cecf0c71115609185110a4211541de813d1c82100403683410ab617c235ec5510aa61af23b8c1e5061917c61de8e41080236e4747806d0b0630d42ea84af0d39147622485f10fd111c60d286f087b30d6c740429988c638e432e8b3a834b1bb40d28167107d069637686e912b625640d290cd08e225242658959126e142c356851105f204f409c8e170a3a23e41a387c10f92053c3b88909061222448808f6d1eb217cc05183d90d0a0a6406f8a72a19b25642318471129211cc09981391857385c6f6892f00e64334615894308723772238c6ad05f211c28e0c3131049419e35784709aaf035c06e8a6285ef036c57b41a58dda1ba40d2853b12b60bdc134887085ef256435688e7027204cc04182f9061a11c44a48e172086419c35c827b05ed069633d86690dd21bb48e08167117225644ad883f0d5a03f405a87d11286355c0d2892f237e01cc54351c18dda21c28dfc92f088624da12ec25704ba2a8a8abc56b22ae00b28ded1bd1782036c58151bd81aa03345b85195a32a2cdc06a8af4a32b033406d8b9699ff465467f4f4d814e358409b8f4ca3771614116860ea37310cc223893ea36f087471251b397ea))) (q (q (ReplayFast.packedGroup 6 0x35f401345198fd2429c42044ff8d2e384226fcbdb0552135a26dc51315b6124226bcc911611130e2d1865e86c7313c1038b6e868b0d8c1a28433087a25c21b1c43f089211444b5434592f6111c4b64341807a43ba008c0110fed0ce609c898486671a940bb817b064e041c16442d38d6e43aa160c139026e08c215dc2c1231d08c60bc817520fa3cb418641438462281c18640118ab600442a78339003605d40bb81430c1619b40df87dc8287004419c801b061a05e40ba817b18220cc40a1828f1795004600d830d02f205ec16982ed068a156c0ba854f066600441a082bb185a07cc6ea8c8e8023004c0bc817b05da157c2ad80230022007c2a78dc70fcd0d1618082fb0fe10cce0bc817500360c34503817b05a60bb42af8adb0d610b4e00d830d0abe05e40ba817b0666281c56d877285770d0400d830d05f605e40bd82ed02ea0b4c15d434180360c3417d817902ea05ec646828d18250c266ce85cd0986076a14cc5471ec1077e2738f468163004c0bc8f0280430c2418640139032004c72388110a0a200426687fd0682145484d849101e21fe40b287d700e623d2009c01306c60d042ac854d00421fec406801b061a02c430788050dda20543ef8961014614745b5845906921ffa058c0130ab2153471c82990c1500863fc80210026006c2ac854d0c1638e44018813061a0d8c4b085190a3a11643fe402180261bb43fc40138ff220440ef86ef0036077c40c830d002613fc409880b09ae1fba009c01b03be008400980b10ab21534305833d09bd077e40c801b0a9a0d8c00983450ab20084294900903be147c058860f09b514a628f87fd00360c34009855900421534058860f0a330d0440585191005136e33484da8a3f0d8c22b8f668a33028c806450b870a2b6226fc1df09b7006c18680130a9a374419842358a7208d418644d78982446a11bc90712060d24482417d846e05f4186449b980a0a8467e449991522434418430d8936135c186849909af126c183889089871b9479144a38d6e048c2928e571e15126e24d88a10946223419190bb20ea178444c84730a2a3b62251c89109330594411888f0932131c44f90c70f12032c6a3888a893b01147aa90492095126e24d88230932002444a8eed1115126e0b288908933386c44e4411887a131c20887be882f097c20b8444892f0e541d184be892b10fc21c892c891f05e4787448b89163364670864519c5122e245864f0c923392245cd3719b51116803864d0ca634a220bc64b0caa349a1fbc1f716f50f5e1eb8af3041a2e121ebc209040e2c021e6c1e9160a11f459a43b9840207d45ec847d19010c7e1df8404863b07d463f4319812a3b7c6b784fc86270ba489b430b9242281a16ac7cd1b350096007802501d645ca161cf8704710b0649e82a105162f32135c0b5139505362b78dae81cf436489c401b82d2006c0b2885701ce059400d884e81cf006c18e816506322114185814d0dd621643568829098e14ac3c487571bfe039c187831b0da220d417e82d50d99039e00d831d02ca0c64422814d04d614ac3c48dff0eae131c18586eb0a0a1f9442c86ad10522084073883505fa0c4c36640e7908a14ac3c58d5d098614543ca871b0f1a1c843e187891bfe1ab43eb87d50a0a048c16180f101ea03dc18f88430a522fc425186c105823a2c1ea824b01cd0c7e22d862b0b7e0dd426683ad1ffe0d6c01383c521610c660a68505117e1bac00d81650fc90b5616a8e2e829b1bbc18e81650036214c42784511a661e2c6ae878f0f66053441a8319108a17b4263852c86330c740b2801b10a6213c699878b1aba1e3c3d9814d106a145c057884f10a634cc3c687210eda131c228852d0f221b342f4884d0d1e122c4218609224a39ac710414d82ca42ec414861304c61464728884d11c2211200dc14d0036264a18ac31b1a690c1628a80ab026e382a0a9c0ab0931053607e801b0a3e234405a814d123a1abc08d83111a8e1c9c394872d0eda1c5c3e98153132a39dc3e885df0da2125424f849b12fa264430988bf12e6142c26f83b92012258c0398443071a0f3407041538036053448e816506161bac17e8ae6829b006c46880fd029a26543568e771dde135c3e884950e5a1c743bd87c112fa1f4c3da8991117e25cc2858519130e054c7108ee282a701ac03988851e1a258a0a6c01b11a202d4408880f063a149435286eb20220c1485d899104f6184c131814d12e63f4c728897d0f621edc7698d5d0e32146488189872102258a0a6c31d202209e40b288e106de261c34b80f9067a1a448148baa8037006c0a68153124a1c8c24b83150a06265c18c8975117e260a0a9c20f12ea3bb446c414d898e006c0b289990012396418e86eb132e34cc00489750f1e1ecc3ca871b08a2079485d831f11b2184c4c6826320e6440c07986570d9217ac1fb401b882e1414247844504d60c7418d81530a0a38243c58d5d082e0594185801b0a321bec0a688db119e1ab424e85e90efe0b0e28a8f35217a02ac053879f07ae0b0c82543d78a2a42f40558123039e40cc59d85871d5505362828e090f16357428c87950e361dbc3c480cb01fa02d426b814d12ee263c26d84dd088e12742f483d70eff04dc7528fe504710f5e28a90bd013e0f5c070834700e637bc4b446fb8a0a38243c4886109ae2222222c4170ddd) (ReplayFast.packedGroup 6 0x2fa2249d08f01920f148048f04844b089451485410c0617f400880210456259456c865b0ce2197437384f71a96195c7ca89168457041c8d8422594520b6c2498aa7045608940df801b10e12b6600d89ca954f19b42a043d187a20582514c1390eaa28a42a086030266006c76588e71523197474986f294af035c0688a6892f703544bd42f7a15e037c17b4a29845626124e5c1330de524d61be85ea8eab006c4c7470d8d022b6a2a0c01b105905c601880870eaa1c3438587331b7e34ac2a081708f730fc43dc443b933224d421d4999888e11244c849359332270c87f84511269270e4ca8d3e9333264449990ff132b114421f893e932700fc42b498f826605aa4c6c7650b06183a4c4c18304d208ca4c3cf8b080d260e19286d9185525f62b28d6492f73bfc85780cd169125de2f081e092eb15fc447888b04691f7e2c2860a8f4f1e9c3ef8ccd03d2328a3efc2030fbd1e9e67c8c9303da32f22b7c5850dfd122e2b787a6888b100c2008585077e182a20bc48b082e194422241278d9e049a4b9c57f0cf925c62d48560800f001c201496d9f160ffa4b4ccbd16ae07ac64949638ad20e142c89106883711e448b841b0f6907960f289c28fcb07943f2430983ca0c2237fc1e50dfd25860f28df68ab307942ac449d83ca1272251c1e509450c660f2831886170794185430d83ca3ce2009c01306190c4e0f28312891f123c1864305860a0c32161c2c306190b560f282d4881f103c186434386860c324a6ca57061924f681a830c925b3d641864435886a0c32491cf3306191f5e3eb830c92433ae4186491d9c6a0c3200dc01b06192466548830c92270794750490d83ca3a3a3e9c7d30619241e0f28a28920b0794712448583ca1212481c1e51b7106560f28194920345ec18648e991d20c323cfc79f06191dee3bd830c91fb079483d48f583ca375a0c4c1e5031123c67df830c90a3079442848ab83ca22aa470c1e51c91236e0f28f7091b307947aa48d583ca374a468c1e51dc1233e0f28be2918b079476c48bf83ca381a456c1e51fed01b60f2806c9153079483f48a783ca42b23b7c76f061922860f290e8913f07946e1489d83ca420a1b9c1e506e522660f28e8286070794181489783ca3db244ac1e51ee922460f28aa6911f079470c414783ca051a446c1e51d19222e0f28edc9113079472e47eb83ca1faa3bcc1e50ef117360f285cc910b22fc186486183ca3b7a42cc1e51299215e0f28f2490a7079472f484f83ca3c5a422c1e52269210e897830c86df0dbc1864841a17a0c3241ad087061920c60f28d80905307947b946cf83ca1b3a411c1e5209920860f28fec903307947fa481583ca30c2409cf8d061920460f28e6c901f07946c7400783ca001a3adc1e50eb520360f28f2680e30794038480b83ca399a402c1e51b21200e0f28d68900307946f547ff83ca3672124c1e504911ff60f28d988ff707946b745ff8bfe0c32115c22b061908b6116830c8447088c186418183020c323fcc1e51ba10896112830c843f087c186422984520c3210cc21906190886110830c844f089c186421d843a0c32057c0af061902ae055830c8437086c1864217842e0c32108c2110619085610a830c8427084c18641d983b20c32053c0a7061909be0f2826e83b707940ed45fd8bfa0c32134c26906191816302830c8c1f079430741e183ca078211cc239061908ce119830c8c0f181c186418383060c323fbcd3d0619180e301830c845f08bc186460b83ca182a177c1e505dd075e0eb830c83cf065c3fb81e903ce27ca3fbca1703de27ba31cc1670c710a563f4829517b207d458347f1852a2c123f7c01b061a18f43678f2c8fd31fa45a081e9165d1fa610081f518f51f9e3f3820103d2299a3f3ca6903ea2aa23efc1f718fd135626a87e719c113560f48203195d0f363ef83cd0402080c5b58b7708fa2c3a1dcc9bd07723e9c8d481eb17ba11f464a43cd89aa08345a843b987720f345a847e783ee3212001c18500051f96047819514511f7e7d391a9040a2ffc681847d1a2905160a290848fbb342461d81ff1981054e2f085608027004c0a9448f8026123a1a1c01306851f5e0098c068fab004c7b543d980260f623e9c0131e991f360098da28f83004c72247bf802645ca3dac0131e7d1ec600990d28f3f004c88e4791802644fa3c7c01318691e0600991168eff004c893477b80263eea300c0130c011dbe009903c8eaf004c7294727802644ca391c013112d1c760098e1e8e2f004c85846fd80263e4a37dc01320311b46009901e8d9b004c78046c980261e7a360c0130df91ac60098f688d5f004c76d465f80263b4a32dc0131c45195e0098e128c13004c6db45eb802635821dbc013076d177e0098d6a8ac3004c2b040278026009a2afcacb0c922b322acc54f21b915362a68c5503de32ba2a6c20903ee305a1b1d18506c608241068b1a8a7307a4549451f99c2330c1068b4a896f07dc640412d8a3e40140e787731a5a1ae425b80eb01f2048c372812d026e3b7c0be452d8a5a467461d452d853e0a8c629451f8036239a096c013002240140e7877301d634b435c80f90a2a147c25b81230dca12b47ae85570aa6152c25d84b304ee3b4430790550ce60e5c11782df216604b4718845b00b2196c1da45298026145c3c0451f802612dc259805f0dfa)) (q (ReplayFast.packedGroup 6 0x1c6c070823f1bc202243a480bc8493430409e862a831305d423c84a5052a06240228f8f111615fc834884683130a54124845f08c213c425784e3094a101c827803f0766223c0c4833b0df106262c282a7032e11d42ed85b703110c0e0cb82a7854e27040f489ba854f07d40f58a16852b13d427884e3015e101c1128813009213d470e8812849313c425784e3094a0ffc20083af075a20841164029867a092400d8029060e1b3a147c9b3235500a612485db112e006c8a6860f0b0a16040e7813b0cba1bac33885db0c1e16142c08b230af22c747f88583051e0a8c153852d00522c5c62083d118710a3e2ed860f0b0a16040e78a9d01f21dcc23989628493225c19d833d16820c0c00d880d213e092414787e9062a1fc400d828f067a0c0c44b833b1682203484f824904020a52147c31506760cf444b8b410606006c406909f04922cc4646828f17d50c5619d833d112e2d04181801b101a427c1248bdb062a2d540f4828f16150c565ed833b067a225c5a083030036203484f8249052a2d0a124c01b04920c543fe4bdb8676225c00d833d16820c0c406909f03d60cd469a824913710ee601986710cda19741dc8bdb04022a5464c83d119392f6e0198c83190a0f4464443b9806607d40f58a95198e0f44661430380360cf444b833b1626225c19e833b003626f45a083031d6a0ee44b780a316130a8c26fc2a91615135e26f8bdb09ae2c240f58c17851e32ea5f5cbdd03d62f9a4b0cc1903d6080464a431d92c20c725aac7e916a52c2626f8b09051e2d5259acc1903d22cd259ecbeb16792e1659c8b8516b92fae5a781e916c12d164b48961168926ce4dd81fb13652ac6660820718452a760e780eb0ee52a5664b91b519811bb654e81ef156114e637681fb0a722a525efcbeb03d22f7a44bcf1d112e2e6609e83969667065c0f48a1e912f225c00d496da09e25b24b0c20103d22cca171c33d00360cec5cc82e303ce2d044f68c170b022b6c7658d2f12c1305e19e833b02622d02609c6550c9243846088cc6980f301c47e4c1183de30a2171c33d06760e5c5a042e185c60b846974c0787fa45325cec0ad108d2e6619e833b0285211e0548026904f10a4215837b0cd218da135c26b104e02e44234b97973a2e643248b9692c7176c4b188d096cf311c5b3820719f130165748acd03ee2ac2017c649005d2fc67ae80f8930f2184269898697d3152444540798f4601e2034c4b3095e11e403443f799ea461c10483f6953f460454f81f70412305254fccad03de313a549ca9303ee2a7a1fbc3f719e92f965b781f519592f8e5f18b39041a32ba5f1c1f703ea2dca5e6ccb11a2607bc62c4bcb90c20b945bd454d8a9a46225d5c5db0b0a183a5c2c1e916952dee43085cd1bca076a5bbcffd08ba03221ebc3d72319296600e800f11a5093e1278cbc89a723d400684d28f5f186c20847278d9238dc01346a1811e44ea315c1e71e3a118a1ecc62b08e6133482290ed0d420f6439387ae860b05dc52c41f1815e0c120b8c1f102e12dae0f88f9a804b0074012431385d60c4a4a6c269129924f6134893c91db23b45a04b579f12050a3aac4310ea9295e06a8a56940306b479e4805866620124b1c68b140123a60bb896282a705e40a943318bfa23a2119c33104652d06796822e954705ec34285608f2f00443cb44719f9211c2503c13f22f9121604a84848cc707b433147d381561f4a3cfd0e70f3d18f685c8eb51d8208e631e82389407024c07c427184e208ba478c3b71be21582425c32d1d45156e2a781750ab6183c50346ed9d4e2a52231c19708c607a40fb8a2688c7285c0f68a4484ab096c12a8aa28233059c08c4455808a00fc8b743199e5a09c6339817c82331bb423183bd0a1e04cc08c8e4111e21004339865d06323e2c796411988c60ef42878133023210ac334865d1a9a22144008f8b140d0466045846308aa09c41de850f1ffa40a408c82e70cd2197433089631a9a280c4428f8b0381115623184cf1aaa0dd45a083b52126115218cc50f08c6148418c4271877a143c13846ed8dda05a44ac482b909620aa466c0a901391bb637686e912b6250c41f88cd11712c4e11a88291e59233635687d181fa1f42425c8cd109501a60348026800f1c147c78006953302bc302840294b3245c4b14a05870a0e2c55681ef1531280e0b4887094030bac79049f7940227bc4fb820313e5280650081fb0412289a500ca4503fe285a0f9cb13032e29140f989f293fb280450186bf13f922ae27984f114b22814520431990c222ac21584af06fa056418c4b5180ae02c2597c861101e1d7a52dc2f7000a296c5974b418cc243fa182c4cb06092cee43082ef095e22aa597ca5714fd25ee05581810471219e4338cda85ef25ec17b4b0f965e2cec5878a94967707fc1018a96965f2af454f81fb159d219e1048c2290cb21942218866961f082455a4b078b6a3a62582cb6f04062d224b9c7f9209e25ca427c095109e1d6a4b1c08b00c2009a017c02f12c52b9e36082f494b71d5477f80048ed328dc14789e8865f0cbc19d88e6865f3e2c40686971ff640e482c906b065e04cc3b8876902d5296652d8a5909f92b664d189a109f928965118a2509f92a9e706816a8eab3bfc6ab41538b2e054a19cc3390ee509c60a7827100f5053e02b814e844b08943aa4a29999e) (ReplayFast.packedGroup 6 0x1444890448b97660f3c5d6447da13e34d2237c045122508265e6831503ee082460d4469827e1d946978da4882b21dc2238874881f4644549820903de2aca1d9c67b0ce60d8a1a6d09f1b250d2654e8f42866f04fc44c4315a3322f3217ccb2716c245a45af42c596ce0b14106820916310b168c58c36855b1adc379416382c60be411542ab8596380a14ec33d11110a5e57b8af903d22bd2147c3011215081e14791ab0402081c4f74237846e2d5a14ac775082908de2f085d50285085e05784068313320c1688cb6830f409c38a8d508297015c01341478e5a184c4f8402b867a00ac1108f7f005604f4239802b0442052c0288dc909e2138c09b8a51028e07dc0cb90c111120ffa0a3c02b026e052c4d6810f13d100ae27a84e3031204cc0a4847300a23724015814b030e051c0a6c1b504e5051e024821708e601446e4802b0296061c27884e3080e25bc0a68175028e11a48a382730422060c0d482ac828f052c23980511b9200ac0c38175043e425c0a3421f835209ca10bc47300a23724015814b030e06dc139418980a211cc6e4814b005613c4271840712de0534237818788e613c4271840712de19ec0a6c2ab138a27241e789c68297053427a84e3029641e20a6c673105900ae0158673029a0cdc416414d829a00ac27a84e320f105360a5802a828f13d42788146829720a4111402b88e611e4836802a828f0274034402b8056053423980511b92051c110814b1116278c2a481f7069e065a0a3ccf100570534015847300a2372423b8479096212cc10f813d1a822f5c1428197058e07e40d489c51362051c23e89cc829b00ac23980511b9209246c48a0a82972364110402b805628dc0a5821f0ed20a444068a5e829700ac51b84e30a6213d4522814b032e0524108880d0522103a0a5ca45146e11cc0288dc914a613c4271840709ea13cc0e483b305a20bd400d8236805713c4271847300a23724298840709ea13cc01581a91b5a065c0a582f50766061c872814d031228ec1458a34831306a48728dad032e00cc1ea8297091628ca0a6c47300a237240a641879b5a065c0d48cf10297087c45090c903f20a72015c14b02720d3427884e308e601446e48531080e13d427983490422065c17a89fb005605364e289c1137e06241688702805713cc27a821105ea065c25884b3058a13c4271847300a23724203802b029a1abc51d414d896212cc16283d511e500ae27984f504220bd423980511b92065c0a68087052a27f418a82171ac600ac27184f50422065c0288389070e0a5c4558a3d149206dc33c81868693052c25884b3058a13c4271847300a2372429884070a8220341a4820d09170a44525434988e601446e489c5031223cc1a488ee869b052c27884e308e601446e48531080e06d44508d5b036a179c872847300a2372427a84f30422065c17a814d069a0d242458297137e06241688914891711cc0288dc90ac50a5e0438da70e161c446df8611052e122c16886bf1471179e872847300a237242f38a3a8297138c29884f5029614c427884e308e601446e484070bea087c67845f5896212cc162888f0bea03cc23980511b9227944f3899d07aa0e2447545f581e626c22a0ca33041a26fa298c17509ea13cc0228531212204f417a82f11b5a023c04180688a6304dc29881970442011423980511b92150442b8a0a8a83088409e81f70a8114c6110804502ea36b404785310eb6152444a80688a830884022847300a2372442b89e2855b12bc25882ac87670ecc52281f91381103e4e6820d14bd08a62b285930cc5014602884731d6a17d47c5822909e2138c20785408beb01447c58051009a11cc75a84f508f203e440942a788e6065c231836d054d0c564cf89ae829b0c5451d814d13810c5625884b3058a17d435f86af062a18ac4df46af946a18ae16888e28beb295418a89cc8bcf12c425982c514aa1afc47f4563947627041ea887c8abb15744e089c9040626ea2aec55d141e285a2aec201041a289a1e8c1ad10310ece0fb81f513910c5601983d50aba3982183c0a7004d0ab62d482ac852b06241ea821794aa1afc51d418993821afc4e6405180a206241248295007e085c42b904f055f0f4418a89b10552273210bc24900a20e0c23b847909c60ecc4fd8225042e065c4208287055e0a740a6830688eb027401343b3849201446784295894a12bc1d9824900a213d42718149052a227c2df833b10590f464f482a914bd0c5610289e1055228ba14ec9b1139a0a744df430793d2297c14e8a36855f29544f2829d14690a5625284af07660144124801b09c613d40a4813310e216fc37c424988e611e4836418988e611e483684af094a06241d983af0cf2223c0db801b04e50536043814c8313014427a84e30297356c0a44051895e129409b8051200208847bf83b280a3062402882490035014678e8045031205d427984f108ee12bc252805107660ebc48785bf0afe1abc0d6888b0432179c6ec80a700d101460c484af094a1c941d68249045243040cb8175122201ac78e8045013e0e0c23c80a7004e0144834805b213a07542b1853d02d6052c14a89e1142e0abc5174295852a29144f482af14bd0a5623982950c820c1c4e789d7055e2772183c5d109ea138c6f0874b0c2217d44fe8d8d11550a56218846b10da102c7c28e4b0f2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d26010802d0442358c0438b5e8cf300fc83142eba2c20bac3a4402d804224a4638890f0472050c33c8a45148e23bc8499089159e1f9401648ef804224a46388679121e1c4411c81430c5623bc5228a4702b604fc17780af005a46bc5678057122924a60108679121e1c4411c81430c5623bc5228a4700c21cf48ad815b083224568b087fb0c320bac3e9402d8042243c11c8cc511de30fc69d8d310059243e477829d00363ecc485c43112a923fe1f78047122523ce19e867704e523be010867911de2b3c3f0c02100ae30fc6a482a500222ffc01e80eb0162052c0be42d7804230fc0b68dbd1a06343c3f082a5074a0b5a477c02111d734243f480db16bd238e06f8d088fd3008408787e8805b0084016487b86fa01ea33cc0210cf21fae61f82a50fd304dc5ff402d805a343c6f9816d1a0519e60108bb316be1fa43f58021047221ec33c88ab8376228619e827290f700845af87eb004208e443d81af113f0cf46bc487b804230fc6878b5f006208e46388fc10e761cc414e8dbc90a70cf413747eb819a2b3a16bc2d717fd1fa60108bb316be034468447439b9a3ad443a87428d2700843f48d148bab2eac08c85728963008419284b309621fac73a41fb804207ec7bb4581804221ec4068b410bb6214c33885810c1e081c7f8851710c22254418833b0d06122434941fb804217540fd82011635225e010847703ce05e42ed856090f700844068f1113da079c44b887b1133154c56d48978bae17640a2487b8042203478881e713da160430783e9028a1a0c40ac0110ac104e625881388a6b10ac21381310a6910568c98415089a21ea33fc0211539141e0108e7b173d00062c980010b5d0e5e06a840e85d300841cb82e8861700841854309811e0bba174c021112e05f411c8861058a19a433d816705d20f5c215850685d3218404a881116ed0b16010817d112e0c2416282e9102a076c3ad85cd01321bcc33f870285d3008418481cf02fa08e44308897136a226417582e90de63294258813b09f922660108f0b0de50c26010817d112e0c240ed82df113d0c2601081cf136a05f444c80990611226601088990472225c80b86f2913f1bcc74f816a913300840be801d11320ce217cc0d105f1226616f8eb103b9225e0108b99067a08e244ac4e909ea048c5bd4881804222020fcc0210286023c0fc48818286023c3fe47bd87061ef20a5c03b0116052a43ec517130d21de6608ef1198d21d62558ec490cf0fbc0238822825700744308b7b0ff604ac27e48478bb6182a0e7c021039d20ce6f18be5041a07dc59b482d98922a6a285c50b15ae34641c48d1c8a17142c56a838b1a35142e1c3850a8ab705e42ad4819811e06523fec9f913ee0652119c08f1132199c11986f48fe331e463247e9999208145b147af840229ca3bcc203041a29a23b8c67508d91dae64181f71981134e10181f717b1134626984d08e9707a4559465181160732300cbe103d22fb22b3c54509aa080c0fb864f190515162a286532035151668386511981136e6628d0f0c96344a268d12309a2339a269d123040607a465944d183ee322a14bc297172607d45cf447d990607d45a4441b970a303c61343b980ae11ea19dc5171d2d0c76336865d2146180218dc2db1e3a0892171c969063a2d1216dc01b044a00a416d8f8b10520b8c48184d3067a006c01089bd16120ee44b042e3844a006c827800f105200841438285063611f4269801a85b7203434290d71f16136a157c8811f6a10fc4c8422585c6006c16d801b044a176c0148517067a008478882ae85b70bac2e642af9fe2081c46842338d6e1de2112c33d0042050c11c808f003607e64fb89f90e95008619d802082ff00fc8274141955a07e453740218042263a09ec5d122a504e6257847712e104ce8dc8932804304cc01086f280cf02e43d74021905a0044010847311ce21c43528327020e1514619811d0a2a0eec3b5813d21761b9c3b886190cae08944c44021826620b403383250d6e04a434b88e710e238b435290bb202e041c5488021028204e409e8545055e1daa033c2db0ee220b42b3822b0fd225943f889651ff201843528141023a08942938011046604cc3b586e709ee352c00e800f122e05fc268841b00ce09a433e476b8a4e1b5c317876b1dad1fc614182810d661a2400b801d1e6e1b9a3f4c32711cd1f762358a5a8f1f2dbc5b6864316e11b564e189951321104e1be86c085bb456c0e04233867604cc0b58233067604cc37982db9d3a239a158c1230a2e1e3a119c33b0266272c11982b105ba0b6c86d86f90cea19843368ec91f3a003c4b987dc85631dc4119c98f023a272c01081330df2198486d8225027a0504119897911cd08ce330815f0562104c11986d50d661b6435a828314024182158c0110fd21b5435986d90df60a0c15890608fd3159c2928c2a8fbb04f411947758d0a3932209c6e7082640fa3b4ce2d1811085e28b82168e9704fc1774749811e1ffc3bc91608e5b2fbc1548c168e2b12ac16a4711812a022c119432f865e236411a470b8d4e16a425d883285931b241644703861e104c46f422f845e452411c46bf8a321262357c2a3052232d2315c17502f2050a308d0b509f917d61fa914c8bcf1f74433820303f6313a2eacab11691125624a8941089e24a22b1c5171c0115064b08b348a63) (ReplayFast.packedGroup 6 0x4a601081110dd218bc094912d03a209b413482e910b229640ee83f71f663d4c01d8021072e2a7a0eec525011e0d3c430814d8ff622540a641d180421ba4088812903ba050c10f86eb03a1087e31780e5085619d40e341dd8042050c047912d0c5e149448281dd03c603942f18927095e45820eec01b03a318bc7f5816a834f21ec2164129804218bc08886e9011604a4134862b0286069c861833103a2423c706893d0cb5074686181dd04d207440e041dd8d6e3d7c192889283a30cc400d862f0b76196c55341a7804204a413481430222022c31780e5034e424c39e8ffd0cea07020d3c021025209a40a1881701ca1864010862f1d26155c134862b022214944bd811d0faa1b9423c8699028a0a0c149412980420444317840b0d96190400081290eb60c540a185cf0cf619dc54f854d0b2218743d6870111f20e0c1c5840f00763a42094c08b0c5e1adc094902911a6048c2f94129804214947848e9f096221841754111804208e40be826910c219a433d81110856109c3ad80951ce23ff2088c0210dd208e413482c502fa2184292811101921d6c40181290d6e0536372869882230084374823904d20b140be88610a4a04440ee85cd03b61a6404c86e4822300841eb82390dd20ecc33482c502fa218429286410d6e405c44a86e50d3239bc89d8015034e0be205ec247225501560108f0500fe09a40da880b05de05f2016c6df02d21bc2005c0311b790006010800b198a07445d980cf16be08cc057802103a22ecc0058cc5019e2d7c10f82330432326c044823f0222034c56780011a261714687814d0cce00b4235840b1e0e31c402a8ddb0e7e1c4c88980bc846700840058cc5005a000468981110cce09846e0421f8042002c66281d11766033c5af80d3159e00ec0a68111005a00046898a45148e050c047821f11a6145c0988232843f00840008d13001633140e88bb3019e2d7c088814d0cce00b4522821f026204fc75786f4843f00840058cc503a22ecc06780af16bd074601080011a2604440a68667001610747a2846d07960e0c0e88c3f028608e440883ef08a907460108111001633140008d1303a239f44088acf043245aa0e8c0210002344c0a681110cce3d1420e80b3005a002c6628a45148e08d40578265132225040e8883d023a3f2c20886d712ad053648581118042002c6628d0901ba035c06f8b5f17662b3c088814b82ce424a088c0210016331468480dd16be035c5d980df159e00b40008d13148a291c0888967004204fc09885dd026e18ac0a580570076022c211862d22c242243588125122a1a2c7488f3b028615840d5858b0fee0ffc46941118daa108c8b086d70de900b6010800b198a0004689801b005a204411a81650222342406f9093159d044601080011a26107404581651f5e0cba016c0210016331400d826504c200046898a45148e2ecc06980d7019e2b3c6848b5f007605a40988137066e2ffc35586671322044488c88d680170cf4010800b04e62b3a005c0210002344c0a68bb3043e0eac5af802d148a291c06d8d090cd6107471380830c763f1c772891705ae453c04a90df1af630fc29e86db00163bf481587cd07060f2c1cd84559ae2340a16bc02119f231c464d8f0910360a1c4518cec84e700840a68bb30fc200840008d13036a19a4139414d8042087c1d58b5f005a31c40008d1301a201540668d09159e19ac0a680210002344c3358b5f187e00c413981bb1a1e0b5c397843b830a393a1d5c21f004208843f5421fa28e008400086691a2501f608f8026805b00840008d131f9a2b3c19e802d0cd6087c03e8bb3019a2d7c01080011a263f34197c7e9159d01f601085a31cf225fc0be402d804200046898fcd11d62b3a000c3ab0042331419780011a1200b430980dd01ae037c22a8b5f17662b3c045846f00ae208403e867d0876059c8d28e90875700841d58acf000223aa1d5c32f1efe00b2197c02100023424016832f16be0eac06e80db198a2b3c0da8678875700841978b5f000234240688bb2865f00840008d09005a0884662832f01ae2eca197c021005a0884662821919360904022832f159e0eac6879063035631c4001874f1fb10eae392802c865f00840168221198a238c000c02100022b3c2d88cc501b21fa45af407d803600fc0ba814b08de3a4487f8916800300b4197803f1d2200842d88613005a01f40dc84db1a1e227c638832f198a1d2464d82410ba608d41c1839f000101f6010889f18e20cbc02b85b1198a1d2464d82410ba608d4016803f0c2601f48aa8383073e343c26d80019a0615a40009153079611ba197c0210b621d2464d802d007e33145d98089065e31c40d5903b07560e0c1cf8d0f1a0615a47e287991b7e233c3e7432f80422ecc6628c9b0ba600b42ca86c709021d0441087851a1e121c1978d148e93008444f874918e1227e783802c8e930084016874904322d7c2d88cc5113e033c5d9489f804216c40168749113e06143a78cc5048e00fc309805704ce136c0dc8fe6913f0084662859513d63f0467c8ee717651d26010802d0b6233144108d0f0e9206ac638889f1a2a121c3cc818513a1227e4c9802c8e933e0401645b1805a16c414e82108b6300840168c9b113e06d40db81a9159e343c63890cf04a61d247e787410f0a23bc6818569071216c2477cf8b0059)) (q (ReplayFast.packedGroup 6 0xbc2206c021158d0f5e0108d06879f008456643cd8042330a1d5c02115a50e5e0108c608703008460f437f804233021a9c02118d90d460108b5a869b00845354337804230ea197c02117f90c6e0108b8a862b0084552431380422d0a185c02115690c160108bb085f700845bf42f980422be217ac02105e90bb601082ec85c7008464e42dd8042325a16dc02117290b660108c5e84eb008464c426d804231f2127c021155507860108a82825700845cf40298042006c00781e1024600a419a824f027609b46c984ed050601247c584a31ec609d409580f884eb008409d8407101a0b5486884a920d61bbc13a820d0cce119c427842e84eb20bc47d426d809203ac07c831305a9093e01081231f1605241a685170a2a36241e6896f0146093c15082a31621093e01084df0d2500a6010801b005220a42b1904e83c3008411a82db066a22f2007c0210036078419e826d05b23e2c0b28335001e00a4414831b05ba145c85282e30ce217e412784d6801f09d400742dd8042006c01488290aee22a216cc0210fdd09b6136802100360cf416c427586020bec48f41e18042006c13a833d04da078416ccf1d026e222c46c854903ca0c5426841e18042006c1368f8b067a0c0400780290636413c414800d214a22a433884d7120640e2007c021000208d400781e111c21fe2136c33d00360894136830a84eb0b74492801b05f609d43758997001200a4820800084eb0cd419e83050042006c17d800105f2078446a82750f4e0b6446e4305801200a216ec2dd060a0594010801b106e0bec000833d001e07843fc88570a9623842689057062b0aa4162430585ba0be600d833d06150b7616e8165106d0b7600d82fb02ca0be400d833d06361974338826d1e3a0b7217cc01b02ca240c42a833d063609b42c2882904ca1a5439642eb80421f7c2b985d70bb214fc18184fc85bb00848b7849323590b1601082c500022f740f68be685af0b5c3a58abc85af07dc1018aa8858b134c30042938a56028c3b142918ef22af2106c291004208344248b5a841b083458242918002336c1008b6e850f13bc44a428380421572139c02116ba081428f41e18042003c3fc854910ae07840f284d10d5e07b41488c8c83c3008434986af052208145a9400f804200340078045009208d40f08557050e26e410291a684db008415d85810ee5093e00d87df0bae15bc19a86e70e2a223211fc615132108de1e090a0843f00846838cab03de31320eec02116820fd40a141d185420a7c5e981f717910686090913083230dfc25f80650b51063e3348bd082db008418782ed11bd0536010910b1025051632b86f2825300840948b9501ae325a094c021046a01140948c6d028a034c5c5414581ae0512094c0210252008400085d10aca164c8a9866309020e0c1e58baf106a122a0a2c0211716277c54141299762035c68341118042093c630402f805e1bac438403780422b445658a6b0b9e3cba01ac0210dd208e40a68143005e000479d8037006a3ea409440358d9600d40d088931f7a186474940358042006c01a8c7318c2092c3718c68806f008411c802f1e761ba40a686cb0002063c0888571025200dc6639115156900de010801b006e2b44123885a806f006c3208053017a1b8c0108cfb048600da094c0210472053400d862f01923fe4473411180421b2c3208c1f152e014c05e8c410cce037c61d40bd8b9e02f201bc05319721cbc0c28190806b00843208c7318162a942e78cb91b421cbc3c186230c3e433c219867518d900be01081110dd204a4017862b0286023c0a6801b006a08dc01b897b024605ac19287b0806f198410f403580420444094802f028600d410f867d03a21ba40a6808f0c561b2c320800112f602bc8598467070600dc0a2839f02da07745bf80d3152d077601081dd1762034c56641dd804215c42e7859111f21e643cd87830e62187c7d2916c82db008460f8cc322ae2ad20a2c021070618ac000858d028a307c65f8cc302da3d2447c41458042173c36581dd049a051461e8591163e23e20eec02103ba2dfa10fc96705b907760108bb1175a2edc3a8869106a1051601086cb049a05140b685ad1a010516010824d0b9e1494365872f0e6e1e0c3c2861f11f2163c520865722c100de010803700ea2a7401340378042331c0e08ad1060a034c5da4035804207443748111005e05340a1862b0252149400085bf0df61dc405790b31fae00d45248d0b1882345c6828145079e30041a94035804204442df802f029a02bc7eb8129028642cc31586fb0a4a19040008035006e28ec8b0403780420f3c8c140358042173c01a8c4313e630ec61c856d028a00dc5e783810f4900d601085710bee1e943998dfb02da00d451d814483a30084094802f028604440a680af2166023c29281d103c61adc091917483a314942f1869908e645820a6c0210286023c29282e910c2053489d402f822209a417481dd004209a4174826d0252044437485250d96190400081f30cd23ecc33b8315153e15342e785650b2207441e5821f081e0e2c01788f90f321e0c30f861d081a0fdc0649197023a145c119895f04b6325464986d9112108ce010917e843f008400085cf035e259c1fb862122fd074601085910002173c44e83f7081a188430e87ad0e0223e41c1838b070a24ac20781af18d5) (ReplayFast.packedGroup 6 0x4dc1b984210a9612fc02f810b01da0aea2a5c689057510860098781097d0dce11686030d2a073a0acc03f0ce608b40d3814b06fa0dec3b78159084212bc290851109fa04dc2a541a7801e069a0a5c00f08ba00fc32e8673085a0df40a581a79eca1f6a0a5c4bb045a180c09b814b0fa503be55180ee829710240e7403f88ba00fc01d865d0a7200fc32e814b1c6100fe1b9860308ba0464339865d0462069c01f85110a7238c4779900900ae0f1436886088a7301ec748837d0859069e33986fb0cba0dcc2fe81a7001a00f429881e2834f069c02b816708f5069e22e8e31034d0dce22e86730cba14dc118853906e60c6229cc23108ba04642908585007e175430783031cfe24d43b243738bb644ec1b9800d003a3d4a137c119101507ce0f984e909ea13bc27d83e704de0fec2fd8f8b11a21bea137c3e704de13667c5823887cf07cc098800f0ce607cc4448ebe84df04c40f9cf8b03e60f9c339811904de0c6415686ce87cf3e2c0f9817d10c20e9c00781f3111208e2137c7370472081c13b41f39f160fec174858703e609bc24484d884df0fec17481f30b0e1a0c34d41f3801e0fec1f383ef008e0fe43a68539095e11e423986d3113a07cc0bc808f05d209bc0138ebd00ea3d5a369c47300a2372229cc3e707f2046427e84dd801e3fba26cc54b0d29127e42a8142868314e414ac3b10fc90546364832c81771f4426e80bb0fa2054436984d90e52127c14a404f8682013a45ccded0fc921de1de8ec30fc9218e33888bc909b4054794859d0afe15823b8c00f117112c63b886b7023a149425888308df3003c32086f88fcb003c497473f85fe0002183c0ab060d1bce00791468d33003c37c462386fe0c2c1c386148be318741ea834c8b0300ec01f8238855b003c156454b8d161a0c4c245398ee61c541c585391179079611c81e50285127600786f289370f5c19b8db106a50f86151849a869f04743d8433d9abe33ba19ac1230bbd04ce0078133088e17c20b5c00f02d50ca60078862821f0c2c09b810f0a550b1647a913b0d320ba213cc011002a00347918608844b13e40a44161801e0ca200dcd7302f9003e0078225067a09e400d403980720582154c34f10b509e615d8339026e160411c400f866a003a107c0951ff905a60fa8c8882cb0f843ff823480e3023c014cbe92275003e0148169001d00a6014801b1116152403886a105d901c600d8029026e127409f88d91e3a222c2a58045067a05d4038816510460b1415484d082cb09e40b28169003602a443b802709a21cfc31187e480e305940b4801b00e221dc10788fb0efa2132107c20f11f521de759820f2039188e5308a310406188a014c169067a00a2010c02110ed22f60108cfe9153008485245678042159a2a2c0210a891ff601087fc8ab700842ad476b80421daa14bc021052d134601084d08607008418145638042158a451c0211679106e010841a8c570084315489f8042304a117c021045d14e60108538840f0084103489d804227da1d9c021076520ce0108832912b008454a42a780420a9a2a0c0210a8118460108610869300841a4453f804214fa298c0210a61224e010897a83e700840f944638042118a448c0211809103e010840e84130084104463d804218f2446c0211ef921ee0108b0e8a9b00842a6485b80422a7a42cc0211625212e010884a90af0084573431980420c62138c02104e1204e010881283cf00840f34855804225d22f3c0210bcd213e0108d348f4f00843d348438042210a424c02115850b4e01082d286c700841b1412d804204b22afc0210abd211601091a2907b008471d449b8042126a296c0210a5908c60108230861b008418642c380420b0a41bc02120e90d0e0108342906b00844a6482f8042400a21ac021086920a601089229037008449048178042467a406c0211239068e01081a2900f008448c4805804245ba401c02123591fe601091088fef008464f47ef80423d023e0c0210f811fb601087ec8fd7008486747e98042458a3f1c02112011f8601089e28f3f00843cf47cf80423d8a3d6c02111891e9601088ec8537008414d4235804208d23c1c0211d3d1dce0108b3e8477008411d477180423c223b1c0211a711d6e01088068ea300848754239804208e23a7c0211fe51d2e01088448e93008484f47418042439a39fc02121550aee01082ba8e7b008476343f780420fda39bc0211fe11cce01089ec8e5f00843f1472d804227e238ac02118491c4e0108b568e0300847514071804201c237dc02116811bd60108f0a8aef00842bb46ef80422012375c0211c51182601086088bbf00842ef46d580422c9a363c02118151ac601089f48d5f00844ff46ab80422702349c02116b919e60108a428cd700846374663804230f231dc0211a19188e0108a4c8c4300845ac461f80422eb230ec021159118660108c948c2b008465f4601804231aa2fcc021175d17ce0108d048b9b008468545c58042331a2d8c02115a116b60108d108b1f00845b0458d80422ed22b8c02118e515b60108b1682fb00840be455d80422a5a0a1c0210285155e0108a0c8a5700845f3451f804233aa26fc021142d136e0108a1889af008465e44d3804228fa251c0211479122e0108cf6890f00845fd445580422692208c021134d0526010814885e7008417942f18042))) (q (q (ReplayFast.packedGroup 6 0x1ec33b8269204e21e4049407b847219f409b807b09760df418387d31afe19fa03dc0ab085a1f342cc807b0af6073a03dc54b0ac1013e02a8179005600fc374845d02321484239850d099601ec1ba90a91bf2013c1ad86610cee16cc71882390e2204dc3e68913084205063548db480f7117402a802b007e04643f2807b047219a40b38073034e21841348093907e377203dc11920490156015803f0232050c0be80550cee409c8124055805600fc0be845d02320154760804706ea3d3a02ac697005600fc0a180550cd219dc85487e502fa1ba422e80a70156059c3af817309ee213c33f80f90c610156015803f05d100ae2888175007e1ba422e81190a4206b402a802b00f6088433e81670c52045c21290892126017c81387430fca05cc09187170306024a03dc03f035a01540b38141204e015c249847b00f5050602a816720523a4408c8dcd0fca00ac0b38055035a11740ba803f0dd21484173902902e6048c29883310a76050433e862d022e1c742c48bf0828304641348a0280f719a411a402b80aa06b401f845d023211bc03d8853036a409c22e803f035a015408c846f00f6214c0da802b0a421f946e69151117a20cc5f183850716050456e407b8cfa204411a4055835a11740ba803f0232015403d867d0c520544426804522ba241c46986c1078a353c38b8dcd0b12236c3a784d0909b05440d6803f08ba01ec33e8629046a296c428913b06ea3c120a8c16702a1003e007895c828b003c0a2416d801e05b2147c00f051d212e0078d74908b003c4354703801e1c0a24ac00f092920fe00788649077003c4384839801e212a413c00f10dd146600785188933003c24c4825801e2112405c00f237d1fd600789528c4b003c31247f3801e24c2371c00f0dc51f6e0078dca8faf003c46f4533801e14ca3e8c00f136d1e0600790c48edf003c86d474f801e3a1239bc00f1fa91bde00787f28de3003c43646cf801e1fd2366c00f12751afe00788388d77003c49b469b801e239234ac00f12651a0e00789428c73003c458460f801e21a22fdc00f10751796007893e8bbf003c4a445d5801e25122e3c00f12a11696007894a8a83003c4ac4535801e24e2285c00f10e510ae0078908883f003c3784413801e1bda195c00f06550f8600788ba86e7003c4574341801e22ca196c00f11690b1e00788b684ff003c452427d801e20fa124c00f1049083e007832c83e3003c4ad41c5801e239a0acc00f129d05460d6803f08ba01ec33e862900aa05d40ac81830302054421484130e2d054600781f100aa06b401f845d00f619f4316817502b21f5c23b8183076e060431486e90232148427c83c5083e054434b8115065a0bc41a18689038a14ec25f41c580b201940e24151801e05d475b9179154635dc0a887ce83e305640c181ad007e117403d867d0c5a01540ba81191cc6353c3668ef309f203d4107915d0a6105660d6845d03e201fc049c00f08ba04640ac407b80aa11743748119025201ec124827f042209a4049812304fa210213fc24908ba1ba402a807b023204a46e6802b0a42236c0918531106209f647b82f484931174374805500f600ac08c8521008a42fc110407b89ee1aec4134055823201ec0948dcd005606b401f845d0a4204a43f286e90232059c02a8172825319a46a9407b835a117401f86e90cfa18a43168129046a3f7c0f1837d06ea003422e807b14b504a601f86e91c1e04a400781670d7e0cac3d34129835a117408c812903e237343f286e908ba059c03f817283e30dd42678705075904a600781ad007e117433e862d0c5205d429088350ac211dc0948375099e09fa094c00f023237343f281ad007e117433e8e0f0c5a1ba432081670d7e07c40b9832b0d2e277c7398a2907c204a20d6c45d02ea1ba408c85210afe09f40d68249068213c427b84f907860dcc2da81b9036e158452d8045217e07c40b390c101da04dc007845d02ce06dc0dc8a5b0dd20cac16343738afe171c8bb859b08590b1e007857f02ea1ba422e81b9111a1a5c1f086390f02004c163434188ba198421542498cc2003c12480950afe05d4374845d0a42059c0618ffd06fa017c27884f709f21794072853b097e3c7c3c085610d121d3a124c34104fa15fc22e803f046a06dc2e38f9509f209221a0c00f02ea11742bf81190a42022c237816701863ff41be84f10a7609fe21088e684fb198422e8375084e16fc0c584f90b7e09265098148835b06b4426420f82ea177c13f87d6807f19b401f41d38c5a39520b9c00f06561afc28540ed801e0bd4179827b065900fe01f867301da05ca0d3c20f085505ce00781c710e103b601f867301da07140078119204e11740acc879237e0012076c58501da144432e815902e613e4845814882e711747ca817282b3046422e803f204e19cc07681590b0a183c1188181034e13e47d185ea834f003c08c845d007e409c33980ed02b21614307818102ce1444118865d0dd214840a482490a76296c0d3876f03a6109c27e8717097612e43458fd111cd074e03081d2834f3e541bd85a5078a1f320acc7e50bb617f437d841b1b9a22f43f383890a8103b632e8673007e409c22e81190f5603b47888341237617642eb85110a6903b629d80ec82971a5c13e40ed88ba00fc0b3865d02b2109c2788673045a069c0a586030a42) (ReplayFast.packedGroup 6 0x1f946e68467062e0cc420585cf0fd603bc185824f048e316c3b081ed130103be2a18e1504a609b205ec0030ce20004333867b0862190411c81a30ff203bc0c280bd0b8a1834029825b0dc6135a029c5cf00a6061e0c3912a817b014c06c858f0a7a02f40c3c6cb0939061618583cf0b62091c2b28593030e01340c9880707063f140c287988327173c2c98565048e19041e581930bed061e2d885930616091c0c381938f4206160c281928347000c338867b0002199c0d187e5043a081618582050699087633d8671000209cc1c4821d01b21364310421d89b218520d1c00104e61594320838309b203bc2c985af0f321e6c0c287870ece061c6c282610fde146c30a4187861618741a687c90b6103be18a839701b21b52049c705047100d62b291528007000c150888d0156011c045803502ea024c6e68eb51eb6133448b875c81270a840558f1d000219041e581f3043200fc04983cd072e0dfc44d826c8127037c1a983d704520b7201fc30b062a0f3c114824e806b000c44680ab0126070401f8035093902ae05580ef06fe036c18940ef81be03641a8409380060a8408c80930c7a37340e0902510f202ae1858a8f01ba0d32049c003099e0ed41bc84af10ea00ac290888d0126201437d816722cd024e01581671f7102065e587ac800719dc33d82a10006214c7c581c2800719dc040867b0ce6000433482a10c8209a400180930b9a0f5c3f5856506a62a3c6c38705066d024e1c18415089a10e40578517222221fa001c093062a0f3c2d88a8f11f237a43cc83d300060d34109824e8127024c2b883530cd623e406d879b0daa1cc41108cb90d8d024e04983d701b61a4c13781370cc60a94197409380a625f421d8798810319dc33d86690ce60004150802b023219040b380c9010202ac2fc80930b1902ae01588868127035406d831b060a0be42b2895f008e417c16d4081862a16c4547916903c101fe32f842e80f319c4209403f826204dc09f803f0cda15e439b8079180e15e4336809280f319b4239836d108a38f43f0403f878a01e401f85210a46136c2ab821d104e19c4378860f087a134a01fc03f01021a6201fc081027e04c41e281670a7614f401f8343111a21d481380ef0ca100fe71f807f06f203bc01f891b07f6379a040c3c51ef219c432e8081007602ac08c8e3f131601fc8db88d300b6061a040c671078a0d0c1e1888d10ea0fec76a874709520dd404040ab802202ac03f40ef895e11cc1b683ac815702ac01d867102623cec71f898b02d60de402c87b1075a0fec3a384b7092d02ae01d865d0ce204c42528f3b1c7e262c03f816b1aa2006405587b080f304c4077803b00f21294253853b1e7638fc4c5807f02d600641d487b10d3219746a880ab893a1b64234407981de01fc23d813f0262068c157807906ea246c1d683fb086501e61e28f7903460abc077803b039202ac1fd80af075a079c25c80788157068c157838301de04fc09880ab1c7e0de401f891b08671d1c6f340ab878a3de405582af02620d141bf84a307ae0cdc1a984691412104c32586d70b990abe2908523055e134a0d1c38301560f147bc864103461ac426d867914121aba0d1c0ef0076068c1d684b9095e01e20d1c65d01de00ec1e28f790156072409f813107f61d1c2c18765131a029c03c8187093a196c3528f3b03461f620c3c6410706059c0c3908f0fee217424d843310bd12de36e849c81df0d0c25b84d101de1fa41da8df91e9503be3388f7b01dd12de1a183c509b6137c25b834301de223443a8df9010103be09f813107ea19c429e8ead21aa0db2055c0ab01dd13461a184b78a7613341b682a1092719c434c40ef9ef20f141c08137054a14aa055c1c91dee05dc09f813702620d0c055843101be1fa415084550822022c03083fb008e03ba055c343078a04fc09b81311ef211ec0bb87e90ee60a8426984a30116018405580af01df3b541b685830eca009c25d837701de1cf223dc67108bb14f434c43438fca1eac1a182a107ea1422210c4210ca619142e2442188420dfa212c65b0939108632385cc87b30e2430a43c590a6089a1e1c34305290ee61bf83cd070a18521a1c66d10c50cc62d885f3071216b218bc3150c020e2433542e9826208d2173c615096e3352150c3b1117a1f92137c85304421a4c137869321ca0a84586426f85462dd2107c3890fc906b63968143113a20c20d3c47321e105ce0cb8a4f059e128a0a8d0270fc901d603a87e4828f088c201412986ea1f9207ec1f30c09024e0578de680f7133c3f2405583b2075c37e404f82ce40dc064403f899e0eb2015c04f005600fc02a87e502ce01ec0a1817d212604a203dc0550fca059c2678375009e00ac01f86e908ba046429081790772398c0948d531a9e13c40728861047216043168661026e0eb403d80590f46073c82e83d90d5101ee183867f0b0e1084107834280ab0e0c02a804f007e1ba422e816700fe3c143b881f104fa2cbc07e831704d2224c2a08eef0a721ab40a34055809e00ac01f814302fa09bc134807e809f1ba422e81190a42015403d804f0a22059c3f2880b0ee207c413e8073016a0c5c4d48a8715ae045c887404f80f6013c015803f08ba04641ba84cf21523e843328047047101ee01f845d00aa059c0d3886107860f14278804f02f200ac08c85210a76)) (q (ReplayFast.packedGroup 6 0xda21e6c2690fe90f161828398878704a421643b582520e6a15bc2b70d120a121d9c1670d310ec6094842880ab0b7c02a410f821e09ca18ec01906390ebe47a87fc875b12d46b643a9826211a2143c28710610e965dd82948103149404041a78a42069a076c6b901d900b601687da874717a42b343a197be121a0d1c4e1034503be26080ee81a7139c069416587c6059216bc2d7000508de28b8236873f2ccc251431982422332012c7e70005008e011802484db138c136418d808e06320d0c0a9034109c618c827087070e0c236436587060d921b5c38306d50d9e1c18366873b0e0c2e4439b876a1f921ccc3ad0fc90e5e1d787e486bb0d743f2439588a61f921c9c45b0fc90e461ce87e487170e7c3f2435586aa1f921acc3590fc90e1e1d087e4870b0e543f2437f87261f921bcc3910fc90dde2df87e480ef01dc3f243758b6e1f921b6c5b30fc90d6e1ad87e486af0d5c3f2435f86be1f921a1c5b90fc90cee2de87e4865f0e643f2431b874a1f9218bc39b0fc90c561d187e4862713343f2430986f21f92182c3770fc90bee292898285f33f246b342c3861a0b0a171c6eb105d0a2e1458c2e8207040c87a42db895e426216cc4650fc90b1e7ce8e0c8177186c05d401b97f2006a157c45f0fc90a461488a6d01a22a12148c0d501b62bea13acbb916ca033456b41098212004c30442738a8a0002137c4ef0291080629286a3097d04b619c812d1e3107b626a8001079a07b413a4197912a11f410081e9166d014641084af00a2065c48884290fca09bc0f48495094509be27a84f3143a287c1c28a2484db13c436983fe80a70ec43f2826d04de014c55c426f870a0e2c55b426d87621f9466c8abb070e334a114c2290005099e3b98715070a0ee478a8c2083eb0ec40fa87e4849f0f9c430833a843f000c10f83b10fca2abc0f7882c83930724001418d87de06320fbccab1a4607dc1eb4247896641da120c0cd0f1d07d60018241041e07d4557424187ae2db40fa8caa8477000c11d8241070e312c0f78ca684831bb4001423b940a000a0c9c1b7036a061e00181871122064c1c381f7194d08a614887790f5d083e5b48a7116da0ec4107421d8ed61cba105c4590fc9081629e8a8683ff1c0c0c241fd8286175c2ec85510a92225c39984fc83f3050c2a885490df602bc1fd81dd112e1ccc6e241eb82460bd20e4caaf03ee43ec68f419395d20e1c690418787160e1456e81f71559061628c8498822307cc79840ef8a0211fa05ec4130a4a03ba029ccd10712336201fc0030ff2084489840378cee1bca001c0bd007e19ec01f80030cee0a82001c11100a6000c7c5817c8007044401f885300a6000405e864110c2000c33d86690766061c1058185006d061e2b680db0ab9000e0d481b70005061633b867b0cd2000c3498351071604f43f2900922b504f606a80db05f1037e54780df0bf1044601f811107ce1bca088cf8b008e244c4118053081e0fdc06a885b053a00fa087c0010ec6457c42d864f0a99037e06a80cd06a1034e27984ed09f623f2029c053017b1bcc01f40538ce600fe01f80bd00a60db423987ab07f6011c8a6855b01a6037c3368ed481bf19c401f40d38b063f8c25a83790bd62632029c053054200fc2bc80d3007e02f408880df09b6137c0874111807e02f422a8411021d037e06f84d30946043e0988c0681a719b401f4053807e19c405e85f5007f02f408780bd032606140c3811107a204f401f88ff07de219c28380d300a5061e0c980bd09be1b4c0f54185832602f426d8f831f1600fa088c1c9032607e40c28f8b079a0e5c0008187032604f405e861500de220c3f2823b022211bc2298d8a830b06140c941f98002061c0c9813d017a034c28388ff03d73e0c01f41c9817a064c04781952181064e0fc80bc827b02f4446808b027e04f444e872d032504f605e8f830279068e275896c83270bbc0a14187861607b412741859f0602f209ecf8b054103be35b81230f7102f605e847b015502f6077813d01b21fe405582350a7a02f42098525030902f611a813d0ff202ac22b915b0179061604a8194827b02ac22e8185047208d400080ef0ff202ac33a80bd04e6456c22d813c817b02ac33a80bc830b06148a640d989be036435541858ce202aa09ec7e51b9a01bc1c480d90c4103be055830b069a08140fe81eb0002157412786710ae500fe1328261007e0b1a029c00110f607b4860824e807f0a8401f8455082219c4000887b03da01141278819104500fe15080d3000619c400081ff03da00fc029846f0286227439691af027e1212029c45708c2456c02987e4807f187c182850705f60e24860803588c21f92017c6d70825000e0018671006a00bc3e84035800614f405e80030cf600d41f784610fca00fc037c30b07b20f3201fc0030cce02f401a83ef08c21f94198831707e619c4320803f00de1154208824f06120862037c2470002173c037818680a709d41c48618807f02f400183ef08c21f9418b86670662091c1e58671000219ec32081c900a600fa01ac0bd000619c400086670cf6190486080ef070604f401a83970ae219ac16c88f903da09043c2875304cd00d601a83cd04da17142b28fb0806b06142e88034830b0b8c1238052806b07b401a91650b5900d60f68034827b0c2c18a83cf049e15940f6813c81df) (ReplayFast.packedGroup 6 0x204c003818104da00742a380110d32107c0c586a302da105c0d481ac82db145c0578ebf003a1a640b3841f080a0f044098007030209b42a980110b4200b4100804f0d92307452d81f71a5a08440b6418b80f6132c1b54093803a1a64049801d031e02a401b818a831f1bcc11c40938a42001c0498517003a154c2a38011015e3afc11c817d080a39040a484f10782039402581e3083e1a8c0d6818f036239920f1c40b09961a62049c55303360d22003c01d000e228404941e180960e741c38f1f03670d545fa41ad8096151c2d48191035906c636480e9050a1f3a003c0af000e02a4429818b875e050a00ec18b003a00dc05741ad860a1b441b5401d8316100c8cd817d03e604642a985510a8e3b3c24e8349202e078c42181cf002a00742898796831704642a985470022062c20b86270939062e08c85530aa216d43308ecf093a024c0c5834921761c4a049c093080505de5e08bbd0c862efa09ec34f02d504ae210800081af00ac3fa40d58c822282068c4310fea113c21f8449078600cc09588a10de607e41098221035a034406b81b101aa2e1c152813716f103563228b9b04a62e42068c7f5087e1124218844f078600cc09586f3035a088410981f911420354068813d02ee19143248257195d05de576864f15d504f60d8825d0b620a7c550412b8fea10fc218844f07860374019844908a204ac06a80d1157e26844d186450c922af455d8f11027a095c554412b8fea10fc218844f07860374019844908a2035c5d4812b13aa274c3228ba71e2215e45c9813d0c2e094c71981770b3a46845be81ef1ae22e841fd86cd0cae0ea209ec8c11192144409888a7015d0376131863881af00cc3fa80d70c9a19143248ba503f22f0a06bc0330fea2f1432a864f175207e45e340d1806610c43fa844f0786112406b80d101ba04f451684171456338c78881b319ae1fd45158a2d086207848a6889f1b8a1f7a0d9c7f50892114421f858307f625ac29b81311bcd04f63fa8431212207e43b1813d0c9e0a7c62b413d853e316206ec8ab0fea113c21f844901ae04f418d803b08a210c406e808f0366234c41083ae83670c6c66b8219036503766448143234206e4633825101b904f618d8f1103f2335c644813d03c308b40d9cd71185104f62e288211821034606b803308621fd422783c30892114421f86450c920344788813d03f207840d99065119507e6379822683c33c4410f8c84827b3c441e188a11ef204f438a8c8504ae06b605788c0827b3de478883c31fb6419446080af03f21162068c3c301a2228420b831b01ba3f6c3f840dd9182232409b85110262077c8b881ad029903461e180d1082e06cc3f888ca81a31bcc0d781bb042631dc1048cae806710c43fa844f087e112409e81e10066035c06880dd0c8a19241198b7311562d32119c3c3046622845a585790b862c9431c423384762d2c18d833b03722d1c37d8233162908ee37981af042a06ec5958b39041316546d540dd81a2035c2c78b4f114206d414f8b20806710c43fa813d03c211240198b0301ba2ea445086f3036a06ec5c38bc50c9e15ac5e38b6b042a2e5a019c7f5027a078432686450c9200cc5e18ba7037623ca019c7f50c921934218844f027a0784224820911422e942bc85c3171200cc423829680672bdc18d8ba1006635c45be85731726174c04382531b9d08261048ba5063606e419d8ba10df62df4119c8471ae108263fa86f3035e06d410a81bb172e2e0c57f823b171d04f63fa8431027a036c06a82f7237a1bcc3228b0104460a7c57941e18fea078411986450412034452b8a730de6088c14f8a6484131fd432486450eaa112453f8a6315162a2445086f3042a088c0d8820914f229ec11dc25302e105861198649089e0f0c228843f0c821d54464823f02c210ac7f5826b14fe1dbc544423394ea03445464161859610fc22783c308a207842f285d50a42059c28882ff0bf602d41888a8d13362a14322862502c22a2c36c823322920822119c23303c30d3406881e084671d54224843f05a208cc5408a8d14fe298c159864514f62a2c129822302e229e2119c0d114ea087e12b86388413299c0688a7c83ef0a4413a41d184d22fe42618dde839304a43da404388560bf42a04037808604dc09f81f7006e1bcc008867b0cd207240e88f8b030e0a520e8c21f081e216c0f9804701aa234c04583f6839319044299091035e216c10482bb039e1a140e881c9000208cc8b483f6839300ec045896711a60ef47ca81f30efd061e0c381c883ef19cc37941c9839207da0c9c1b7036a064c14a421f843e08ec14a446f86d611b6182839a858b1904379428186021752021c08f22761524445808f0de61fec43088ad024604fc3a6867b058a093c02188d280bf005c02f908d050111a625684bb0731110e221844d0d290c3e18782cf08cf20dc215446582860fec37d446186121e8c1cd445f85fa142a22ed0bb0855116e7db842688b319b445f4417882e19f43fa426f89c209ba112c4e50449115e10583b488a700d433e80fd052910ee09483931dd5044612c81110c0910e63828ffb21ca3d72219c641083d10b650f89bb01a2274a20ac6a50a4a1c9a208c30900ea0e5a205c36b00f50ec61de83b087e7058406487d717710f9e08c87f487b3204c08e816a87a718143fa43cf815e)))) (q (q (q (ReplayFast.packedGroup 6 0x14f40b5815d0161013e0ba804d015e162c7f1860902960dac36883ed0e0a013c29e8175009a02bc2c58fe30c1208d42f586d302d6084e06c82fb0825013e0578211036a0684027822b02d5052e057804d0b163f8c0ba86090432052c157869882970134057858b1fc605d4304835517ea08640a582230bfe084c13c822684671a1c3bd4227844e296a115c15f01b1089e87e86988427162c3698175062a0e140df80f18a4e03c20a5c04d015e162c7f1835504f2084c12c814b0389087e120817684330d5447b80af0b1601347f1870502ea09a408c8605006a0ddc11a8417042609642f084250e721a32109c007080a0efc40a41f987261fd20fbc783085507d62ee859f0ac107be27d846d0736105c32b81290759074e11a809514b506fe25f81b38cb6107a0c8c3230855060e33d87f482f719d43fa41638ce21fd2083c3350855041633087f481e314840b540ef8d0e3c8205ec6d70d7a18fa058c0b1020e071200ec0b1020e03a4259811d0a4e00740bd8167026e056c05e87570096012411581630e02145c17781910e56104a05ec2370512068200ec0b1020a12f425d84b3095a149c078819f026e059c0df82c1017a0d1c02587b5046e068400e81f30222075c2188035085635143fc82fd099239a43e285c6803b02c425684bd033e04dc0b381bf017a12cc25d82c100961ed429382370342178c1a3810501e21fd40d983ed03de104c17b880303ae1b5c21580331bba060c6a2831b04c600741a080ef065906ce058813702ce02f402581d3070606ca0f7c5830c1502f60b381370a2e02f476684930eb1077e13182fd07c102f608e81bf0582059c09b8517016212cc293875700921bec11c8f2b11ea0b8c30280bc837f059c09b81bf0d3107566ee80df03ee0b3c8ca41d38a2e02c425e84bb096612b408e852708060964025823705e21ed4795817502f906fe28b80b1097a12ec25984ad023a149c33d86730222100c11b82f100963cac3da817504e106c60ba855902f9067e0ad80b0830732dc1668cca817f00841eb864b0b9902c60c180b1017d060e4b280d900ae00f46a2906302ce04ee1bb86988163259406c8057007a418c09b8167023a06ac0d786fb04720254058906f01d6077a05fc96501b2015c01e8d4520c6042c0b38527036205d447b81b50766067c05f8129072639fc09d8183110a3ad41cc81d30ac213fc24e413b827604dc59d8858836303644b2803d20c606fc29381370276015c1d9867b04e209a404a80b11676245a06cc3b303620364085813702ce04740ea81ef085507560ef88f7047219740ea849c83df0bf42e385a50e9e1df20f1c07308a5077e15682f0836303640b383b3093a19a409d8167023a06c413481d508be10aa0eac2ad05e203ac16341b189620a3a0d3c0e508b5067e0858dbb1e46432a06cc10b1b763c8c09d816712ca047429380d908aa10340d380c7036213f477d8423083216c4547819f0fea2664322855f08a200046d488c31f3e09520cfcdbb1e46067a0d8c00309ee1a6433d86690cee221421382a10252012c1b341a781b20c2c09b80ab081a1154001810b1b763c8c09d816712ca047429380c70832107427e85b10496069c35b86b9082601e4442823900023ad486b85f1075625bc34888c6834f1154001842b1e5620a447b884881b3042c6dd8f23027604dc0b38965023a149c0d380ab01b2031c20c84fd055a3cac0d6c4930469069e0858dbb1e46059c4b28699033f000c008867b0cee09a415080c70e0a012c44287d50e0e19fa0cdc44f072d064e78d82f082db35141ca410f84d2060c11c410b82ce1a6407a8965002203dc3ea811d08e604ec09b81670a4e042c0878271012a0bbc0b68191953218140c0c67b0471043e08580f512ca03dc09d813702ce043c24e416d812a3cac1568610821f00443ea8473023a149c087809505de3cac3f686f515323e743338e0c821f20dc0878e0505aa10e481c826902da33a2087c4ab0626043c3738ca502db197411a410f89ee043c2c284071fc220ec2c282350afe20d40da819303e9043e36b86b3095612a400881d5028a1e4474c81c4821703d44b2801101ee1f5408e8473027604dc0b385270906043c1388f8b0e0a466c0c182350c0a127408583690dca1ddc1828144821f025479580b1055a367c1788f9d0939042e859809704e23d448cd823481fb001c08780fd0127043c2418355012603d423980070e6e1a6420f81670d4604bc0d386d70d6e1b646a5810b073a0afc0e2410b8322042c38581c48217169c085819b1075043e04980f70a26001c008900f0eb2381436884ab02da1a64087800682db154c0ce819f047a0d22087c5530639024e44c80079d9e001a00ec3550731001e0038093080600743fa85510a8e145c05783ff1116043c1de8281087e0aa42f340078126100c0ef8007003a1fd42a383750a2e02bc1ff888b089e13c4275828710b5024e0b680930b2e166c34e8007002216641ba801d0fea151c28b8181037606b40578ebf02fa0e9c0a480e503ae13c4275804b06d61b442418d9f033207120d6c55100060a0421b885b0d420d8a0c0c239015e113c2f3416d8126001c00883750a8e3e2c136818106d602bc75f83a7038a204c27583c109061b2478f409382da024a0c7c7b502d505b628b8f8b015e10141e084eb1d7e) (ReplayFast.packedGroup 6 0x1ed42d38137057a196c0a040d9800a013c11c82690d31027604e816a817f057c0cf409d800a00ac0278699013a161c1af80bf02be02c40e740bf8a9e152408e8181014e1ec409b89850cf602f60a182df0e2502760278005031a060204bc12d039d013e015804f07261a62027c3ed0ce211aa026c247097e055c27e402b8a7a001402780971fc202740158515017a02fc023804d0a9e180c2c38143026e36cc4c2867f02d612b416f87d512c902fe00282391082160c3de402b800a00ac1b28603047102f604e804f000a02f402685490c061c4a05ec09d009e00143388238813b19ec027409b8a2a01744204097809e001433d881a809f14f400283831b2e0fb41f5804f10350176058816a809f0014057816b023a05240588083023a0524058817d08260bec36f82da809b011c1e7402b808e02bc1b34021826e36ca00ec37508d9003e05f80210caa19342d640058e0a162c026800706d2003c1bb8005014e08841168eb506263f8c369805d003a00ac1bc817502d61d5c4b284b70f6900ae1bb80a7044208b41898175082e05ac027875712ca0f2425b81c8803b148416c802b003a105a02ec00f00ba059c01580c880bb1c142c5804d000e0da40078005014e3ad41898fe30da605d402e837902d604dc3da9179206101761bb8221045a105c08b804f86ee105c07891610dae1272007c699000a029c0038eb50b1601341b483130e0a05d40078075070a071420a841e801f14840078005044208b40038eb50b1601341b483131fc61b4c0ba853d082e07bc1cd8129140d007609b8a071d9640c2007c0050b16013400383691d6a3f8c0ba837f0d32107c09b869f1aee04240e240058b16013400383690e0a003c09d800f000a088c0038e9502ea01342c58fe31d6a01741b487050da600747cb8113009e01641848075085e1f7202cc5eb08e9013e02785eb09ba379a027c313061201d41cd816b018211aa00ec005000e3ad42c5804d06d20c4c7f186d302ea03c400e90310c121c343388460803b04bc00380050bfa003c1118175009a162c7f18eb500ba0da418986d3003a19c4026858b0da605d41cd846d14b60c240138097028a13f200ec369070a05ac058815d084a12fa007c0050446001c74a8175009a162c7f18eb500ba0da438286d30a42059c00782d900561ba432e80c914b6200c03a8385008617ac3048027107203b458388f0801f148482a8de7025e1b12002c00f02ea01342c58fe3000e3ad402e836906261c14369801d233608440db81a9009e016400290130252009c816818e800b1fd40ba846b068a0e6c2368005061217ac17c821e80b30c4c02c846b01920e6c08e84bb0456052202cc05d0faa05aa027c705003a06dc00780071d6a162c02683690626059c02784570191013e003804d0b163f8c0ba87051d6a0da4007801d042206dc8cd805d00b204840b385210da6027480983c7013606cc189804f0a421fd425d83791cca010c3b1409b824202741e384f72026001c026858b1fc605d400a86090e0e3ad402e836906261b4c4068857056e026c1828815022a071204dc2b50679017600b80f50c11016618980270612013e29e839a803b003c0038eb50b1601341b483131fc61c143698175046a007400a8309009e01640b3805d0a7a296a02ec521000e3ad42c5804d06d20c4c36981751b3e0324184820b034e07640d94059802a0c24027816b002a1d5c08e82130291013e1bb839b05b20e4c859882501e205ac02782e50161013e09780f11e55007611a800f000e3ad42c5804d06d20c4c7f186d302ea17ac30486d101e2026c04a81d31b060de400e82d902d602c40ae804e803b007429e802e803b10bc29e846a801f001c75a858b009a0da47f187050da605d40da81b91f3201d41c28235082e182436880f10136075c04a8d83085202f2003c705009a162c00780071026047400e807500ba01640b5836b1aee45e470b401d815e007406c822307da296a06cc00710260474057816b09f214f41d3401d800e204c08e80af04de0074007858b009a1b4c0ba816b0316367c06c836b22f236ca06cc2af1d7e17fc0d9403f85fa20aa003c12f001e36ec1aa8483003a00542c5804d1fc61b4c0ba80f101de059c3ab810b02be001c1ef838309fa0df47b7803f097d001e00e87f5001e36ec1aa844f090602bc2c5804d1fc61c14369817501b20ef41df83e5000e10943d1800514b60be40db821e81b302bc0ba83a70446296c3d1809301b103be00e87f5001e36ec1aa844f01e204bc2c5804d1fc61b4c0b580b901fa1e740ba81a501b20efc0d940d9815e0e9c11984fc817314f40b5403f8d0e07d200ec00f007e36ec00e8354807f04641ec401d8b1601341b58605015e1c1413482350232003c00b801d16a2056c0b5401d8c0a02bc3828269110a003c2418235023200542c5804d1fc61b4c0ba812f007e017402c80f102d612fc00e804f077e1092027c4bf09fa0b9437080ee807f04bc08c858b009a3f8c369817514b605ac3ab80d905f61f42007c0af0b1601347f187050da605d42f5860902960dac36883c1009e09a408c8605110a08d41d381d7012a3514215803f02d60bf405886750cce17541f081e305f602e40078a8c809f01340a5804f1a8a1fd4227879c82b7056c115404f809a02bc2c58fe302ea18240a58d45009e)) (q (ReplayFast.packedGroup 6 0x1904049421386861fd2087c10f0fe9084632088aa84170b2c1f9411182221fd2103c24f0fe907ae0f5842a81a719040694205856210aa101cfc30855079616581e483e707cc3fa41ff85c210aa016c641005907ee320884683eb0b2c14741ef859607fa0f6c2cb045d07a6320829883c714c421541dd8c821552081c1030855076e54c87f483b309c43fa41d78c8215ba0e9c6410fbd0726427842a838f0b2c4bb41c38c822fe20dfc641229906e6169842a835b19047e341a98c821bfa0d3c6410ab1069641e842a8343123c215419f85960b0a0cec4350fe90666406842a83271904238418f8c8224320c6c6411205061616591488303189c3fa41778c8243520b9cfeb085505b632088be82d30b2c299406d8c8201b20b2c2cb1f6d057622587f482af190445341538c822f420a6c75b0855052e3a8842a82931c8c21541478e9610aa0a2cbf3085505061b7842a8277210421541398e3a10aa09acef90fe9039616580e482631bd4215412d9a9a1fd2093ce2d08550496377842a82473834215411985961ffa08ac3b70855044e37487f4821719dc3fa41098ce61fd2080c6690fe903f633387f481f319743fa40f58c5e1fd2077c6410c6d02e62dd87f4810319b43fa407985e610aa038c2f508550116091842a806b09ec2154029864210aa012c70f1b29006600c81b30f45005629e80148043095c0b84015802a00d434c40158a2e000c010801507060ef4203816b023a204c058815f00f21b6436f8ef4802b19ec00180210c0a053410b816b046a03940588325093900362f7873e80070a7400a8003002a00340228029004a02e40d64029802a011443e401583ba00541fa83f10bb6081c040853d00f100560ee8239011e0052001c00300e221f2001d04f001a000c16b8029046a0fbc13281e904061fd40778ca8805308d41f7800d05ae0b9c0778029017208d41f18463082614948b040ef806a0e2433a81ec8053003416b8003005202e603982ae80531fd411a8413005e1adc36c842b0f4e0bfc18783e11912321c12d864318ba0f440f6400d801a00a4056896700ae05b2014c00d07ea02a429e802907c602b424e853d08c604c4315852522c21b643d8816a805300340548029002b0ebc0ee400d8a2e00340918149007a03c405c81dd040e0ebc5e5801501623514157816a8173003409185170172046417580ee8173145c00680f102d612c420981f300f2145c74d8283050e08d2006c1650a2e02e400a800d0aee3514157838b02d6101c058815f024d02e628b81db061a08d405c867105d502e608e80b880ab01543df40ef8a2e261c11a40ed89d2111449640e98c0a017a06fc005028d03660ec842a814b0a647e3859702a62fe40528402819f05a445140c79e22203c20b40b783f615cc0cb40a789c613c4200405f80be100a052c00502f9027626c8402810b19b4042844a812f0d6414a4095943e288c3248a2a8113145c8a487a4810b07cc02fc0050471007636b8b2c802f00743fa8021089e01cc6ee801d0082351400b8021015e0194002805f0b060d840be80f90fc5017e00c804100be0daa031c517223e1a741de84af00c60dec0618561012a048411b85290d161acc04e842b030a0222032c517015e17fc18f40598f46351200ec0af02ce1fd41e5802110ee0324068801d05ee01645d18bc1040a192c18d8bbc80b3008406482f7000a00ac55c8b4918460c6c042803119b202942b587c68057098c01580dc8087287c4ec80cf138d00760088005015e025c0be85ff07ca059c01088770192034403288a10a2e0d5c03d83590a42016406f801d0ef611dc04e81230085027627e871d0db20caa02cc07b035e06ec03a83850272016204bc8a106ae145c03d83590a4202bc0108179042a101427883c1077e089404b8075070a009c07481be812f02bc0b3802110ee03240688517042a101411283bf078213c40bc835706aa01ec1ac85210fea36ec01380e9036612fc1bf81770f1e03345718ae10c862b92032c35506b2145c057802100ca085420282591d7e03940c9822480cb22841ab807b06b202bc010800502fa06841f285ff012e06bc03a8385013a10ac0b9801100b3059c2908059036601940118bf6813b14c417681230dfa1c0204bc01d03aa10ac3a083b7109d0226679848b05a23282043d1bd232a025c6b18089010e2bf204bcb8d019a2ca203fc36d0fe901967f1860880c3132c0b5405f83660692027c5830afa105a015c0b70491008629e801380c20274015835508e6013c1bc8317000a008423588a10a4608e4194801100260192010c02b013a0d741ad847306f20c5c002807f004203c42048096804300140278181000a027403f802b062e0084053802b0726004404e835d06b611cc1bc83170d0a04c40b580f10f6a0ad415c86a70ed21e7c02f80c680ff0ce424482ba80cb1e0425f4061805602741aa838b000a0e440e3826908d6148c6ac81c301b20d741ad847306f20c5c03084f9023e04d42f588e91b6a01940cc819d097e1a0403f86a880c300ac04e8355071600141c881c704d211ac2918d5903860364053851506ba11cc1bc831701da106403088e909fa1b440618101024a251c15c8a1481db00ac04e8355071600141c881c704d211ac2918d5903860364053831706f20d6c1ae851508e61e4c0b587570f62) (ReplayFast.packedGroup 6 0x7cc3ac803b0092350c0638773035601ac00a80910f1a1db43dd84c506e20e342b4809f0f2a1c6c13080e10012092402b82ff024e09fa02bca5d06a50146006826107ce0cb2024c057018a04746a2803d0ac500ee130800d07ce0cb428b800d03e6000c1de8401013e00bc0968015089a02443ca871b007603e409a403b80d63a2200ac00d07ce00542e3402f8006145c00681f300750056001800d03e6005428b844d005e00ee43b80f9025900be00a843d0ba900560178015000600ec5a48517001a07cc2938a1f0eb20bbc024821c8077000c50f800d0a4e145c04f8111050e065a017c00d010d005613083e0801b001c0018265002a00ec20b800d089e200410e400d8006001c01d8417002a200400a8003000e00ec20b8051008e0fe4231800d0c56050c0d1802f1f56054c0a3402f87f2011c1ab8003076204a404580450f52177401781b300f61f32006c00304ca00ec00383a3190e00340e583e080a3000c003803b04e60994028821d087e0184094828080a300ec0018007082e200400a403b802a3c4400a800304ca001c1fd805300760ff40d3818f00a2099c39981e70ee61c5444f8061061204a411386d7011a01f46974061800e000c11586f880a300540018265000e0fec029803b07d20ff40d381d3034601446e2401584ca001c0018061016e005437d841b03ae1924067800e802b000c030851700290186001809c802b176c430806c800f0184003801501a9015608e80bf102500560308007002a020c054401580d202bc030800306ea1be40b3801500aa032405280d080ab018437c807b086601a405780810a2e000c1de88770762390420086db0dae0d640088c0300a901a600382c500c101560c98d9f0bd5007601e88a8802b001c0418054800f018400a8007034e05b403883bf003a0c64042830303ce02b441083d100d1021600e8061010200542bc800701a606a4068816d077e000c8b080b680933c743b9401d80c2020400a800700e2069c024801c8103148429283dc8093000c25284af054e0c0c1cf89110335007600a80610af2001c0d381a90a2e000c0ab811f023a032443b869d089e0df45ce80b6800f00542bc851700c2000c0578065046206cc00e86fb000e03b43ac80a71e6210044548e2b09d602140408a5b017e073200ec0af0462005428b80610092000c10d808f080202642908017180600740f640998172023c00a8061009202bc00180ab0436145c0cf8a1101320bdc0ef8ad9157200bc0b040b98006145c057808f0802005410d8061063602a62278054811f039402440858a761be2040c03d0366016400c832f0da246ca00ac003002a01240018081046a04641d3408180c2012400180a90102071c0fa812a81030124030800d04ca145c0018463043a0ba421f844f0baa10cc43b86d71c55018602480030a2e042c0408085015e07cc1ff83bf023221540f2404980920184043c3e702d5020e0019001036e214c06f4061802202e40248083010e042c047808102ba220404780810a4e0f9c001826d1b8a018205cc0490106021c085808f0006076a047c3e703e6001423280d900c1021e02480030a9215fc2bd8579017215f419c81cf0806021c42980ae810f02f4058408380920412030c49d084a048a024c04900c2165c0018517015e019402280a501de0ef40dc814480930184024844f000621dc06880c9017e050203cc003000a086c20140618092113c21f800300c201c403c82c50106200409540838006020c40883b10501020e0018877050101e60308071089e000c20183551f220b141328003047208a452d80db10222d343228b4e80c301840d880790af206340c782c5060614fc102407982fa223c11a406180c200dc24f4061806e15e40d3818f022a05b41f483fd07f6113c0018045015a041c0e481fd0e9a068c0ff8821095e0e5a024c003009209941628a21143e01843b9821d02ea15fc0c6818f0409018602482c5000601c4030820c80e315e40fd4061811e01241328003058a287c5108194809302bc02440558006015419b852d051a15ec204851e80ab000c14f852d0eea0a2a024c22500aa145c09d8045000605d410d8223000e012420080a71e621d64275807900e21c940758a5b004e0adc0ad8d9f00c223da02ac517008a0894001813908023cc41de8055042a19bc03c80830006084405280871bb9015609c80551096085c0dd40558df6000c09c8f310296145c3ac813b044a15e40a4821f0b3216740de803d00aa07120a4c0030eb205243688313082106ee00183cb184635c466841498d2e000c29641398a2e04ec11285ff0af20f940e88011029204e40dd41d18096000c10f809306d504e6022851700060dd418d81391442276c4d541bb8af2000c42587451442287c0f0414981aa011428b82250af206ec11681d102922cb2112c0030806017c002817d0a2e3904112822d802e1dba115c07b07310056057805e8007000c05780148033190400c42278c8218d2112c6411d51015602a842a81db190407640e981d21fd200dc6410035029632080a4816f190405b4085810a1fd2044c2cb011100be320802e802f190400b409b813610aa0d9c641036501463208050836319040d8422188761fd20f0c64103c100ce320803281a31904068421f8c82170210cc2ad0855085e320839c8127))) (q (q (ReplayFast.packedGroup 6 0x1cc0068443098e006429787950e362b7c5608af115de0f540708a77003f093409f813709220d0200dc00300e6003422184c7003214bc3ca871b01460a4c070826101660f842208126802f016c0d58d45007a073a002c003098e006429787890196003400d80050266111c11080f509ee1a6c22e8e9306e6351c35f4005802e047400d8525038a0eec010801f01ea1b5c080810501f2008c11a81650009008e001811712ce04fc503874d095e0e6a00fc0030036005c0e28021077602cc19380b10666131c00c852f0f2a1c6c74984f70d661ad43a48221003e027c4b380e3052a097c0278db480430c9c05883bb06661a940fc80fd0d86245c74984e70e920a6c4748d4b0591007e109807f0ac100763b880670d05006e006849c8033000c28285030a69005e0b5800d801e003408981f101761dc200ac0030d75003e0b3827c801b035c341400b8006011c1b383690b0e385a004c62302f601ba003c0f31d7500160d281f704061174092803501f2043c0c04003800600140434003801200141e98003002a03a406f817d1d7e0f9c28b819d074e02c427882fb0939001600a8003000a001c227803310ee007a003c0030016212c00a80d5001a0bdc55c8007000a2884004805f012a003c0b383dd00360f640b986d9007a0222007c0030016212c06a800d1746001488f881f1039003600580d50006212c0028a210012005402f85ff0c0e08c400f805500c5002e00280150012001c001801d003e034400580170806003410a800f17822e8c3258bbc801f00240018015000a002c00b8403001a085403c88a9003a007c0688521008200f430380a702ce019401581bb0a7600646a2400d803a007c00280d10016002400b8041002a001c0018021001a003c37d81ab03be318c66e8ba30412320a010c01500060014004800b002e22a400e801f01a21484020803d0806181c3ac80a71e6201940f5814b01d6009c29d8018801b001400e801f01a2000c00a800901be002c2908017008206bc00688a9007a100c3038759014e3cc40b38065000e07bc011802502d214ec00c805908d20082012c003053e3112011c003007e082a010c0232016009a005c005003a007c00a8009000e000c1ee816b02e6002c20b83a701be03940be400b800a007400f80d107ba00240b5801b0db205cc0408517002a000c005821500860612005c009002a001400e801f01a205ac1ec83dd02e625e400380030016037c155800f03be0622005c005003a007c0688015000e000c1e5800b1a4a2db46268cab00422ef2005c0150df6001400e801f01a20f74004816b00361b6408e8081000600940058c1518a22e042e98591019a377424081af1819009600a80090006271c59b8b7115fa09dc2e98591008212040d78b28801715ac004800700060f2c018800b16d61cd40128b96803f002402a80c8803b000c00480650a2e001400a8523223e21dc34e8e4100aa113c1be86070186007c031400d802a000c1e58351066e0b7440b8170800b0014006801b801201741ec4005802a0024001802f007600740168045089e010400280390036024c017802d00760074022844f008200e40d686c4808b00b400e800700060a541aa8038805b00740038003012e007401d802f002a00242278041000a012c00d8009007600742278041000a001c2a885a3008a00b412f81c1109500b6227801d00760054001802d05ee2ae2022c01500121f8c0be402d889e005401d8003003a002410a81e3005a0752020c015000e000c1d2820f019a377200ec01500060114020801c808b00bc7d58fad002a001c001804508e6132c36d804906aa100c1e281c2808b000c0038045005e005420181c30b4208ac7d581dd03d200242ff865b014e3eb4024c53b00b1011601d802f03d207747d5850f1f5a00540048003000a062c1b5801b070a15442cf81530dae0114024804d040200643648c1d0f81013600a800308f2009c03a884b01aa10b2024c02f1f5600ec2878fad002a002400183c10332101411b84f522620854021843f0c72037450d831104f90116123804d07821ed201dc02f229500e601781e9002a0024002801b000e000c0c5846e805f00bc01c80030a1e00541de84010082053c6a283b08073000c00a850f077a10040178009206e181c0a78fad02ce030c00f812108661b5c32f847704ed00be017844f00062f52017c007000601ec1da4015801202ba006c6df07b9002600482c503e6001c0018207001a0a540848186801b002442981b50006081c01b81d88013005400681f3000e000c004802f06020ee2017c003001a07cc3ac802f11ea00bc001800d03e6001c20b8801080500be001800d03e6001c0048053002200bc3ac83e70072105c2018e87093a1b7c4b3813c807300340f9800700060024029817f001a002400a81f307ce001c00183cb0e66079c38a81d90ee603e401c82ff008a086469740398c2a0e0401c85c4801300341f38003001205d40bc862b0d9e1dcc07c844d087a21dc37b4009802a00340f980070006002418082a0801300341f3800904c20cb2004c00d03e6000c004803b00d609843ac8517002a1fcc31c807700ea10f4013847901e20bbc0cb813711720e841a0810d0e3d0026001800d03e61d64028844d0012100c47a8196801300ec130863900a211340018007001a) (ReplayFast.packedGroup 4 0x60008016801f003c003401b802a1504009868300361dc200bc0150022005c8118015006e008a00fc01500261502002c6cb0009000e08d8311003d000600181bf0001008e28e8000804300040018176803f0554000401d9dd2000200dc709000100667288000802f099400040138bda0002008c4490001003613180008013196400040078df20002002c433000300340b58003000a000422386ba8003000c35d8003000a140c721878b0f86001c28a847300021a3c2a087cb07b600440a680088023001c008811d001a07140938029017e030404d8103060d002600e81f0800f1a5c000c001000b00340ac4001838a00340b58003002a0014006801b0002350c1e680070006001400a80011a86005c004801b079a01cc0068443098e006429787950e361e34390876d0c76337c63a8dfd02de128407f80fb071e0e341228e4f067e0d2c070873b0142172a004c0030036350c1e68073001a110c26380190a5e1e34390876d1c420a8c250838f071a16ac1a3800907720d4c12285931012090c2fc815f09150026001801b1a860f3400680079fc2058c2c08d4501820eec24e4001800600540028007003601cc0068443098e006429787950e362b140c1801301fa05ec0b180210546002419880010c3a0f542f8801f01c100860018015000a)) (q (ReplayFast.packedGroup 2 0x119c3098633006a00640d0883b0f6e0cec38c815100d60072004c015016a00340088d4706221ca400480e68007150400a80730a22004400281f1038a1a9400d85230026005c2ef84730996000c09780f70042016457140038996003c288848d0016078c0018770802f15d4007400980d61ecc0a885ab0011) (ReplayFast.packedGroup 1 0x3853d002a003c008800503e2071400d80030ee2150400f800d000200240c8845d0262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27128 : (runProg 6 (evenMask 217) (s27128,get4 s27128 0) p27128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h64 h76 h78 h80 h87 h90 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u26 (R u12 Z1416 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1425 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1427 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1429 12) 26) 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4636,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1109,Z6386,Z1109,Z1109⟩,⟨Z1991,Z7262,Z1991,Z1991⟩,Z2772⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z5399 u20 20),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),Z6737,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2178,Z7571,Z2178,Z2178⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5706 u27 27) u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1537 26),Z6897,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2330 45),Z7777,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨Z921,(R (R Z5847 u60 60) u124 124),Z921,Z921⟩,⟨Z1833,Z7076,Z1833,Z1833⟩,(R u113 Z2553 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,Z6472,Z1133,Z1133⟩,⟨Z2035,Z7427,Z2035,Z2035⟩,Z2810⟩,⟨⟨(R u8 Z251 8),(R (R Z5507 u60 60) u124 124),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z6790,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2223 43),Z7606,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5746,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,Z6943,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7823,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3434⟩,⟨⟨(R Z983 u87 87),Z5982,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1877,Z7111,Z1877,Z1877⟩,(R u113 Z2613 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5276 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1152,Z6582,Z1152,Z1152⟩,⟨Z2060,Z7458,Z2060,Z2060⟩,Z2840⟩,⟨⟨Z344,(R Z5559 u87 87),Z344,Z344⟩,⟨(R Z1408 u92 92),Z6827,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2243 43),Z7654,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5770 u32 32),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6971,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2491 49),Z3506⟩,⟨⟨Z1038,Z6066,Z1038,Z1038⟩,⟨(R u109 Z1925 109),Z7160,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2675 u124 124),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5337 u20 20) u60 60) u87 87) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1204 8),Z6696,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2087,Z7503,Z2087,Z2087⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z5660 u27 27) u60 60) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1504,Z6869,Z1504,Z1504⟩,⟨(R u109 Z2313 109),Z7678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3250⟩,⟨⟨Z764,(R (R Z5804 u60 60) u124 124),Z764,Z764⟩,⟨Z1774,Z7006,Z1774,Z1774⟩,(R u113 Z2521 113),Z3613⟩,⟨⟨Z1093,Z6186,Z1093,Z1093⟩,⟨Z1972,Z7223,Z1972,Z1972⟩,(R u113 Z2720 113),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4664 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z6406,Z1113,Z1113⟩,⟨Z1995,Z7281,Z1995,Z1995⟩,(R Z2781 u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5416 u20 20) u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1306,Z6743,Z1306,Z1306⟩,⟨Z2201,Z7575,Z2201,Z2201⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5714 u32 32) u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1553 78),Z6906,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2335 45),Z7783,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3337⟩,⟨⟨Z932,(R (R Z5857 u60 60) u124 124),Z932,Z932⟩,⟨Z1853,Z7083,Z1853,Z1853⟩,(R u113 Z2557 113),Z3758⟩⟩,⟨⟨⟨Z35,(R (R (R Z5232 u60 60) u87 87) u124 124),Z35,Z35⟩,⟨Z1138,Z6480,Z1138,Z1138⟩,⟨Z2044,Z7431,Z2044,Z2044⟩,Z2816⟩,⟨⟨(R u78 Z282 78),(R (R Z5532 u32 32) u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z6806,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2228 107),Z7614,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z5754 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1619 u87 87),Z6953,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,Z7843,Z2435,Z2435⟩,Z3464⟩,⟨⟨Z1016,Z6006,Z1016,Z1016⟩,⟨Z1881,Z7115,Z1881,Z1881⟩,Z2626,Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5295 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1156,Z6590,Z1156,Z1156⟩,⟨(R u8 Z2065 8),Z7468,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2846⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5567 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1412,Z6849,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7658,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 Z722 78),(R (R (R Z5776 u32 32) u60 60) u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1742,Z6976,Z1742,Z1742⟩,(R u113 Z2507 113),Z3524⟩,⟨⟨Z1042,Z6086,Z1042,Z1042⟩,⟨Z1939,Z7189,Z1939,Z1939⟩,(R Z2679 u124 124),Z3878⟩⟩,⟨⟨⟨Z139,(R (R Z5375 u20 20) u32 32),Z139,Z139⟩,⟨Z1240,Z6719,Z1240,Z1240⟩,⟨(R Z2098 u72 72),Z7531,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z5671 u27 27) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z6874,Z1509,Z1509⟩,⟨(R u109 Z2317 109),Z7697,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5815 u60 60) u124 124),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1780,Z7016,Z1780,Z1780⟩,(R u49 Z2525 49),Z3635⟩,⟨⟨Z1097,Z6218,Z1097,Z1097⟩,⟨Z1979,Z7230,Z1979,Z1979⟩,Z2734,(R (R (R Z4504 u27 27) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4700 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z6430,Z1122,Z1122⟩,⟨Z2020,Z7412,Z2020,Z2020⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5470 u32 32) u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z6762,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2206,Z7586,Z2206,Z2206⟩,(R u26 Z2965 26)⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5723 u126 126),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1586,Z6915,Z1586,Z1586⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7788,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3380⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5863 u60 60) u124 124),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1864,Z7091,Z1864,Z1864⟩,(R u49 Z2576 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5258 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,Z6488,Z1143,Z1143⟩,⟨Z2049,Z7440,Z2049,Z2049⟩,Z2827⟩,⟨⟨(R Z296 u72 72),(R (R Z5544 u32 32) u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1327 26),Z6813,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2233 107),Z7627,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5761 u32 32),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u80 Z1659 80),Z6962,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R (R Z2460 u16 16) u64 64),Z3489⟩,⟨⟨Z1022,Z6034,Z1022,Z1022⟩,⟨Z1886,Z7140,Z1886,Z1886⟩,(R (R Z2652 u20 20) u60 60),Z3827⟩⟩,⟨⟨⟨Z88,Z5306,Z88,Z88⟩,⟨Z1160,Z6630,Z1160,Z1160⟩,⟨(R u8 Z2069 8),Z7476,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2853⟩,⟨⟨(R u8 Z357 8),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1471,Z6853,Z1471,Z1471⟩,⟨(R (R Z2294 u76 76) u124 124),Z7667,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5781 u32 32) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z6980,Z1755,Z1755⟩,(R u113 Z2511 113),Z3546⟩,⟨⟨Z1065,Z6118,Z1065,Z1065⟩,⟨Z1956,Z7196,Z1956,Z1956⟩,(R u49 Z2688 49),Z3885⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R (R (R Z5379 u20 20) u32 32) u60 60) u124 124),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6725,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7535,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2880 128)⟩,⟨⟨Z459,(R (R (R Z5684 u27 27) u60 60) u124 124),Z459,Z459⟩,⟨Z1515,Z6881,Z1515,Z1515⟩,⟨(R u109 Z2322 109),Z7703,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5828,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z7024,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2529 49),Z3677⟩,⟨⟨Z1101,Z6304,Z1101,Z1101⟩,⟨Z1983,Z7239,Z1983,Z1983⟩,Z2750,(R Z4546 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z6460,Z1127,Z1127⟩,⟨Z2026,Z7419,Z2026,Z2026⟩,Z2797⟩,⟨⟨(R u65 Z237 65),Z5494,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1315 26),Z6786,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2216 43),Z7600,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u45 Z633 45),(R (R Z5740 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1594 u27 27) u32 32),Z6938,(R (R Z1594 u27 27) u32 32),(R (R Z1594 u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7797,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3397⟩,⟨⟨Z970,(R (R (R Z5872 u60 60) u124 124) u126 126),Z970,Z970⟩,⟨Z1873,Z7102,Z1873,Z1873⟩,(R u113 Z2603 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5269 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,Z6526,Z1147,Z1147⟩,⟨(R u8 Z2056 8),Z7454,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u8 Z310 8),(R (R (R (R Z5548 u32 32) u60 60) u87 87) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1401,Z6823,Z1401,Z1401⟩,⟨(R u107 Z2238 107),Z7639,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5766 u32 32) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u128 Z1666 128),Z6966,(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u80 Z2479 80),Z3498⟩,⟨⟨Z1031,Z6052,Z1031,Z1031⟩,⟨Z1890,Z7146,Z1890,Z1890⟩,Z2666,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5311 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,Z6674,Z1165,Z1165⟩,⟨Z2080,Z7483,Z2080,Z2080⟩,(R Z2866 u64 64)⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z5584 u60 60) u87 87) u124 124) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1489,Z6858,Z1489,Z1489⟩,⟨(R u45 Z2309 45),Z7673,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z752 80),(R (R (R (R Z5786 u32 32) u60 60) u124 124) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1770,Z7002,Z1770,Z1770⟩,(R u113 Z2516 113),Z3591⟩,⟨⟨Z1077,Z6146,Z1077,Z1077⟩,⟨Z1966,Z7215,Z1966,Z1966⟩,(R u113 Z2713 113),(R (R Z4258 u20 20) u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z5387 u20 20) u60 60) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1292,Z6733,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7561,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2885⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5695 u27 27) u60 60) u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1519,Z6892,Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z7772,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5840 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z7050,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113),Z3688⟩,⟨⟨Z1105,Z6336,Z1105,Z1105⟩,⟨Z1987,Z7258,Z1987,Z1987⟩,Z2759,(R (R (R Z4580 u32 32) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4640 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,Z6394,Z1110,Z1110⟩,⟨Z1992,Z7263,Z1992,Z1992⟩,Z2773⟩,⟨⟨Z194,(R (R (R Z5405 u20 20) u60 60) u124 124),Z194,Z194⟩,⟨(R Z1302 u90 90),Z6739,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2196,Z7572,Z2196,Z2196⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),(R Z5708 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1543 u14 14) u32 32),Z6898,(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u45 Z2331 45),Z7778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩,⟨⟨Z922,(R (R (R Z5850 u60 60) u124 124) u126 126),Z922,Z922⟩,⟨Z1837,Z7077,Z1837,Z1837⟩,(R u113 Z2554 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5219 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6474,Z1134,Z1134⟩,⟨Z2038,Z7428,Z2038,Z2038⟩,Z2811⟩,⟨⟨(R u8 Z263 8),(R (R Z5521 u27 27) u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z6793,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2224 43),Z7608,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5747 u60 60) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z6944,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7833,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨(R Z984 u87 87),Z5984,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1878,Z7112,Z1878,Z1878⟩,(R u113 Z2614 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5282 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1153,Z6584,Z1153,Z1153⟩,⟨(R u8 Z2062 8),Z7459,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2841⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5561 u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1409 u92 92),Z6830,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7655,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z714 78),(R (R (R Z5771 u32 32) u60 60) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6973,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2495 49),Z3517⟩,⟨⟨(R Z1039 u92 92),Z6068,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1930 109),Z7163,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2676 u124 124),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5353 u20 20) u27 27) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1211 8),Z6713,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2089,Z7506,Z2089,Z2089⟩,Z2872⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5661 u27 27) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1505,Z6870,Z1505,Z1505⟩,⟨(R u109 Z2314 109),Z7679,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3252⟩,⟨⟨Z776,(R (R Z5808 u60 60) u124 124),Z776,Z776⟩,⟨Z1775,Z7007,Z1775,Z1775⟩,Z2522,Z3620⟩,⟨⟨(R Z1094 u87 87),Z6198,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1973,Z7225,Z1973,Z1973⟩,(R u113 Z2725 113),(R Z4364 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4684 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6414,Z1114,Z1114⟩,⟨Z1996,Z7402,Z1996,Z1996⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5428 u60 60) u87 87) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z6744,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2202,Z7576,Z2202,Z2202⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z559 u76 76),(R (R Z5715 u32 32) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u78 Z1559 78),Z6908,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2337 45),Z7784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3372⟩,⟨⟨(R Z933 u90 90),(R Z5858 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,Z7086,Z1856,Z1856⟩,(R u113 Z2558 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5233 u87 87) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z6482,Z1139,Z1139⟩,⟨Z2046,Z7432,Z2046,Z2046⟩,Z2818⟩,⟨⟨(R u78 Z290 78),(R Z5537 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u26 Z1324 26),Z6809,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2229 107),Z7618,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R u109 Z663 109),(R Z5756 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1622 u87 87),Z6954,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R Z2456 u64 64),Z3465⟩,⟨⟨Z1018,Z6008,Z1018,Z1018⟩,⟨Z1882,Z7116,Z1882,Z1882⟩,Z2628,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5296 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1157,Z6594,Z1157,Z1157⟩,⟨Z2066,Z7469,Z2066,Z2066⟩,Z2847⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z5569 u60 60) u87 87) u124 124),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1466,Z6850,Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z7661,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3211⟩,⟨⟨Z724,(R (R Z5777 u32 32) u126 126),Z724,Z724⟩,⟨Z1744,Z6977,Z1744,Z1744⟩,(R u113 Z2508 113),Z3525⟩,⟨⟨Z1044,Z6088,Z1044,Z1044⟩,⟨Z1943,Z7190,Z1943,Z1943⟩,(R Z2680 u124 124),Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z5376 u20 20) u32 32),Z141,Z141⟩,⟨Z1242,Z6722,Z1242,Z1242⟩,⟨(R Z2099 u72 72),Z7532,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2876⟩,⟨⟨(R u65 Z440 65),(R Z5672 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z6875,Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z7699,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5818,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1781,Z7018,Z1781,Z1781⟩,(R u49 Z2526 49),Z3641⟩,⟨⟨Z1098,Z6298,Z1098,Z1098⟩,⟨Z1980,Z7232,Z1980,Z1980⟩,Z2737,(R (R Z4541 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4712 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,Z6434,Z1124,Z1124⟩,⟨Z2021,Z7414,Z2021,Z2021⟩,Z2787⟩,⟨⟨(R u65 Z231 65),(R (R Z5478 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1312 26),Z6780,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2212 43),Z7597,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5729 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1587,Z6933,Z1587,Z1587⟩,⟨(R u109 Z2360 109),Z7791,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3388⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R (R Z5866 u60 60) u124 124) u126 126),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1866,Z7095,Z1866,Z1866⟩,(R u49 Z2579 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5263,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1144,Z6498,Z1144,Z1144⟩,⟨(R u8 Z2053 8),Z7441,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2830⟩,⟨⟨Z300,(R (R Z5545 u32 32) u87 87),Z300,Z300⟩,⟨Z1397,Z6814,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z7628,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5763 u32 32),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u128 Z1660 128),Z6963,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u80 Z2474 80),Z3491⟩,⟨⟨Z1025,Z6042,Z1025,Z1025⟩,⟨Z1887,Z7141,Z1887,Z1887⟩,Z2660,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5307 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z6638,Z1161,Z1161⟩,⟨Z2076,Z7477,Z2076,Z2076⟩,Z2856⟩,⟨⟨(R u8 Z359 8),(R Z5580 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1477,Z6854,Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z7668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5783 u32 32) u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,Z6983,Z1756,Z1756⟩,(R u113 Z2512 113),Z3551⟩,⟨⟨Z1067,Z6122,Z1067,Z1067⟩,⟨Z1959,Z7198,Z1959,Z1959⟩,(R u49 Z2694 49),Z3886⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R (R Z5380 u20 20) u32 32) u126 126),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6727,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7536,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5685 u27 27) u126 126),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1516,Z6886,Z1516,Z1516⟩,⟨(R u109 Z2323 109),Z7706,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5829 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),Z7027,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2530 49),Z3680⟩,⟨⟨Z1102,Z6314,Z1102,Z1102⟩,⟨Z1984,Z7242,Z1984,Z1984⟩,Z2754,(R Z4562 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4728 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z6462,Z1128,Z1128⟩,⟨Z2029,Z7420,Z2029,Z2029⟩,Z2807⟩,⟨⟨(R u65 Z239 65),(R (R Z5496 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1316 26),Z6787,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2217 43),Z7601,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u45 Z634 45),(R Z5741 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1599,Z6940,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7798,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3399⟩,⟨⟨Z971,Z5958,Z971,Z971⟩,⟨Z1874,Z7103,Z1874,Z1874⟩,(R u113 Z2604 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5270 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,Z6574,Z1149,Z1149⟩,⟨Z2057,Z7455,Z2057,Z2057⟩,(R Z2837 u87 87)⟩,⟨⟨Z320,(R (R (R Z5549 u32 32) u87 87) u126 126),Z320,Z320⟩,⟨Z1403,Z6824,Z1403,Z1403⟩,⟨(R u107 Z2239 107),Z7641,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5767 u32 32),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6967,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,(R u128 (R u80 Z2480 80) 128),Z3500⟩,⟨⟨Z1034,Z6054,Z1034,Z1034⟩,⟨(R u45 Z1892 45),Z7152,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2667,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5330 u20 20) u32 32) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,Z6676,Z1166,Z1166⟩,⟨Z2081,Z7484,Z2081,Z2081⟩,Z2867⟩,⟨⟨(R u8 Z366 8),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1493,Z6863,Z1493,Z1493⟩,⟨(R u45 Z2310 45),Z7674,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5787 u32 32) u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1771,Z7003,Z1771,Z1771⟩,(R u113 Z2517 113),Z3595⟩,⟨⟨(R Z1089 u87 87),Z6148,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1967,Z7216,Z1967,Z1967⟩,(R u113 Z2714 113),(R (R Z4274 u20 20) u32 32)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5392 u20 20),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1293,Z6734,Z1293,Z1293⟩,⟨Z2155,Z7567,Z2155,Z2155⟩,(R u128 Z2886 128)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R (R Z5699 u27 27) u60 60) u124 124),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u26 Z1524 26),Z6893,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2327 109),Z7773,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5843,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),Z7069,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2550 113),Z3707⟩,⟨⟨Z1106,Z6350,Z1106,Z1106⟩,⟨Z1988,Z7259,Z1988,Z1988⟩,Z2763,(R (R Z4584 u32 32) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4644 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z6402,Z1111,Z1111⟩,⟨Z1993,Z7270,Z1993,Z1993⟩,Z2776⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1304 u90 90),Z6740,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,Z7573,Z2197,Z2197⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),(R Z5709 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1547,Z6904,Z1547,Z1547⟩,⟨(R u45 Z2332 45),Z7779,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3322⟩,⟨⟨(R Z930 u90 90),(R (R Z5851 u60 60) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1849,Z7078,Z1849,Z1849⟩,(R u113 Z2555 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5225 u32 32) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,Z6476,Z1136,Z1136⟩,⟨Z2041,Z7429,Z2041,Z2041⟩,Z2812⟩,⟨⟨(R Z272 u14 14),(R (R (R Z5522 u27 27) u32 32) u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z6797,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2226 107),Z7612,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,Z6947,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7834,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨(R Z985 u87 87),Z5994,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,Z7113,Z1879,Z1879⟩,(R u113 Z2616 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5289 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z6586,Z1154,Z1154⟩,⟨Z2063,Z7462,Z2063,Z2063⟩,Z2843⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5563 u60 60) u87 87) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1410 u92 92),Z6833,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),Z7656,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z715 78),(R (R Z5772 u32 32) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6974,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2505 49),Z3519⟩,⟨⟨(R Z1040 u92 92),Z6074,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1931 109),Z7164,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2677,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5373 u20 20) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1217 8),Z6716,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2092,Z7508,Z2092,Z2092⟩,Z2873⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5664 u27 27) u32 32),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1506,Z6871,Z1506,Z1506⟩,⟨(R u109 Z2315 109),Z7682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3255⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5811 u60 60) u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1778,Z7010,Z1778,Z1778⟩,(R u49 Z2523 49),Z3632⟩,⟨⟨Z1095,Z6206,Z1095,Z1095⟩,⟨Z1975,Z7227,Z1975,Z1975⟩,(R u113 Z2726 113),(R (R (R Z4412 u60 60) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4688 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z6416,Z1115,Z1115⟩,⟨Z2006,Z7405,Z2006,Z2006⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5451 u27 27) u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z6745,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2203,Z7579,Z2203,Z2203⟩,Z2942⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5716 u32 32),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6912,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2356 109),Z7785,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5860 u60 60) u124 124) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,Z7089,Z1859,Z1859⟩,Z2574,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5248 u27 27) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z6484,Z1140,Z1140⟩,⟨Z2047,Z7435,Z2047,Z2047⟩,Z2819⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5539 u60 60) u87 87) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1325 26),Z6811,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2230 107),Z7619,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z664 109),(R Z5757 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1623 u87 87),Z6959,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R Z2457 u16 16),Z3467⟩,⟨⟨Z1019,Z6014,Z1019,Z1019⟩,⟨Z1884,Z7138,Z1884,Z1884⟩,(R (R Z2650 u20 20) u60 60),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5300 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,Z6596,Z1158,Z1158⟩,⟨(R u8 Z2067 8),Z7474,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2850⟩,⟨⟨(R u8 Z354 8),(R (R Z5570 u87 87) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1467,Z6851,Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z7663,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z746 u16 16),(R Z5779 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1746,Z6978,Z1746,Z1746⟩,(R u113 Z2509 113),Z3528⟩,⟨⟨Z1063,Z6094,Z1063,Z1063⟩,⟨Z1950,Z7191,Z1950,Z1950⟩,Z2681,Z3881⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z5377 u20 20) u32 32),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1245,Z6723,Z1245,Z1245⟩,⟨(R Z2100 u72 72),Z7533,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5677 u27 27) u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,Z6878,Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z7701,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5819,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z7022,Z1782,Z1782⟩,(R u49 Z2527 49),Z3654⟩,⟨⟨Z1099,Z6300,Z1099,Z1099⟩,⟨Z1981,Z7234,Z1981,Z1981⟩,Z2748,(R (R Z4543 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4716 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z6442,Z1125,Z1125⟩,⟨Z2022,Z7417,Z2022,Z2022⟩,Z2795⟩,⟨⟨(R u65 Z232 65),(R (R Z5485 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1313 26),Z6781,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2213 43),Z7598,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z618,(R Z5730 u126 126),Z618,Z618⟩,⟨Z1588,Z6934,Z1588,Z1588⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7792,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3392⟩,⟨⟨(R Z959 u20 20),(R (R Z5867 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1867,Z7098,Z1867,Z1867⟩,(R u49 Z2588 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5265 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,Z6506,Z1145,Z1145⟩,⟨Z2054,Z7442,Z2054,Z2054⟩,Z2834⟩,⟨⟨(R u8 Z308 8),(R (R Z5546 u32 32) u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1398,Z6820,Z1398,Z1398⟩,⟨(R u107 Z2235 107),Z7634,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z702 78),(R Z5764 u32 32),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6964,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u80 Z2476 80),Z3495⟩,⟨⟨Z1027,Z6044,Z1027,Z1027⟩,⟨Z1888,Z7142,Z1888,Z1888⟩,Z2661,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5308 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1163,Z6646,Z1163,Z1163⟩,⟨Z2077,Z7479,Z2077,Z2077⟩,Z2859⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5581 u60 60) u87 87) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1487,Z6856,Z1487,Z1487⟩,⟨(R u45 Z2300 45),Z7669,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3238 128)⟩,⟨⟨Z750,(R (R Z5784 u32 32) u126 126),Z750,Z750⟩,⟨Z1768,Z6990,Z1768,Z1768⟩,(R u113 Z2514 113),Z3557⟩,⟨⟨Z1068,Z6124,Z1068,Z1068⟩,⟨Z1962,Z7200,Z1962,Z1962⟩,(R u113 Z2708 113),(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨Z177,(R Z5382 u20 20),Z177,Z177⟩,⟨Z1254,Z6728,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7555,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u78 Z492 78),(R Z5689 u27 27),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1517,Z6888,Z1517,Z1517⟩,⟨(R u109 Z2324 109),Z7708,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5835 u60 60) u124 124) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),Z7029,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2531 49),Z3684⟩,⟨⟨Z1103,Z6316,Z1103,Z1103⟩,⟨Z1985,Z7246,Z1985,Z1985⟩,Z2756,(R Z4570 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5194 u20 20) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,Z6466,Z1131,Z1131⟩,⟨Z2032,Z7423,Z2032,Z2032⟩,Z2808⟩,⟨⟨Z244,(R (R Z5500 u60 60) u124 124),Z244,Z244⟩,⟨(R u26 Z1317 26),Z6788,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2221 43),Z7602,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5744 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1602,Z6941,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7803,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3432⟩,⟨⟨Z972,Z5962,Z972,Z972⟩,⟨Z1875,Z7104,Z1875,Z1875⟩,(R u113 Z2605 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5273 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1150,Z6578,Z1150,Z1150⟩,⟨(R u8 Z2058 8),Z7456,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2838 u87 87)⟩,⟨⟨Z326,(R (R Z5550 u32 32) u87 87),Z326,Z326⟩,⟨Z1404,Z6825,Z1404,Z1404⟩,⟨(R u107 Z2240 107),Z7652,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5768 u32 32),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6968,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u128 (R u80 Z2481 80) 128),Z3501⟩,⟨⟨(R Z1036 u92 92),Z6056,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1918 109),Z7158,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2670,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5332 u20 20) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6682,Z1167,Z1167⟩,⟨Z2083,Z7489,Z2083,Z2083⟩,(R u128 Z2868 128)⟩,⟨⟨(R u8 Z369 8),(R (R Z5586 u87 87) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1497,Z6865,Z1497,Z1497⟩,⟨(R u45 Z2311 45),Z7675,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z5788 u32 32) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1772,Z7004,Z1772,Z1772⟩,(R u113 Z2518 113),Z3599⟩,⟨⟨(R Z1090 u87 87),Z6162,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1969,Z7218,Z1969,Z1969⟩,(R u113 Z2718 113),(R (R (R Z4302 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z5394 u20 20) u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1296,Z6735,Z1296,Z1296⟩,⟨Z2175,Z7569,Z2175,Z2175⟩,Z2889⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z5702 u27 27) u60 60) u124 124),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u26 Z1526 26),Z6895,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2328 109),Z7774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨Z883,(R (R Z5844 u60 60) u124 124),Z883,Z883⟩,⟨(R u107 Z1828 107),Z7070,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2551 113),Z3708⟩,⟨⟨Z1107,Z6366,Z1107,Z1107⟩,⟨Z1989,Z7260,Z1989,Z1989⟩,Z2764,(R (R Z4612 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4662 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,Z6404,Z1112,Z1112⟩,⟨Z1994,Z7279,Z1994,Z1994⟩,Z2779⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5412 u20 20) u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1305 u90 90),Z6742,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2200,Z7574,Z2200,Z2200⟩,(R u113 Z2930 113)⟩,⟨⟨(R u107 Z557 107),(R Z5711 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1548 78),Z6905,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2334 45),Z7782,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R Z931 u90 90),(R (R Z5854 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,Z7079,Z1850,Z1850⟩,(R u113 Z2556 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5230 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,Z6478,Z1137,Z1137⟩,⟨Z2043,Z7430,Z2043,Z2043⟩,Z2815⟩,⟨⟨(R u78 Z281 78),(R (R (R (R Z5529 u27 27) u60 60) u87 87) u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z6800,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2227 107),Z7613,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5751 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,Z6950,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7837,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨(R Z988 u87 87),Z5996,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,Z7114,Z1880,Z1880⟩,(R u113 Z2617 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5293,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z6588,Z1155,Z1155⟩,⟨(R u8 Z2064 8),Z7464,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2844⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5564 u87 87) u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1411 u92 92),Z6848,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7657,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z716 78),(R Z5773 u32 32),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1731,Z6975,Z1731,Z1731⟩,(R u113 Z2506 113),Z3521⟩,⟨⟨(R Z1041 u92 92),Z6078,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1936 109),Z7167,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2678 u124 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5374 u20 20) u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1223 u20 20) u32 32),Z6718,(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R Z2097 u72 72),Z7509,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u128 Z2874 128)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R (R Z5669 u27 27) u32 32) u60 60) u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1507,Z6872,Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z7683,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3263⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1779,Z7012,Z1779,Z1779⟩,(R u49 Z2524 49),Z3633⟩,⟨⟨Z1096,Z6214,Z1096,Z1096⟩,⟨Z1976,Z7229,Z1976,Z1976⟩,Z2731,(R Z4470 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4698 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,Z6422,Z1119,Z1119⟩,⟨Z2018,Z7411,Z2018,Z2018⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z5461 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z6758,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2204,Z7584,Z2204,Z2204⟩,Z2946⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5722 u60 60) u124 124),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1572,Z6913,Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z7787,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3378⟩,⟨⟨Z936,(R (R Z5861 u60 60) u124 124),Z936,Z936⟩,⟨Z1862,Z7090,Z1862,Z1862⟩,Z2575,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5255 u27 27) u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z6486,Z1142,Z1142⟩,⟨Z2048,Z7438,Z2048,Z2048⟩,Z2821⟩,⟨⟨(R u78 Z293 78),(R (R Z5543 u32 32) u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1326 26),Z6812,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2232 107),Z7623,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z5758 u32 32) u60 60) u124 124),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u80 Z1654 80),Z6960,(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R (R Z2458 u16 16) u64 64),Z3488⟩,⟨⟨Z1021,Z6022,Z1021,Z1021⟩,⟨Z1885,Z7139,Z1885,Z1885⟩,(R Z2651 u20 20),Z3825⟩⟩,⟨⟨⟨Z87,(R (R Z5304 u60 60) u124 124),Z87,Z87⟩,⟨Z1159,Z6606,Z1159,Z1159⟩,⟨(R u8 Z2068 8),Z7475,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2852⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1468,Z6852,Z1468,Z1468⟩,⟨(R u107 Z2273 107),Z7665,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5780 u32 32) u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z6979,Z1754,Z1754⟩,(R u113 Z2510 113),Z3545⟩,⟨⟨Z1064,Z6102,Z1064,Z1064⟩,⟨Z1955,Z7193,Z1955,Z1955⟩,(R u49 Z2682 49),Z3882⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z5378 u20 20) u32 32),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6724,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R Z2101 u72 72),Z7534,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2879⟩,⟨⟨Z455,(R (R Z5678 u27 27) u126 126),Z455,Z455⟩,⟨Z1514,Z6879,Z1514,Z1514⟩,⟨(R u109 Z2321 109),Z7702,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5825 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z7023,Z1784,Z1784⟩,(R u49 Z2528 49),Z3672⟩,⟨⟨Z1100,Z6302,Z1100,Z1100⟩,⟨Z1982,Z7236,Z1982,Z1982⟩,Z2749,(R (R Z4544 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,Z6458,Z1126,Z1126⟩,⟨Z2025,Z7418,Z2025,Z2025⟩,Z2796⟩,⟨⟨(R u65 Z233 65),(R (R Z5491 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1314 26),Z6784,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2214 43),Z7599,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u45 Z631 45),(R (R Z5735 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1592,Z6937,Z1592,Z1592⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7794,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3395⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5869 u60 60) u124 124) u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1869,Z7101,Z1869,Z1869⟩,(R u113 Z2602 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5266 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,Z6518,Z1146,Z1146⟩,⟨Z2055,Z7453,Z2055,Z2055⟩,(R Z2835 u87 87)⟩,⟨⟨(R u8 Z309 8),(R (R Z5547 u32 32) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1399,Z6822,Z1399,Z1399⟩,⟨(R u107 Z2237 107),Z7637,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z5765 u32 32) u60 60) u124 124),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u80 Z1665 80),Z6965,(R u80 Z1665 80),(R u80 Z1665 80)⟩,(R u128 (R u80 Z2477 80) 128),Z3496⟩,⟨⟨Z1028,Z6050,Z1028,Z1028⟩,⟨Z1889,Z7143,Z1889,Z1889⟩,Z2664,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,Z6658,Z1164,Z1164⟩,⟨Z2078,Z7480,Z2078,Z2078⟩,(R Z2864 u64 64)⟩,⟨⟨(R u8 Z363 8),(R (R Z5582 u87 87) u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1488,Z6857,Z1488,Z1488⟩,⟨(R u45 Z2301 45),Z7670,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u80 Z751 80),(R Z5785 u32 32),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1769,Z7001,Z1769,Z1769⟩,(R u113 Z2515 113),Z3589⟩,⟨⟨Z1076,Z6134,Z1076,Z1076⟩,⟨Z1965,Z7206,Z1965,Z1965⟩,(R u113 Z2712 113),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,(R Z5385 u20 20),Z183,Z183⟩,⟨(R Z1280 u27 27),Z6729,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7557,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5690 u27 27) u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1518,Z6889,Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z7770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5836 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z7032,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2532 49),Z3686⟩,⟨⟨Z1104,Z6334,Z1104,Z1104⟩,⟨Z1986,Z7257,Z1986,Z1986⟩,Z2757,(R (R (R Z4578 u32 32) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5201 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,Z6470,Z1132,Z1132⟩,⟨Z2034,Z7425,Z2034,Z2034⟩,Z2809⟩,⟨⟨Z247,(R (R (R Z5506 u60 60) u124 124) u126 126),Z247,Z247⟩,⟨(R u28 (R u26 Z1318 26) 28),Z6789,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2222 43),Z7603,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5745 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1605,Z6942,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7819,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩,⟨⟨Z982,Z5978,Z982,Z982⟩,⟨Z1876,Z7109,Z1876,Z1876⟩,(R u113 Z2612 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5274 u32 32) u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1151,Z6580,Z1151,Z1151⟩,⟨(R u8 Z2059 8),Z7457,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2839 u87 87)⟩,⟨⟨Z341,(R (R (R Z5556 u60 60) u87 87) u124 124),Z341,Z341⟩,⟨(R Z1407 u92 92),Z6826,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),Z7653,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3176⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5769 u32 32),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6969,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2490 49),Z3505⟩,⟨⟨(R Z1037 u92 92),Z6058,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1924 109),Z7159,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2673,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5333 u20 20) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z6694,Z1201,Z1201⟩,⟨Z2086,Z7492,Z2086,Z2086⟩,Z2870⟩,⟨⟨(R u8 Z372 8),(R (R Z5653 u27 27) u32 32),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1503,Z6867,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z7676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 Z758 80),Z5792,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1773,Z7005,Z1773,Z1773⟩,(R u113 Z2519 113),Z3609⟩,⟨⟨(R Z1091 u87 87),Z6182,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1970,Z7221,Z1970,Z1970⟩,(R u113 Z2719 113),Z4340⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z5398 u20 20),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1299,Z6736,Z1299,Z1299⟩,⟨Z2177,Z7570,Z2177,Z2177⟩,Z2893⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R (R (R Z5705 u27 27) u60 60) u124 124) u126 126),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1528,Z6896,Z1528,Z1528⟩,⟨Z2329,Z7776,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R Z906 u20 20),Z5846,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1830 107),Z7073,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2552 113),Z3710⟩,⟨⟨Z1108,Z6368,Z1108,Z1108⟩,⟨Z1990,Z7261,Z1990,Z1990⟩,Z2770,(R Z4616 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27128 ok27128)
