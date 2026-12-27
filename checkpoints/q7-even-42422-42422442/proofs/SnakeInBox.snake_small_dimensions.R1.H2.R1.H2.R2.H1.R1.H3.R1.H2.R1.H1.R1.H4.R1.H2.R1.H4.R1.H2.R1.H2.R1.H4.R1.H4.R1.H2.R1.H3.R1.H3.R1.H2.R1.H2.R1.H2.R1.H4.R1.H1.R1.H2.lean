import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s40543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953199) (lf 8781695107665167712298) (lf 57349)) (node (lf 125906229469349) (lf 1116999921649516590) (lf 125906229469349) (lf 125906229469349)) (node (lf 31339772813353) (lf 6715398563727063498796) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023623) (lf 140753058463827) (lf 2023623) (lf 2023623))) (node (node (lf 9740205152083657170948) (lf 3162411) (lf 130857722298424) (lf 9740205152083657170948)) (node (lf 1044931881915957384) (lf 6862900447727854010392) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 69823350956091) (lf 7822284274044454305838) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515))) (node (node (lf 9597722761) (lf 3490133) (lf 9597722761) (lf 9597722761)) (node (lf 61026049810471) (lf 9371846792941266337816) (lf 61026049810471) (lf 61026049810471)) (node (lf 565315) (lf 9150512904345811009594) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 6567779561946705330196) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122774184073) (lf 954852741401444376) (lf 84122774184073) (lf 84122774184073)) (node (lf 133602945179827) (lf 7822320294045380313118) (lf 133602945179827) (lf 133602945179827)) (node (lf 182524299477004) (lf 950367284655325222) (lf 182524299477004) (lf 182524299477004)) (node (lf 1117027414004498644) (lf 90163980468260) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1204363) (lf 3162371) (lf 882802288551755824) (lf 1204363)) (node (lf 96218610196615) (lf 954863187500105782) (lf 96218610196615) (lf 96218610196615)) (node (lf 66524816023593) (lf 7084369473998944649260) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040025) (lf 6125057697579801018376) (lf 2040025) (lf 2040025))) (node (node (lf 7379454317793297612932) (lf 3326259) (lf 129756331376700) (lf 7379454317793297612932)) (node (lf 102816082649227) (lf 6420241640352802766872) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216607263) (lf 7600878312461798129716) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241477) (lf 1153011673955860492) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 105015240155279) (lf 9150341752166807830558) (lf 105015240155279) (lf 105015240155279)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 129752304648212) (lf 7449960527) (lf 7449960527))) (node (node (lf 12550627475) (lf 954852741804097566) (lf 12550627475) (lf 12550627475)) (node (lf 33538661834773) (lf 7822194198753371848744) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712209) (lf 950357389721616432) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 1062977066414964772) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 1099008063262588976) (lf 9463472261)) (node (lf 22542605918217) (lf 900825483422728227) (lf 22542605918217) (lf 22542605918217)) (node (lf 94905178115550791936065562) (lf 7600959372857044434988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056403) (lf 1062940780651659272) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3350935) (lf 8781587032269226901566) (lf 1155085)) (node (lf 26941055082509) (lf 7822203197156533583896) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551866551) (lf 9150539922645040398388) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638257831) (lf 129751767777292) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651726) (lf 7379481342685233922078) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99135754527527676485877768) (lf 1071972718918615048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144045712428351662) (lf 1099008061383540756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 105014032031887) (lf 105014032031887)) (node (lf 93091568025198314593337364) (lf 7600869298665473605672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 14160461880) (lf 1744981) (lf 1744981)) (node (lf 141303956185305) (lf 129753512640550) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 107756703416376) (lf 9597689991)) (node (lf 57727649128457) (lf 1144024269602144328) (lf 57727649128457) (lf 57727649128457)) (node (lf 4094124085) (lf 9371756733043346669614) (lf 4094124085) (lf 4094124085)) (node (lf 17181638864) (lf 1044909887320424456) (lf 17181638864) (lf 17181638864))) (node (node (lf 11745222795) (lf 3490121) (lf 140753327751248) (lf 11745222795)) (node (lf 1062946280693907596) (lf 9150404799263056248856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4362592317) (lf 9371846809433940754486) (lf 4362592317) (lf 4362592317)) (node (lf 128108608430249) (lf 738668407972724750) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 3473791) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 7600878300367170224158) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560226109437932765320) (lf 116008006647822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846315699) (lf 7674611236765148987428) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1351843) (lf 1351843)) (node (lf 93696104730989123407855638) (lf 7379562412976084877352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 15839420476) (lf 729159) (lf 729159)) (node (lf 1144052310303654074) (lf 1153018273038991402) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 155655) (lf 140204578824383) (lf 140753327439914) (lf 155655)) (node (lf 8412526040113757855906) (lf 837768497676632116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35737953558553) (lf 7600842279266732589100) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 17181802707) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325703) (lf 3309867) (lf 140753863868472) (lf 92919001325703)) (node (lf 32438747488267) (lf 7822131139562495524888) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738356146207) (lf 7822320302841473335342) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 140753327161352) (lf 1990851) (lf 1990851))) (node (node (lf 14026924169) (lf 3424599) (lf 14026924169) (lf 14026924169)) (node (lf 34637770711055) (lf 9150539907251877609496) (lf 34637770711055) (lf 34637770711055)) (node (lf 1613893) (lf 7600959383852160712768) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 747678905762365460) (lf 16040943819) (lf 16040943819))) (node (node (lf 118757524684948) (lf 1144003925751349272) (lf 118757524684948) (lf 118757524684948)) (node (lf 133603213631667) (lf 9150512888952648220702) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 950356289807319082) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1103514964915290292) (lf 129753378390052) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1071953475719888944) (lf 1597587)) (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 94300641436780481776877608) (lf 9150404810258172526636) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16711884953) (lf 738665109706276872) (lf 16711884953) (lf 16711884953))) (node (node (lf 2885804043) (lf 3359031) (lf 129757942186044) (lf 2885804043)) (node (lf 8633913991695816810658) (lf 7084324427007554584600) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115691405495) (lf 7822257255745224917044) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676901) (lf 6494019602851450667020) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (node (lf 96218744414351) (lf 6715389548831227346974) (lf 96218744414351) (lf 96218744414351)) (node (lf 13490512007) (lf 9371900865823608832078) (lf 13490512007) (lf 13490512007)) (node (lf 8523735087) (lf 129752304680980) (lf 8523735087) (lf 8523735087))) (node (node (lf 499739) (lf 1144001175226703902) (lf 499739) (lf 499739)) (node (lf 64324987412501) (lf 6715398561528040243240) (lf 64324987412501) (lf 64324987412501)) (node (lf 663625) (lf 950367285326413872) (lf 663625) (lf 663625)) (node (lf 9372063017957968363702) (lf 1153055656032239652) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 97860561862706) (lf 10000375941)) (node (lf 57727649128487) (lf 927847087293972544) (lf 57727649128487) (lf 57727649128487)) (node (lf 138001528610987) (lf 7822347323339725979692) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 765686707470549000) (lf 2056347) (lf 2056347))) (node (node (lf 11610988677) (lf 3473729) (lf 1153055657777070142) (lf 11610988677)) (node (lf 97318390292621) (lf 6862999526919656341528) (lf 97318390292621) (lf 97318390292621)) (node (lf 105015642808479) (lf 7600896327959819272246) (lf 105015642808479) (lf 105015642808479)) (node (lf 16577781927) (lf 129751767810060) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 3219847) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719401) (lf 9371729702649489375262) (lf 3288719401) (lf 3288719401)) (node (lf 128107132035271) (lf 950352989259120652) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 6494001601647080685604) (lf 7047094321) (lf 7047094321))) (node (node (lf 104464276209806) (lf 954870334661230632) (lf 104464276209806) (lf 104464276209806)) (node (lf 134702322573461) (lf 6863008542915004121128) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308436063486623764) (lf 127557509644344) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1121531563521933528) (lf 1062953976804655142) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 130849266171960) (lf 11208351879)) (node (lf 128104447402149) (lf 1117009266760155220) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575925) (lf 7600878309163263246382) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 936823494652952584) (lf 876647) (lf 876647))) (node (node (lf 13892706439) (lf 3457357) (lf 140753327947880) (lf 13892706439)) (node (lf 26941189349415) (lf 7600896311467144855576) (lf 26941189349415) (lf 26941189349415)) (node (lf 35738222010417) (lf 9150539923744552026166) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835670185) (lf 1153018271159943182) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 878288798956634136) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 7084387480700872769566) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1663051) (lf 950356288330924052) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 1153014974101405732) (lf 7852679253) (lf 7852679253))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 105015642841239) (lf 9371810772940340330536) (lf 105015642841239) (lf 105015642841239)) (node (lf 974931) (lf 134148203896892) (lf 974931) (lf 974931)) (node (lf 25502367804) (lf 1044928579018096682) (lf 25502367804) (lf 25502367804))))) (node (node (node (node (lf 1138821) (lf 1153061709118554302) (lf 855780690384846896) (lf 1138821)) (node (lf 1368103) (lf 1144013272338382900) (lf 1368103) (lf 1368103)) (node (lf 66524279136281) (lf 6715425585324827770924) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 6124949611188743929864) (lf 8120901705) (lf 8120901705))) (node (node (lf 11342520453) (lf 3211569) (lf 1098982770468175932) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 6641584554839210524696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 34638576148511) (lf 9150512897748741242926) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 1062930885315297292) (lf 7852597349) (lf 7852597349))) (node (node (lf 14027202701) (lf 3440987) (lf 14027202701) (lf 14027202701)) (node (lf 91277957943850287122137102) (lf 6420223629252828135454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 125908377215173) (lf 7822347334334842257472) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 792714902304587796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 878300893987373086) (lf 1269787) (lf 1269787)) (node (lf 8929061900174174208146) (lf 9372062969021915398174) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405666967695) (lf 950363986388828202) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523817079) (lf 855774093315112996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8560145030894435418160) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 878307492936286266) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 94300641436780481642561560) (lf 7822257251347178405932) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 614427) (lf 1062939681140015112) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3178809) (lf 130857722298428) (lf 11476770955)) (node (lf 1417261) (lf 9150359763266782461976) (lf 1417261) (lf 1417261)) (node (lf 106115691372719) (lf 7600923348458071916596) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074085041038983332) (lf 8560054939110678544396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704425491) (lf 3482023) (lf 5704425491) (lf 5704425491)) (node (lf 131403384971407) (lf 7600833264370896437278) (lf 131403384971407) (lf 131403384971407)) (node (lf 1646665) (lf 950352988990685192) (lf 1646665) (lf 1646665)) (node (lf 140203773485231) (lf 9002866873271107174420) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 499733) (lf 774711505823563816) (lf 499733) (lf 499733)) (node (lf 31339638464533) (lf 7600842277067709333544) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712329) (lf 116010422566962) (lf 1712329) (lf 1712329)) (node (lf 13872496543863466164280) (lf 1062946280223146022) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 1044932977064640562) (lf 13221666949)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 1126004372998078634) (lf 9371900847131911159852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040479) (lf 792708305234821128) (lf 1040479) (lf 1040479))) (node (node (lf 43432789794823) (lf 3178821) (lf 1099008064604766276) (lf 43432789794823)) (node (lf 130303739125901) (lf 7822230218754297856024) (lf 130303739125901) (lf 130303739125901)) (node (lf 7084410014100092207262) (lf 7379562420672666271798) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8121032807) (lf 1062957273594757132) (lf 8121032807) (lf 8121032807))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362477609) (lf 7379508364282998194206) (lf 4362477609) (lf 4362477609)) (node (lf 114912455598217) (lf 116007872462860) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385142991847472) (lf 7674593222366639472676) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 532511) (lf 1144021519011135528) (lf 532511) (lf 532511)) (node (lf 134152566751380) (lf 9150404808059149271080) (lf 134152566751380) (lf 134152566751380)) (node (lf 134704470204565) (lf 104459175182396) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 1062977066549182502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 129755123269688) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 1144030866671910996) (lf 97318121808009) (lf 97318121808009)) (node (lf 4094074925) (lf 7084387489496965791790) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 3408207) (lf 140753864851572) (lf 96217938911371)) (node (lf 34637904994343) (lf 7379562404179991855128) (lf 34637904994343) (lf 34637904994343)) (node (lf 11806208975238779568176) (lf 7600923351756606799930) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9150634525732254580904) (lf 1071934784022216718) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 878301993096364056) (lf 1253401) (lf 1253401)) (node (lf 63225610018867) (lf 9150422816960100646942) (lf 63225610018867) (lf 63225610018867)) (node (lf 1053955576127045770) (lf 1098994317488193556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852564565) (lf 8560081973902582349860) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414894044227608610) (lf 864786796906020910) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 135802505322663) (lf 9371846801737359360040) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 129756533604414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 1044928579018129450) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 141304358969537) (lf 1071953475719856176) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 31339638497305) (lf 7822230229749414133804) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 6051171642093026263048) (lf 14564368585) (lf 14564368585))) (node (node (lf 11342651529) (lf 3162419) (lf 129755525972028) (lf 11342651529)) (node (lf 96218878664843) (lf 7379454317788934766616) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823216705567) (lf 9372062977818008420398) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564517) (lf 738667308461096972) (lf 7852564517) (lf 7852564517))) (node (node (lf 936845489046913160) (lf 3514795) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 131403519221931) (lf 7084306415907579953182) (lf 131403519221931) (lf 131403519221931)) (node (lf 954873085387358340) (lf 9371900858127027437632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906717868) (lf 801722101290909716) (lf 15906717868) (lf 15906717868))) (node (node (lf 3959644179) (lf 864780749256523806) (lf 3959644179) (lf 3959644179)) (node (lf 31339638579237) (lf 6862963506918730334248) (lf 31339638579237) (lf 31339638579237)) (node (lf 936862535504150670) (lf 129756533440554) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114800375) (lf 1098968476816998436) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 954870335869190202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33539064487979) (lf 7600923344060025405484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 747672308961034248) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3391803) (lf 7674728344649111994430) (lf 13624270987)) (node (lf 33538124898341) (lf 6862972505321892069400) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200686117039) (lf 9150485879449511854132) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449927719) (lf 1062946278478315532) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704425477) (lf 3252619) (lf 5704425477) (lf 5704425477)) (node (lf 131404458745999) (lf 6641611579735509680158) (lf 131404458745999) (lf 131404458745999)) (node (lf 57729259970569) (lf 116007604027400) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983758) (lf 1062963871201493012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 64325524299813) (lf 6715425583125804515368) (lf 64325524299813) (lf 64325524299813)) (node (lf 1745107) (lf 129756533506098) (lf 1745107) (lf 1745107)) (node (lf 13872496542763149099064) (lf 1044926379994841126) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1062953977609961522) (lf 1006706695)) (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224227823600260169882) (lf 7084360467899201519662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752254075088) (lf 1153018270757289992) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 9961593105863866925062) (lf 3375433) (lf 8781695128555888640080) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 7084369463003828371480) (lf 130303739076749) (lf 130303739076749)) (node (lf 9371810785588483047582) (lf 9371810780636921724982) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66527500509225) (lf 1153049057351761932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 11879702701) (lf 9371756724247253647390) (lf 11879702701) (lf 11879702701)) (node (lf 128107132035209) (lf 1098994316951322636) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577896691) (lf 6494019616045590200356) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 819749701120606252) (lf 303139) (lf 303139)) (node (lf 34638441930803) (lf 7600896320263237877800) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 116012436029500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816747) (lf 7674638261661448142890) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205143286557491204) (lf 3227943) (lf 129756331376696) (lf 9740205143286557491204)) (node (lf 792726454291169416) (lf 6346391613663047041048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1564735) (lf 9150422825756193669166) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 3375445) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123601455) (lf 9371810764144247308312) (lf 61027123601455) (lf 61027123601455)) (node (lf 17181450430) (lf 7822320309438543102010) (lf 17181450430) (lf 17181450430)) (node (lf 7449960491) (lf 1071986463216615438) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759285257) (lf 864774695835664408) (lf 31337759285257) (lf 31337759285257)) (node (lf 92487031301390908245950482) (lf 7822284265248361283614) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 182524299526212) (lf 950356289538883622) (lf 182524299526212) (lf 182524299526212)) (node (lf 134706483601589) (lf 801730897383931940) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1107986125593821334) (lf 9150539916047970631720) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 1071971067906121808) (lf 1777815) (lf 1777815)) (node (lf 115457101795695841518534718) (lf 140748897353770) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 141304358953151) (lf 1153049059365027882) (lf 90117)) (node (lf 99517413499013) (lf 1144009973803499566) (lf 99517413499013) (lf 99517413499013)) (node (lf 31339772813337) (lf 6862972516317008347180) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 130857723125870) (lf 1630359) (lf 1630359))) (node (node (lf 10268778631) (lf 3195179) (lf 134156257230904) (lf 10268778631)) (node (lf 1044931881915941000) (lf 7084261376612771282968) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 35738356211759) (lf 9150449847353957941294) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 1062977064535916552) (lf 1990891) (lf 1990891))) (node (node (lf 11879440525) (lf 3539285) (lf 11879440525) (lf 11879440525)) (node (lf 34637770743823) (lf 7822347312344609701912) (lf 34637770743823) (lf 34637770743823)) (node (lf 1614019) (lf 9150539925943575281722) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 738671706507608084) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280490633) (lf 954870333587488792) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816485367955) (lf 9150485867354883948574) (lf 102816485367955) (lf 102816485367955)) (node (lf 1695823) (lf 950373881725190182) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 855774093315080228) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1335435) (lf 3187075) (lf 936845484885508144) (lf 1335435)) (node (lf 127005338443943) (lf 954870335600754742) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524816023577) (lf 7379517379178834346028) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777817) (lf 6272631650169745866760) (lf 1777817) (lf 1777817))) (node (node (lf 1138699) (lf 3424565) (lf 1071971067906097212) (lf 1138699)) (node (lf 129205167055019) (lf 6641602569237720039448) (lf 129205167055019) (lf 129205167055019)) (node (lf 96111964126363120197550110) (lf 9150404814656219037748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638241445) (lf 747674507715854348) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 9371702681051725103134) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302198343) (lf 9371900862525073948744) (lf 5302198343) (lf 5302198343)) (node (lf 7449960495) (lf 1098959680723943444) (lf 7449960495) (lf 7449960495))) (node (node (lf 12550627467) (lf 954870333990141982) (lf 12550627467) (lf 12550627467)) (node (lf 64325524299827) (lf 9150359772062875484200) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 116010288349232) (lf 5436465225) (lf 5436465225)) (node (lf 17114783975) (lf 1153049058962374692) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 140753327489072) (lf 10000343173)) (node (lf 57727112241189) (lf 900825489529700416) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911276715) (lf 7822320301741961707564) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 1153012773199069192) (lf 1728667) (lf 1728667))) (node (node (lf 106501) (lf 3375425) (lf 1062977068159795262) (lf 106501)) (node (lf 33538393350157) (lf 9150368770466037219352) (lf 33538393350157) (lf 33538393350157)) (node (lf 105015911243935) (lf 9371900851529957670964) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577847527) (lf 140746884055052) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 7600842271570151194654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99135754527527676485861384) (lf 1098994316682887176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944145) (lf 140753327259668) (lf 7449944145) (lf 7449944145))) (node (node (lf 105014031999119) (lf 900827139132686376) (lf 105014031999119) (lf 105014031999119)) (node (lf 93091568025198314593222676) (lf 7822230227550390878248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 116011227922488) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360920) (lf 1071947978161750054) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 114354578489400) (lf 10134560903)) (node (lf 57728185999369) (lf 954876383787122766) (lf 57728185999369) (lf 57728185999369)) (node (lf 4094124077) (lf 6863008546213539004462) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 129751499341832) (lf 843877) (lf 843877))) (node (node (lf 13892706443) (lf 3375437) (lf 1153052360450097232) (lf 13892706443)) (node (lf 1062944631225090188) (lf 9371765728147973521432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 35738356228145) (lf 7822347328837284118582) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835899593) (lf 8560027918612425900046) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 11879686313) (lf 7822239229252087496734) (lf 11879686313) (lf 11879686313)) (node (lf 8560262138234951729288) (lf 116008006680590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224480056519836713138) (lf 8560054952304818077732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 864785690951942188) (lf 1368227) (lf 1368227)) (node (lf 93696104703966975552176150) (lf 7600923341861002149928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 15838470204) (lf 974937) (lf 974937)) (node (lf 8255348797) (lf 801734196187250730) (lf 8255348797) (lf 8255348797))))) (node (node (node (node (lf 155659) (lf 140204310388927) (lf 1153055656434892842) (lf 155659)) (node (lf 8412490009117514285188) (lf 864790095440904244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 66524816023607) (lf 7822203208151649861676) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 140753863868499) (lf 5973385289) (lf 5973385289))) (node (node (lf 110511187370119) (lf 3326251) (lf 936853181466918972) (lf 110511187370119)) (node (lf 58827831894059) (lf 9150296712871999160344) (lf 58827831894059) (lf 58827831894059)) (node (lf 69823350956079) (lf 9150485876150976970798) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 1153052355618258952) (lf 1990819) (lf 1990819))) (node (node (lf 14027202703) (lf 3490135) (lf 14027202703) (lf 14027202703)) (node (lf 61027123585063) (lf 9371900836136794882072) (lf 61027123585063) (lf 61027123585063)) (node (lf 5704851525) (lf 7822320312737077985344) (lf 5704851525) (lf 5704851525)) (node (lf 16040943787) (lf 6494019607249497178132) (lf 16040943787) (lf 16040943787))) (node (node (lf 972861642219094152) (lf 1144021517937393688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6863008549520194945170) (lf 9371873817837565493278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 950357389318963242) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027413064843444) (lf 1071946878650089508) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1098975073886765104) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 94300641436780481776877592) (lf 9371765739143089799212) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 680011) (lf 7010501413119470108680) (lf 680011) (lf 680011))) (node (node (lf 5033517067) (lf 3408183) (lf 1071984262045827132) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 7379472332187444281368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115691405487) (lf 9150422829054728552500) (lf 106115691405487) (lf 106115691405487)) (node (lf 16443547845) (lf 6567806579146423091212) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (node (lf 131403384971431) (lf 6862963501421172195358) (lf 131403384971431) (lf 131403384971431)) (node (lf 15503843527) (lf 9372062995410194464846) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 1071938082557100052) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111373) (lf 1144003926154002462) (lf 1812111373) (lf 1812111373)) (node (lf 33538930286629) (lf 6862972514117985091624) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448521) (lf 129756533489712) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 792724797640802342) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 1098976173398360114) (lf 11074117765)) (node (lf 31338833174537) (lf 927847081589628992) (lf 31338833174537) (lf 31338833174537)) (node (lf 102816351084699) (lf 9150512896649229615148) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020867216195738) (lf 7674611221371986198536) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 94567463469188) (lf 3506497) (lf 1062977068562448452) (lf 94567463469188)) (node (lf 130304007577771) (lf 7084360455804573614104) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200551833775) (lf 7822257256844736544822) (lf 140200551833775) (lf 140200551833775)) (node (lf 15503777959) (lf 1098955282677465100) (lf 15503777959) (lf 15503777959))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362477615) (lf 6715425577628246376478) (lf 4362477615) (lf 4362477615)) (node (lf 114912455614601) (lf 950356287794053132) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317522337872) (lf 747687701855387684) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 104464276177038) (lf 1116985077504344104) (lf 104464276177038) (lf 104464276177038)) (node (lf 134702322458773) (lf 7084369471799921393704) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 15839420472) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153058410315186392) (lf 1153025969352065062) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 134148203708472) (lf 13355835527)) (node (lf 97318121824393) (lf 1117009268907638868) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575917) (lf 7822239238048180518958) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1044909887320457224) (lf 942183) (lf 942183))) (node (node (lf 11745353871) (lf 3490125) (lf 1153052362060709992) (lf 11745353871)) (node (lf 34637904994347) (lf 7822257240352062128152) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362575929) (lf 9371900852629469298742) (lf 4362575929) (lf 4362575929)) (node (lf 1117020816129425608) (lf 78069352562702) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282224791) (lf 810737553325326360) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 7379535385880762466334) (lf 1466419) (lf 1466419)) (node (lf 647243) (lf 116008409301012) (lf 647243) (lf 647243)) (node (lf 8121131093) (lf 792723698129174564) (lf 8121131093) (lf 8121131093))) (node (node (lf 29140078370853) (lf 927848737165393964) (lf 29140078370853) (lf 29140078370853)) (node (lf 135802505322675) (lf 7600959370658021179432) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 134154579509308) (lf 974919) (lf 974919)) (node (lf 208915397509180) (lf 129753781043242) (lf 208915397509180) (lf 208915397509180))))) (node (node (node (node (lf 1204357) (lf 1153061708850118846) (lf 936845484885475376) (lf 1204357)) (node (lf 30239724216359) (lf 1144021519816441908) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953542185) (lf 6862999537914772619308) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 630578718380752904) (lf 5973286937) (lf 5973286937))) (node (node (lf 13490004101) (lf 3244337) (lf 140750239547452) (lf 13490004101)) (node (lf 90068884532266470469812234) (lf 6715371531134182948888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823216705591) (lf 9371873826633658515502) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181))) (node (node (lf 14027202697) (lf 3473755) (lf 14027202697) (lf 14027202697)) (node (lf 97318524510375) (lf 6641584558137745408030) (lf 97318524510375) (lf 97318524510375)) (node (lf 117111478853765) (lf 9150512907644345892928) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906717924) (lf 8560081965106489327636) (lf 15906717924) (lf 15906717924))) (node (node (lf 253979) (lf 819744752982736926) (lf 253979) (lf 253979)) (node (lf 8929061901273685835922) (lf 6420241649148895789096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 950367284923760682) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 936838887815741476) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1062953977475743792) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 900827140340645946) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 1153011673687425032) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 3211577) (lf 134156257230908) (lf 13624254603)) (node (lf 26941055131685) (lf 9371720692151699734552) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691372703) (lf 7822284277342989189172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 1062942979943383052) (lf 1892455) (lf 1892455))) (node (node (lf 3556974613) (lf 3506545) (lf 3556974613) (lf 3556974613)) (node (lf 105015105872015) (lf 7822194193255813709854) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259986953) (lf 950356287525617672) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452495) (lf 7674728321559367811092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 499725) (lf 878296496611885096) (lf 499725) (lf 499725)) (node (lf 64325255864357) (lf 7822203205952626606120) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 97862105399346) (lf 696403) (lf 696403)) (node (lf 13872496543863466033208) (lf 1153018272770555942) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 129754317946930) (lf 13221798021)) (node (lf 26940786647049) (lf 1116998271643877440) (lf 26940786647049) (lf 26940786647049)) (node (lf 1126004372998078618) (lf 9372062976718496792620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 7010555456314998652936) (lf 778271) (lf 778271))) (node (node (lf 43433863667727) (lf 3195205) (lf 140753327652932) (lf 43433863667727)) (node (lf 97318390243469) (lf 9150395792063801491480) (lf 97318390243469) (lf 97318390243469)) (node (lf 9371810785588751548590) (lf 7600923349557583544374) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8121032777) (lf 1153029266142167052) (lf 8121032777) (lf 8121032777))) (node (node (lf 954862087250813060) (lf 3473789) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215908654132681343016) (lf 7600869293167915466782) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 128107668906181) (lf 950367282910494732) (lf 128107668906181) (lf 128107668906181)) (node (lf 202317119488048) (lf 8560036937906308562980) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 4362330137) (lf 783720904101576748) (lf 4362330137) (lf 4362330137)) (node (lf 1098977826827436180) (lf 9371765736944066543656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 116011227922492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 1153049059096592422) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1122313) (lf 3326245) (lf 129755525972024) (lf 1122313)) (node (lf 128104984289445) (lf 1144050655733727352) (lf 128104984289445) (lf 128104984289445)) (node (lf 4094074925) (lf 7379535394676855488558) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 7674701293364533772296) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3440975) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189316623) (lf 7600923333064909127704) (lf 26941189316623) (lf 26941189316623)) (node (lf 141300197744817) (lf 7822284280641524072506) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129196200) (lf 140747018305550) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3825410071) (lf 878304192119652376) (lf 3825410071) (lf 3825410071)) (node (lf 63225878470707) (lf 9371783745845017919518) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436432453) (lf 950352990869733412) (lf 5436432453) (lf 5436432453)) (node (lf 7852433461) (lf 1062946280088928292) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 864786790463569966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855784546461073558) (lf 7822347321140702724136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 140751649882174) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 129753781076010) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 1098975073886732336) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 878307492667850806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66524279119913) (lf 9150395803058917769260) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 7674485120582419595272) (lf 16711885013) (lf 16711885013))) (node (node (lf 13490135177) (lf 3195187) (lf 1098986069003108412) (lf 13490135177)) (node (lf 129204361732267) (lf 7822176175558769311768) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638307647519) (lf 6863008549512073887796) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 738667308729532428) (lf 6778560549) (lf 6778560549))) (node (node (lf 114361021612172) (lf 3162467) (lf 114361021612172) (lf 114361021612172)) (node (lf 105015240155303) (lf 7379454321087469649950) (lf 105015240155303) (lf 105015240155303)) (node (lf 1026930679425286276) (lf 9372062987713613070400) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 801722101559345172) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671579283) (lf 878307491057238046) (lf 10671579283) (lf 10671579283)) (node (lf 31339638579221) (lf 7084324435803647606824) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071971074416656526) (lf 1071972721200316458) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130791) (lf 140748494700580) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3227913) (lf 1062977067220271152) (lf 2483200005)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 34638576115755) (lf 7822284272944942678060) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 7010510420318724866056) (lf 2056413) (lf 2056413))) (node (node (lf 11476885643) (lf 3522875) (lf 8560172060188781084734) (lf 11476885643)) (node (lf 24741897609229) (lf 7084333434206809341976) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200686117023) (lf 9371846808334429126708) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040927463) (lf 801717703512834060) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704687637) (lf 3375481) (lf 5704687637) (lf 5704687637)) (node (lf 7010555477762724118670) (lf 6715398556030482104350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 950373879711924232) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983726) (lf 8781587009179482718228) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4228112399) (lf 837761900606865448) (lf 4228112399) (lf 4228112399)) (node (lf 64325524299797) (lf 6862999535715749363752) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728707) (lf 1071972721737187378) (lf 1728707) (lf 1728707)) (node (lf 136905775554793) (lf 129753512607782) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 140753327505458) (lf 2617319431)) (node (lf 57727112224777) (lf 927851487487967304) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575931) (lf 7379508373079091216430) (lf 4362575931) (lf 4362575931)) (node (lf 14765719760) (lf 7674647250169005228040) (lf 14765719760) (lf 14765719760))) (node (node (lf 9961593105864873598982) (lf 3408201) (lf 1153049061915164752) (lf 9961593105864873598982)) (node (lf 792728653582860428) (lf 7379517368183718068248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9371806279240076607646) (lf 7600959378354602573878) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 108807751456828358694338600) (lf 1099008060846669836) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691241495) (lf 3383707) (lf 3691241495) (lf 3691241495)) (node (lf 106114751783081) (lf 6863008537417445982238) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668906121) (lf 950352989393338382) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846332147) (lf 6567806592340562624548) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 878301994438541356) (lf 319523) (lf 319523)) (node (lf 31339772796967) (lf 7822257249148155150376) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 127550328823868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816699) (lf 8560081977201117233194) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205152082650513412) (lf 3260711) (lf 129757942186040) (lf 9740205152082650513412)) (node (lf 1044931881915957412) (lf 6420178589958019465240) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 35738356244535) (lf 9371783754641110941742) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 1062963870396186632) (lf 1925351) (lf 1925351))) (node (node (lf 113811198697607) (lf 3391829) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026184060943) (lf 7600959361861928157208) (lf 61026184060943) (lf 61026184060943)) (node (lf 140750441922736) (lf 9150485882748046737466) (lf 140750441922736) (lf 140750441922736)) (node (lf 8255266859) (lf 1099008060980887566) (lf 8255266859) (lf 8255266859))) (node (node (lf 3825410057) (lf 878307490654584856) (lf 3825410057) (lf 3825410057)) (node (lf 92487031319405306755432466) (lf 9150449838557864919070) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1495239061718728716) (lf 950357389050527782) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 136905641205941) (lf 801730897652367396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95119098552453) (lf 927848737299611694) (lf 95119098552453) (lf 95119098552453)) (node (lf 1107989974220062870) (lf 9371900844932887904296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 1071972723750453328) (lf 1728711) (lf 1728711)) (node (lf 141304358985975) (lf 1062953977073090602) (lf 141304358985975) (lf 141304358985975)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 1071986465095663658) (lf 155653)) (node (lf 125906229502117) (lf 1144021519413788718) (lf 125906229502117) (lf 125906229502117)) (node (lf 66524279136309) (lf 7084333445201925619756) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023575) (lf 134156258009204) (lf 2023575) (lf 2023575))) (node (node (lf 11342520455) (lf 3244331) (lf 17181802552) (lf 11342520455)) (node (lf 1400875) (lf 7379409281792660979736) (lf 1400875) (lf 1400875)) (node (lf 35738356211743) (lf 9371810776238875213870) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 8781695088973470040072) (lf 1925315) (lf 1925315))) (node (node (lf 14026924173) (lf 3359063) (lf 14026924173) (lf 14026924173)) (node (lf 61027123585067) (lf 9150512885654113337368) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630403) (lf 9371900854828492554298) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 738671706776043540) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122707067016) (lf 1116982327987077144) (lf 84122707067016) (lf 84122707067016)) (node (lf 133603213615283) (lf 9371846796239801221150) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028331806735) (lf 1044951123167608870) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117027414004367540) (lf 936838887815708708) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1597579) (lf 3195139) (lf 1044931877553012784) (lf 1597579)) (node (lf 100616656707719) (lf 1116992774085738550) (lf 100616656707719) (lf 100616656707719)) (node (lf 66524279021593) (lf 7600878308063751618604) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 6493992579054663139336) (lf 16711885001) (lf 16711885001))) (node (node (lf 1006739467) (lf 3506485) (lf 1098992666072973372) (lf 1006739467)) (node (lf 129205167022219) (lf 6715389545532692463640) (lf 129205167022219) (lf 129205167022219)) (node (lf 96114251527134608856891422) (lf 9371765743541136310324) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 6420241643651337650206) (lf 131403519221903) (lf 131403519221903)) (node (lf 98531217785703672605851654) (lf 9372062992111659581512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 140747420925972) (lf 7449927759) (lf 7449927759))) (node (node (lf 837756402512576650) (lf 1116982328389730334) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 29140480991253) (lf 9371720700947792756776) (lf 29140480991253) (lf 29140480991253)) (node (lf 663631) (lf 96762593771568) (lf 663631) (lf 663631)) (node (lf 17114783927) (lf 1099008062457282596) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 1153052358302613552) (lf 11074084997)) (node (lf 31339370061863) (lf 900825483422752832) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911276699) (lf 9150485875051465343020) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 6494019600652427411464) (lf 2056395) (lf 2056395))) (node (node (lf 368653) (lf 3408193) (lf 8781695118660283990078) (lf 368653)) (node (lf 33538124849165) (lf 9371729699350954491928) (lf 33538124849165) (lf 33538124849165)) (node (lf 140200551866543) (lf 9372062981116543303732) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911047) (lf 936825693676208140) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 7822203200455068467230) (lf 1450033) (lf 1450033)) (node (lf 128106595147973) (lf 950340894631034892) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944113) (lf 1153052356423565332) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421510402190) (lf 927848736896958504) (lf 87421510402190) (lf 87421510402190)) (node (lf 99517816152213) (lf 9150395800859894513704) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 116011630624824) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153058410315284712) (lf 140748628918310) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 127550328635448) (lf 11208302727)) (node (lf 97318121824421) (lf 1117005970372755534) (lf 97318121824421) (lf 97318121824421)) (node (lf 499771) (lf 7084369475098456277038) (lf 499771) (lf 499771)) (node (lf 876645) (lf 140746615619592) (lf 876645) (lf 876645))) (node (node (lf 10671480967) (lf 3391821) (lf 1071986469256413288) (lf 10671480967)) (node (lf 1062946280693858444) (lf 7084387477402337886232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362592313) (lf 9150512902146787754038) (lf 4362592313) (lf 4362592313)) (node (lf 136904835899561) (lf 765690006005432334) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 9150404802561591132190) (lf 12953460909) (lf 12953460909)) (node (lf 8560262142083443769480) (lf 129756533211150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2007157) (lf 1062942981553995812) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 878307491996762156) (lf 1400995) (lf 1400995)) (node (lf 93696104730989123407757334) (lf 7822284270745919422504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 130849266360380) (lf 729111) (lf 729111)) (node (lf 25502367860) (lf 1062947380003225642) (lf 25502367860) (lf 25502367860))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061709118619886) (lf 801737494722134064) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 31339772715033) (lf 9150368781461153497132) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 5460866824533992112136) (lf 8120901717) (lf 8120901717))) (node (node (lf 110512261111943) (lf 3457327) (lf 129755123269692) (lf 110512261111943)) (node (lf 90067113590792198824411146) (lf 9371657641756916432920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956063) (lf 9371846805035894243374) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 1062927586780364812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11879424137) (lf 3359067) (lf 11879424137) (lf 11879424137)) (node (lf 61026049777679) (lf 9372062965723380514840) (lf 61026049777679) (lf 61026049777679)) (node (lf 6778593349) (lf 9150485886046581620800) (lf 6778593349) (lf 6778593349)) (node (lf 16846250155) (lf 765693304540315668) (lf 16846250155) (lf 16846250155))) (node (node (lf 118757524684936) (lf 878294296917508126) (lf 118757524684936) (lf 118757524684936)) (node (lf 8929061901273753084066) (lf 9150539910550412492830) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 116009885696042) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 1098968476816965668) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3293443) (lf 140749300006960) (lf 1089541)) (node (lf 127005338427527) (lf 864793393975787578) (lf 127005338427527) (lf 127005338427527)) (node (lf 94300641405253634983526424) (lf 7084387488397454164012) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007699) (lf 7674584199774221926408) (lf 1007699) (lf 1007699))) (node (node (lf 9597722763) (lf 3424567) (lf 1099005860212703292) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 7600833261072361553944) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691405471) (lf 9371783757939645825076) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443547813) (lf 765688906225369100) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105904783) (lf 7084324430306089467934) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893165191) (lf 9372062998708729348180) (lf 13893165191) (lf 13893165191)) (node (lf 69826438094895) (lf 1098959680723976212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 4093861901) (lf 1144001175226966046) (lf 4093861901) (lf 4093861901)) (node (lf 33538930286613) (lf 7084333443002902364200) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448521) (lf 1071972721602969648) (lf 14027448521) (lf 14027448521)) (node (lf 66528306077753) (lf 792724797909237798) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 140749434191922) (lf 13221601413)) (node (lf 57728185999399) (lf 927848738507571264) (lf 57728185999399) (lf 57728185999399)) (node (lf 138001260109995) (lf 9371873825534146887724) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 8560054936911655288840) (lf 1810645) (lf 1810645))) (node (node (lf 1171471) (lf 3522881) (lf 1153049061109858372) (lf 1171471)) (node (lf 95119232770189) (lf 7379508360984463310872) (lf 95119232770189) (lf 95119232770189)) (node (lf 140200551833759) (lf 9150422830154240180278) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266164902) (lf 140746884087820) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 128106595147913) (lf 950357387305697292) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522337840) (lf 747687702123823140) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 855771350710796430) (lf 1116999921246863400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99517749035156) (lf 7600878305864728363048) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510330671253) (lf 130856044576824) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410180968664) (lf 8560226090190170095654) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 17180360760) (lf 11208417415)) (node (lf 128104984289447) (lf 1144030862041055267) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575917) (lf 9150404811357684154414) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 129751499374600) (lf 942187) (lf 942187))) (node (node (lf 13892837519) (lf 3539277) (lf 1099009166800748654) (lf 13892837519)) (node (lf 26941189349391) (lf 9150422813661565763608) (lf 26941189349391) (lf 26941189349391)) (node (lf 4362575921) (lf 9372062982216054931510) (lf 4362575921) (lf 4362575921)) (node (lf 1117020816129425576) (lf 855761998687207438) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 12282159239) (lf 12282159239)) (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 614411) (lf 116008409333780) (lf 614411) (lf 614411)) (node (lf 8121131061) (lf 792723698397610020) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894308389) (lf 819750800632234030) (lf 55528894308389) (lf 55528894308389)) (node (lf 100617327796375) (lf 7822320299542938452008) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 134148203995196) (lf 581655) (lf 581655)) (node (lf 25502318652) (lf 855777391849996330) (lf 25502318652) (lf 25502318652))))) (node (node (node (node (lf 1335429) (lf 1148555360443678910) (lf 1044931877552980016) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 837769597188259894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901657) (lf 7674476113383164837896) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001325701) (lf 3309873) (lf 936856480001851452) (lf 92919001325701)) (node (lf 90068884532267569981440010) (lf 6862945483724127797272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 34638576082975) (lf 9150539919346505515054) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 6493992581253686394892) (lf 7047258149) (lf 7047258149))) (node (node (lf 96766553849992) (lf 3490139) (lf 96766553849992) (lf 96766553849992)) (node (lf 105015240155307) (lf 6715371534432717832222) (lf 105015240155307) (lf 105015240155307)) (node (lf 125907571875973) (lf 9371873836529263165504) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307833233580) (lf 1062946279015186452) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 483355) (lf 878301993499017246) (lf 483355) (lf 483355)) (node (lf 1482805) (lf 6641602578033813061672) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 950373881993625642) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800631) (lf 1044925280483246116) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1062957276010676272) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 927848738104918074) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638710399027) (lf 9371783753541599313964) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696389844098957338) (lf 6494001586253917896712) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 10403045515) (lf 3277113) (lf 17181802556) (lf 10403045515)) (node (lf 33538393350187) (lf 6641611576436974796824) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200686117047) (lf 9150449850652492824628) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944167) (lf 792710504258076684) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3359091) (lf 5704458261) (lf 5704458261)) (node (lf 131404458746023) (lf 9150359766565317345310) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874309) (lf 950357387037261832) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 1153029266679037972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4093812749) (lf 783718705078321192) (lf 4093812749) (lf 4093812749)) (node (lf 64325255864341) (lf 9150368779262130241576) (lf 64325255864341) (lf 64325255864341)) (node (lf 942163) (lf 116010422599730) (lf 942163) (lf 942163)) (node (lf 113643491687329514818043960) (lf 91263492096038) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 1071954575231516722) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 1116999922857476160) (lf 57727649128485) (lf 57727649128485)) (node (lf 1126004372998013082) (lf 6715425586424339398702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248788697) (lf 7674638242969750470664) (lf 17248788697) (lf 17248788697))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 1153052359644790852) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 9371756720948718764056) (lf 130304007577765) (lf 130304007577765)) (node (lf 9371810785588751548574) (lf 7822284278442500816950) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8121032745) (lf 1062963870664622092) (lf 8121032745) (lf 8121032745))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 7822230222052832739358) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595131529) (lf 1044951121422778380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679219) (lf 1062940782530707492) (lf 7852679219) (lf 7852679219))) (node (node (lf 532505) (lf 878297596391964716) (lf 532505) (lf 532505)) (node (lf 134152566636692) (lf 7084387486198430908456) (lf 134152566636692) (lf 134152566636692)) (node (lf 8117540287063797563540) (lf 116011630624828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833403) (lf 1071986464827228198) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 140750642249784) (lf 40134926082057)) (node (lf 128104447385737) (lf 1144050657881211000) (lf 128104447385737) (lf 128104447385737)) (node (lf 499765) (lf 7600896323561772761134) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 8560145008904202862600) (lf 1990885) (lf 1990885))) (node (node (lf 113811198697611) (lf 3457359) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 12953567408) (lf 9150449853951027707962) (lf 12953567408) (lf 12953567408)) (node (lf 1117020815994978472) (lf 1062963870798839822) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1677893641) (lf 864774695634100248) (lf 1677893641) (lf 1677893641)) (node (lf 92484965266054652776169490) (lf 7379562407478526738462) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5033730061) (lf 116009483042852) (lf 5033730061) (lf 5033730061)) (node (lf 112434528969722038816768052) (lf 8781442902787499622436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414891845003001860) (lf 878307492130979886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1107989974220161190) (lf 9150512894450206359592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 129756533653572) (lf 1777863) (lf 1777863)) (node (lf 14093884496544365527102) (lf 1071950177185005610) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 17249018049) (lf 140749299974192) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 900827140072210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66524279119897) (lf 9371756731943835041836) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 7674512142180183867400) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490266249) (lf 3227955) (lf 140750642249788) (lf 13490266249)) (node (lf 102815948431499) (lf 9150341748868272947224) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216672815) (lf 7084369478396991160372) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021612168) (lf 3228003) (lf 114361021612168) (lf 114361021612168)) (node (lf 97318524477583) (lf 7600815249972386922526) (lf 97318524477583) (lf 97318524477583)) (node (lf 8412670170696942895236) (lf 7822347338732888768584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906668716) (lf 9002812830075578630164) (lf 15906668716) (lf 15906668716))) (node (node (lf 10671579275) (lf 900827138461597726) (lf 10671579275) (lf 10671579275)) (node (lf 64325255864371) (lf 7379472340983537303592) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416623758) (lf 1098994318964588586) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130743) (lf 8560145024297365651492) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 8781695110963702595632) (lf 4630683653)) (node (lf 26940786663461) (lf 1144016570873266234) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124558541550665754) (lf 9150449846254446313516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 7674593206973476683784) (lf 1810587) (lf 1810587))) (node (node (lf 13624500363) (lf 3162431) (lf 8560226103384309628990) (lf 13624500363)) (node (lf 33538124898317) (lf 7379481339386699038744) (lf 33538124898317) (lf 33538124898317)) (node (lf 105015911309487) (lf 9150512901047276126260) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577798375) (lf 76969840934924) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 6862972508620426952734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485877828) (lf 129751499563016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1076488969238724782) (lf 1153035863748902932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86441664369572064459407374) (lf 878304193193394216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64324987297813) (lf 7084360464600666636328) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1098994319501459506) (lf 1990867) (lf 1990867)) (node (lf 141303956300009) (lf 140748628885542) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 1153055656971763762) (lf 2617368583)) (node (lf 31339370061833) (lf 954873085252239432) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575931) (lf 7822230230848925761582) (lf 4362575931) (lf 4362575931)) (node (lf 17181671640) (lf 74770817679368) (lf 17181671640) (lf 17181671640))) (node (node (lf 81605370723245044522893318) (lf 3424585) (lf 1071986467645800528) (lf 81605370723245044522893318)) (node (lf 1062946280693907620) (lf 7600878297068635340824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 140753327194124) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 11879702697) (lf 7084369466302363254814) (lf 11879702697) (lf 11879702697)) (node (lf 8560262142083443769540) (lf 950356287928270862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443662515) (lf 765702100364902436) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 837764099630121004) (lf 352291) (lf 352291)) (node (lf 34638441930791) (lf 9150422822457658785832) (lf 34638441930791) (lf 34638441930791)) (node (lf 729171) (lf 127557509644348) (lf 729171) (lf 729171)) (node (lf 16846315707) (lf 1062946280491581482) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 1071984262045827128) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 6641539518842936737816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356244527) (lf 7379562416274619760686) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 8781587002582412951560) (lf 1990887) (lf 1990887))) (node (node (lf 113811198828687) (lf 3424597) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770743847) (lf 7822320290746845429784) (lf 34637770743847) (lf 34637770743847)) (node (lf 140750441922736) (lf 9371846811632964010042) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181262891) (lf 6272631656766815633428) (lf 7181262891) (lf 7181262891))) (node (node (lf 5973155865) (lf 900827138058944536) (lf 5973155865) (lf 5973155865)) (node (lf 102816619602099) (lf 9371810767442782191646) (lf 102816619602099) (lf 102816619602099)) (node (lf 182524299526156) (lf 116009617260582) (lf 182524299526156) (lf 182524299526156)) (node (lf 136905641074869) (lf 9002812838871671652388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125905692598437) (lf 954870335063883822) (lf 125905692598437) (lf 125905692598437)) (node (lf 9076653868811560468630) (lf 9372062974519473537064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 129757943062632) (lf 2023635) (lf 2023635)) (node (lf 141304358985967) (lf 1062963872677888042) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 90119) (lf 140204578889919) (lf 1099008062859935786) (lf 90119)) (node (lf 6641602578041397330052) (lf 819754099167117364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953558569) (lf 7379481350381815316524) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004269683425430) (lf 17181802579) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 13490004103) (lf 3260715) (lf 140753461166136) (lf 13490004103)) (node (lf 32438747504683) (lf 7600770210677578252312) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823350956087) (lf 7600959373956556062766) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 1153049057083326472) (lf 1925283) (lf 1925283))) (node (node (lf 11879440521) (lf 3408215) (lf 11879440521) (lf 11879440521)) (node (lf 61026049810447) (lf 9371873814539030609944) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663171) (lf 9372062984415078187066) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987))) (node (node (lf 972861642219094152) (lf 1116999920173121560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816619585683) (lf 7822347315643144585246) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 129756533407782) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150688575524852891828) (lf 1044925280483213348) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1335443) (lf 3219847) (lf 129754183729200) (lf 1335443)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 127005875314855) (lf 127005875314855)) (node (lf 94298575369917379513745432) (lf 7822239236948668891180) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564270233) (lf 738665109437841416) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885787659) (lf 3522869) (lf 140751447654460) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 6862963498122637312024) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 96114251527134608856825886) (lf 7084387492795500675124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676933) (lf 1062940780920094732) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 105015105904807) (lf 6641602572536254922782) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893181639) (lf 9150539936938691559502) (lf 13893181639) (lf 13893181639)) (node (lf 8523735119) (lf 855765297222090772) (lf 8523735119) (lf 8523735119))) (node (node (lf 221197) (lf 1116999920575774750) (lf 221197) (lf 221197)) (node (lf 64324987412517) (lf 6641611585233067819048) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 116010288382000) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 140753327390756) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 1153055656837546032) (lf 13221568645)) (node (lf 26940786663433) (lf 900827140743299136) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911211163) (lf 9371846803936382615596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 765686707202113544) (lf 1663131) (lf 1663131))) (node (node (lf 11610988683) (lf 3440961) (lf 1071986466437840958) (lf 11610988683)) (node (lf 97318390292645) (lf 6715425574329711493144) (lf 97318390292645) (lf 97318390292645)) (node (lf 140200551866527) (lf 7084387493895012302902) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911015) (lf 1044912086343712780) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719405) (lf 9150368773764572102686) (lf 3288719405) (lf 3288719405)) (node (lf 110514274869385) (lf 950350790235832332) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449747505) (lf 1153055654958497812) (lf 7449747505) (lf 7449747505))) (node (node (lf 104464276209814) (lf 954855490918711336) (lf 104464276209814) (lf 104464276209814)) (node (lf 134702322573477) (lf 9371756729744811786280) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544182333624451366932) (lf 127550328823864) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153058410315284696) (lf 7674701309857208188966) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 15838183480) (lf 13355786375)) (node (lf 92919941079177) (lf 1144027568137027662) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 882780298319200264) (lf 942181) (lf 942181))) (node (node (lf 11745222791) (lf 3440973) (lf 1099008067020685416) (lf 11745222791)) (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 4362592305) (lf 9371873831031705026614) (lf 4362592305) (lf 4362592305)) (node (lf 128108474212521) (lf 792711603769704462) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159251) (lf 734173610880778264) (lf 12282159251) (lf 12282159251)) (node (lf 12953460905) (lf 9371765731446508404766) (lf 12953460905) (lf 12953460905)) (node (lf 8560262142083443753096) (lf 950352989795991572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528306159669) (lf 8781415881189735350308) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1466531) (lf 900814494413422636) (lf 1466531) (lf 1466531)) (node (lf 105015642841255) (lf 9150449844055423057960) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 130856044576828) (lf 680007) (lf 680007)) (node (lf 208915397509180) (lf 93462515351594) (lf 208915397509180) (lf 208915397509180))))) (node (node (node (node (lf 1106053) (lf 1153061709118619838) (lf 96761050234928) (lf 1106053)) (node (lf 8412526040113556504708) (lf 927848737702264884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66524279136297) (lf 9371729710346070769708) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 6051162634893771505672) (lf 5973385241) (lf 5973385241))) (node (node (lf 10268778629) (lf 3178801) (lf 1071961172301299772) (lf 10268778629)) (node (lf 90068884532267570048622626) (lf 6346436649659320827928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 34638576148527) (lf 7822347324439237607470) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069))) (node (node (lf 14026907785) (lf 3391835) (lf 14026907785) (lf 14026907785)) (node (lf 91277957943850287122169870) (lf 6346436652957855711262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 97926681115941660810297348) (lf 9371846814931498893376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 1153014973027663892) (lf 15772246187) (lf 15772246187))) (node (node (lf 118757524668552) (lf 878297595452440606) (lf 118757524668552) (lf 118757524668552)) (node (lf 8929043885775664726162) (lf 9371900839435329765406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967751) (lf 116009885728810) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147507) (lf 140748494667812) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 872488965) (lf 3326211) (lf 7231979457584931782704) (lf 872488965)) (node (lf 127005875298439) (lf 864793387533336634) (lf 127005875298439) (lf 127005875298439)) (node (lf 94300641436780481776779288) (lf 7379535393577343860780) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007691) (lf 8560027915313891016712) (lf 1007691) (lf 1007691))) (node (node (lf 10403029131) (lf 3522871) (lf 140753058463804) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 7822194189957278826520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200686117051) (lf 7379562419573154644020) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369543845) (lf 765688906493804556) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 131404458746027) (lf 7379472335485979164702) (lf 131404458746027) (lf 131404458746027)) (node (lf 8486430125394151096454) (lf 950350789967396872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 140747420958740) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 172045) (lf 1144021518340046878) (lf 172045) (lf 172045)) (node (lf 64325524332597) (lf 7379481348182792060968) (lf 64325524332597) (lf 64325524332597)) (node (lf 1712335) (lf 1098994319367241776) (lf 1712335) (lf 1712335)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 855781789896507442) (lf 11074183301)) (node (lf 57727112241161) (lf 954868685058244672) (lf 57727112241161) (lf 57727112241161)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 792708304966385672) (lf 778319) (lf 778319))) (node (node (lf 43432789794827) (lf 3547567) (lf 1071986466840494148) (lf 43432789794827)) (node (lf 130303739125925) (lf 7600869289869380583448) (lf 130303739125925) (lf 130303739125925)) (node (lf 140200551768223) (lf 9371783759039157452854) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 1062953975059824652) (lf 1908841) (lf 1908841))) (node (node (lf 954862087250813074) (lf 3416479) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362477613) (lf 7084360459103108497438) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035269) (lf 116007872430092) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317522141232) (lf 7010510435711887654948) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 253977) (lf 1144006675268616232) (lf 253977) (lf 253977)) (node (lf 134152566751396) (lf 7822239234749645635624) (lf 134152566751396) (lf 134152566751396)) (node (lf 134705007206549) (lf 134154579509304) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 1062963872409452582) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 936853181466918968) (lf 13356032135)) (node (lf 128104447402121) (lf 1144030862041055299) (lf 128104447402121) (lf 128104447402121)) (node (lf 532541) (lf 9371765740242601426990) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 140746615652360) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13892968591) (lf 3359055) (lf 140753462198382) (lf 13892968591)) (node (lf 61026184060971) (lf 9371783742546483036184) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362543153) (lf 7379562422871689527354) (lf 4362543153) (lf 4362543153)) (node (lf 1049465172316979368) (lf 129751902027790) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 819744752580083736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30240126951443) (lf 7822257243650597011486) (lf 30240126951443) (lf 30240126951443)) (node (lf 13893197963) (lf 129756533260308) (lf 13893197963) (lf 13893197963)) (node (lf 66528305913909) (lf 7674638258362913259556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88253503491431971867082756) (lf 837765199141748782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015642742935) (lf 9150485872852442087464) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 17180549180) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 936842186350624810) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 129754183696432) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 878304194132918326) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524816023605) (lf 7600869300864496861228) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777877) (lf 1152998479547695112) (lf 1777877) (lf 1777877))) (node (node (lf 110512261111941) (lf 3326257) (lf 1044942872669356092) (lf 110512261111941)) (node (lf 102816082665643) (lf 7084306412609045069848) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823216705583) (lf 9371900848231422787630) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564549) (lf 6567779557548658819084) (lf 7852564549) (lf 7852564549))) (node (node (lf 114358739894408) (lf 3318163) (lf 114358739894408) (lf 114358739894408)) (node (lf 97318524510351) (lf 6862945487022662680606) (lf 97318524510351) (lf 97318524510351)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307833233580) (lf 1153018271562596372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959676955) (lf 878304192522305566) (lf 3959676955) (lf 3959676955)) (node (lf 33538930286643) (lf 6715389554328785485864) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071971074416656582) (lf 1044951123436044330) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130803) (lf 129753378422820) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 1153029268558086192) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 954865386523361338) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638710399019) (lf 7379562415175108132908) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 747672308692598792) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3359035) (lf 140753863868476) (lf 11476787339)) (node (lf 26941055131661) (lf 6715398552731947221016) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691307167) (lf 9371810779537410097204) (lf 106115691307167) (lf 106115691307167)) (node (lf 7047274535) (lf 8560081960708442816524) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 3195253) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384938639) (lf 9371720695450234617886) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535120437257) (lf 116007603994632) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773255855) (lf 8560226080294565445652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1279055281267048460) (lf 878297596123529256) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 33538661720085) (lf 9371729708147047514152) (lf 33538661720085) (lf 33538661720085)) (node (lf 679955) (lf 1044951123972915250) (lf 679955) (lf 679955)) (node (lf 13872496543862660726840) (lf 855775192826708006) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1098976173398392882) (lf 1105927)) (node (lf 31338833158153) (lf 1144019869408149568) (lf 31338833158153) (lf 31338833158153)) (node (lf 1126002723126591642) (lf 6862999539014284247086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17248788689) (lf 8560081958509419560968) (lf 17248788689) (lf 17248788689))) (node (node (lf 9961593097067773902854) (lf 3342663) (lf 1062977069367754832) (lf 9961593097067773902854)) (node (lf 130304007577741) (lf 6863008534118911098904) (lf 130304007577741) (lf 130304007577741)) (node (lf 9371810785588751483038) (lf 9150449851752004452406) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047028777) (lf 1062977064804352012) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 9150395795362336374814) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668971721) (lf 129756533194764) (lf 128107668971721) (lf 128107668971721)) (node (lf 111830139851395719213236274) (lf 1153012775078117412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 158333969612824) (lf 810742501865848876) (lf 158333969612824) (lf 158333969612824)) (node (lf 1499191) (lf 7379535391378320605224) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 114354779979836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816755) (lf 792726996932493354) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740061028098481635332) (lf 3211559) (lf 1044949469739221048) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 6198817661073102192664) (lf 128104984289417) (lf 128104984289417)) (node (lf 499757) (lf 7822257252446690033710) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911367) (lf 3490127) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994319) (lf 9150449835259330035736) (lf 34637904994319) (lf 34637904994319)) (node (lf 140750441922736) (lf 9371810782835944980538) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925227) (lf 8781695092272004923406) (lf 1925227) (lf 1925227))) (node (node (lf 3825410069) (lf 864780748853870616) (lf 3825410069) (lf 3825410069)) (node (lf 92487031319406406334308386) (lf 7600923336363444011038) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436383245) (lf 950352991003951142) (lf 5436383245) (lf 5436383245)) (node (lf 136905641320629) (lf 1153018272636338212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274414894044026257412) (lf 900815593925050414) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1107989974220161174) (lf 9371873823335123632168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 129756533751888) (lf 2023641) (lf 2023641)) (node (lf 14093884494345342271550) (lf 1098971775351881770) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597575) (lf 141304291852480) (lf 855780690384879664) (lf 1597575)) (node (lf 100617059377319) (lf 927848737836482614) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737953443865) (lf 6863008545114027376684) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777865) (lf 1062930885046861832) (lf 1777865) (lf 1777865))) (node (node (lf 110512261243017) (lf 3277107) (lf 1044949469739221052) (lf 110512261243017)) (node (lf 129205167038635) (lf 9371702677753190219800) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823216672799) (lf 7379517383576880857140) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 1062939681408450572) (lf 16443580645) (lf 16443580645))) (node (node (lf 114361021595784) (lf 3309923) (lf 114361021595784) (lf 114361021595784)) (node (lf 131403519221927) (lf 7822176178857304195102) (lf 131403519221927) (lf 131403519221927)) (node (lf 1026937276495052932) (lf 9150512912042392404040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 81367887446036) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 927848736225869854) (lf 12550660251) (lf 12550660251)) (node (lf 33538661834789) (lf 7600833269868454576168) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071970524325265550) (lf 140751649718314) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783987) (lf 8560226089090658467876) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 1153049059767681072) (lf 4630814725)) (node (lf 31338833174565) (lf 1144021520219095098) (lf 31338833174565) (lf 31338833174565)) (node (lf 94905178124558541550600218) (lf 9371810775139363586092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 8560036922513145774088) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3244351) (lf 1062963874020065342) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 7600842268271616311320) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309471) (lf 9371873829932193398836) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257863) (lf 1044912086343680012) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781442908838841073806) (lf 7084333437505344225310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135164195684672269221896) (lf 129756533161992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1144045712696787118) (lf 8781695095570539806740) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 105014032031895) (lf 864783498371137576) (lf 105014032031895) (lf 105014032031895)) (node (lf 93091568025198314593337380) (lf 7379508369780556333096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 5570527288) (lf 1728659) (lf 1728659)) (node (lf 141303956283625) (lf 1044926379994873894) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 104457765879864) (lf 4764852231)) (node (lf 57728186064937) (lf 1117002671837872200) (lf 57728186064937) (lf 57728186064937)) (node (lf 4094124085) (lf 9150395804158429397038) (lf 4094124085) (lf 4094124085)) (node (lf 17181671632) (lf 936823494652919816) (lf 17181671632) (lf 17181671632))) (node (node (lf 10671480971) (lf 3457353) (lf 1099008065410072656) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 7822239225953552613400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 35738356260921) (lf 9150485880549023481910) (lf 35738356260921) (lf 35738356260921)) (node (lf 136904835915945) (lf 6125057700878335901710) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 7379517371482252951582) (lf 12953460911) (lf 12953460911)) (node (lf 7969930299079227113608) (lf 950357387439915022) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577880243) (lf 765702100633337892) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 864785690750451747) (lf 417827) (lf 417827)) (node (lf 34638307680295) (lf 9371783751342576058408) (lf 34638307680295) (lf 34638307680295)) (node (lf 778329) (lf 15838371900) (lf 778329) (lf 778329)) (node (lf 16846250171) (lf 8781442906086034505770) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205152083657170950) (lf 3326247) (lf 140753058463800) (lf 9740205152083657170950)) (node (lf 1044928033423917192) (lf 6715326495137909162008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738356244511) (lf 7600923345159537033262) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 9002947931467330224136) (lf 1892547) (lf 1892547))) (node (node (lf 7600842271574514024582) (lf 3473749) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 25841409253391) (lf 9150485864056349065240) (lf 25841409253391) (lf 25841409253391)) (node (lf 17181450416) (lf 7822347331036307374138) (lf 17181450416) (lf 17181450416)) (node (lf 16040960235) (lf 6493992585651732906004) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252196339615170568) (lf 927848735823216664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100617462112403) (lf 7600959365160463040542) (lf 100617462112403) (lf 100617462112403)) (node (lf 182523896823820) (lf 116009617293350) (lf 182523896823820) (lf 182523896823820)) (node (lf 134705544077493) (lf 1153019372147982372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517145063557) (lf 1116988376039227438) (lf 99517145063557) (lf 99517145063557)) (node (lf 35737953558581) (lf 6641611587432091074604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 1099005866588143720) (lf 1728663) (lf 1728663)) (node (lf 141304358985919) (lf 1062977066817617962) (lf 141304358985919) (lf 141304358985919)))))))
set_option maxRecDepth 524288 in
private def p40543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa48e541fd9242457c1748e3d1c96077438e917d047607f472f91cf0b9e396c1ed821710ee209c441889b1cd210e48e0866d051d173e73d917d22be0a0435188230dfe173c38b4823a39e45f48af8e5f12420ba471e8e4b0e3a08ec72a8e7d0df2208c8e1917b83ba21d44408219000e0a42411d15f23a639522e7d17d239e457c72f892105d238f472581dd0476173c1eb821723a221d22e7c1e122fa07e4490915f05d2392c0ee8823231210cc1c581271c3a39ec16c85ce904745f48af8e5f12420ba438e823b1caa2204411888f22f639a28e9c4e91cd1473e8e789211c96474c053918ca3a719a472f892122be0ba472581dd0e3a0a4444091d19046223c490915f05d21c748be823b1caa13bc1a951cfa2be45f414086a31c7a1ae473e91cb1cf547368e18880a3971bfc38a51c98d061c528dece7d0672386a8d3c6830e2545ee2748352a2f31be473e482190420032490ce7b22fa248410091a722d124868d389210d4645ea490c92122fa457c72a8e7905020cac8de4921a34e07848bc91a71241471e35d91aca383076c1ed8376a37f0b9c8df805d1ce6470410c51c590ea470e4a3888f06a524860088920904b2094006514d83b60b9c10b821907be0174739832d1c351c768a6871ca3831ae41978e7ca37f0b9c0ed83dd042e085435c805d1cfa0cc470d51bd8e8a39f28ddc04b01951c7673d82b10e3946e6158871aa36f02c406551b5928e22628bece6922fa06cc70a51b38dee1c4a8d8c06f0c0d46be38586bb065e46b6402873aa3571aec377518b8d761bb28bec04b231645f28d4c5030a3d45f60f0917ca34f0b3c73d51a380d208d28c8c9491121458e73e8e1b016e443a8a8c6c11cf1173e73481b51c2910be72584391cd107f673491a303fa049c8c841fd83fa10bc219839503c2173a117c94710e907f61ca81e103ba077c7258e5b234e397c8a881fd1cd20eb41d78e1d1cfe049c8ad875d053a0a7c221844d089608ba8a8ce5f072a07848a88e1d009e083c3569162a34f0774725839503c239ec35482cf041110be1ca842f03c239ec354820d009e39a48c8d1911c3946960f080530d5e08328a7c82910f124860f0914e906319bc4188920885f10bc8d1ce5b0b2b165472f4867924e219a2cac3971cd101ae282806b0b2a4686362852e885f0e540f091511c3a013c8a7842f1cbd467e39d9195900a3a02217d1511c3a0e540f0842f21ea1d748b1ce7f075e39a2217d163232a392c0fe91511c3a049c027823b072a457c72a83d70712465c8c48881104622c473483af09d239fc3c187ab085e05c40a5519d8e26466e38087030c9546268af91891ca9466637f873aa32f392c8cb8e54a2c7454470e839522c5465e17482eb07ce39ca8b1c12703c20e2c0279162a32b454470e8127072a078473491950b9f456c2e751959cd207f4221844d08960a7414f91950eba173a8cace69072a08bc2e7ce7f075e397a117c1e121ea049c0278d3b045e141c32585cf02a108be346802b045e1a3401587a7232705b41fd5191875a397a8c7c1e10d5a1d741078013071d46268c4918d9c2a462e16c8e7aa313029c15b828ca30f1bfc73d518590ee460e4a48882a2c309940f083132302082c338867322c146060078011046a19ec155517f886e39a28bed14d041545ee8b48e7a905720ac44f5179855645de3828e7aa2eb22644a388b0a2e7140c02986af0a3545c628180530d5e14728b7c50300a61abc28f515fa2be45b638c8e7aa2d7251c44051698e0a1c5a8b3c87722cb252444d516382a2052c0b1861d0319458611a80190555457e16a8e7aa2bb19342eb515b8eba0e428acc315054d455e0f080530d5e082a8aac93910d9454e38780bd0559454672f83ad1cd1453e107914d8d5239ea48ec829123a19ba8a5c70b0555452632686170cb51c6638c86730e39451e0ee805d05fe086242ec95b10b9451635d86eaa2871aac28b4a938842102c2118a92a283103c2128ad8a27f16a436990d6a27b016c35b8218a2772e8c36b8c44a2730a0413c86a30dd52c6e05e864a90a71d7434f8780906b02dc38282ae906724fc4a088c68deb1bd458d86d5170517b64a18945106620d446f88530a8217b40bf51378b72175c2ea87650a121ee42a19135928644ce49888de85d338f472a82e91c9544c630f85b10cb544be54286d3151544b65a886d316ad1bd636b86d316411bce37a86710de544ae2dc86170c0d154e19591288a8b154c2a28606a2531c2c39e51278e1a0aaa892d0170e9241ea891c45722431f7c3ee868ca217442c0e68567833a00aa2b0c5670bea1582384c5030ba21aac28f47078e121c1c325511f8c4e062a88ec6270319446e4a788faa23315ac2bd48f7906a23da88bd11718e6133c67e51178986131c64651158a4e16ac2cc51138fb62042888ce351c9e093472b510f8e160aba3a0c67d0d061d8439e88148e7f1d0433d873ea21b18a40c6445190c624644b1418f832a117c21e4185831e17e40c2444f88a21924227510b82ca066c0e65109866e08e2883c69f0dd544160cf81c6a2070db41f051018c0217dc04f8562a1ff185420887b2a1fb1d0c85450fba1fa43ec66b8403196943f657b8ae107fe2b4a87dc4150812328a87cce1d02ee397a059c0af0166192a87bc1dd060a10dc14750f5824e0e3a879c1d903e5) (ReplayFast.packedGroup 6 0x397c11f82b11cd20eac4148869128e209c219887521f2199470d83210cd21be410b8e7d07ae46548ff84d28007397c0fe8e2d1cd20ac40f381d90146000c12c8e790d8247b48f98e1b1ce602a418185948007397c0fe8e2d0756000c0b882b1105221a443589471292220445980dd094a0c6c18f917e894b079c0fe8e2d03b247ec119801b00d219f436383931c3639f421980a90df20c1c14a40a39cbe07f47168e6907560ac40ec823b06aa20a443489471102129436380a322a339f470d90f78df20c1c0548290894b000c0b88e6904760ac472f81fd1c5a0eac414886b129222cc06e8869128e210c440835506c2079c0ec823900ae01a470d80a9094a39cc87b83071cfa45442198293231b1bdc8cf5151a32a134a87bc0a903fa38b40ec828d052210cc37b86f909a2463473e44a5815211e418191de81bb397c0fe8e2d07560f5c1f3842709be39ca001c2b103ce47c472580031c7a0374034831d1cd247ec1b084a5014608e2252c4a5000638f406e831d23e2392c72f81fd1c5a0f9c7398e690756137c21b8c5906fa31c2252c1e7000638f406e8069063a454487b91f11c960ac472f81fd1c5a39a41d5882910d221ac4a38949117a22cc051823907ae0f9c73984df086e0c142138e7d0e761fbc0e784a4814701a48fd91511cbe07f471683ab105221a44a388810cfa19fc11386c71cfa1be48fb81e703fa38b40ec839308660a4c05180a70056385402491f4a3f7454472f81fd1c5a0eac4148869128e22040f3823504621b1c1f3917ea3db0c74360826d2345454672f81e703fa38b411d825922a208d206ed0f723e2392c70d80dd05ce0c0c1838e731cfa467e8cf8e7a81bb47c472580a9000638f487b82b11cbe079c0fe8e2d03b239a41d591ed23be0c6c1f3882910d2251c440884305220a3437c84331cfa1b1c39e91f30472160c1b0805701ba06e4268482983fa38b40ec8828a3bf0ac40fe8e2d03b2477a8f6ce5f03fa38b473480031c7a47c472582b103b208ec12c8e790d8247cc8efce730b2b10dc1468881128e16548fd4003a3e2392c1588e5f03fa38b411f90f90006386c8ef866580ba0bfc0ec86650432198c33481f123c647e2332c1d910ea21dc4a3894910d2220c0f8866523f143e60fe8e2d047e0ac40ec8e7307ba39a41d591ed128e21a4414c82903de39fc28f8e7a97572ea45d3837d1755000e0fe90f723e2392c87c80031cfa3a0469dc321100a1cec33881030e260b8a001ce5f03fa38b411f82b103b21be418086b922f6085c4a3887710d225244418291000634ec8efc3ab1cd143e619091ff07ae3a0490090f91cfa2014076873ea1f3397c0fe8e2d047e47c472582b10df20c048bd894710d243e455d84eb1cd143e672f81fd1c5a0764201840921f207c462c83c923bd48068ff8e5f03fa38b411f91f11c9613644028e691cfa13ac1808363175947fe2798e80a3fb049c1e4915aa1ef43dc8fdce1505ae39ea8fcc0a905fe0a428bdc30122f547de09391f4a2f71ae48bd51f58362387217ec3dd05f947ce0f3831b07ce08ca87bc6f723e2392c1588e5f03fa38b40ec8037014e39ec37f8e691cfa0eac69d8869128e2204149829121ee10cc17383011ce638f41f391889a770ac472f81fd1c5a07640fb81ef0d2a08fc73c8d3b1c7947c61658e7aa3df01bc11a430b83b208fc1858216a3c302dc8f051ed90ea220417e51eb83fa38b415c81d921ee0a3473e80a9064a386a8f4c6690439479e0dd8b2c8947040c70d84e10376128a8f2c0b30195478e8b58868a3c30c5c155519f8e2619c48cf51df8d3239fa8eec22f10d1476e1218e3ca3b306c40d98e1d1c2a475e09391d58092052a8e9c05d04390bf617e8437051e0a3433480070439474616482aca39f14042e1850ea38717340a8518d8e7a06e42c180dca313079c33d86830472006c1c9518788fe11ec5a5517f9cfa39cc87bc6f921ed234600c8021047219f41c9451f8d4a07f4716802d007e00ec73b8e1d0a06174428f482983b21a641dc81f0904f220443a828f051a19a400382188b2b029c0fe8e2d1ce607642ca917f051916564428829113a165471e8883104e21dc43481fd1c5a00dc73981fd1c5a076446890f30cc6085c1ee8e5e91a307f471687cd847e397a2cac8d110d207f471680371ce61f3473c86c10b2a396c69d8395230e43cc8c48e7b231a39dc11d875d2385473672a82511cbd470e34e85010dde14c428785c10f1146261ca81fd1c5a462473f8e5f0762387409380510ba205428c4c1fd231238b28c6ce7f23130ecc72f5187872a07f4716868f0d321a6c73f8e770eba1e242e88e5f0762387269dc6c103c607f471681d91a7607dc0f7868f0d321a6c11d8e7f1cee1bb437787bb0a8a0fb403682368b2b21a40fe8e2d006e076421d859503ee199c8bec37722bf0f6472f49218732397a3e6c86903fa38b401b869521e6096472f471d80de08da2e7c0510e1107f68af8e5522fa08ec38e89211c96077472f85cf0f9a39a427481fd1ce610dc8e6918883fb173c8c6915f1caa45f40fe85cf04d239e449080c105c21d1473e86c7066a1bfc8cf47cd9242392c8af91871ca91f163e285f70f99461e1758e7303fa2484725915f1caa0bbc73e86c705ce461c8cf48238346068401545cfa2be39548be81fd04d239e43a28e7d1cf6)) (q (ReplayFast.packedGroup 6 0x28c73984351cd107b60518e7305ce000c72d81fd1c5a07640f68e7f074e1a643aa82e90876392c18b83130632386c71e8e7d00ba0f7c35c821d10ea21dc4a3894910d2226c1bc80050f9a07d2174c0031cb607b473f875503fa38b41d380a31ce60b9c0ec82eb1c960ba471e831d05f2386c0548295110a24e444e917c85d30bac72580031cb607b473f875503fa38b41d380a31ce60b9c0ec83df06ee227c493887b110e0bf470d83251cfa1be435c82e885fb02a402e91e905290bae0018e5b03da39fc3aa81fd1c5a0e9c0518e7305ce076418b83130632386c71e8e7d07be017435c837722ce08720f6c2fd05d61a3c73d81ed042f0b2c8b441ed85fa0bac0518e7305ce000c72d81fd1c5a392c21d83431c360c7471e821707be221449c81ec842f028c73980031cb610ec17391eb1cd107b6333866303b221e444e821703da0dda1a1c0a3094607f471682fd05d61a5473c8e7b019a0d0c8bd87bf1d01128e17e82eb0cc6028c73982e70006396c0fe8e2d03b20c6418f83251c9638f470d843b07be0174054821d230a0a5217ec0a31ce60b9c0018e5b03fa38b40ec86f70cd20be471e83df05fa39f418c83251c96386c73d843b00ba02a4352821d10ee252444191b905190bf637b86f91c9639ec165871a85f30c4c18f91791c950bae0518e730006396c175915f014639cc17380031cb607f471681d905f239f418c831f064a392c71e8e1b087601740548295110a24e443c87cd04290be633580a31ce60b9c0018e5b03fa38b40ec86b91c7a0c4c18e8e4b1c3610ec0548295110a24e444e892106ed0bae73d851f014639cc17380031cb607f471681d91cd210d417582b9058a392c70a83170626386c71e805d07be087443c8939117e128a175c0031cb607f4716839f014639cc21a82e703b207dc434894710ea220414791f11c9638f418b83df23a6386a174c21d000e0a52051c0a303fa38b48e680a303fa38b418d87cd1c79028e0018e5b03fa38b40ec80a31c7a0c6c1938335066639547258e7d1c360acc87b8885127221b417440a39cd20bac72580031cb607f4716839f05720bac72581fd1c5a037433288691c36251c19c80a31cf90bae0018e5b03fa38b418a832f1caa39f435c914d10ea251c43488b30006396c0fe8e2d05d3248406ec1fd1c5a07640f781f1005a00fc01d86991cee38743848e7e800707f471681d91cbe000c72a825122c64634434894710ea454471e82e905d639cc06e8e4b065a46fc70d40dd85d639cc17491511c7a037487c9163231a21a44a38e5f03fa38b40018e5504a2028c33291bc85d307f48a88e3d22c646344348947110221d472f8e2d03b220a472582e91ce60bf473442e9a2a238f48b1918d10d2251c72f81fd1c5a000c72a82511052392c0518e7d04f20ba44db8b9310ea079c0ec82dd0dfe0be410c86b30d6e1cec73c880510161a7434686ed0dde1d7431287c685f30be470d8e5f03fa38b40018e5504a2454413c916310520ba45c982db015a39a44db81e700ae47d40938049005520a617c88291c350be68a88e3d01ba43e48b1918d10d2251c43a8e5f03fa38b40018e5504a20764179866500ba392c10c82f90d721adc7398e7d1cf21c2c8e38e80a2a303748b1918d10d2251c440800303ce07f471681d905d639cc1f39151231223448c882af1c36392c87b8e7d0d8e39ec119919f050545461758e7322c646344348947110207f471681d9064e0cd419991511c9546460349195050608c28b1c0031caa07f471688b3857e39a2175ce5f0006395427180dd03ce0bac17388b31c96458c70a91771cf5458e72f81fd1c5a000c72a825122c545de38280b105a20ab2459c2eb05ce397c00188b31ca90bae0018e5505f2392c1758e5f1167138c0fe8e2d056609448cb42f99cbe000c72a84e303fa38b412882f9116602c470a91638582465a459c0dd03ce45dc157482981ba079c8e44827a32221aa17cc0dd000639540f382f905ee458a06ece5f03fa38b40018e5504a2079c4138e731cd20afc414886b129222cc8f982f105f20bdc71e8e7d1c361b1c034910906fa03740b891d8a3e7397c0fe8e2d000639541288e69057e20a443589491122209c73984e306a5467e34e871286170f7435c830aa32b1b048ca51979cd220a4435894911220d4a38dc6a50e35463673488299cbe07f471680031caa09441d58828904f10cc72f81fd1c5a000c72a825103b2110c7258e6905660eac4148869128e22044138e7d05de1be414748279cbe07f471680031caa094473483ab1c960acc4148869128e07648c682e7066a209c71e518d9cbe07f47168e690756000c72a8e4b056609444148869128e22048c680031caa07f47168e4b0566079c0ec8293051e02a41749197233d4566058915891a3079c46851f185ce0c4c8f58e4aa3bf1894303516d8c52062a001c00322d9472641a8e7aa33f1b1c70d919580d208e28bfc675239145ee34e86c104da1bb287cce5f03fa38b41d883b31c3a34ec73f4003800647c47254d3b83ce47f22cac6ab0f051296362859881471be48bd4003856239a472f81fd1c5a0eac0018e3d047e43e43328e1b050a028c1808e7d1d0234ec08186ff05c5028e1588e691cbe07f471683ab047e20a443489471102199470d81d901460a4405381031c29028e0fe8e2d03b2) (q (ReplayFast.packedGroup 6 0x12ec40d865d0c7618f440791fd8c0a071a73ec1ed17461f4432887931cfa2e64249922a9cfb07b45d187d10ca21e4c0cf9229095a057c0e48a8f019a03ac0768b93173e127439687f312b225844ad8931127623d487f91fd0ed619345d0418f86da063a5cac1ed17462e5c3c989b11736102c0ea8a8f02be39f45d28487247e48e45ca8b9908ce0db40c49201209139f65cd81ed174611bc9208b9908f639f49219247a2622e743798719248b1b4c85452438c7a195c0e38719100a133c858836921421d1c8134e7da126133c73e5241898e441291fc15f03da2e8c3c9848724722e643ea91b912b2256c4a591c90eca1dac5d085b90c9a48f60a385d6a477184436987b6a47307b45d18651033e44140e284c3019a03b45c98b9f0e5a1fdc4ac896112b624c44a588f523fa19345d0876b239147f632d91310b4247f45ce51e98ca212848f452378b7a192a91ac6c10ddd48ce059802aa3431e743e341eda34207b4310881d22a219843e287c7174216c435e8719173a47fe377850b23fd08263518208a46312cc38e806103951c76259889f0e3a48be0cd802aa45b142c869522b88ca48943f95229895a44128aec5b922b9487e0ce81c490cb233c43251a1973646845d287d108de487c5cb9227a37248964ac895b2447252c3f4521f97360754547862103a22c3c0af818d0136487c23791a1174a07b43ce92210f922e64240922309de48940e58107203d48962648b9306d21ca481491c70d7619cc37752239736417c2648b9306d20d2c807521fa43e2e6a910c4bf2209487e0e881d5161e2a3c310865d02be198431e921d838a486e084818c915b250445652198f361e5c3465217929e25343f4486d90da25628d0c1ed0f3246845cd88190c421f1a90ac4bb101e19240e352138fb21f5c34652118092052c907c021019548361839028a4171f6c2638814a41303b42cc52078b72175a902c0c10229480e2dc85d2a403049c1c551ff8d42434a8fec5230b1947ee35d91f78d3a1bba8fac7310e6a1a3273ecb9b17260da41a5902c9c2b1ddc3bd868c83db07b45d287990eca188440b865d0c7619344078ba123ea2e6c44d84bb1cfa2e6458781970fa611943298e14a3eb07b45d291a18c42205c32e87990c76203431e86370cc226cc0e88b0f03aa2a3c0af85b10b5e071430380e5234147ce1be844ea3e31f4c22e87e6a3df0db482751eb8c5206228f4c7290fe9452e20183e0913f12cc384c16b038d117e314887483db117c5cd91e90e122e6423281ed151e1d942d9860f026a39fc2e4445f83da075454741ed8e122e643b2889f172a117c8a58b9b090207b45d085b30276472449089550bc6246448085c883db1c245cc848108be18a43ea8765136216e48e491791242252c5cb878d12b6058c45b818f06d60fdc1fc81d1161e13240f6514ba29647a68a88ba0a29b067406f81c4a2971c245cc889f172a117c3b2914a913f1c245cc87650efa2e84232889f22962e6a70ad14d0b6621644808915036e172c2ba8634913f1df45d085b30e122e64232877b0c5206543ea8765136212040e891c912422c3c4a589550bc6057c4ad8919116e240421e85c906d604bc0c583cd008a082a384c7091736385444f48af919e22ba8ecc8b311f53a3e38282aa8e133854587870917421d94310881d2296198427c84ff09562e4c3f781b30b5e042c0888b9f0e7e1cb40698e8ea3a7256c4ac51cd82c646f28e4c46f104d46fe3ce816b237b0df41fb51b98ca21e5424387f2a32f067c882845302ca05ac1c74e15a32e11e425f84ad172e2e6c2378e14a32f1f3454781d51736464640e84f88e131934384518d8ca21e5424f87f28e131df45ca861b0eca11d48a88b9b22f22e5c3848e1b161d454630d864d22a11c2632d865d0e1245f64ac895b22f7252c41347099736123432987090b5e2e7a8bcc795090e24828b3c94f1299458e4a88e3d0b91457e47e87e7128225421e0c36d0781454640e865ca29b24644aa87e6a29739f440e86210b6639fc2e4860b173a43e62d886609cff240448c8955104d39f640e86210b6604bc09a8a8f03120614330860500e616843e586cf0ab22e74305850b0b8a39de2a18e5f91f639564a788da9c9718a44404e3d928223f270dc4bf02d6441270ac765136f1e54490c6510fa2209c3f988bf929a22ce4a7895c913f0744587489b8fb61e6440c84af101d2266310880f110718ec32e488182be062243cc6bb101921d60b1818890c724644314855929e2152436c95b118520a60b187a507ed209e3e887e68f9b057c882471d833a071a0f9c03f03e51c2640b8ba50e4e1f443fa46cb8ade4452364c0b10656452a333c07b0ccb21d44a388368a3f1b2c364860689471c2c39d437b8fb60bae3d2880e85d3078c365871c83db181c36591ee8147000c72d81fd1c5a07640f68e5505d2028c15882b30582392c73d8e150e0a02c406e8e1d00760e9409082eb094607d4434894711320dec3aa871b1cfd128e0f68e5503fa38b40518e7b0566392c15887050d1e1c52175c1ed1caa07f471680a31cf60acc72582b10e0a095417540dd8092032a051c1ed1caa028c73984e701b90d0e301855e81bb037472f42fd8d3a1bb206ec1ed1caa0b9c0018e5b03fa38b41cc825106a6209c06e42f98d3e1bb2175ce790d3a1c5a174c0031cb6) (ReplayFast.packedGroup 6 0x196a949c5d7109e189487c52578136057c88e484f8bae188461d85d7186e495c42788fd102e30fa47ec5a90fa2239a46ed29311b9239e30585b30a164b342e3890111fa24644a0895511ce1fa40d98580a59b06c40d787e90b0247fe4aa88eb923223aa427c765186e213c3e2879b0e3247fa92bd257102e30fc92887d113654946305925090a316cc23a8850a59749fc4aa52578c1616cc33085a10a16171448088fd123225044aa88e7247316042bc81b30c5e1faa8b1c523223214fc72ace5511c9450e38f874aa26f1a8c377418b82c6062a428c7e70276458a427c7650f8d17b672f853c8baf07b461e85d7155217b442786171875213e427861f186d213e21280750db2213a2f6cc3d0bae2aa40f684250daa17b44288c3b11bf193489848518c2a1dac5cd89b10f7117b661e81ed0daa175c5548425247230dc3798075109e30ec2f68c2d08ca495a2f6c64d0c2a45248a185a1226e04bc0bf85ed10a21edc49885eb11be1502427c615026a2e6c3da88fb0bde253c427817e8f6b18543b58b9b13621ed2962c0df01ca00aa8a1c15502ae49045964b9b8c2a2e6a2ebc6230bae30b42328c3d03da1b5438c90a90de644c42d892870c7242841b492810b4a30e22ebcc3d03da450c2dc864d229244c42d085af186e30e4291856b25961d943b692c50bad4b2e30886d52596253c49e88db12561ee42a0825d0ea54b2e472894d0afa06cc3f65143987a30ec3b592390fb607b436a8719228644c42d892870c7218f41b484c525021f3461c8b2d0b4a435c86f90bf10a606ec22c83171de9450e61d8c3d03da1b544f28c370de6142c873914321954b263018564a58b051c60a5239987a07b461f879124722aa4212925f1876185c96252c7903e197291ccc3d187e1e443e881ed258a182430e8627187630dc3b586d924721eba962cc3d187e07b440f86d5258a30ec326865ca58b1e443e8860d0ed64b0e3d7893d2583253c4a687e4a57f1e443e884750eda498c3f352bd927a1eba95dc7910fa218343b587b3247324f44a788fb129a48e25d1c147174520ce41984f08413078410452b9825e0622436c86d09e14ade1a884f0a56b250446e485b919e216a959c15f0136061a958c7b71276256c32889590fe5227649c889ca55f1f5432884930f2a1fca45cc8b311714ab63ce87caa5571f54249818ea55304740e28083011e066c2b352a78c4644c432d8c370b4216bc61c87270a4615ac2c352098a4e16b490452a5881e4a8e3c987b6a54323bc46c529f8b66171a94ec6bf0ddd3c4e19183689d6f3c4c75b81b520494a6e36a903ea533148c2a052978ea64a5649f9293928224b2948c1e1079d4a3e3cc87c6a5170f3c94583d0905b003448b882ca4df1304937528d84c638ca945c04f04154a263c687930c0e058c61052878c4e026c08f811d015a032c02680490abe4a163018186a50744cc428528181de4452939c7b70e4e49cc4a1527f9232240293ec6230cb923be4ad88eea437057c90d4e8f83ca3a3a93dc49d24cd49e68e98928a4ef17942f183e4a4eb16cc306813b0ede1722939c751125f24c449752718daa1eda937c37d105149b63cc880ea4d7131c3e6526982be07140c6818901be49a2888cfaf04c64442934c13d09f5499e10983e4a4cb2584446c931111948f62dc923ca4c71ecc1fac3f5129949868b388c4a4bf18542d981350ed6172492ec9b10f652e6e2d981351735496e0a48141005549660b5819f0399491e3698540a47f180c30083f6a457058c1f983f70bee13ec114818b028600aa1bdc4a910360dea1fac94f12790fce1f9860507e9488642c891912a948163e88a8f8b6618343b58a8ea18b1f4c3b68ba588c21f9a5d1c163174318740c44b9f8c7618f42294b9d8b662e6e3b585c8973313041bd4b95819a4812384c63d0e112e4e26091bc961f026c88e4a8f8b9226ce480891912aa1f924d8d11b127913ee0478083005507b65ca81ed174613ec587865303a2073c5cd8a8f02c6188c0c6809b173a48ac40d8ba50de61e443e889b10cb616bc91f8b9f12521c9c4ad89590fe126c60f68ba30cae1c6489f44fb972a05ac9108b9903da2e8c5d089b1151e07545cd84b32262072c5ce80eb01da2e4c5cf84fb10362e94379873f092e1c9c36990c489f7197c08584fa93632e540b589b11366188c9238b9b031a06240219230a48f2e845ca816b24422e640f68ba308b6491a92bc71921512e865ca816b03da2e8c31e864d113e071c5d08b9b08f21334237876b174a49563c88920915710f44559253929e22e2928c5b30a161712927c7d1231922a64ad88a8a49b1cc4924524ba3a624ea482c95b120a17c2924c79f0f461a32466c8cf11992e5e4b088f5926223d25cacb97172a492458751038f261014881524983a2073c5cd8a8f0c4649245d2881b245549260f68ba30fa246344ac895b11f224a44a5923f22922e84921c60d247148fe0f68ba30b4216c42d78b9d173e1b4c393874aa47316cc3b587e703621722915c1ed174619842d887190de62e7473ec6d321d12e565cb8b950c1217e42fb8e7d173648a45cc861f0c46185c5ce8a8f174216cc09a922b174a206c90a522b83da2e8c20881590f2619443ea84930fe625644af895b128224ec42689090f6e05fc29985f09cfb07543118a8e972b2e5c5ca8e7d174a)))) (q (q (ReplayFast.packedGroup 6 0x34f40878719155205dc0d78ec09a7b000c2d88c370b5e30e438c86210ad6148c3278aa90c264c1c9858c3b0c9a197440b8e1d187e34f43e887270b0e23c4986c8e5120e069c2be530b8a164a7c2bc930991d223fa983c719155205dc982c1751cc54bf645491028bdb142c2f6929ea5e7242c4b1527b8b0e1d2c499c8f712652e562c48b950af9395629e8e550af139ee09281c49c3b148c2b58817187e1c9c2c388f111de239449485790a721d2a616c165005510be3c881738fa21fca051c1c5033e134a001c5d3155227844f2927b229230ec2d9860f25fa05ec0b98e7b187a104420e8c21182a073c596816b1c3645346168e1d00060214048809d005630dc09281c5038e03b40758479099a30e46028c3f0c9e148c39687910faa17c44af87f88007386c616816b229a000c05182a7085d38760b58e1d010a0244015819b260539ee8a48c3b0c42198440b8c3f0e321f4447392f31cf54c0e1bf812ca6031aac28d52ff8182033408b52fda4f605dc55452fb936217123c5c72b0b191e163c586750f094be634a90f2a5ef059409652f58e0e1cf2487c82d121d4bce04e8c36a5e31f543f952ef8d42146a976c7d308ca1f9a975c21f07f5464e1129192a5cb4b943d752e98da6150a44bc831112d4b9e02986af041d4b962f5853ca5c715ac2c352e1878a09a41fc52df86fa0fca96ec8ef0b0d4b6e90192070292146a96cc62f0fd14a6e028851aa4f71c6483c52318e5212743fb51f9843e0fca8e8c7270b0d46063748560a2b31f448f451418f3a1f2289ec043008e1752884c16d12b7019c303494f8efa480a32cc64d0cb1252602785d8928f27844f287f50fe211e43ca910b02d630824a0c167005524fe2d289398af2161c49bc8ef11c523ee30e88fa8e3b05ac38e493582d648c2498c3512535249e3ca927a8baf0eec2eb41f38d3607ca492c2c922b1247e0f291d09237076c8fc49198842450248bc24f227924560f29180842b076c10a48cf83c644221bcc1df06f10dde0ef837686eb077c1ba421983b6086210ec1db04390a460ee8290851b0774146429383ba0a4a147c1dd051d0a560ee82948a1f140428741f183b207c20fbc1d903ed162632785888b9316cc2e445c58b6617122e5c5b30b951fce32887f2837b194c0de47f58ca21fd23f8c6510fe11fe632887f88b1b193c2c645878c9e161a2c5c64f0b1507d60ec81f483df07640f748bb919e22ea453c8cf114d242e48c890a91af246446b485992322162470c91911c120ee49c883a904b25244124913929224da469c94911a521ae4a4886a91d324c447445f1928217c2484c941127d228e4a088a2920f253c48348e5929e23923abc95b0ead23064ad8908916f256c45b452591821492488c8c11249235646088d49097245c425483f922e20fa45ac927116919be4a3866e9043251c41048bd928e22f2421c94710851d5e49a87568cdf246c337490f923e19ba31ac9130c69243648886349217245431a4909921a18d2483c90f0c6917c648485f091af242c2f8482f920e17c2292c8d70a490036417800ca5671adc10dc1db04354ab60af81c68fef19443fb50ff8f2643fa900c6292559478631392b2a347079c900519583c6465287bc1dd21ed463e0f291e0a2b7078c8d146c983ca1b2241ac1e51069449e0f3915aa21f0f1c8c745538d8e154a72dc1e5224d38b60f2910e841f0784107420d83c2083228bc5030a2d1476281851c8ec716f43b1412d8b7e04b2105c1e10415081e0f08206846f078c11b423983c608e2153c1e5054d08d60f182348467078c119423183c608c22edc5b90bb517562dc85d48bb316e42ec45718a0e15c228cc5030a31146e281851a8a5f141429742af83ca0aba154c1e505510ab60f282ac8557079415541fd83fa38b2001c0031cb50e460f383908727079c1c9438f83ce0e3a1c5c1e707150e360f3838ca1eb079c87a52d782c6443292cc4bf24b145de0f29176a3db078c8f6515383ca454a8b0c2c722c14b560ae8186a5a7188432e52d18a4e16b42b252a7a29a00aa94ec0eb2527067c26181c8a3cf492c3d951cd899a1c22789c69f0f0219f437648798f4621e24acc60503112536293860692031d943e445d7876a0ef47c045d38bae171c30d81ed0c9a452432e85a111be205c61b8c3f0dae19442e98aa90c2601d42d78c390a4615ac39385412542161a2e9c5d70b8e186c326865d102e30fc32885d302be058c5968c21249e258c47b92a68ba707b42eb85c70c9a237c61b86d70c3619748a489e1031206340a38145182a081c23a85d320ca3e5412881132049174e326861b0b721efc3de85d322561a8494e48fb8312063409f84fa90a31534303484f8ee621422e3c5d7109e189461d9293102e30fc32887d1259e1c6489885b111f64a1c554860f026a073c2e38b2d0fe21fd43ca84790e12308247dd1310c7a18e42d88369250230e42d290dd064a3c4c77a90bf0392479a2e3c5b312b225744ad894f11f224a44a5890f0b8e1fa428481a90c6a15ac2b98c390e96149c2d586cf0ab922ce3e886510b6622cc3f28c15129a23ec4a785c912ba178c3f848fb8fa2194447d8901129e24644ae89550fe21fd43f3878d0f2a11e42328c21239a30b2459c7d10ca211d442887e70bc6253445987f0a59f1c7c3938c390a4e16ac2cb92cd8c72) (q (ReplayFast.packedGroup 6 0x3a6e74d8e9305863d7a9fec2b3057e3fca9fdc2b9204d3a6e15b82b51d354fe6091816ea7ef013c9fac6ad041d4fce9f984a1092e2d6a9f9cb3b0932318a9f8d3ef0926127c59e53ef8936123c24e8b72a7db02742b053eb80a246a29f4c0ef02394c2e3ca8ae08aaf15ac98545498aae152430346bf8d7e1af430353e78b5239da9f2c57d261217229f1c1dd056607ca9f0c0ed03894f7e285929ea7bb127c2508c6aa3cf1f448f387f2a7b71e443c98ceaa7b31e443c98ae2a7af114c72d844ea233142c88c4e8f85a23a3a9eac4ab27a70a5c22a53d186c20b9214fc29f0d1922be4578964a79f18349e6c76b2685229693f88a4878311841e053cba4964aba9e4c76b19454f1e8e992aea4c7498c86253c5a30622429e1c09f02c644729d4d3a90ab94f063e8849925da22fc3f9415389520df45cf414f82a6004c0a753bf8ed61eca9dec6c104714eee31091a0a773182c98553b7a2ce1f9a9dac7290fed4ece05b802a811b023401553b18fa2213a9d7d32b0b194eb63ea84970fe54eae05882aaa753011c8d453a78a0e192a9d2c6ad0f014e8e2fa8596a7431dcc5d2539f8a1642529cec6bb24254e6e24b9328a73317e42fb84a923794e3e025820ea6ef0d6c373c21f04f5149637086e70d190036292800ca643088413c531f8dfe1a32967c4b9101d4a3e40c928e974b1f4c5d2528986fa44063ed84529c3b109436a87b8987b0a8c22a4c3b84220f8a61cc6c1001e08da61bc2532039235646a8872982b1ccc397868c93cb1a9c28d45ed827617b2079c19d01e607122e9c6d30c221e44328856b0a461c9c2c388f311ea27944b0862d0fe1171e47785888007000c2e38c3b028e305423a86230c9a19748a485a10b721c646f18ddf0ba644c42d78099186e30e473685231c3a30f43b686110da61fb485990a922022542916c8e112a944069bb928913c930fe39387d123a64d2c3fa80cd08f2072a61dc0030c46171c32685d5240e1aac61d80030c46171c32685d5229215440c24c3b8a362cb689e8184916714bc30345c78006188c61d88b30b8e4e3c5968c150ee611d485b87850b9e42742858c370dd244043e54b2da71e000c31188b30cc230ec0a185b10e3230dc28c922c93c304ec79748b39876000c31188b3165a057c2e38c3f025e278460a931f0c1630dc04f818c93c3000c0af914d13c130fe0018c218c460622459cc3b0006188c9c7812f184230543b9931f0c16183461b8c3d102e30fc96788b2a63f11d43b985c925e738f44a887ec984330ec9c785c7025e000c0a18c2118724bcc61b860b0b52064c990862f11cd4bce31185ab013e149c2af931f0ac930860c985b3000615ac2d293210c16183461b8c3d013e205c96b8c3f25e63082990d321261630da990c5b30006188c04f911d0bfe180c0b18c2125e630fc40b8c3d0ed64a242e488ff223623a449e857926421eba9cbc94b0fc9446688c93090b8924de2c489370af94e564758962a72717149c8c9b10f5d4e3e00193610b8d4de63e988c0a5e7194c3e892f3249d279695a85f10a8205549bc49e18006188c4f089e5027a050c01585c7011206329c6c785128b1dcc09d84751e59235e46b8944a717056c92787950be2257a9c4c69f220e4e1e33e8782a70b1aac28b5383887a22ee45d8956a703205c947537f8eb61e0a9bec7db10294dee3008564a6f301cc0c653778d7e441a9bac5270b2d4dce0b1818ca6e3453447d536f8daa106c3dc536d8c5e15f29b5c33122514da62b588c0a6cf013428c53658a464b8a07bc0e9005503c607880f70055233e03488cea6c71b649525361813206129afc09906ba04529aec79910194d6e04c818ca6b30e243b152858bea4a129abc79502e54d56372868c90a70f3442983d4a6a718140c6535182be06329a7c32b054209e40ff802aa69b1b3c3a9534ba3a623bc3e887270fe217ac2c653498a121d949015347899a071a9a2c8f512c21fda73bc50b1cee4a7a9a1d25d0b914d06026851aa67f19440ac879511ae258c3f8533d8b0e2e5c3f8533ba27a0a0a99cc1370ee6172299bc16b0f4a13341fb53358f4a133440a53338dd21b9428d53318fa24c963c89324a65f131c996c7db101d4cae47a8860a6531ca43fa53278fa21fc2992c7270fe14c8e30087caa64314243678562a63f1b9c8d4531d8f420e043b1531b8c5e1fc232cc6170cb14c664ae916725d94c5e30a841d257d4c563e893138f221fc2988c5b30aca15842908509105e446c2e253078042052a981c69f220e4a8e33e8780a4131cdc2cd4e5f9cbe171269ec16726051c1e495874e8b271c1c2c98570980b10449514aa98a4616224f1c0470a31277e05680ca8007000c55485a90b4a30dc61c91310c72482469e494182da25024a3c0e30d951e3e04e86250dd24b42001c0030b6230dc4a38c3d0da616bc61c856b0a462aa430985d30476278c4ef878f261630ec32686170cba207c93d8c051a7b073c5964c058e563014075871f0e56301444bc4cf03960724302864910291e3e369856b0a46184c0bb81750a82236446d92b5226623bc472892d1286161c2bc87530f6e1cac39287210a1a1e3c44b8352928f000c2d78c390ad616c461b85231552184c2e98621039e2cb469e808501220424983930b1876193432e8817187e1f443938947261f2e5c2c353078006) (ReplayFast.packedGroup 6 0x174428e5545898a4cb29aac6df26a952ae05b870b29554f2e30a93cb1809550e02686a7235155065f3876b17c954fe3938d1281ff003c00880feaa7b125459b553b9a361cb4689552d854e0aa4008952c9d1f02c4747553983ce079422b55378e221a3248bc1db122d54d61be84d8aa6707941568685005554c600a80caaa5f1a8c10549dd80962772a96c673041554ae05882a6aa531a8ca93c04b041554963608232aa47095416081ecaa4320ec442551f8d4609d4a8ec0450415541e1379506aa3721c441f8076aa3301eca71c83f10e11c5e33d8716845b0a6c14c822d29c608daa8bc6c105f9545619d86c70e71544e25884f4aa23073c4bd422d8cfe08b4015550f8d8208daa86c06500c20cfaa85cb790a162dd2a6dd4db16f9542624c8cc6aa0f1b04a82c065046d540e95a9298aa031b1c11954ff827a34f2a7ec069046153ee246849f18c953e60328234a9ef019411854f58d8208d25d8c7290e4e2ec2a79c05900f553c602c8076a9df53bc591849b17a553be250849d162953b61b284f4a9d70dfc1fb46fb8df61bf448587eaa9d30d5c27a54e78f7e1e028eed1dd29a55396246848709022d6aa71c01f0d19538624c8be8a9bf127c2498b68a9bb06ec06a54cd80b65332a6dc49119ed53663638234a9af016c10d54d58df20a42a69c05d061a5332a68c0650055533e0bd8076a99b1ae410c54cb8df24f12a64c46517a9531e05494c585da4f169e28352a9871b1c8ad54c1806e07baa5fc06901fd52f636a8349081e4052a5dc6290f9552e61d683b11f3152de6068629154138ae715825904ae39d2a5ac49709422caa715cf9d04c638aaa59c25504b6393aa58c6250c520282a57c18127f152b605b832905554f169e28290a9570cc41554f59896e3d62a54c81d0cc2044c27f54a78e5a1fd2a52c35f09e9528e302880d101e1b1c19a83ef04714b3e3429459259e1ce2a50c1c309f9527e37f87129d57018c0c08eaaa93b155435080470a39526e34e86a50f85526609280b500554e6e3ea939aa92f01a4315549582d612cc0e554938e4e47443ca9344a92318740478145030d523e15482af01620b92372c6e50f9147063aa91c0a91b011c35085550a35522e38286a9059e1c5a8ddc2cd2375522618c82aaa90f51ac7c38f53049638baa35d46b047e095c71f546b9cc209047dc513b8a621baa7f8c6d3177d38d671a8255049209847104e359fe2096c1218e349fe351ac7124fdb9fb63fc47ca82b320493f6e7ed82b5057e3d8a7edcf7105723f6a7f1c70b27553d6e0f686d522753aae02180a09d2f3a5c7ad8fe3058a3aaa7adc2b905763aea74bcf5b1ef60af474b548587aa049c1c9548383761bd2a40cec91f2e0aec7f9547fa8fe0af41628f64a8ff3acc15c8e9ea8fb0044010814ca8eb003c00d814c8e631e8c11982370e6251d250aca15142e4922801d00305723e8aa3dc24304923db2a3cc21303d951de0d2864aa8eb007400f924893bb1aa410549d793ba275aa39c32b04652ee665186d5177127764ec836d13b9229e3b788a6a8e3012c10348a7a4ea04ec48188a7078551be18c946d8e160aa2a35c24f1e9151a61388206a8372d5ca0d8b64a8cf00840a84f199e32519c7be83b51e01519e1d983b11e393c668258f19077a3de2a32c04902a1518e06281b6919f1b1c46754618c9a185c32e530b8fde4f64985545f8eda2bb2a2ec05100554bc63c892f0a8b7013c02985d4a8b319fc342873ca8af19e400a868b02961e0c90354558d761baca29c6730e7918ae11c87a30d8e20522c3c62b0b0d28260f381e5089e2822a28c62f0b0d513e0e586470c06167aa25c7d10c2e19348a485a10ad64cc44ae88e522ce512c2bc544d92c223d48e8544ba6921f929cac56b0e4e15f49ca87f0a887185c32694410eba43d4a2154498eba511e3528782a88b185c326943fa40650fc90354438f061aac2ea5441a40e480c093943f80a2052aa1ec63b0c7a1152a1dc29705b950e63e887b324961fc2a1bc60302d21664a1ac56f005550ce24e930ea863012402685d4a85f24243db530f8e5a148c2b5930f0ff14b16a0e92c49e1739140ba8f0aa85b088419d52c5a58a159ea0e81cb039205a42b3542ba492204aa14c0e101ce00aaa13c091010a00aaa12c7d30fcd4936407924d1021508e0cf81c8a84317e43018562a83f14b40748598a83b066c0b281c687c30e8c1f0541b86da2dc297bc19b25ed22ae0cb84610fa622aaa0cc4ad0391505e0b29228a82b1ecc955c3f50fd90f0693a813b078122e695588b9255d504e0cd864aa82315ac2c5540f82763cb2a06c297089d30b60b48c2ca3a316a42b5852323a1155e2d48556a817073c5c64f5981d60722473c5a911cd22ae1b6849111563d62a04c15b0a46126c93151fd903647f2a03cd29280b1cac64b5215896e03ac0e551fda3fa19742fb85f92429235e46b87b6a807187c2d88564a3fb18f431d84bb23fa12ec40747b58f261ed287cc61f21f150063698cbaa7ff1f4c3f453af81fa07227acc15b1eb14cfe2b8864aa4c7034c9d781bca2071c9c99f4f598922440a485c90b12a93ad62b5927a9d5f1e4c9e748a58fb220521e0c8a507813aa62fc865c9d371db49314e959d2a3abc74d8fd7058a3aa2757c2b305820afc7574e9b85720aec75a4e959d363db474a82bd1eb1))) (q (ReplayFast.packedGroup 6 0x58ae23987ecac531ab41065627ac22257261dcc3b067958963528780ac4703bc2cd5621852e0cf236cc6d90a164beab0fc0fb0055444e2579112ac3b1e14791561bac32118c143961aac331f4cb0c4fff895e13e27f5cfeb1ffd586e45d843ea5e31264978561988c61fa2b0bc4af265958563c893acac271a9c9f55611a2ce1dac3f2560f8d5a1e0ab06d49f114a1c4a58dc7db16361152b05c1e1079958263678564ac0f12c4a5256058d9e1582b01c287087d580689e8186abff0fd43d855fd869611f439584f10ea257ee49788c8ab4f121423f8ccea9cb5394ad38b72abf311a43b687e6abef13c493087ecabeb1cacaf989330e9d57ce3959410abe3187c9685297a52e1edaaf7c351069e07b2af6d36d0fd1023630f85ab0a4e15742b28047011957ae3b687ecabd312f496f55e78c2a108c3db50598ad6148cae350079ee64fcc7ee4ffb8f261e4466c4fe58eda1dac6594437886e3fec82c8439211910de21b8ff3086a3f9221bc43b086e414a7f5cfeb0f5a401aaf2c5050b76181aaf1c0c7019200aa96ac61d027e4b5297dc60d25f51c5e17e869d0e2d55b618f831b102904b61c1812ca0eb17cc2ff8186825b057409649598bee256280fc16100e140460f381e307f1138627084eb09ca13bc80f44e189c24044276905e89c3139c270900e9e4b422479285c320e955a604d956d2ad1569e23f95a6abc315942af95df8d4246a26b0cd610c0d57764ae925308794b762d98906a4e71c9c93987510bc24b7449455dba82257664998750a4e71e449394e5f9cbe14f2040c14726c101fe03f8001010114362d4850d0af11ec63d885e30f71575e2d486d31ced57563c8876d08d22482ae9c791172f1c9c3fb8b9728214bee97d87b8a6f3065c9bc55d182c64d6a975c4cb0f4a058c97555cf87aa0f343ae8392932b264c4ca802aab9b05840458186ab971c9c5b655c989021174ade4ea98392072c31e8ea8ab8b16a4ae255c78f221f54393933cab8b142c30a923b0da624f44a1911b22664a7c0ba8542ab871b4cae0c5a90ad656fe291927aab7b1e443b58920ab77187c2d5865aab73072c0e485f90c7a196aadbc16b0992072aadad2cb0b8956ce2d795b10bea196aad8c0ef0e6e1672ad7c5a50e9d56b62d7865b0bea17e42cc8647038956ae34081e303ca1a1c39c833cab531b543698a98ab4f11ec2408b66aa8f0d740738085022953ee284956e942b1e9450a5125a24a41e2a1cc79128714f9e30593e69c3b185470e4e778c1639daa6fc48729bd52e625094fa8e631e9439854b384b252ca8e0c39d238148c63ca9230a7f705940e243b5876a52e29f9c2b327f54fc69f987ef27e14a262609288980b185460247578b6a1d5a355c6ab2a8d56963e891b8a95f1aec17e54738d8e51caa51c06d2945522603194aea8d31c2ca4451bb816246ea9ddc04528d14e0640e93baa68f18849c0533982d64d1a492c60f267107ce0ec81f28ebf079449247418ebe1d02ad1c15f2451552630b9548a7ef0f2c9fb559d8faa1204ace55a182c63082acfc72728a21fd2acec7910fe550d62ce859b0a5a50d2acdc92f0ea549763b5925d0b89164e32580b90b252e4e3d28b928a8f019c2a3852e927315ac49c493f8ad624faaccc3d5079a1d743c05597833e0712acac15f031a453427d558b8b76141431487990c0d55ce22e93fe9f4b3e94ab983af07723e22ab9d06721660ecc7cb4fa5a1063e941d590b2aadb19fc33b86eca72b0264377515f8ee6457c2e452c1a5822572967c5a5272943968b388269cfb4b3cac58e7d103655ecac9867f0d0a1ce433b86eb0a065654ab6956f14d629745388a630da64392ab7c6170c9a480aab6c67f0d0a1ce433b86eb0a061a243c087830c2e19342ea81472ae655bcab690e58e4e4392acac6890cee17043c09594aaf7141c34285050cfe16bcabd8598ab2b19dc33f86eb0a061a1439c95950a16432c86786d314ea1c9c532559594be298452d876b0e4e43b2ac9c5030a0a19fc33b861f0b6215742af809d0dd939f6344867f0cee518487c87810dd6564c73e8a5d14be1dac8784e7d8a1639f453555938a06434a967d58b103a18848a886610cba18ec967871f26ba43e42d785032b26554486955938e4e1f4453188e714b556460628edca59f2074310865d0c761984ac685af0d0a19fc9678738ab1f43e4377836709fd563640e90ef2b171a1433b8712ab131e6440c94baab0f12e427e5039a0ee40e41228fccab0b140c34486770c3a175490181470f05560e3f0864aa59f19fc3cc8819259d5606314928eaaff0604303557d813e55a2abdc0ef0e76165aabccf191e460e6478355778e76167aabac27104154b3e967880caae7073c4bec9870da625f2ab8c72b0e4e2812ab7c1cf131555b60e7897eaad738bc1258f86aad3140c28295678c4e158aa10d421223955961b284fea90307a4a3fd47f2901111e223864aaac7523c16e55618b761414aacc7a52ab1557e2d1939ea51709cc945555d84e654a2aadc6290b7614143ce955982c6181aaabc16b07f555560fc83610505554e2858a50aaa329842858a70923f02c448f554f83f20f3a46ec5a7253223743a9554d81c615bc2cc554ba93e1c4c380880c8aaf184c09a8556936726cc2e44e359c6a51acaa58f8704ba38baaa5d46b1ee1552632685d4aa8f) (q (ReplayFast.packedGroup 6 0x16cc0c986530fa65a54248937913664b0c42f882f037a15b42b5813102721b4402f800ca727058c5874905a72624ec28489050a42157abc3c3412f0b01a411b526782b6126c93357838fa6119490b893caf035df464e577f95965df623a95eaaef71a9c3529202ae4f169c29180d30e565c9a941c17f25064a62bbcc04902995dde8a485a10ad6148cb75927b1caa1c7c39585092ade1d9497687e5198e31c43e796d6aeeb1f443c892c2aee707e41b182e4aee31854208879311ad5dbe0fc943aaedb1254642576babc60b6abb4c4a118f95d9e0ad81bcaecb257cbb1c9090f5d476621791d92cd15d8636987b08f17148c3c553b7a76e2572bafc36709e95d7640f90f8aeb7018401552c78c9a4b1a9dfc60d277d5d663b59718acfb1844b3e57578b62026cb9e57558c1a1dac3d9975387ea47c29b1c61126c55d4614b82daae9f0c1c14a574d806607d2096c1a102595d2e04c8363031a0a0c13c81612779025604a974982860612883c6bf220d5d1e04c811cae8b1dac8f85743898a5c52ba0c48918c55cfe0a1973dabc25cee301818cae7357ec3a95737898a50320fbc69b03ed5cd625e940cad67142cb599364ad9f15e4b6787e4abdb215c42d88e912ae57b29b2c5a326c95cce36a8a94ae6347d4b6b572f843e1e9426583faae5b207c93e572b8c46196ab94c0ad023d5c9e3a889330b195c96362852f22120632150c2a108b15c8e3d2816326fa163c30345958baa1654903572191ca459cb8e971fad9e1fb2b8ec7e90c5e15e2b8dc06b0c0d23de369861112121ee42f5923a919723dc46557198b5223fab8bc09b06b2578c08f5715852e50f2b89c40b082e108c563571188365bda5e7c42108162f3ab87c47f090a326aacdc6d32b35542624f9508ae1b2f8c20d8cb0ae1732bc20d8be0ae031b543698be0ad675accb8057098a165c02b83ccd1081e2f82b82c12f2cc923fe28586d311fd5c0e23495eaae0318342e2534f8fb613149be845506324d3a58dcb1b0c955bfe3d284c126f95bf6353851691ff184447f5261a4c213c2b7dc79328295be629385ad2bc15b8e23687e8a72718349c952e5a2e65b8c28d48ff8b8a23fc88d9133127a4b92b7bc6d50f612c6e3ed8b1b08aa5bd63878570ade70df4aa756f18a463952adad5b50fd95bbe4958752addb5b3c2bf56eb8a4615ac2d4894b12aa254c47788eb11c224bc2c4857d25321d4c06680c100e60d1408a4c058da6301262ec76d0ed63172b74c61722b95b9e30f85270b56157ab72c0c10b015b8e35382dc99871db466156e1883a104464e56dfabc201342af56dd843e57a2b6dc617286259d29d4c5ab0a4e187c9d495f0adb31b4c65747b992124ad43dc93490a795b5e3d284cb10295b5610f8278ada7179c48356d1927a23942bc541f8b5e507ab67c5090eca55bab66c5af22915b2ea0a87ed0bd2254448487b92d9615ac9bc86d319dd5b2e3698d08ad9304dc8af56c7822204141a056c5903e5182b61c7d10fa633da3d9c79308161ecab60c69d0dd55afe2b592dcad7b245c02d8666ad770f543529598aa8f1dac3f3553588ae54d422a517781ce08841ae954722ee0cfab0dc7d32c3520b6416887cad731b4c2d48750ad6f169406995f2ad6b1b54a17532b8b4a034c0de932b2be550be3a5927b125a17aca1756b391ea23fa94ac7b1252a1d2a31ac8f50c695ac62b588ef11825abe2f392e2ad5b19e43458782ad57047c2c88114ad53012cb1453878ce24e1ab53d06b076e3e325d2d38317495a9633b86890f055a8e7d0907b047e3f42b2cc6712cb15a867d0964120f55a7e33f86890f525792ac1c6890d0a141cac1569d8cee19fc3754cc38ed6330aabbc67f0a0a1a142839576ad37058411c56998cf21a040f181e10dd609ea9a1c60d26855a5e1389646ad2b1f4cb085693864e09eab48c2cb0e315a3e1fd83f30f420e42b46c705055d575e0bb817b2bad5a2e2858aea921b17c448656898ce619ec3765687809e0832b42c5590de55a0e04e8280906b0cb441a5631809e58c2a42d485079d5a0633986750fc159fe0938390acfb16a494b567ba2e655bab3cc7590f0619c43d45677846208cc036851eaceb185c8ae93012a9159ce2a8913d0a354c860429320ace307840f282daacdf039c110833e9e43387c790566d850609e43609106acaf595c2128411179d3ffe40d8ffeab371b545f653d1ab36254a977c1f927a13fc636a8ff08a9f153c977566b824e114ab34c60d1739599e09383f6accb1f4c54756638d3a596417e566188223292b2fc6a9041959763828712acb71a7437596598cf61c4aa89c3572a25595e54d840f15bd59562fb85f907ed594e33986830f05511e8d39446ac6b1f44b1a56519616142c58042eb903612d4175564f85b21c62b26c7930f222f4ab25c6730d061e02b24c7d30fa22f7ab23c6ad05a6549ab22d07b1f12096c7314e1f82ee05ec70f564382ee3ca2b20c251207558fe16a8718ac7b0fcc1fd8167072158ee11483faac73405c83d874521010fae8d3962487d30fac1f48606a72f1bcc87453798fa64de49cb5637a03a421c3a2907eac6b4b0421742d785ae1c62982c75d2c1d469e33a91a69deb3bd40dd90be9e434c14790563388e61844a0a53798ca64de2b13d627249d58c6354820e81ef038c07b562f81de046ab16c29d08a9) (ReplayFast.packedGroup 6 0x1a8cb86c04f041d088e1118280ae171a943c457078fba1f7c9aa91210f361f22b82c7e5075e1fa2b7bc7d10fd15bc62df85bd071d567e3fb85eb2b3d5bae3e887f4924f103449356e1975a034c5f1532186ba4c82b68cca509423152b65d6e11596101456c45418b5a1502b4ac6c30f51450e3679142a5d3142c974567d892a331ab13c4a1085d4e9e2dd93a6ac3f1084b7b53a5a74a0f32b05c6d30e95575e33b86890f0d57360f3960aa03f088480f52398a1248e207ac0f52c3d48de3b587ae9f9b1a3489092369f3f1e9425a88129cf339e47cf82411f9957161ae942902294e469c885c886870d0c58755a7a6e621d4039812f27cd50ee3b79718a46717fc0b09232a7d70d64a1d536f88e2518a9a2c727268a4b8a228c45103794db60c2818d0c0657849afc0510abd4d4e1ac8002a54b1b54952520782ba04f40c3462dabae571230cc5a923a21c9c2b5852311e64cf431685f08bb7481c2ed861922e54d3e1a68752a6234c4454b841b15954c4620e842517794c06af18114a597188cae846ab80a21aaa961c4852e814ac62fb9352a2bb058c26a51358baa4c0490350df8f224ac276ac04f040d30ee20b842108462a425cec0e101660452096c13d025902e605c8114948b0d64ba84a4183ce078c1fe49b186b204524bac48d2b4d24161be973491db091ca66456d86c604722a0c5272b610e060f381e5089d04e689a923a80bf06c43f6400d827207441c0854111da1dac02f97190019017e3b586230b62026c02f81850c1a04bc5ce8e3d12a25cfcbc0405f813616c430685b30c46194c0ad8793262225d43678904801b23b4306876b0a820e0431181d10ada33445208a47148a290c9b7800d19de017c04c809526c20634097813d0c0a05845ce88231c7a25443f68477269e000c0fc974a80bf33443c9970700bd23b62a083810272074466a87931362342c30888ed1fca457465948ed8b521b4c0c98a4f14a2188c61d8be5013202549b0818d025e04f4301816100563b542d78d110ad6148c93d872b19020d7407081150182031c2be800311da11dc42d94629dab16a4aa68d110ad6148c93d872b19020d74070811c987716a4369879302b6103c9b1967d1276250cbc18345069a0d2445491d3125e33cc0018c81249e1d2c14b8d190e3e5cdc262836b187526c60e881390a8233541c087ab0b62026c4d887851fca32cc23a84052bd6254448487b10d9e500c2b095f1250a4fac68886a70b4a437a4d8c381013616c4311813913620254b9e49b1a26218e43d590f9103e0e0404d85b103a204e42a08cd50c462f9436a89b10bc23b5468893752be25b9c39986a10dd93b5604d8a4f14a216942b5927b0e56320476a8143027a5784294971700061c6423b90a09dab026c0c395cd250a05742af85652bc25c5cb31804d0006031476a49b1881e1b5431c8793254a24ecbc188a919e6499c64092812e86344400185a5069a4a5a2a0c9b12eb226c430885310702188cae8813903a21eac5f2959b0b524b0c2a0881f1a3219842e985af1a214b0e7f28cb308ea25e64bc97108a8316a45278a510c4649bc9b9887519e601cc0478083027a11943e9802b0fd22554b7588e11a2215042d785212a9926c61c086232ba207443d592cb1362207c87c86611a1e2f842d087910daa4b0a4d8c6232ba2058c587876b17c24d7c657927513625c429afd26f10ea5c1467752cb8702058c09c81d1161e342a4bcc93d22ce57aa4bac09b0f5e1b3c5878603280515b6687856d19a11b4620d92be8a7f148c2d1853e870304e40e781d10f56194c4bc897515ea1dac306971915e243e430f91310b62207c31b86390c7618f4368838115b2056c3c9800d15ca4b2c57985a525861b3c36a9311013a2a5a961c60d0ed61ebc961893d11ca446c8b3936d173a06d43f652cb8b62187c0dc8527222a165c0748805100225340b7812908a51b46565977f259649d21c0c7ab027207440e78af50ed65c6457890f9103e1e94898863d0c7616cc4bb897b07022bcc2b5937915ca13041be937d08b2154c1f943818f4a44c431c86370b62187c87c87ab0a4e251c4a685970e66250440280932be2157c350804d0dda305408f838104da0fca2b6c7d12c4d04e68a485af0b6216843d596c50c2e073c0e886530ada04e436885dd0bc2184468481930ad64de467796952d9632bc23a95eb2e42252c4aa893d11e2230447597112d6e16249b68be118fa0334060935ead9745242d885af1a1215ac2d08081028e2f84b8395490daa1ec428496d0ad2b2e8cae887a509822f84b85937d0daa1c7c94a46d183a2073c3d596c5027245242d085b10b5e15b43688b2d26de1b4cb4a87930f5e4b0c49e862f11ca5c840d9857cad2b1b4cbc096eb19a54dbe6688caf0f26457623a840528292cb68a485b1105f193430b8147165a59d2368d1490b5e16c430b85b907ae2e8c0b195d10f4a44ac36884c12e4a4df2368d1490b4216c436886d30b5e5ddc678970d08ca5b2a368ccaf17c211d49b79721127904e68a485a10b6216bc2b68af115e604e430886d30ad6148cb75850924f65dfc97687ed2ade55243958ae508ee0f2455d9737000515b630b87650eda4574ab785090272051c6578131196104e65788af302631844369856b2de1017e306876b282a06c49e7400d8f26056c3b597190c1a))))) (q (q (q (ReplayFast.packedGroup 6 0xedc1d2905686f31d541bc53af8d2a07d2986c23f03e9001e43f888b0432001c1484bef896e4eba31ac635153a2fbc0ea8be697df18d454e81cf164227545fa930d0c6a2a740e78b2113aa2fd4a3090f917f2155c5f75649893a524aacfc49f2925272e8e9939a8b17474c47787270b1606ecacf46358c6a272c59086230cb6168493e91310b5e2fbc5fa81d10bd22f9c40d8bfc8c6b19345fc863517fa59243e897c48c6b19345fc85b30c7a18ec3118635164207445f397b71036204487c86610e3e2fbc2d7850b17ea5f0e291893e8c6b057c0e289d501d649ac0668bf5176a2f74327856b27f606543e98634ac932ff43e8864d17f216cc31e88e717de43e440f96492f6e5e9c59081ed0e32127c23b908caf6f18f43268bf90b66592459081930ca618e423c97c317ba12a42578bd117fa056c3e887950fe625744b192dd10c615ac0de8bf5019a4454bdb57c38c7a19345fc85b32c922c840c986230fa61194be197c597a2058c58797b6af8711e4590815b2f86206c25c8661176a16bc9958bf4af872c845fe924f2f8325748b393feac932754ad191fd113e4ab47ac8bf517ba2ff4b248bd108f22ed4327856b0e5a06543ca890712ba1fe24e6c34b2be9272e311865b139a272cbde57bf89021fd2bdec15f031a5654bddc10903360712986c5a526195ee62b585a327715ece24997b2af6f239c5f757b592ba1fcabd9c7d308ca48949ab57b18cfa0e42986c81b17fa17a45f788df17f25ec40e78b208bd315ac39387d10ca2148c8e8933d11e217a498657b18ad6206c5fe87d10ca216cc2ab8bef226218f444f8f5917a22ed43ca9231259e25740d3890693ab16bc4ea57af82c203940e24b978b4a2e5abd6c3c921e91eee34f87bb0f05574e2d295d2af572f145e3920517855ea609281a4a9d312aca7457a781360d94bd385b1023d5e9e04d911d02c20574bd395932bc5503e3b9940eaf4f237c04d83650cf21a0400a97a52352026c3769420af4b07840f1827892f311d44bc51a5a34a0834351856292f31db44bc57a38daa4a52bd0c0b7055d5e7e141827b2f3b019411c579b8f221e4c6525499a932071abccc629293306340c4806100865262bcac0452f171a8c1065783816e0a9abbfc5bf0b720542b43c689002e0e440a8895907ed580630e81452c0157c63ae838ca553057c9544197832e056c24881bca92f0f2cb43534580b2489e017807a906b489c172883505b5489e027965f041a0b8433980b7065a0aba82cd22720b12c6e263819f0fb62c6a315c62b292e05a40e6523d8c3a48f2386c70d05590e5e1cb8f7d20ae0eac8254397872e3e641cc906a872f0e5c1cf8f8c8b1723bc8e9858aa637206ca30431184260c42933c05d05e60862925cf6b1f0e09247a55227a44e0afc1608ec8a44f3ae41629026a0b33dcc74f82c31f2d3c0e28f88b298171374b8990fa98131e541f24c078e1a0aa2601c125029530062dc85bd0f112ffe0af80a312592c9604f95f095431e4c20792668b1b1e9440a458b8b1a162c2f5931a93ab03b4ad686390c7a166430181c4925b057c0e547b98fb62032146c0a9051918b633e82388c333c7c79183b91e05055e3dc8c0f02ae193460589d5240a000c09a977f1541055e3dc8c0f0f2244c4603892d1542055c60485af229218b460541578c2216a43c8865120b2148c30c8c03268a05540ab8479220a2c92496d131180e188c2e997830cb51ee65ff8c0b2292518430b864d0b4216bc2d8881b1812301c001978b0a4615ac30886d31542395421185090f7255bc49689510eca1d4c27687ec97ff1dacb8c8c0721f2206c001978b03aa2a824eac76b0c1a0744ae48b251806386c9258c0093a7303c31089d313aa07440ea8b251542489c5ff9269a4d25e4e0cd9594a96f188440b865ca44f1374bc98b2508d21f44a5b8e1b244e3002a5bc4dd2f262c940af97952baa1fbc234979709a605c4a5b84690e32419c20995d103d95e5e38c908caf2b11e4240910518055e4e0e880029243178c490470f8e1e0aaabc8c3f32f1f0fdc3d3978ea74b4e941e8578f831a13d4032826b04695e3640d84f8a4971ecc92595a4af17000c0e88b252f1a302c3b5978b127a459c8f887e518061f449358c0eaf1b5e34600978f0eca1db45ff81472dd15e3e3c980030816074459287ab28c2193440f926b18061174a0a86112262301abc6c71900062e8c5ff841708d2419abc5c76b0c1a1eccb8c961f1802301c9e181ec8fd7188440b865d0cc218ec38c87eb00065e2623790b48fd7205c9ae871f0b4247f444d8b251806194c0c987d308ca073c55095810eca1fac4a596b12f0716bc604577f8fa25dfc6069781903a454487c8c0b11ce301abbfd7812efe302abc0c6230ed6481409795a118025e044408b24af03127cb1a577fa29216bca258c0882db05b41fb577782c61e748085751a4265cc2af9c6e30dba484aa72c72719ed4fee2d295f292eb25d4a7253598f424d629efc60b27bd46260cd93fa91a30f9c193844311a24624157422d83c608b22e9c5a50ba5515e0139456a61f168c98754338f2a50caa1bc165286d17b630585eca71719449c551638b46458a8cbc381232d58f610f963cae830f1cb9fc75d0f114c8e2fa9322ae7b13149be57358d5a1e22b92c2e12cbe0b6a239c4730fd15c863b9962aae2f) (ReplayFast.packedGroup 6 0x2ab42d28c3e98a3314446f8aaf21f244c48e68aa5102e2ac4c34c40b2df718343b596faa79b31240ea8002a41f0124907814c98a3074453c4c49b0d261bc8fe987318922acc3c887d111be27545578aad240a06bc9674c498e3247f430a91310b62237c4ea863d113e3d640ab873f1892314461581350f2610449e64c49b0da1ca462485a521b961cec3791fd30e6314cc3ac5b1306561cec3990f913aa207462558738e3247f42c185a50e4e44c42d8863d21ba3d6439f587192161fa2c37d86f14f243e489888df103a206c5578ab1156648143b5879102764f04b1a8aa3154e127c0a98aa4b0df073cc3790f910362cdac37d0f911be20745998b3530db04d490258699556073c59791fd13aa311c6209869103a3114998895d22362e6cc35d44b188561a60e78b2f13aa31048fe8c4728c2310c09a98690cba18f47ac87190e7e1c9c87758698bf218849148c452cca30ba987c795093a4c3ac33d85713c60612c32c5af1f31563ea2d93f4ab132cd43698b2e9e0746c47814e5f8c16142c2d185231cbd52eeac4927d0c7621e43cc94bb2b1d618e18b9782af5b1d74bd6586182c20632c2fc4b129f15f3625884fc924f056449342a385461162945d28b079d0f063b784050781517604d8b0f2f9a06140ae945cad070d9cb41585d9f7209547d557c58c1617229cec7992f8a4e74407528f8f324a3ac2dc63b296d458e2859162b0b30cd4a80585780a21462c2ac23329fa08c433f800f0acd06960128029034a4e9ac29c075026a39dac28c47b23dd613e234845d18250de61ce8378b09b0bfc02e914701aa212c43e584b863e5362410c1dd01520164410584992221b6a8e7c03d239d611e02d86b7049e086a8bac3db22e91dd62e08774aaeb0114aba5793af260712c22c09922191d9e3a284f08eaf03c488543718f261d9c1b88756b087455c2ec48d586aa0b6a287c69b0a1e23540f95837b06e4f7ac20d3390c924cd2adbc0eb2b6d479e3b5879123cd60fe6d18da107b635e2c1ec623110160ee26187ccb07304d494f4825904a211406a583791f25f764779364a65b205c3cc932caddb03ac9629431227a04528ffd241098e1f6c30297dd039123a68ff87e890af215c42d88e912ae1fa43f6862f2dd960d60cf864ab067188440e8660b0631e6440b932ea5a72074969582f8c5249a2910d221036d4466308876b223160b631495949f97125c4ae92531f9560ae34f98298d7e1bbabddc15f229a5eec27d58278e6e2042947c4b90c524a3aaa2c8172a891f0e35087c2b04b18042af58238b221cfac10d821092a125c5915821962e12845ef581f82be5262a4bc6ad292d22663cc8898b03b079c0f183f2b037067c3ed84c708a919ae335821a923708bc8b591470cd2246a86ac5a90b4a321a7a8d0d51ea2093c73c50d583d2096c73c4e8b9d1643ac29c90d4b03318843305817899e03f440a86450c92167c30181cca2eb0e748ba58158ede4d0ac09c79d0c5248043e3869f2e7d604604f911cb01f057409e91eab01b3a5416d8002b017257488d93deafdb0df425492df2fda113a242c48508fe3332bc0d8012f0160260f381e508b123fe5b18b5f0ed623fac03c15f03894bf63e984170f2657e474d894b0bca4bf2c02c7731749232e46584f0b0072d5cc00c76d0ee62e32961d2c330022d6c23e8b3ab00311ec2418b3caf031dac5aa574d8f4a181ab53c16112b54b0e23f92c28e37592c38d52339fca345c3b98cb4a37f152c033852e981f1a64ba64c0d83c6079419f49d38ed61db45aa47eb98e22cfc2488c648d7b057491944bf897e46fa0abc6bd02ae303235ec7eb181e274c3e89781000515160668bfe8a3b1af435f85450a3a186c37951df8dde1bb43ce91dea1fb42c487e90a0a7e73e5c9fe93f31fad525607694949cf7057c0c69595020e39ea7bcd0b70f5a42ba30cc25704963d322ebc6190bae5a9a1d4d06b07523c7a1dcc3b91ef10e8e1d18396afff5ffc1ce83b31ef55ffe7c083a7209158b61398208ab0300ac411962ca97752ec34f9580affb18a43cc815f102e49f431b863b0c7a181c9ae806b038945d6216917506f15fee0af9596aff323bc8e997f7a5c617ac3f857f58f3a0fdabf9c16307ed5fc623b87e8afdf06cc3f457ed879e458427a52a38ce24a8abf5c4a906fa113c96f831309e95fa622f92d700860542bf3c0c508ee3b22bf2c4112475498e2919262afc718a40b1879d27022074ad0927d1f3252ec96b8d3b0c6e152434f86bf07f209bc377528f9032204c947880f0f961cd434f9212afc30bacb01c63b24f957761b695dd255d3f2e0ca96029be737ccb3b8fcaafbf1f4cb01c4632c0510f63e98465032a10f2994c7d126515f762c98814a933188ca4c892ca37b1e748de57db890e5f669ab97d7af962572beac06f04695f4e4ae97d1a2ce55cabe7c7d327074e0c3f34ba58fa60db42308ba4af9b0584045911caf97459cb7b57c98c9a44f4b3a57c7855612ac15657c58f32204abdbc3290d82456aa9bc5bb0b7a18fc3209536a3bb57cc40a4f998c4619827bec67b0ddd3c6e36082e985d208dc03686069e0312aca0643b7a3ba07d2051c0a309b10e86167951e873f0e841db8f1b07720e7c78e43a19e020e847cc83a91ef50e861d083bb1ef93c067808f0507463c1a78dc3b71e360e9c79643b7877a)) (q (ReplayFast.packedGroup 6 0x283c531860d0b6627ec53381bf149a386c51a959d12ba446c42a87d50ca2116c0ca890710ea04bc94f8575036d283e4fd8a670c46057caf28f8d143e1e7453281bf149a386c51a959d12be19345d19149141e168420b88f72b26296a7c6c9fb14ce06fc52684870c46057caf2878d02e63c664ae916718cf11bcb7b49fb8c4606fc52685bb0a0a556450f899f02be4904ac595e5146a29941c8878d0816298c4f5d3bf0ed65d4a4cfc1bf149a07444cf48a78efa229a1d2c61d0ba90e6e0cf93a6837f0e6c4bf81bf074a287c70d81cf133d0e961cd897f074a06fc0e79149133e12b4a1189c5821613d21d2c39b12fe27ac53284110f26497c531439bb0ea06fa1c8c64d2b0906fe4f58a65146a0e4450781bf133e073c4bf839b025e051c1d2439b873627ac1c88a0f00521a241c985032a924e920dfc9eb14ca0e445078a35037e25fc0af89b518ce298a0dfca3508ca27ac532839b143e1e4c2dd841124be298c8fe864d0c2e299cac1969f092606fc82f48a78c3a5fba1cdc391141e28d44f58a65073656845d1812f074b5994531439b92fe28d41cd8a63263227acb328a64873728d44f58a650a061a14344864d2a9255bc69d876528c2206c9768a670fc2252c4a88791034a474c48484b3275a38741f989fb043e27121c8c9eb0d1219dc1ca839114c61e0c281956e872300a43448395072228d44f58a650b821dbcaeb839b143e10141b6904a873717040148689072a0e4451a801708c205444f583950b82575c532876f073607a44f58a65114e1074ad0897e87373c64abc839b074a3e32ba0c6212bc93f2613a979493d7602c40e9741146a0654ab289eb30f2287c7e48479097602acbef8a6724a61e544ae93ac9f93287c342867f0cee007c27e835f06ce1c544fd8239138a123c1098fc8b0f319fc00f879d02d612ccadb83fb09fa0d9c11a5741ae8261d6ad1980b9cfa267aba0c97f103a073c27c84ad133d5a0e3ce93c582d6579298cc503025e04d4aa48a62a593190430352a19a2a1cac64252378836107454f4c0f8766303a843d11d0c4e4b22834c5230a1624fa2b6c09d0ad932263569740990f0b1caba4c6f809e082a634c64f0ad623046174c67acca04bc6104c5b8c161b4c91b4c098a46142c2b5853f254216225d0c41123cd27fe217876b263126d60a38ba08dfb051c72540ab93aa26d425684b3096e12ec23c84dd0e7e30246318c6f18d21f5432887270fea25744af896122ce242447a8c6718da27fc279916724a611940ca97f1087e37948349029120e1bf40558425278930264ea89b5095a12dc25d84791812316c643935712ba459c6448c93984631e2644c81d21f2319c6394c87993261d46464c5b98b604d464385571925321ec05935698b7316c9ab895d22ce321c63b8c671929321e8a491510b4217a46484c5b9932454464b4c0982b210443c9925f181231ec6498c9708ca193c46f8c8d0a461b4c6df977098131e4c208925f0c2a056423c87d126ae4c5c86f895d12be1b3c36a86d322ce22b464497f1181213cc0ab8211190e09ecb4181f918b5321e5d788df1765319e40e95652c32055a4ffd0f913fe31a46028c8693ff1c9c8e88c670822421a4dac4bb096e26d456284ad157212ccbd98ab693ef25748b38c2287cb61e41f249b5936a621c0af84b30976188cb4f987c936b621c0af8b0f095a12cc25b84bb140627b44f789f713fe4abc4af89090c464d8c9ad89b4b10f057c31494a903194afe20292be9913518487c8c88b0fb057c61086231cf6057c311818d011e4d6c61084ad096e61f49348101106a1c640ab820720b1076e0ed86b91061621671482471e99620e456895f26ad3ece1288fb2b103188c0c6587fa2a21e22c3ed7bd1cf64aa29dec279277a0a0ac3dc15f308961e61089682b0ef1c9cbfc48af89261e5445792aeabf757ec3a754518a46169c3939451262561ce47b88f2b0df08fc80a586b8992607a8a5c58f0e7d22be457815906da452abf7c1470bb15b4ebf483872fe95ae626795c781d624b2a5dc5230b460d2c39596b912664b8aa4cc77d2dd14db69c285170d421f12628c81d09f9311e04f910c988b02541b44c438b4a1f44620d6f70e4e5fe44a54aab8fa21e442d2856b26621c9c621933c93cf279c5478aaa985f238c2be4a8f91be2a3a597c90b27fd2a3e31185b101364db24f4c94b27fd279e5558c51188a279c00189e9188e19440e88b2f13aa2a3c6208c2f0b4a15acace87d5032a4de6ae38c43ada62572547c791001a2cbc3e697fb13aa11e40668b97188127a655589e700060744597926b185e308c4a587d3032a11bc38c8de31bbe23042b589d51881279e5558c51188a279c4f48a8f165e47f40af95a3188e30bc611894b23a610bc23c9498984711949ff4a8f955631446228a8f188e206c98d8f99188616cc3b585af18823ffc2b59379185d2a3e54794bb18812a3e55587d118a231142d7914918862a3c3b5812f2c6a568424f8c22a9771f446288c4526622574b08986a98a3279c4f48aab0c463144001881d1f321684bde85af165e31042b593cd188e1f442c588e312965fbc2be53cd903a52ea628c46f15560744597815f2ffa27546238c410b4a5bdc624cc3f12952aae62493cd155531266248003279a11bc6288ab32dee252c8e995a5154a074453c89d502d6) (q (ReplayFast.packedGroup 6 0x28763d595928e5b1c7c2bd8727135d15ee40d911283574d9447888e50ad6193c285983725ba06ac2bd439b94660e6c3968a1d034a265c44d89af037e1a1433f87390e4e563250ec39b034a28cc4cb81bf143a26bc4cf899a946b11bc8bc4a3383a228cc51a8e7d143a296251ace7d037e16940e88a350c9a29440c981bf0c9e1f442b592dd12ba23c452fc72725c617ac9934a3583a21cb40df8a352a22556c8988a1b2b3e291a51ad2d30e5928ce0e881a51cfa28c250ec72d0d0a19fc3cc88170f72551439e4a05898a4cb24fac46914c90e6e396839b034a27d45028a59306228c2502c6770d0a1c4c0d281bf0a0619fc8fe881d147e1ce487c8e85253a55c486749f5834a06fc342867f0fde1ce433b86850e2627d494e8a310e4e28724fac5a50cee1a14389872713ea281450e8a3093eb27d450ec81d21dd281633b86850c421c4cb418a050b624372502ca050bd22872502c49d140a1f44a194a05948e12b4863439b837e0e6c4cfc46f18850e6e39681a5037e0e6c51a899f12e6205c4bf90f91472155c519499f94be1cb21cdc72d034a06fc342867f0cee007c51f899f07ae1ce494e82390b4a1c4c50295710696120c87790dd2bea3f54863865705fe0e6c224900494bf4a7452f4ef981a61cac77c4a7184be09647124a6b8e4e1e543f84a618dae4a6252fc79928b2482a51dd1d32b491cb639681a51476188c52f89a702be386c935969e94bf074473e8a548e5b06fc4c3872d14aa564c2d28a5f0aae29ac98d85e914e927ee0cf9418850f39f44d341a594c211940ca81a5050e27ec0df86850cfe4c6c53a87390e4e379452e4a6193f606942328195037e298453549d18faa4c920d2c1bf050e3e344fd8fdf1fb206948fe931b039e268a0d2c7d3032a3f6421985030d0a1a243f08a712ade19343b281a525da252c4a891d312124c9487f8e1d14562744800c4b32ebd29c63278a709fbf193c1c881951fbe29c65558a709fbf47f48254fd98a06260cab7876525da1f4c4a591d3264a4c6c4c54f8d837e16cc0ca846514b9270e36986d513853d9e7fa8fdf057e3d9a7b0cfef1fb20afc7b04a0d8ed6296a143c9fb2b260a1a4fec3f5277d25f63139558850f27ecb4e8287037e28344fe81d5032a116c4be8ef79bb62972597c1592ee127f61c889fd14d6116c0ca8a618b6629763e9864f0ad62cba4fec5050b76188caac89fd143a5d5452e49fd8a0a16ec31195590b4e1844369845d14c2288c20581d12bfa268cb5c89fc94c3188c00b8029004a007c3e9845d0ed6296c3c6879303a257940af8994941b0a1c4fd81bf141a297c53a8a1fa89a287a506c2870d0a19fc39c89fb2d3a06fc281881f0fa6283453086d3219a3a16a309550941b5674393895d21d6446c8b386d328c2490c52e49c183aa262a46bc0eb300d1cb60ea89868a7b103c3b593bf07ea4bb2143c28713f61cb429e899b001a295229ec9c114aa06fcac988d70daa291c50d86110a46169c9b1894322664a6429e807512f60e44aa9472d837e27ec52a8a5926321e443ea8287141a55a40af8623148e5a7c29185a30ad656dc99e872d13e928360df89fb14aa296414389c1002e1a1433f8677003e25ecac986ed0e721b543938a47014201d474248d78d0a19fcadb873d30810a2e3b58a50850f27ec143897b14aa188c965800d1336057c506969e851304d4b32428793f629541438a1b082205643c98f8d0c2a06fc327921d2d3a291c2918dc711ad0a1e7c6823b13f6295421981bf0d0a009433f92610a62169cb4e93192b6e27d4157873d0e56400486c828705160a240018363207a531477b81091d0a05ec83e5319801a266a95ed54927ee55ba930ca47243b27ecac94f8d93f629543699593148d283652a85bb0a0a188caac8a1b0f2628341c887d308ca29443b5860d14b71f9c8b392bc941b1b3c369957d148d0ee61cb8a0d07725ffa506c397075e5ffa4fdc9fb037e193c52d955b1f1a286c2b587d30a060654232921d14a255bc326877d296e283445c8a58a43b16ccc384f8d8c42296c40e8f9924fa18f47c6955b037e193c2b5921d279a1f4c0ca92dd12ba39f400b8029004a007c4ca92af135d487640e9461209739f44d14f8d82be487252dc62113f606fc52d8f8d103a25fc82589a3306647f4b4185a10fa629c49698a230c7a43e47ac8a5d286627f2825c1bf13f6296c7c6904b002e25fc014814d0d0a19dc389813508ca3ca2825c56b12fe1884327898312d206548fe96830fa6262c4b892dd09261e54bda4f8d92fe29444bd8029002e053409a86850cee1c4c2d285571e7216c45234a5b93f639f4a884a4d8e4e41a24fdc9fb03a229324fdc1d513f6296a532c77322f127ee240847b133e1e6451a89fb12e1296e0ea81bf0c9e29944bf8983032a16cc2b587d314b5299653281be94cf101c95b4a65946a556c5328a2b08ba310a532ca652fa64aba532ca3508ba61ec4e88a63aae6101c1a89260949b06fc0ea89690052005c00f80252ab6265423d864f0fa629344d185b3032a15ac52dc90b2ae5293628195492ade051c3b28195174a264250fc481143d28d60af958a943f1f5439387f4933f28ac0b58a0e92ff140c00b80292a9255bc3be814a837f06fc526899f03aa25fa507c79d2e8127ee31093c4933f267c311815f2bca3e3450f879d14ca) (ReplayFast.packedGroup 6 0x16c0c684eb02f601f421885390f56365c2dc85bf2ef2214a000c23f007600246c9803f1ab60edc6cd80010cd60f5c6c784eb0146362415f889385e6224a051c5ff0c6e17cc32e832309e62014051466b9b1e45e46a4803b10de22d411f85b90b7e13ac33584271ace05c4bbc51798366363a4c6c6ff235919ae275898c801321cc4888871107e08fc2dc85bf0cd6352401b91e7243a34c402d917900ee00246b3521d8b7a16e4a4e8d970d6e482c29886db0f561eb46cc96251b39482e2dc85188aa315444f151e7808e01446988d6700b645e28e7c5310a3119ae2dc866a807716e401d930d007e00dc6c98d490cd7550c6cc403b847e16e48e74001847e08442dc85fd0bfe0fec335800110ee21ac01d91cf8d36364c6cc95431a9253048e4c2b10e3100ee000887b116a21dc43585fd0bfe08441fd866b1b220f7411f85b90b7e4c34016803b1ace1394213800982e20532000c5fd0bfe08441fd866b1b220f7411f85b9001246d443480012566086c6cb8663261a00fc0198d93293a34c2000c23f0b72000402d930d275e34c434d8d97293a364a335c39507325bc46c540099b1e36441ee85fd0bfe08441fd823f0c8619042de85bf075611541c98d8b086a0dd41bb80090cd546c602085bb0b7e02b4bad51859ada05e469c5179848200cc1d881792a364c328aac58529a6444e43e884b01b1444615a8ec8a2033ae47ee82bd204d3a7e74f82c1056e3d9274fce9f05663aca86ed173292e480a86cc42108162c52867c41f17891cee33886730e75175e31c8596876b1a9417143a38bae3c1c1da8f0507663cb21cbc3a32ffe0e5a866c16307f10ee630083f887470e8c1dc4f078bae0ed41d583af1e0d112637c8301299a461414844478892111a4fec26b13f942ae093814c8f87067c88045178a2e4e143e1507d8ed65c224fcd071002e16bc4fc50719fb2005c500c8170b5e60624fcca01002e141428385970cfe19dca4f95930dd644fc4fc47eba5861faa79fc5a91e7d412e01794f093830ce44e0497b856a25ea80fc089203d143e01f850ea07b137400650338c1e60e2802c6172f91303e12b8c0e9133205c44c50018d2e473a3ddc7590f753f7eabb80169fb355ec00b4fd581da56b27dcc2d32ab9277616c89dc9f5f02f4b7a470f817a1c3a7d5c32922b619eca564f8daba25d2a7a4c61325053cfe30692e89e4b18349c84e8589825c8a73ec64f2d61393e2d295f49c7f1694aed4c3b8c1a49725d0c6212951299661d931094671934b6d4a31891a5422511c23900da46c250ec6c104de617ca834a1782be52449624a158fba4d624fec0653095270e26980ab09b50cde19b94c293832014c1149bd9f0e093c7a549af935e26f4888825f04ba38fa4dec9af1c6e3eac1308fb8935f26bc4de8247049239824dec9af1c9e093c80a49af848a09341258e56933f26bc4cf924b048a09347b849af935e617412882591f5d26be7a58f4904be3d4a4cfc23d048661ba4cdc64b0bfe071a4cac1e50022009405b8566912708f41a9889322aa453c879866324cd263e0b5968e931b05dc213452f8a6214ba4bdc2ef0df210e4147497389164ca21cdc3552edd0c9639b9816837f18a49a8401f82a200ac0b088fa802f0e6c00b801f001906960fc8852803f39f400bc017034a0e6c00f898f064a28fc4b981bf30da28e20dfc1a5002e06fc1cd801f131e0c9451f89730c2a140cab7876512f6069400b898f12e6007c1cd8423082210945188a17200226f24bdc72728710c964b991fd03aa28c200bc01f1c360c940df839b003e263c4bd86050f56564c94e9459241655c400b95c3148d005e3d58017005212b44ca814d0f565a74baf89c31e7e06c485543258736263c4c6832509ba1eac40f8503002e1a24014867728c205344cd87811e490c9600f897b0c0a067c342867f0cee131c9be81c90e7a1c4c192899d933a13942779032933b405c273907092f7007c920897a931b108c205897092f7007c4c7839b0f565a7c3048617131a48a4882897b1436294452c8479174126361cd87ab003e5a7c30b8609131e441423c898d144625c4515842323cd263623c84dd131a102c8f3899b83aa260a4c7c01f07361eac0af899b133a188c4c7499d803e49ac4cdc01f02be0e6c3d581a50d0a19dc31195e5133628c44ce8a150722102c23796fb147126760d28a3f0736266c518899f037d23ce479895f28a1266e0af86232bca1eac344867f23fa28fc3d483912b4228e409792048bab480c1e585d4932f41640f64995833e3d6491485f9095a140c34280251322265c4cd89950ba9266e1e494ed27ad265e2818685004a480c4cad43d29da0aaa4c8c503002e00a40a596a50bb1263e70d969e931b270452c44f789ee482a396d32f09ef1814920401f89ee266c1cd87ab003e0e440ea8968803f0e6c27b899b034a265c00b85bb00521414012801f134611bc0ea89690c461cb42058421082e26544c689912ab25b744d7898f091656f2396c4f71336268c1cd81d512d2188c23780170052009400f857b135e5584b7d89948af71dac3c889fd239113de281872d134655bcaa486890cee0e6c3d58783079206944cb81bf09ee26bc3938a1d2b86267227bc6850cfe12bc40d857b089e13dc18c873c8e5b06944cb839b0f5606fc3968a332b262672519c76b2d65)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3eb862902c620a4b3f8188904b423c17782fb13b1202640487fd21250dbe17f83071f8500b61ff905f1dd6412478f848306de052c016804900863af472e80a500b2209251ac15f24fa1ffc0e349d99dda5e847f6445d88ba205c38c978888bb27643b2845d186a2cac51a81d1183e4a745944b2b986a27644f387652b6e117c6c6812f08de209c4aa895324fe24bcbe281d116562cca61ac45d186a4a740e88b3688bb1c6426e843308ba0d14af7987b259613544ce4d8da59657ba22ec45d13cd2cae4f389d90c5219343be958f28c245243df85a11b162cac0f64d8b81320d74141445d88ba1c642d489db0dae07b41ae9026984b142c72a4b2b8dae1d4a4ecc9d91b1607b44f3853108de074459597fd3076571c23c8a67118623148e991672b4a4ffc61a4b2b93b2362c0f689e70b5257bc36b875313b624a459591d3140a569459b49dba7a255ca4eccd8b03da074438c8d8d13b2276c594982f3076275460f984f184a377c6c7c19514b936364f386290f3a56dc22f92d70f9204bc03986d70b5239dca46956f1665362ec3d93471b1607449658b289b17074459b8d89890e3c649ab4d8587fe11746bbc36d209127860a789e097572eac6fb4d73a96a54f461a432d865a5e0a6b3c5fd0bfe0fda5dbcbb7093e2c42416c05d1059356e6ad8dfc9a9335246b74d5b9c0a1eb46e54d499c0a170c6fa45bb83ca16f42dd87050d521a320f8c24903e134c6122825f1b09306613d899f03d92eae2bb8df4968714c480049f3836627ca525c26729f127ce0d78d6c933716f42dc869f29cd26360da8d6891db35bc0da8de0912361646c3486f85de532a429c2ef29a91c8e351923489bf16e48b7400189be00046b9964f1b311aae0e682f5048e4712335c24507b62f2a213c5ff0be606321b9cb0b0e4e2c0a0f8c6b724cd073617a88ec81471aec21340018002363203ec6370be60eda01dc7730eda313a004cc1b0ed63062000c1e9000235dc0f180091b1e07346c484e9057e094403e86c103e221bc43588b511220d4c17383731ab60bec17b8d9b1b22109c16e800303da2874698803b02f6028a213c5bd0b761a7498f43738d82363c6c484e9232a456c1eb826f084e05ec69841f1839a36241288d8f057e00240f783731b3101f66cc81cd1b1209440048d8f057e365c34a81f110d6224427480011aee078c03e8d3109be46c46ad83530e8a0b9c17b8d9b1b3e3644363898c89bf19ac6c743738b7200fc01b8d932a86352203ecd97039a36241288d8f057e07a42dc8073050607b403e82db0a72550c6c941cd801200046bb81e30b7a16ec0e68d9b0d8e27f4698803304ae0dcc26e8d990dfe1a34347869d0d4a07d46cb8d9d10de1eb445a817b08610dce6c784eb000235dc0e68d9b13fa34c436381e30b7a16ec2fd85fd0be6366437f868d0d3a1a943538d971b3a1f246c985630f5a14e468641d98dfe1cf20e6c0011aee07348f68d9702161d0c6ca41cd89be0dcc0ec871f039a363c0008d770c7e17ec6ad859f0e46365c36094f91a62095c35547238bf618fc38f859f1ab6137c1b981d9039a363c12c86ab89d65b8226fc009000235dc11d826b04da34c46cb8033275e21c43a1883f1b2a042c6ad8059299d0dce6cf81d90e3e073400480011aee190c32085fd09e6364440a84550376356c8f68d9704b20d9c0dc85fd0bfe53f4c1083d707ee2edc24c8baa83b317ec31f871f0d56137c0e68723133634c412b8853133634c412b87231b3e1c7c0e680011aee19042fe881509e607646cb9525266a2c443958b1c83b3266c69882570066137c0e68d8f0012076434a93af10d213ac1b9499b89be1c8c6cf871f039a363c0008d770c8217f4a7c94f70d82365c12c8853102a4cd427984eb1631214e5fb872b176d1c8e6cf80011aee09b46cb823b001209ac6988033275e21a434a84df0e3e07346c781d90c86190431f85fd0bfe18dc2f9818d09d605ec1b984f3102a266c54643738d6a1c7c32085bd0b7e17f495088150e4631fc4f98b3f0e4219bc266981b18ca0e4c1b98c708e471c7c2fe8641102a16f42df87230e56292c5bb866f099a606c669839319e20dce1b98d8a89bf1c7c31f85fb0d56137c3948727039a363c2758c7e89bf137c6c885f30c6e13cc32e44df8e3e073432186410bfe11e422a81c709be125c42987271685214e31f85fb0d57167c08585968cd706cc6a444df8e522cf20e6c35f1b1e00046bb831b1b22137c32186410bfe0c740e68d5b0bf618fc18f859f1b3617f4ab681bb16ee1c9c5be43b78222196a1d5c17b20950b063d68634807736246a482c104a213bc00494c110d622441a982e710e220fc43788b5006e00046bb8d3102f600ec21380770d820f5c02b8238814734c46c4825103d20a0c6cc80011aee1b0401980090b72550c34e8d930d3607d44378871116a20fc218807f0f5644ea03ec033001209440f78871107e00046bb874529e6366c19b8d5a8077365c6c48d4903d216e469882832a4601fc16f85310a725bf46c94001800200261d58d8e800308fc2dc803b10e220fc000869b0d321a546c98d991b3a365caa1949d1a9234c401b805b00f601dc29881790d56359a000c03b10e220fc43788b5047e07a42de85bf0bfe17cc0048d93007e45e46a4866b07ae0f6c6c581e7071e363c00091b11a62) (q (ReplayFast.packedGroup 6 0x1e147a343c1876a17440a787ff005a288c3ed87d7071a47f4c2d83c096530b7c60c47ff805a47f41da802d1446206c3e7863b0ffe51848988ad1121b239c56647ff839e52dca308b5705122d523fdc617287d174698d802c87831e14c0085d115162a241e08a7e8ba304cc78e8f23083a506a234cb13039e2a421efd5ff25d90ed631d851100590c16232819506da12449c14227844e0fea016d85b144611940ca802d0c921f3c31d8305076a32d456581cf0c2a2d3c99c8fd5226232746588caf0f260564208864f0a4636fc2b5890c876b0c145118465005a1f5c31d85d1076a1d94919913107be55bca3091490c2e014428d87fb0b5e11a22e8c3051446119401687d70fb618ecb3f83de876b0c145118465005a1f5c31d83b507be1ffca30814e876b0c145118465005a1f5c31d83b507bf16541ef83fd827604cc57a43b5860a1ff40a7812f0fb6288c232802d0fae1f6431d85d101820ed430b91311aee0ff4157870d06b20b9451ad77b0e251ff60089306860b1f6c511802d0fae19243e786410c762cac61a94610ffa1fec3ff92ad06090ff67fb8f5f0f061a941fe43b5850a0ed421d90910f06583c3528f9107fb0b8ca408002876b415c3c1960f1d2e0ed400143058c3a196c594967f08ca065489885af07fa35dc51a904f20aa3dec6c68441050a0c143f58d912d8e3aea6c8c28501820aec9a9980c9b1b22dc9114a35946a0db40068b5c9aef583cb3d43fd82c63c0c1fe4c359656288c232802d24661e146f68de908ca065432487cf0c7649f43ff9425255a252c4aa88c124fe30d468b813b0b9615d42e84c35a4ea00345bc4b2b805a192431d8cb5165649f260fc15f2f5e4a9a595c7ff255a00345a74a35996a0db466b4a23b0b600b43ed87cf144633d4653876d08ea1f9c4aa895124fe242493a8cf3146a2da43ed8cf50c2e1f6c324863b0cba4ce43ff8cc7255a43fc5724a35801a33d2511ca230fb618ec8fe8511169a073c5644a238c76144423a87db0f9e288c3b687e712aa49fc93a8a3523fa4c6c5b74a358fb6073c98d8aea94471f6c57691fd039e2dc240cc4031aed202640c87d727021ec4c3f40079062001a3b7c71f2b8504de20e81370ede3c8a288c81b24f911fe350869f240511a633886410c7650fc901801b0246144445943df8f0a48cc796402d8c920f7c01688090ffe4ab2016c7db08fe00b451a84690ffe2026b0183de88d31f6c016846f1ba211a431d81d1169a2ce40ca95b314ba2d4a234c3df08fe00b423786230fb62cac40486490c76074493e865b0ffe423c956872b0b5e2d4a1efc47f0fb600b42378a232e2611a41ef847b03aa2b221efc7db005a11fc2378a232e261eac234970f0fae0e343ec864907be326a595c47d0906326a511c63b296e288a51ad1872e1e2d32511c02d03aa2b4a23fc6492672616c016847f104b07445ab447f88de11fc3e7921688ff00b4237985b08fe288c41281d103aa29f2412c8c5104a4bac0e88b1308424ada412c8090fb21f6c31d8a3503a2188c93e865b22621ffc2d0912d104a276a51ac1d11671288e3ed802d183d11fe3ed802d183e1f6c0168a351446616c31d847f16ae075453e92eb0c462cac36a83510cb616844ed4c1f83a22d325ddc5230dae3ad2595cbbb08fe2c4a51ac48908fa2d32511cb3908fe315a4ecc51f14451ec63cc8621268e1a7c3e5446993b2417a016c02d30b61ec43ed87d70c924ce41c684690c762cac51a84dd21f641240ea8aed06da2b82595c4690f9e105cafc8957119a13c41a284e113b31ffc83647b1b0b600b423487cf03a2276420b876d2bf225544a8927f121249d43d881d516562a2446f912e965718ec93e87ff20bd27663ed802d30b60744234863b16e206540ea8a8b24fa188c3ff865b1ba216bc52e8b88905313ec0c3402d8c7652dc0e887db13b219240169339105207545458a81082e1db48628951121245243d885b1225d2766324802d267220a43ed863b029e2cac4ec94b70f092cae0ea8a8908fe2baa4ecc469281d165630b85949053074423c802d13b220a4324933902c61e943eb87db0f9e18ec5b895f912aa49fc93a8b6f165259fc1fb48298c9200b499c84690fb61f5c31d847f105259fc22f8b290f0a6004272906a965318742ca4829805a11e441445d1832a4884976402d88f211a43ed87d70fb2192431d838d03a200b4c28985b07be4ab45b2876d09ca43144a8913112125d845af43df88f2302c270904908763f9c1ef81c9062e5e821efc1d514fd00b631d94b700590ea640b9460805b0ea45958b2907fe07443ed87d7071a11a4320863b0b2a00b490185030ba2515ca1f83df072e048c357851f2425174631d92030a060ffc23c84690fb60f7c83581e30eda607c5b8402d8c761f5c1d48b2b0b2a2ca40e887db071a11a432487cf0eca4e1c3c1960f0d3e00b45b895f912a224243d9861122622daa016c479255a0ffc23c83df283a052c016800f008608dc11c831d050500b61ff904903be04bc2e8802d0a0241821efd04907be3ed21d4c1d10fb60ea45b787db0f9e18eca5b8b710c1a213a1d4cb2907fe1f6c3eb838d08f211a4324863b038e057c0a794b70f0a0ea48244b2b88f219242fc81c70fb611a40e886170c121f3c5b7813b22bd2ca60e884790fb62d6c59481d515ad2ca632492ac93b3) (ReplayFast.packedGroup 6 0x459c5fa84732446312a921c7270fa215acbfc88e312965b3a530c61300ea2982914d229246b484482c522994664162911c36722a2488432688df219e45242d785b905ba3ebc22384f4a44345242d7864d0c2e237c2dc921da2e6516c6bb954923cf55bc341875b0ff9176ea2d90dd2c52176a8d6d35b26c205740a2801ea34319e4b5687c2a32b19443ea89d10ad64de2867c617288e5dec3e15089895a13d282ec9512bd5413639595c29b37188c6cd4f7f88de3dfa80ec38f07165bc43b098349feb3a5416d81ec9fdf267c4d780452cbd00ee025978a801300ec0044f939c6a3d940f64f7f88ca329a20ac4151ec13dbe0248043022d2a7608e804102351056532841508262a72503c413080e281a7b0ca6515a6433c65a4f119fce51923acc63d08ad0ece7b083b305723fba1d9cf6f1f250e9e3ac87a8873b0e748268f7f076641721cec39d1f1e0e9c8444e459ca20ae47224f0d9e220acc7864ee59fea0bec77250078c7218f405f4fb384d21b04bc24c37a00e30dca838fb3203a08f47de4fb3847e3eca803cf8f1eee09741228e332a0e3d5a72ccc371f1e3ddc12e8e32986f30dc73282511cb130de12b8c369edf3d8415a8f6e9fdf3fbc15990229ee714142838597002d3d969f990071ee60ad47b25007a7fa401a8c3d0671d820b0c80b517981620ab288ec5092c09444605897c6a2035a2c57350ff802a009c0a695cca193008ca9850918c9e5afa759d1011d660adc8884eb39fe60b0c7594fe780423f9a835c015004e054250eca1d07f1060e0c1977f2afd417e0589532a0b737a43255057827604cc575505581e2159a827c21f131d16062d4850b0b0130962918c24a0930a9cbc180bb038940f6249849f16994006022951f27ea1f127fbc13b02662c2a62bcff718ae124c62a4ff7892e127464d4fed826a2b227f3c01301953f761cc905a9fab1e741fd4fc38a3e1afc4cf4fa98022519a7c8c6ad271d3dee02282069ee318a48d04f5f8ad64ee23fec7fd18064cfa3d1c6a30dd91cd639a87a32e793c8e36094f91e453cc60c4815d2b9d3c9e9cc816325be0df4bc74f2382c64b5c88e86f29e3f0a141874f1d828e0612776c51f29f11cee39d918b0e7e1cec9d44eeb896a5e3276fd46102a13af63b687d10e5245f4989416d846608d43d2816c9a77417c7c88ebd07660ec48488d3b1e4d3af682f8f910732413a75dc1952f9d3ad659181cf153d3a7e956863d24f92ede3cc8305101d2ea6a778bb717512f6617282db0d4a59725d8c37d04520fca3b1c817060a21e21c2c3850ec52c7658e825704ba3dc258ed01504a63e1a52fc65b0cbe188440f49e58fa21e548a485af0b425ecc4f288f112ba297c92787f117b22c7494e8bb093cb1f448a485af0b42237c472916718ce5fc43f281ed0eca55bcb74850900a245cc4f285810af203042b582e506ca2f8a74bd225249d37b628d85d88ff3189c96844518b2e166438f80cd08a21fe2231d2cb08c6270c6f68df786ce367a6f6c6232596118c04c935109a136fe0ca8ba48fd723dc4a844639b7e3a5c6e88463259602643f58ded221a05849de8df718e2319464287d50f2a1fcc4ae91672c324ffc0ab846103f231626fbc46309c137b66fb8ded03a22d1a6f6cdf703a22cf46f68b492b9202045a24e979ba2118c44c8d9f09c237de59f800d190537b63f58b3d167e2cec5a392fd167137a632197a9016602d408a4dd1813223a6311935088c7188c23192ad125a18f4474446386c6055c1b392cb0fd637441b1871908c642326e8cc6318e22cf481e8c79113231ec3e895a5117e5b8a6dfd2cb06ce367c4e184f49b3f206c27f4d9d801e0d9c0ff93bc98e702aca0e89ef13f2275463a8d9d18f24544c19982d18ee16c455c855718e536764ea8c7523fa31ec998944b0fa22574b088c769b37057c0c34d9981564ab26cbd3271b2b49e43a544598fb611626c9ce9f1ee63f7415d8eb89b233c0c1fc4d8d88ce116c6554485890a2d9423d8b70873b0e641ce8fa8991b053c85583ce83470aac38782a90346192a61acee1049a3b7a3f5d2c30fd630d4247849b16d130d6b3e8b5c95271024549841f080e2b823e1d56f25365ba2246c4c70f8510262048a9715262a72204c409179610445f3440988122a4c5e844898912122c2468b40891332342448b848ccb01dc33294cc96571a5412d90f29447181c31b88e98216196a455c02f2d79220e30d860690131a8c13986ee8fff1a8c13986ec8c6318c431988e90af91f5e322863b2746196a1dac5af2c450c1631d94b7005a0ed4182931b029d0c16441802d23fa206c3ff830509720ed451187d70fb618ec2ca880911561db4c0181cf161122ae31d85950f0a119445581331e5922ae5848a89218a22ac4a88b2b12125c44b1e8a9a9657073c56f48838ffe0ed451184650b821dcc09d814f30b61e1479648098bee220a3ecc81b2b0d17463eb87d923ea50aa1e0c789073d0c161da85d1029e1ffc0168a230c760f0440481cf060a2b7c45594b716110c1631d813b060a4b4cb328ae0860b1dcc3e783049013073c25a881b10121e14595813b15822c2424a876d21912cae5958ac1161212543b68f3096571dcc7a343c1876a17443ff802d14460f0459591fd10122a24545813b2cc92cae01683c1076a17440a787ff0266206c8fe88093002))) (q (ReplayFast.packedGroup 6 0x4c4bf696810eb637a43258571016602e23adc4b3258904c630b85472636193446f87c30ce219d4901850922a209ec37985b90f520ba471a88df22a209ec8a485af0b424c6c31a86e717e204c45fb46e784f6454431a91490b5e512c4f28bcc88d3151c30b864d11be1f0cbbd86750ce2454413d86f302fe45242d785a1263616e423487a90c5a0ba44d79243178111a62a386170c9a237c3e1977b0cea19cc33892032dd201448a8827b0de611840bf91490b5e168498d85b90296300c3fe801b113e1f8437393eb046a38d423446e7a46a2e722a3d1490b5e4c6c32688df0f8619c433986170cf219d490196e900a209ec2308fd922a23aac05085472256006400d87a90ae224d4a1f85b92fda5a04a3b427b88c2193498d8fd9229216bc8a8861711be16e41b396990eb622bc60b8c4d2dd21f0c02881410ce219cc33a847f0506043ca13827b2fda1b9cbbd9563126a45242d0931b22a21c641548d93155909ee1b3827b2f3e2374a44819d1eb13136457877f2ce659b260bc8df0c2e19343ad88af22a20d9cb4c846126363f648a485af0b4216e4aa4956f025e05243b287792cda13d4039810f08f22f6438c905913ce305c66d8155291202ac62686d318a6490c6254c4d9aee2acc6268c53185610447a44d778fa21ca496087f499b72374883827a982f45242d0931b22a224d45564b3187de0fc47814aad955a2cc49218b36955b194c0e7819315662ac45558aac915f45cc2ea475b915e237c30b836722a2347c8a485af0b721d6c13d8c171e060fc427a4c17915e237c8a8864d1a3e185c1b3841d2cea11840b3814a973b30749218c16915f237c30b864d06ce454468f841d2cea118498d91490b5e16e43ad827b115e2374091814a91bb3c0c28f87a8915f185c326841d2cea16e433a86830f8621369bf87fc8eb7452446f86170c9a0d9c8a88d1f083a59d423085af0b7245cc8f38d7688c3454430b88df105e347c23088df22a24c6c32691490b5e05fc41790cf1a3e185c2ed862d0b421d6c9218cbc8eb7237c8a8931b0c9a45242d7817f105e433c68f86170bb618b47f8944b178241ec2078ca126e63e8408996408c5b331465f940119762f1c308907b1f42094412b88dc88c30d9cae8935b013211840b08283050218b46bb446186be237c8a8864d1a3e468498d8fd90c2e4d6c04c815d1b161074ae291ad22e6031c95e441da8b64cea0bfd1490b5e168446f817f0fa211843b68791083a1d6c20d92430fca2fac4a886110da65d8a3adc8df083a05fc23091490b5e16843b687d10c9a185c92187e512a2242447b971117d510760bf84610eda237c8a8864d072a347c86791490b5e4c6c1b388af02fe11843b691490b5e168430b88df083a101442686d328961d6a426c7910fa2365c39387e512a224243d786110eb7336cae88afa82ff1d6c0bf876d11be454432683951a3e433c8a485af2636185c4268b9d2ba222bc20e8b01160e1b4cae190e70e562b142589377260a47e25cec8df0c2e19348a4915126360e548678d1f02fe1d6c426876d0b5e16845ce8073115e106c5f88bf70c221b4c23a9299245a1fb25cec8df0c2e19341ca85db2292454498d90cf1a3e05fc3ad884d26e6401491b8bf10da641ea426c39506ce044c08883650bb64dcc91b8f8920f6419c76082c51eb51d6e0bf876d11be454432683951a3e433c8a485af2636185c2dc875b0bb62e74426811306ca591477c50058daa40ec74182531f413be65ce876d17e25934b1981ec909b2e744269082973b106c2028bd2909b0e54b2993872cf21ce4174899f17a61014b1c475b82fe237c8a8864d072a347c8d090cf26363f648a485af0c2e16e41b38b9d1df24d6c04c91ad02c20a0c14091731aee55bc33e875b10993be65808ae30da6101483d4b9d8eda0e5420e88afa106594c9c387392c7105fe8a485af2636193446f9151072a05fc6bb867d0d061ce48b9956f0eb6185c8678d1f115e33b477c836723423f642dc963908062c349ad8099235a0584140884d973a08e20bfc8df0c9a454498d9149072a433c68f85af1a5622bc6768ef906ce34941418073200a02640978b0d0c26100c0ac817f2c72213438f97dc9df334945fe86d7080241ea457d151263645242d78d2b0ad6237c69285230c9a347c86785a10c2e22bc5fe85db0dae49ec7d0871f0e5632641af903b04a258e2457c8df22a2193468f91a1219e4c6c7ec91490b5e185c2dc95d1243a0d9c4578283172244f449a4d1f8c9a185c9c4847f0f8522be1b38d2b26ee0a0c39f8c9902123be2230c8df22a20e548d0864d219e4c6c7ec91490b5e185c23097bd08e6347c5c483e119ca56849b995d121ba044cb428bf50dae5a821f0c7d10f2a056c24f918d12ba257c8b388ad0fca1fa4b8283e088e745242d0924288c345242d0924308e6193446f9151072a433c8a485af263648842308d010952386c4578b890e7e324425090c688c31f4423093ff1296474c3fa939b09323244adb8b88a44345448a485af160a11cc3948c912b6e488a457c64d11be45441ca90cf24424fac8a88395244245242d7835f11be19348679229189511ce8a891490b5e16849218b0519ca22bc68084730e52324494e9223839e2e22239d1490b5e454446f85a124862c1467288af1a021e5468f87d1072a1fc46cb895d0dae) (q (ReplayFast.packedGroup 6 0x1e4455581a7259d179e0ca86512f6633a45558ce2888f47f46968d05088e33ac0ca84650fa609ec5e087e91a52348c4a585a514ba23bc73e85e70e56162405585b1019a56e2426c19723fa12cc44f870903222754adb913106e619442488d03155633fa248c4650ca24ffc4a591d3273632545558c8e86e734b46948c97209a348a175c6d31b2d065e4268aeb032e188440e846527fe254c49782eb15be5ecc5858799296e606431d87cb0b42450c9ae42eb88ca4ffc4a9892f0c4220743ce87cb0d9e4b4cc0c863b0b4216bc17583730e95065e4268b0915d61f4c2328a89174e13749ff894b12aa25444a9885d116e474c4758909125e4bc4585881b1aee2b7c2488197087e02a487c8afd0b521b4c9b1960b03821d4c43785af018a15f42b58b029aef21345848a8915d611949ff894b23a64bc45858953125e35da426cde9109a188440e8ba7303216bc0e78b6f16c62e1c23297b314ba2e3c7038e378f32526caa54de99bd2213440e81cf303216842d885af170217a45c34de9909a4b4c31d81cf05d62e3a426c1cf16de37a45c7884d2f662d8a6f4c1cf16de11945df881b21f22e044268b6317831e4c5e093fe974f064c0ca8b6e909b073c5df8b6f08ca4ffc4a5895323a624bc6bb884d174d35de40d8f9f096a35dc87c871f068a0d9cacd874c9aef206c27e4cdb893a574a635c0492155313e0fc93212ed53136062857c986f03349fd47978f8a1e5c3c44c19afd6306261ac4750eda296a60cc4a91e4d305e3a1902497eb12cc27a48f3aa0623ca4f2c9e516a92fae055892c97b312ccc0e846097830fd4bf24bbfa8162c225d3d60716892e760ca961a955b3f2c9cd4a61acae1bccacd907e93cb2a245c793171719270e40e84fe922b24546754997aeee556cc1740f1a83a03c40e5493599d2313c64a848f2c3524569cd8c6a91bb026c9ca484d971e58545c647fd986e267a3c5c0d30f151fe622f96672fd11f8625e812d06fa48aa3d4ce1b16f11e863948b448ef3121c2458c6a8eb712f431646e78d461ab43e4462d82c646f4b6945db895652922b8c7991029151e07e801688d3026c3fc44618c464dcc49a80432b41113604c9350888f15ac694827b839e27545c741c1a1b6596c87041398b4e109409c8a6083471b54226417f8666456a00ec8df0c2e193413d801d026322bc2ed401d91be454413d86f308c205fc98d8fd9229216bc2d09461003a0d7c279810b022604441b287190262068c0f1856703820ba437a8447089a2ff49218bf4889b194c369819317d62aac5f844478de6591413182591c610ba676b8fa1058a42a20e0d1490b422ab20d1c8df22a209ec00e836505d2237c8a8931b02fe09ec00e835f28c24524089811106ca04c438c810b09e63f642d7947f03ca159c0e081a3177e2f145e38bc1174e1ca4ae141a3a2920074088864d06ca1c64a3f88df22a24c6c0bf827b06be04c4b3a85b9088e0f243e18673055211340d1444791be454413d9461003a13cc8a4810b022604441b2871926363f640bf835f026251fc0f28567038211841f9846883831bcc0e086f5088e096412d844b848638da223cc35037638ac7c141c19fa251acab541318e3245242d785a10c9a237c2dc801103820ba4a3f8faf054e0aac72d864b0ce61a0c22587c302621e0a174c7190de607b47ad96a28383003c38c86170b7259dc48a823528fe147c5ce83ed026305241e6401d91be4544326827b0c2e007489e9431022a04c40e080b385ca02cc16d41c18de61c647d58d9303da3d6c58e8e571cc2094471741318c9a185c00e913d2862237c8a8827b0de638d4033cff500ce0b94059d77b2cb9019e38c8996803b237c8a8827b0de61184033801d0cf2078c0f2868701421c4c16e862c80cf237cb3a80b322a209ec37984612636452409881c1021e3aac050806500ce44ac1d3965905ca416460c41c18262237cb3a80b322a2193413d86f308c205fc8a485af2636185c2dc82e90ef21dfc22384f50dce38d42b88719293e1c4c8ce870517b202bcbd481c1067e151a2b8c5b911be185c8a8931b229216bc230827b2cea04c4059817f05d21de427a86e70de615c431646e7acee237425b806d27f118b660c8f93236e41622b8c8df2cea02cc8a8931b229216bc0bf827b02620ba427a84470ef21bcc30b85b905ba15c4b3b8e350a8d15c68a485af1f5e4c6c32685b9053612dc3f0905a8a8f09ec8a485af2636454446f89c30c6a1b9c5f8904d17ed0ba632690cf05d1111e46f91490b5e118413d80b30262111cb3a97ad22a21bcc98d86170b723c0427a9677095a38d4234c6e71d69111e8a886f30c9a185c2dc871909ea12acb3b8f9307733ebc22342e98de6185c2dc93872cf218b41748e35178a512c5e0413191be59d405984610c9a45242d791510b7204c41dc965310990ee698d8fd9026211a446f96750166454413d86f3229216bc30b85b902820f2427a84b109522cc42a38bd9020a031caf18941077201c22a3c71918323e4ca95905888d3237cb3a80b322a209ec37984612292185c2dc810f0142006403291090f421e0c1e483f3133e2f647fa84b109520a9a098d1490b5e4c6c326867301661dfc33a88df2cea11842dc87fd0fc202e625484f48167193498d8fd9229216bc30b88df0b725ba490187c300a219cc33c854708d2) (ReplayFast.packedGroup 6 0x1cfc8774153888e14440cb8153151e030cad181a306be0d9c1b286f30e3216d428c41a38bce054c54786230186568c28c93db03465964b6087d72b3608cc7f785b68faf02649ad969b2271068e0a98a8f0f0a068c3eb959b0de616dc873903b069231723ebc62301324d849ad811f02ba51922f3c0c3095613d228ccd2d171a33a41f08cc0832f111c28881530186568c0cb8a8f0a3213cc1af836706ca1bcc38c85b51a5a2e346908bf927ba1b5c86145b5a7b6566c2db90a920f611dc2078c268a333f64068812d09ea12ac28c8d2d14d233a46908c950f2a16a42f487291b2e349c36b85af01ee5d1c31a451989ea12ac7ec80d10c4604b428c84950de612549ed812d2b3616d4b2c82330b6e26bc4cf808303c208144ee948b104600ac38991230e060f1405f8eb701c604241a490d5207116de5fd8bb317da1ca42d48d968b6b41ec81d8dfd215259dc0d98fd11dae091406389c709f6618401545198e32188c28c86f32b3637f4854967708ee3f440ab9479184d14669ed8fd90c465a6404c936126b6058401593bd27ee068c1b9d7290239068e2d085af06f61cfc1b990ed21021eb46cb41978186054cad184f909fe12ac0a98f9901a22a3c2d7836702261464379819706f61cfc74590eb03463482288cfff018511860898f98888f054c0618c192b42188c9b9804302a20e1cbbf816309520fcc28f84a907e6188c9b992cb2c0e53e2151d12105461a32067c9d33005030e06780c323fa34143e891fd1a0a28e451b815308c2057c90a8a8f13aa111c63940cf8a22054c06180cf0fde057c90a884c8a23030c0a9815f242a188c54791fd13aa4d6c691837b1a522fec286c5a9177503460479748819f12cca4a981d002e607a061c15301861fbc0678b6f0fa2034463b91590e5225744b09167125e5fc461883652aca13d426d939319f216a4b05881d1a05034606181530c462a3c67c85a90bd233fc2d798330cb6340c31c87910da60ed438f8d96819f030c3ea80cf01a22d1423287e907cb22fc9cd40d182a62a3c06883e4892b07e47c643e58faa11943f4894b23a645649788c94819f030c06797b32c0e2d8a067c0c302a62a3c06780d1b0665f8c2d797b319ba17a467140cfac0e033cbd98ce8819f27dc97840c38186054c0678d0518ee188c54793cd0a22206c6fb8d030c6e5f845ed86f32b3659dc0688cca819f054c0618ba7019e2e3c3e98c97151e348c2d4849508ca308c4a58953116e23bc497843f2d6e34a42d798331a5a582c36982ef0ea5033e0a98ba70c462a3c9e68511103637dc31b8f992fc259dc2d085af0de6033c5a28b8d11fe2c7c37a80d184263f4a067c6f308ca308c4a5895311de24bc067836501a2566c64a96b71a4d034681f874b1c023f4c52e82f5191d033e3798719126a566c87440c382a62e9c0618a37147234149478511103612e4681863b1022033c38f8cff2b862a3c67c40cf8972609a061c153151e0d7c23280c30b5e4fa47cc98330132206c5fd86f31a4634b436a85a9213d030e23293ff12aa23ac4a588ef07ca2e3c5368a6f1a52348c2b58a5d0b4a4d94554857d0a1a16d42db87210e4a033c06880c3121d0f961af87d885d723bc4758b9484f7191432393d4832f2e3c5c08b87168a59245b14153832e054c4fd80cd1c36067c8fe89d51eb20f9440e827b16122c2c56f8b0319b62b0213dc19702a60f9440e91fd033e3d644ea837b1fb212b488286030bf227ec0668e1b0fae18ec32b9809258a09ec17580930abe0134028943d023e5a4479042eb8bce338c68e8d270f2a16a417545e78b4a179a13dc37b04f634b46948ceb012618542b585a5082250bc36794028faf065c0a984ad220a17e44fd89c50cb5179ea0888f512c217a498a8d2087cb12b488285f913f6198408594a086f7501c3938729191d054e0cb815315120dec5608193130626041f28b0b0fa212848ac895d12be25844b19167115a23d443197f10fd21f94b5b8aaf08ea1d94581836515a25fb42d78adf02b606f4066811b023a031cc198b0915422a6caa78383284d0f9644d881b03822c2487c836506ce56a438c939686f70d7c0e08b0b095653a454481930ca61c641bd8afd21f244c440e8639177e4a042f3437b8b5217a458185af01de3bd20e0c81b120d054e0cb81c106f6073c5c08b8f0fa243e4898881d177e279430a879102a62d8c0ac84110fae2d1424e93b521be257c36786d5115a0f9458f47d7970244c431c84ab25025c545c389e7018a4b3a3d0c63908a10dee40d90f906f507060cb81c1103620740e78bbf171e1e4436985e90b52365c5c3871f0f4216bc07783b50fae12ac1af8a9d02360d0431c863f052e479213dc27b06e50706298819706f6073c5c785e90b522e1c2d7981903821b4c5df45e98b4a17a21bdc89b06f6241c1b38a612815241e25784fc90df241c478895d2fed21764ae8961120e23d4b574447999633e49878cfe832f065c8fe844715d62c2c0ca84652f6619449ff8adf129605ac25991d303961c249cd92d315822c2407e85e795562c0a223c197088e4b4c31e98330b42179c969863d113e60cc2d0881d23fa275487c8f59109a33fc2f48cf8909b1194bd993ff117e24522f3d1fd1a0a065423287d304f64ffc694894b1cfa3d64a024447832e213422387d10ca227542f38d0319fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16bc31d863d101a21e446e86ef25ae06140c683c90796528c13c835d09a244a422b49af902e18a43cc815f2ffa3e6493e86370c0e152499149a3850a0cf24d0c4cf01e1267626e84671efd24d632181c4922b18f40e2490f8ee6120c1ff95f68c8b101c1098dc32cee3eda28bc6453062205c4ea90f9296e18ec0ea881726ba1c7c483845b032a1e642e088170c42145c2d9890f0a16297457d490f902e4272483cae920d22b9a463c6830e79226e0fd809127791d4636b87508ef311bc2c9464583a21e640ea8621102e606487c93470f9616bc54287650d9e397c54345e1902e1cdc1da864526b9164e8b388e50fda170cb8e40f981e603e401544918c4613343849339308224b4898864300d65562175c49101860bac68b8593192a17843bc8d2d0916275469387a91a06386cbfd8ce9019a21763ca8b968f5315ac2d287290ca206549cd87d510b91de60af92411a061f4c0ca89d51022349a2f0cd1703a22e322c9c49101860bac68b8593171a60ec68185e11a5a12040af95b713aa03ac6748d27038a524c31e91311a41178606182eb0922164cb5c8b8c8b27074468b458983f24d8404c9321012a04f448a4545ab6e2e32175c4910186164c175858903a21ea42a289d50bc115160e887a90e7e0dec2a2834b0bc22ffc40f8f99021641122a2cc97191e2d143bc85452ba51ea6311889b13aa2d145b1834b0f26102c241846f09e257dc46188c72f0222a448487a924762c7c5c08099012a5be244dc907126a49ac2378dd1179e0d2c44d8ccb19fe120c487489b869611f444d84f0926b0d2c5b18b870816120c237890f8b4a1cacafd84f0920f323c5a285a524d6118c63b8bb306a21b544ed458985d612442c980c303a24b2c2c4881f0bc243e44ea959b0de61cfc1bd90ea8b134b2c311899d0b1227545a28b1f0696241a2c4c6232596267449a890f0b112676ab087a502c6105c2109011178649a458f49359c3649bc58f897916a9243e1a5846f121e252c4ab88ef119a13c423c847d16de33fc61b892c921f188cab08c232e0628dc654926916dd16265d98c8f168a0d4436a85a51c36276c63b42eb8922164c06189353076243c17581d116c62c7c86c879306a21b542c485e1971e207c7cc846f188616bc5c34589b07614645c385a50ad61d4c94b89291256178430888ef11ca2e042c4857d013616c497f446b8c724a02175c90f092224d4c1d859303a22d8c3c9840b05d62e3c243846b2baa2d52235c35d307626844d185b5166611ac1a7900e85d702641ae983b1342268c2628519170e16942b5846f12762d54bc095eb282a252c4aa85e105d524ee1ae85b50e32267249ac5930922243c0e8893512762dbc5ed8ccb2d72275420383510daa341467f856b0b4a49ca49dc623032a116c49d89af02be5ae407595c71fb24f6c0e284790c7a066c89889c508162884aca49c589e2230c46391d31212567491d8d22935f116c5b18b1f08f6298a49dc34506a22c7c4e489c72d72275407592a917f62fcc2d09194926b07446e88b6f03a237445b1835d08b611ec49d89350562260e1a789818e32409a49dcb632f662e3a49ac0990c465ae45b189a313422ccc97e8b5503f202549039321122b578cae2490f8b2612440618623001a56dc9658b1f08420d44483c6d502c64dcc5878b810de616a480a811320ed1ea61099277254916d614b835d025a313a2c9c4910186164c5bc815f0b6a346440f927d0c7a4ab40e28479019a574c4ea8d108b6b1244061859316f249ac67985b519021f4c0ca89d5102234422dac0c30922164c5bc8a51149e133cc0f459381860032288c22f122d124628885b50a2212442c98adf08de07442058a890f522bac94e89d515822c0c1a584830e5613c446188ef23a6569458584c72846033447fc5a528211ea60e88a89081611bc23d889b09e20d2c56087a92f662c2a44dd7d111891ea64ea8b03099e03ac0e595b9039218142d88649102a1dbc57e459383aa144228cc4c50b5e1cdcad8860126f914460618d1715ea12442888d19103e073c5bc85930a3232022c9c0c319aa073c5bc8593253a33ca2c9d3cb0da643e468545118186345c2488cd515ea1ea4288929d1902131c0cf87db0c2a10445288a4f13aa1464a11924109ee4b1468885f90bfe180c38f85930b0e195c685856b0b4a024cb04942e8a23030c288484d8aca158430085210a125cf438f893e8f53030c66a8af519e6065423287d3039e2de44ea8d110f523204408c72b1021161e327879308221b4c2d3923b0a4624ec59788ef0b0d1ea626787a89023308c2d287d99cfa252a3d4c0eb2b722f042f3c5b11a1514664ea90f91a22413468544918186146424885b50186146424885e703aa2bacbe9959c89232bd42488cf3039e1ea2248c1cf16f20654adb89d5092114663ec85190bcf386c2f347d98a32030c3d485b7801a345a288c51116f1146606185190b6d1f5e1a58e4e8a33030c28c87d703aa2c2a3ebc5e7099a05ac23293ff2b6e27544a581cb11de03340ea8ac127f62c0a2f3c1d503a22a2228cc4651a324ffc4a588ef0a322de40b584cd2b6e27540e58c81186e34422dbcaeb03aa33ca2dac1d5161114660e88511839e2bd2223c5af0239068e313819781365be20a9d6bb05b9030e061815311362074c1984f9095655942d7871906f6) (ReplayFast.packedGroup 6 0x1dcc2098ccf06a257dc48784792b8e31ea4e6cb17109a2daa4cbc15f0c521e744cb845f2fd2495c2df81271b21232620388c908de07440ea8a21032a1f440e881d50ca216cc4e68c4327fe239c543894b150a474c46089730ad24a0453d49cd93aa264c4e697c112e528864c18a80939f529c848895c939b2754adb89c69327310cbd98adc930727546218ae892772d6c4ea8c4319912326203802d0b6607540e8846f15de2a340ca89d514ba2c1a203c02d0b82074449d8629080e386c0b1845f25ae57443168b0f025e01cc25e882500e6273446446458b621ba4843440792763f640e8846f080e1914365c6cb12435f5c4b995a516751b2e3e8846f03a2310c47396f71296474cad2899316c22d7c077809b2dce1b2ca2e464588de3f6426e89d5253a2ffc3e6987b29fa11e4235857f0b6b310cb7b8ca11476252a2bfc46f0ee624849d8446bb0f618a4c17925726a219e434081e103ca1a1c08381010e261bbc6c98b28880f24ec31481d109ba101c2358b6716921364241857f0c8a2c8a2bfcb4909060d2c314846f121e2d6424a979688d73f6426e8bff0f9a61eca7e847908d613745ff80cd30f62754237857f02761dcc3f6895512ae49fc46693df24ae33845338bf088d761ec314982f24ae4d4433c868103c2273c08386ef133d101e237893b03a2137494e8b670b6a2c8c1a8840708d6260a502c5b10ac1260e4c1845d0e3203147609017022241e2235c5a10b52169452f8b8508d62e2a4c1c359201d16d694e89ab1fb2170404c835d26c244340ae85b516b20544a328773009e045408f8d8b01de16c43678b8b1cbe2e122dac35d0b6a260c22e493b83a2075449d8e1b151a11bc3e888e718862a14b7b8a872b76252c31c91d3250225cc53d493b83a2075423785931276275494e89fb88de27964e389cd9e3225ca4e3cc43157d24eebed8a7e8b27170454689d5253a2c1c39f8ac50b4a1cac1a589cd0e9e41a4066892b1602565c2c985b102ca3cec7b7814c91932d044268b10904b2c8c4268b84900739fc2e4457f98c21f5c65f44638f3a058cc0983f688b73cf47a287471e2d02562ba85ca805b116c0e8802d012a20946c685c10b66232423192cb09222c845b8980306a2104c0ca87d314ba239cafb8b89170615044e34463805a02544128d8d03a223242e0846316e2600c2428dbf16c9118e016882508b65ae404a8d8d03a22324401893b032a27540168095104a36342d9846314ba3392231c02d08b65ae44128463012a188c0af8189234636342bf836d06c6403249dcccd18f2118c48748c98b6632ac5ab819513aa297465e482588b649ac3118095005a1704412813b08ce0744c0187ed12aa49fcbe285cb1706142404d85b10685209622d926b012a00b441248c3832a601204ac02d08b60254248862302c64b2c5878189031a04bc03981d117061bd49f3487999f6213636b93e6812b11bc0e8845b005a16cc04a8b6524d627546668d8f19c90256426809508b6188c24a857f805a18d422d893b0afe49ac43c8a67118a23248b3892f19262754ab98d010e5656ba2bfc40708b607440168b470906084c53395f71186231446488a910aa239488d9167125e49dc3f486330c5e27940d7857e93cb06dc9ef929f170614242bb809b0b624d342b049d98c46125249dc34b06a22ed2231c34b06a2118c5da484d88b600b449d802d109a11bc0e8809508b65ae42428b71134e26942c48a630c69213604a84c507025d0c22d983b0c4600b40e8865b134e16842d785b10b122e245c186f50ad6182c612409588b600b44268095185231b40e88b6524d621e45ce8ccc812b2134016809510f207444018b71166a2e745a3480388b6057c824845b02be1374016887908de275438c89e5069e188c84690b51bc2409c7f9880510060da485889d908c60c047e049e58b6630cc6c78c4a812b11bc22d8623005a1374096926b03a226944d38b35168e120c06289e513f62314533863526c2025404c818d025e180c0b09463005657b42d085a52a9a2e224fdc0c510aa23948b381b72fe21fb4317857f8b8615fa4f2cb35018a1704319863111ce16842d28b831712026cb7c8c45250d24eeb5c81d116c92136237845b005a16ccb5c884d03a22dc40ca87d311ce29745c185411711213631184c503a226944d38b350a3224ec5c48635018a16942b5857d11ca24ac9a786cf0dea026c2d8884c93a75e1cb10487990f233342418c7893931e14a0749c7968e11f45b8499d8b821dccb0e445b805a07544e3802d03aa2674576802d08b606542d989d514ba2c124cec02d03aa26744e3c1d115151e2e2d3878a933b4a74561834b098e2754a118b05019a393a337c66f106d22ce0b58b9290f311f423d8c6c8f631e942669556864b133c192941d002e4152192c4cf064a03f430281ca8ec73b9c9068fd68a2f133c1a0433980360574459402d8a2e07444e38799102e137443c802d101a2edc2e0899d06721ec43b1433985ce0cbc19c8335064640b47e28ef31ff20d3c1a8805d0152613406a8669108a460c1484763902e18a43cc8762938f21e42e089c6918f19f446349c7938e28143cc881709ba00b440686290ec74d1c3e587890ec61a0cc32873c938f205c3d849c58e6e005c8fa4879935e13741e4c799102e18a43e587b1268e3e6493e889921f2)) (q (ReplayFast.packedGroup 6 0x44ac0878113026246fc7e18066890f1934a5b91490b4211bcb66892117162d242b5872b069611ac383443f88ba1934a5b8fd903a210f48a4843f1b122b0222ed6cd13a64524310879d02c6117c96b8a1522560fec1fc91bf097a19f4b3f443f91be5b340e889d308de45242d0864d296e16e43108b5917162e142b5846b118a23c44958aa9019a10fc22e8b670f3a058c96b95d12256044c59181311f8646fa22ec9ab07fe299c2788b23069e611404c845d02ba058457e443f88f2139c21f87530dae2c8a235c8e522ce5c7c2bc443f86ba138221ec64d02be52dc8a4862109ba453454d843d24362ffa21ec64d296e3f64ae3847911ae06444e988df0c9a057cb009675229a2a6c94e91a308de0b9cc3d96cd296e452421e815f229a5b348a485a12486319c4a5895723a62334ad289b9256e2f3221ec9d330f6168421e8ccf19c22f4c1a886d713b510f623c843d144255cc6d9895706da23345338bc6887b11e45ef911706a2299c36b9738879300b40ea81d106de137421e846f07922e3c3e88c4318ce2e1c4a585af23a6297cad289730c722d8c5a2875b076a2dbc38f97be8793205c1e490f9303261941828b810b422e1c9ae85230ad61c7c557893f24f614e436b8e8901322c7a21ec43d005a07540e8836f09ba243c4d78bff019a11ac23789d5087e281c62185b510da323a21fcd290fae325a21ec02d03aa07441b789af1fb21374487846b253a121a1b7ca890c9a4524a5b85a106de2a342d79243150d0dbe4f2843d2b6e1e740b5912b0c9a52dc8a4914b0b7218844ea88df1e06275423785a10dca27543e889c713060d2c245872927360654814895d0216494c778836f087d1b965628b0715de1cacab981950fa61f6221ec9e5087a237c4ea864d296e232c45d877d29f62baa21ec9e508de1934a5b897f117626245718aef2ae611ec4ab843d119a1b945338a9e917711bc4ea8993130510f656a8ae315de0db4ab988bb08791b9646f864d0c421df445792db2dd24c843728149028200ac302914c93cb4a744f2877d2ade142432694b713aa237c4fd8aeb958a2c1c580872b2f85279694e8e1b119711bc32694b713aa237c4f28ad515c62b145838b0107fe0d2c241872b11964d92544ca8908de27545818c43161660c440b94b715d618ec0ca8a5d26ba2abc7034afd86c64c0256fc8cd14cd2b4607584cf06ba072431e96ec942b19342dc91312d9a3c0a115c4bd303a08aa151c64d2dd21feca20812307f108ae50a84bd2bd22ec4115882305452b062d785b116be17a45b04aaf902e1e64310949b293d0a8e1be95e9097a078c15149d38c521df40a388a7030a2564557478f852e274a37ec5a315511166411802b053a1162317c74b24f624ac31792168a97132cb6b981d1389143e0af864d2c02452437e85b90c421e74507977708be4b5c895813f0f1e152c78191bf2f620fe21e1c50f07852abea4687c888ff1df496d847f2281281e6218ce2937323ec50389b8953b16e4bbd919c95375ddcaad88fa94eb11bc3f64a738b32005a4a4d2e7129128e60f181e506751f869768cac880f466c38a402d94ea00b20d5c5a7035500b60e887e1080e00b42378a731472101c54d8a73005a2a72555c9150cb52a8630585a318112a760af862309ba207c93e8f990c7a4ab40e284d302124dca54dca73080e11bc0e887e1005a28e45398407005a137451dc81f147529d6539846f03a21f84203802d09ba207c51c8f990b421f842038e1b2ff6033454d894b14e92a6e3e891d3269646e4c328ce494eb319c3f04a7383a207543f08407151627542378c43160929be8e9817294db32ac62f87a9197929a607289f494c7005ca1449f582be45344ea801713e928ee93e80eb02be245251cc4dd103e310cc328b888fc3101c01684dd03aa07445868b910fc229cc53a8cc5027628e451d8c9894c328dc4a54a3b93aa34ac39598372eba349251cc62302be03acbc947e18c4629cc53a926885430df425e82a10fc128de327936893eb13ec01581431b3527360c9819516e126ee2858d24932f1b2c1fd478f82be03cc07c878f005524ee30593b090db122c1a5886c926b057c3149595132e066c9f0486da4620ffc43648d5825e47aa464c6cb07f1215609788748eaf13241fb83fb06fe08a43ab482582c2020c0c6478f926a5a9a365c6070d03147cbea457f83f20a5c46a456f833e130c9e9448782be18a49a891eb011e41ac73d92c52f7a134c07592a8880f2324203802d0b8207443c7848702c65ddc965845f25ae2c3c0978073121e2734240857f0fa207442378fd909ba1a042d78a5f0c7a15bca7f88e716a115be0ca808f09f603dc2b794350e3e1fd44ae885524a606dc21f80c1050a02fa340c7d103a211bc62188e716fd121e3c781d11fb2121c0e8846f0d95121e2378fd909ba275424384810afe16d4235c15f13aa3f64314982f26a21a040f1868708d61ce45ff81c5181a18f40898a5e890f61ec4ea893b13ea569424389650b6a2334c178a6713751e3e0e885c10f1e058c965845f25ae2c3c0978073104a243e4ea89968f1f074448787d3032a11bc2d98a3716ce25d4ab9895714ba239c4668b8b170a299c3c78b22946f2754c3d85b314434ffc52e895719ce2fdc466847b14cd243e2378fd90b8228f45b9982f13aa61ec656899717be) (q (ReplayFast.packedGroup 6 0x2c1a3dbc02d0ed61d9c26e87b709a6188c417879308164d0c4f5812f16e628f451f941d08b120be5b38ca514522ffc3f5d41d14d11de620587ea8b2700b4270876b0c1a1d9c09884dd0eb6207c2c988290f26102c3d99343127a3e642d087788b2711bc27081d50b251d6e270802d0ed60f5c41786231c36058c3ad86d988421b645878b84905f386c3da482996ce329451497fb025a29a23f5c8330f651f66baa8ab88f6f00b40ea93d915c62bbc20589ea8f6b07545464767805a04c403582eb24ea38f44a897028eb72c8cae88b668c5f245493e44e180d604c41754423827660520c3c12f146502060778ace80d751840408617005a04c426e81d109c2105c210806b1746207c24895d1162501ae01684e108460744a3091490b4202040c3864d0262137440f806b150244c489784ef13b501ae3d286170c9a16e40b5806b0c0d13860e8846f0102185c32681310c5e2e8c27091312ba2347c37a906489c318bc040813128c21374270462f805a074423791490b42185c326875b226218bc3ad81d1030e0754540475ba8c2020430b864d0b7204c426e816b103e01acba646058faa1812383cf732869143e70d850e882b137420a46fd89ba2a4a2bdc57b00591b960198b2a870b1f741c2454f809a153a098c7ab026100a601496868a3b19c428e45038a065172362c79923b9181624995dc8b6b10443da45a383c66152242c0a9309911ee0398f508787168c88c418d8c1e5b22040c02d09ba0f0c0068605031a16d404090d8831b0f0c0c384dd005a0034237914911be1684326861708f62d6c0c68b5e88f718141e1818709ba00b4006846f229216bc46f85a10c9a1eac3c9848508f64bf43628081247a1bd43b283de8d8b19348678d1f225a42a2242c02d090a1b945b646058786061c26e802d001a11bc8a488df0b4217443268617005a1814317c1d5031a2a12302c1d5087d0f0e3268617005a1eac1e1839102be580446f914d226a051c09f91a1003d0f0ea3091490c2e00b43d584dd0786102c2118a9312de25c446f85af15b6207c56e8ad129762ada1e1c02d2292237c0c385a10c9a185c23781d50786075423791490b5e237c2d0864d0c2e00b43c98605032a1f4c23d862f121223dc57d856b27fe2974235894b0bba231473e87670f6d18be4a895728c0b2ba43728ae687872b5c56d818d8fd64ffa0c3c3c3030e058ca3091490c2e16e401687ab09ba207c74296ff2ab21b148df818c830f0f0c70d9461229200b43d584dd030e108c46f85af001a2a1440f8a870ede5bfa0c3c02d28c20f0c70d88df229216bc26e800d0f56207cb7f871f03aa2a140c38a86878700b426e83c30816108c302800d0b6a43640408a7e8c0b1eac26e94610c9a16e430243c3a29216843268617005a0744237862f11be5b341e18b5f16c2184447b86d30a4615ac4a88e5526921fb21e1c6fd2d9a237c016862f0f2620bc46f846f005a07448a485a10b821c1c5bf8b510ad61db4b81897912aa254447588a30afa15e40d780c507851c1e237864d0c2e00b447b923b12a224f496c846a8dfb18bc237802d03a245242d081d514fe1e4c46f85af150a2a1c372d23b0ad611ac49e462fa8c219342dc802d0f561374302c545103d1746205842314fd16d620584171695122e41392ed16e512160e88b6a887f0744540436fa5ce4af20c3c5a50c9a185cc399364805b00b409882eb09160dbc8a481d103aa193430b843f026211bc24285b502be48f40a381870efe59ccaa445b5826210fc0ea81d128c20dbc245846f090a137440f91490b42185c5708985130e2bb42d795730fa6065423d8b051296255c73e88cd0e56299c5618ad10c6912162428b6515162dc4ab9808112ae2b7c31a448ba29216bc46f836f28c216840e881d50c9a16e409884dd103e15145458b8908de02042b586350dea11ac1a896ee88cf2bb456988b916190dbe098836f091610fc0ea84670b6a057c1c888df229a468447d45b595da2b4ca218d8489170dbc237914903a2193409889cd16e2237c2d795730fa6433c5c48ddf14c10dbe23784dd28c204c440f91490b4207440ea864d0b7210fc2a28a8b134a269c46f85af17062e242b5846b11e224ac9b284870e3e1cac0668b472e7a1814300879f12b2580487a813f06de122c3a98823203e1bd2233d461229207440ea864d087e04c45128a2719462b845b289d511be119c50b97bb02be339496a9601229a00ac07297fb0b6a268440290cf18da1cac85845b599ca337c6768a1f199915160cf91fe89e303ac51c96ec89171f6c2628452887f04c4016848b087e07442a2443f891656dc09881d503a2452446f8a8b170616842d792cb17462e2421f86350dea2d5c1a8846713b62dc42788b912dfe1c7c31744f18e4e57648e8448b826200b4175864d0c2e04c426e81d503a219742458ac3168e1386248881e8917193430b865d0cb607440ea813109ba122c0b5881f0f4a01ac895448b8b4204c4545846f226216bc965843f17121bd4395862e80d713340b59131308201ac0e542dfa862516c16f44878ad61bf222cc15f229a20a221fcb890a462e0a21ec15f26e10f262e8924c86df0d441a78345098a04c451c81d1098a2c8459a901f08b104c60e881d5005a0dbc1e4843d087e121c033c8df2d9a19348a485b90c421e740b192d72ba2) (ReplayFast.packedGroup 6 0x242493a80c30c2e1fec893971106ca2a7c4c783f700d21eec20e871c8c0b00b45728abb0ece2be22e8c02d0ba2386c30287b5169d181630287b5895253b2302ce1b02c600b459f8b7d1d7a2dec587806716ea24ec5bc45d18ba2386c53e45d18ba212a470d8a8d14f63af48c88a8a8ba300b470d8a82889b11340c886050f6a136c2e887b70fae46445b247d78f6a17449f887e10f9b5ecc5a647b7a7e213822e8cb6716922d645b993ef032a2e943b687730ba22e423dac7b50f6e1f343eb8c550ece326a3ebc7d10fae392c40e9151025e3a7c061915f08f202ac3b985e322fa4ed23ebcccd0ece31b23e6c7b70f6a1f3445c87d70fc300749ab80c312ba1f663b990e48faf057c23c849d255a24b463c89f913de5e623dbc7b502be188c3d587912d3e1edc3eb8c55193627dc9d647d78eda495441384791296474c98a872913da607a3dbc7b70f9b315cbec47b78f22057c21180c30c9a4524b0085a11172057c3b69255104e11e424e894b125a50744f78c3f01f231d23dac6230f6628a46678a2b0f6a1edc67647b5994a43144aa927f24ea1d6a3d9c6230f66284c6568a110f6a1edc66247b58fa61e4c00e80c319861834b328a5b025e500436a8d9b013e2f1a3d9c7b302be1ed406187730f9a06541b697cf08f2123c956892d13f2326450197988f9b188c6838a3d147e1edebde98328f6b45446838c990fa6123c0c788b71296308a3d9c79308461d6e00e80c28c0b113430281908e9b29fc5468a7d11722a02302c6050eb61d3456b8ab70ecf27dc9cd474d8c0a119cc19915101861d9c2d8874c8eb71d6c56b8ab7158e1e9e24b87798eda49523adc75b0ecf5ecc564475b8f5622e4a2f8ab9093a49523a6c8b912762b9a323c9ff159118165628ae315de2b540ca848f174a1db43b984670ba345440614191805a11bc0c8857b96ba2da45be88b9169d064631184d3005a24b4956863d0322191c0cd865b203a608c2bd85d10e52423c24b849d198d17466328c710c0a31622bdc4d3190a32dc66c8cf7091e47ba237c02d15ca2b2c56c88b915f11136237844d2b46164c2bd85d116ca2d1c3e88795093a1fcc4ae9167104e0074067457b803a2a3c061857b0db35d645c245d19722164e40e95648af753b423c84e18fa24894217448389e6403a226c46f090611345458a7d103a454426ec9e10185120e25694ec88df00b42378b5d167e120c5be446f805a11bc26e87cd2ff611e406689d509c2321468d8d1530f62fa41a48e4e89c31f4491287d126ae1fd43948c6489bb00b455d8ad915f2120e3ca849d0fa248940b9446f8f5611bc3e684792d8a00b47f2925508fb00b47fd8cb719b23464211c4050845113653f8a8d14fa113453d446f805a2b2c55d8ad915f211363b6849d136d089e3d38226887f1d943b5923d05d5108600b80ed1fbd102e09e837f25ed0fd63e897f087a71324c0e834b925a151cc0f41c983b621fa098c7092e5901ae306876b100500b601681c900d604c423782eb0af61394ade41ff827a27d20eac5b10ab907260e8802d09c21dac306876703920d2c0ea862303fe0fd41e992eb24de1464b7f8b1316a61c7c2d2856b08425ad21fac7a50996058c52086232ac261aa0ffc46f005a5ae43db41d58696072423784e103aa00b43b5876700d6102c26595b714fa25a44b383f5150206543e997451296254445b89092c3e29dcb97821f06ba059c1f9836b08820a1419d80e12852509c0ff96d487eb5b741fa8a768817102c53f85d12df5102e3b584cf253a03acadc85b10e9a5c6456d434b839211bc01684e10ed61d9c09887b506961d6c0b192cb0fc21b64591434b89ba0d2c51d8b672eaa2dca1a5d8691051072601684e10ed6164c0e4840b0696188c24883d3905e058cb8c8b0f16d50d2e27085930392102c23781d5005a1dac2d9876700d604c421f8a7d14f62a0423e81952e8a599475d894b12a204bc1b588b712125f7c53c961f069629dc0d781f906c60f4c1f5971914ba3ae45428a870192187c04e96f8887f0754016816b099a2754c2091cd03961c7c89880cd120e5d144aa927f20fa2af43eb8afa881711bc016876b0c1a10fc22692c30f661de43c9840b13d60d2c59e444d8c4600b40af89d50fb21134210935103120264097966517911136016876b089a120cb32444d98c6332439585a5089a4a5436a8bc88fb3188c3b5879308164d0c241c12f110110fe0ea802d090610fc53f85d10f2627aa241c02d03aa1f641a584828fb31f6455b474d8f26102c61d89eb2201120e4ea846f03aa00b42d9848315ae363c56e44838ed618343c9840b0ef227ac2418ab88393164c23784e103aa00b43b5876703921d34935926f25962c4c1fac7ed07ea587a3a6d6ff0e3e1dac3068e1b14f60d2c3f6971912aa25444a98a8524fe242449785b10b8a587c3a6850914ee1b3c9f641c988de075401681c924d61edec3487b3805a1dac53a895512a249fc48496692c3e04bc9b08b1483931dac30681c914f629fc241834b0ef107263b5860d098e067c4ea81c9019a1ecc55b87d715b91ece95587b28b2700b427085930f6e1ed431187e1105e2dca3f0c02d0c4613843b389d5002e1f844aa927f10aa59a23f0c02d0ed647c43f08a3d24d120be42a96648f6b164c27081d5005a16cc3da8aef13aa06543e9974514c2)))) (q (q (ReplayFast.packedGroup 6 0x1934098913101fa386c0ab89d5005a33c4adb8c2307ca31fa0abd1490b421e740b587d10b7218840b88583187e3c0c4a587e70eca0a8a098c0fd0c9a44c4016813113aa11cc684413193aa1f4401685e919a61fa48b388b912ba33c4918929d18fd03f601680fd1a3224943b992f281fb00b407e8e1b229233dc2d795b7032a3454642873f14ba1cac6f240fd8c9a00b4310817119b2100c8a485af1a2a03f467b819506da29746d995f1288103f63268d150c42067c94e8a9d190a1cfc395908081f3001c01681712d8a0bac0a792330f0a04d479640f186920c42003c0f1005a000c07c82e7000e207413d946124fa18f44f38d9906e1001e07e89e70a62001c59a8b2702622cda003c02d0006279c298983b005212dc003941d06b60e2c7ad86f30696275c82840fd805a000c5588ab314f22a8c25b89e7283a184436892bf03da2a9470d80fc81f303c4016800302ae03e41dfc81d0e3242d21b8cb27166e24ec599427b805a000c5598aa322a2279c49d80c281f303e413d8371166a2c9c59b8d730ef10dc6016800313ce00a416f80c30c160dc49d88c1b18ae27fc6094371805a000c01487b318550b7e016801d000509ee5588aa715661e9c55140f9805a000c07c95a313ce2cd45938b370a6204c630887910fa2562461a40f995622acc53c8aa30ef2386c24e8aa481e303c407c40fd896e413a078c0f101fa04c413d8357103a5f3213dc79d005a56dc5418b69169e2df40b1845d16f2107423c87f88263544c016813115062da45a78b7b0c4643144aa927f24ea1132098c4c9026200b45728acb15ee43144aa927f24ea0b7a07ec0f1097a03f413d835718a109ee25e802d1c362a0c31681630f3a0fec3108a1481fb03c4a7484bd005a386c5a78b7d16f61f443c8876d104e252c4a891d312121fc438f827b2c42087c07e427b86aa03f6b888b1881e30b9c13d80f106ae119c003881d22a213f40618479015603f41b887cd16950dc61b8841d16b50dc63e88773276e4d5a07ecb7316ce230c5ac4007800e03f41b88b4b16ae40f4270437186e22d945ad87d10f2243144a5895523a649fc93a80c30c9a4cc45b095bb16be18443698c3486e31e5445c8b710fa21db421192bf0fce030c308894b0c9a2dac8e995bb2b961fc2003c2e701fa2dcc5b389a9135a2d645c881950fa60db486284050f261db44a589511d360f7c45488b706e2228c2ef85e50bba11041df83e30df61a5412186b7000d03f61738beb096e03f4ad5834a88cf1d3425b8c5108ce11bc3e8849301861834aa393b112962b1c9e38ac888cf119c5704493896e507432687fb0eca4c2c3e888271296474c3f8871f0af61744957849315911746570933115b915ee25b8bef01fa513a249c46711724afc308933115ce56ec574446f896e50745718aef15aa2c340ca87d306da4f642118405218a3a6c061894b0bca184432687fb115222dc1f18b01270e594c22082112b761ce44d140f184f600b423786230af6057c0c780f10ba211e449692ad01fa18f432d85a10c0a32742498ca68c0b00b430288b919aa334c62493a08c0b00b46798cf10ee630fc8bd45d18a8e00b42e88c9c8a8f00b42a38cc7083a33522a3c02d26ae22e44ae87d919e503ce3b9882681e318140af864d01e6580423c892d0a8e03c2302c02d145a286445c8a0a81e75f6407945d1af66329a079d1490b42057c32696010b72188c0168cc713d2286c50c91d3187e05cc669878d01fa03cc30381c50a5a48ba0c7c02d196e295c66c8cf706da063c68c87731d7611e41a5418f805a336465b8cf72d86296452b815f0c9a58040788479031e22dc4f4457b805a15ea13dc27b29d260ec0168b4f16ba2df43ca87d12fae1fc438f850f16f24ec43058b7514d62ddcadd85270b56175a287c7d1005a29ac245d6cd16ed11369638b7884f70a5c226827b095650f4227848b14fe2a343ca92d314fa29fc54594430846030a245d417203911360168ad915962be454187d109864a4ca0e80cd01fa2bcc2268af50ee60e44413444d8c9a45243fd85a10eca209c9a5894a872322fc53542dfad8a2bd207cc44d0ba203e416f839100525f8c5a68b3916b22d5c24b84e0872300b46538b4f196e316424b850f196a4954b62923285bf0b7cad0812f00525f8c1c897e309162d1c3b38b7089175684097806b0eb50e465b98b912cca1d6a014c16309662f64507839100510b7e0b18623005a0b7c5b48b3f16fa135c24b8dd30ef22decbfa879d06d60fec69d8ebb0d9609a448042df8a1e066c16f848a8a1f556cbbb850f1269122e0168c8319ea125c20e96c51a2d10769d893a10bc629bc4a542df8f561de423c81308337058c311802d19ee5b0c0cd8d1b0f3a143c22f8d192fd2213c2df81270c1623249e18d0e833700b43d590c512aa49fc93a96c51a3103e62e8802d01f22b2c53e8ab515922b5444f84970c7a066c9698ad30c8e0b7c92a40f98ba2181407c8a8d14f62a0475e8a8b27021d941f2848a81f3227c0b584b30c7a06740cd81cb083a4b4c07c8aed15864e6c4ae9167104e4e8416fc7650ff6030a07cd2d30eda209c4a5895523a649fc98a92750186185c4c887fb28ae594c1578729157227441b28abf01f256ec86782de883b227c31e92d302d612cc0e5819b131626245778b0d0eda43144aa895124fe) (q (ReplayFast.packedGroup 6 0x414a13dc02d19aa04ec9b74191805a2b2c0a783fd1e51019e15887191bbe0644b66837100ce064c01687d10fd20f844a58a3719a5064615881930e3200b41b78f971596031442b936f0762419a0c7c12728c9060e158802d03065b1406292330f0a16dc7658f11281d05ce04a8007031e064413d802d02e62d3c5bc87d127621dcc079813b0bc6182c4a5895516ea474c93f87f10b9614243938b7701365b9a0b9c2b10c423f6438c80c502e63b2213dc02d04f61f44bf8894b23a6143c0338b5c84f70ac41b7864d02be5804c3d8fd9229a1c64065947f20b207941b48315142d07b60628ec883230ac40168acb0322053c1fe819b8e323ca20c8c02d229216bc2398af2831f5b1401692330f0a207c85b4173a1923f9c788845881fb416474a977b22d10256003809503260ac407e8173031e20748a880c303222a3c1fd8cba832360cc2d09151018604ec06295ed28c5063e1f18187803a030c0c9813b0ee6063ca31417381fa031456a8193030e030c7fb8172831f216c4ab962a830f007407ec0c5005a32dc0c980fd1a3204ec0b9c1b710b6255cb9040fd818a064c158864d22621c6442b8ec9030e06da04ac02d012a2b5465b8b59310e00b41f18cb6812b001c04a8173012a03f406187850ee60ac438c90b282e74544061813b3066168406295ed0c62518a07ec01d012b00b45be8af9012a03f4adb819a81fb00b457c8b7d031e064204ac15f056200b4bfd983b190a02541a380fd1a325c843b9813b12aa49fcbe28d0f188e1c641b4902681fb0334016827a812b386c0168d1b2d8a11f2004c6cf14b5001e00381cf000e05cc0f680fd00124544311881d07ca4544061881d012a2a3cc3297cb12ba493c64f85e9194102563e885b30326194c09d8773012a209a004c007003a030c1ab89e70012182c41393b11006252c09791d32b42493c60843578186188c1ab95a126e604bc0218151024e100c3e8806b08824ec43b985e30c164f045478cfa8807058c31194e909525e421abc0c306ae100c547845d0546328a22ec7d10f2201ac306876b025e296c226d3611fe1100e06183570fa2100c220ca8f083b239c65c44038ed64954a74849f2da10d5e09d93b10ee601ac30588271296474c9278a8f19bd03f60b980fd22a2030c40e84dd0fa2207487c890c81fb05cc07e8ad315461f443c8801d01861e14aa3860d0ed6252c52d925523a6128498a8ab506ae1d1481541ed800e05cc0f68ad5183a164c1f1ccc5003a2a3c0619759197507b6003817303da20741f194610186164c4f38a8f07f7142cc33871921a50f960b1879d26e6118cc098a1d24010f8e0b9881d003a43e4061814f1fee59443b98f47270a3cd20f6c00702e603f400e878503d90e46bac8cfc83db030c3b98a8f03d90dee6928d0706371f4c47341ed818604eca079857213626ecb348e3d20b903f607e8173805a05cc5658cb703da0dc4659836d193a058c9658b0f08be4b5c5de8caf025e0c6a1b8c02d06da019c64e436d8fa23a5a0f6c02d0307003465a4173805a000c0b9836d030607b218dc0731099060e0b1879d0c42019c22f92d72fd2010c0c185bf024e48fc1fc851f259623240bf8335064e0c6cb928b0f021e2cc452f86390b3507b60f6802d0fa2064c329837115ea16cc9d887730bc6182c4138af11296474c4609159264e15a455d872725022bca1b8c02d0c9a297c89885af15e217a4579436d82e607b440f87d10326194c016946124661e1417588271c1604ec04ac94b12aa230442c927f012a06da0f6c02d15f207b4016879d02c64b2c22f92d7161e2fa404781831a1e14842d486d70bda019c68c434b8a06157a0b9c02d00060d2c0b9802d1462151c1f096cd08e6334a0b9c7d1005a000c1f087e9129623bc8e9915902e6319423c81bb052e0c44a1e8cd30b5e297a1a5c1ed005a2be41a5862320ce59641b6809b0b622c3c46f81850c06584c2af436da0ce296452b8d0f0b52418c2d78d150ad60db49b09845013204bc0ae816127722bf468c80cd04f50db66878be923ee1b5c832435b801a335a0b9c7d1005a05cc3fa85e30e4e4ec466996cd19a90d2e0168a5715f2296466c840117d24d84c22809906c604bc0ae81612bc62bf408f80cd0b4216bc2d8827b1a2a343c7af8d1886231c9c47f427bad9a237c8a48d151a1e16842b5848708d623c20f6c02d001a346a09bc5a5232903e6394872718fd033ea728cf0800f001c06780f88267003c44d41318e26558a067c0cf02e24544061814f026a207479740cf8262033c5ab8b59003a030c09a806a819f04cc0988171003a030c0a78785019e183c4018137172104c6098827b03da00740618311198a328c3e889d50fd20e4465e4311826a5e6c035966124bd0a8ebd98caa84f704c413d8e1b003a030c09a82a300d62754adb8a6c85473314b328cac84f704c413d87d1003a030c2d9860f026a01ac65c8ca313aa32f4291910284f73314652979b0822497c3ad41ed89661c2489841578fa21f4c683413182e203f600e80c3029e272207cc00701f200b407e8b4f16fa1f440c68b7908e6122a07ec02d01fa32dc3e889d51962169462040fd826205c40a780fd02661f440c6815713aa56dc39f837b1e55055e3e8818d02e2053c099802d19aa22e467989d5253a344439f837b0b4a17a42f38f3a8263) (ReplayFast.packedGroup 6 0x302c3d94331866218b23f8c0c30fe1007e00f814a8eaf40443ab48c58c9a433a43ac8751e610ce62df833891870e544ce48bf9e46549245dc4651d7522ae12788aa8b2b19342ca4385870a4d543e448b984060f5402482da8fbf1f7c61e40f1a4ca03c245bc35d285922a60168b7c8ffb02446ce44998ffa541472c448189021262451c42524e1227e78a90350b86410244dc347069a2eb2371cfb71e9e095c71d454b83ca4ecc88544cb8996607437195f30a96220e3bb931c902306543e9881091031dac80d487f8f2610449e7486f825e051cb3280c28b1b1bfc2c644238f26108a436c02d15061fc45bb85570fcd216eb6c8cb490af1f4c6344855818a3b3a427c7d3032a2302426c5b11f3120ce93e863721f218849008f7102c64b2cc1548298c16458a29fc8d90a7d0ff62e0802d026a0ff2413c79d21991c264ba8708901f2df45ba8b77149a2de2401d01129a2117a3ffd51506811fee36985a711e51c3e3b5870e8ff3073c57b47f3870e23223ddc7bb2cc91fc60168b788fcf00b45ba47e1aeb2279a3eccb0d0faf073c5c847d591ce33ea3e6c611248d1eee097983c8f6f34643e887b6819f33dc06797f919e11ede68c8c411a211ed6b738d128f675b2c87d47a782e224642068cd68f1b2f9c0068b18887f1eac21f477983262da20c6c18d15ed126624c8497167d03e607c92a08ec702dc19494be8e9b2c64a708bd48e131c24a6d8cd881e716e4079470994621c2239bc81b000d1c76a5594228e1f4bcc5cd470d8faa2ab2384d4df16b91bee32881728da3133c07586d1147203242b346f18c464dca23fc79d0c4216e4326847f0efa45242a491408db31cac83446d181d626c22c4c58913b11b0e48c84088b3b16742cd85f525991a06a9d8c828bbf180c340419b8c1a066a2c5c53b2a321b92165c2cb062611ac10b4555a38a0862283c58b0a0d1476363832b0bbd0e2e094838a8a0f427c734853921291416282850714e513762aa80470dde482c755851c880f13742038fac8ca7073c06a46478d4617962f295248c671b1c19584a285df0bbc3b1441d883a3db4728825b2049179636094f500de17922efc5df094511ae338867308d608d2318c26320cd18be12c90668757534c43e883f075518b635d85912251018e031895a89bb101c26e8f6c8c0b016c91345ed8496419a252c70f0e7e128ca5584a48bcf1e649ae8323101d0ff61fe8aca88771aec89443d987b210ec66345e580da477a2efc6c728e6177c11a45e38d821ffa2efc019173238b22eec6a3235517468c28dc08b9708fc83344e185fe3fca121c4e10486419411f8f948b6f3e041208fb48b17162c84b853b1ccd162e29a85371cd5090e12184e08af73e5471482631f011066532841508322bda121c24d04863e022bac233046219c4007820a8a8f17dcc12450f901a1ee460344fd8b72220a270cfbf1e9a09647da44c98e161aec35184c90e7913761208e5089931cdc00b81e5065e4e72249c6bb0945122e35d86c30f950aa615882a888fb1a8c8c5446f859a3f8a235c0190555119e35d86a30de1118e29c94f288bf25041fc445d8ed6030a22cc9f31aa111066f58dd50b8635b2177cee505de0bb4778441d883a38a41308f94883b09541298e6a880f6214129823d1c71100e298851a87f70794890870c87cb0c6438582c985924eaa1f1c55906e10f7635482d52ae90efe16394aa873302940f8805d22250dc635d8275226d0dbe353934086db0f74959432d96ea5da468743118b224daa15dc0eb099e3aa2151c15f0c5d09ee15d8ecc837f2e3c36c8b9083371e443e88a0c8323524c689418d801a2a0a0c3cb19081e2d720c1d669120638f442d8951036e18ccaa340fd8ad61c9c2d280fc82e704d42d9819527fe252c4aa88c110b249fc0db8575206504ee679876b19e903f6328886e8053052c601966a800f001c0148171056203f4158871902ee419a07ec71901fa48440f640fd8562066a079d77b080d02563e8818c811b073c5bd40819ef6081c027818480cf0ac407e4029812a001c03380290102188c0b9881d22a260cc1f285a1011a61943e897f11296474c2c5924f194102368a880c30276064c04680f282e7061c00e80c3151e1f4422e841c811b255442c94628103020440e808d0fa20314bf8895511d6454487c80c30b022b32046c081103a0ac400e80c3029e1c6409d8f4281030ac40468ad30fa21e44bf8894b11de474c00e87f32c4e030c3c281bb156a1dac38c8efb06220202046c01d0186053c3c2817280530234311801d030600a440e83e503222d2c3ca87d1018a4b3cc328b528053030c3c2802916ae5d645478b5080530ac438c95a3005242cc9e4876b0545064615887190321060e00e818283234b4c31e881d0562057cad18e4b037e3a7c0e28f1120020cb4a3f418385621c64061813b0c461dcc0c1881d07ca3d0c878908527ee5eb47ee8fa683070ac43c28f411e22031476d408d856200741df80c3029e1e140b9896b15a625b453e87d10f221dac3069255018a5d6452d92cf08f22b3436786d5159e50744a3808d152105ce158871902761dcc7a04067812a001c0b982b1005a060c38c8067032209ec1b680c5193a3b247f397e884f70ac41b781930fa21fa41f0895510b209ea1b7d2cb25ae117cbf490671ef6049c1abcf970732))) (q (ReplayFast.packedGroup 6 0xfae0168bac83fb11ec73c91db03f90e9e70b8ea104b63b621c8ce931d5a0964758436581720d021b0d0592a563d92079c0f32ef619242c68714837f0f1c2ec41318d46451202fc36500be53b425684b70976108409883eb003a030c4e184ff08f202ac2598391074e06fc09a836123b22694666895b17b90d8600e80c30722017ca7684bb095a12dc259847906ca13fc4e1842102620fac1d381bf026a2754055836105325994212898286c3341c4088d2a837f06fc1b0899313fe2a520dfcb0d037e2a7a1c8c36500be53b425684b70976108409883eb003a030c4e184ff08f20e421f5d83d11d2057c31192692f7a0264555810110690e4639b893f0f2d04c633c81e10d0e04c20d2c3490ea1055e2d287a70e4e24a43a540f18b521b5cc29405f8b26017a05cc0ef14c5025e0c9976680bf0d9436f805f01e2025c00e84f5018602e42588157034a2dc45c88a8b08ca1bea0d2c1a5039e0d86561876715d902e605c8361172102e60d281cf13462b8204bc75b01e2017c36f844d06ca13d405c94e908f2025c31a87d906d62a2c4b38b6486d71f643e885c106d60dec0e787d111ce2bfa1bdd1310c721cea1b5c193039e2b0c4e78b04834b073c58640f180be1b7c22683652f4e13d400e8fd90186240c2c480f1034a12c4ad086f1025e01cc0ab837b0c6a21e461188e71296272c645436196e25ecc5b241a582ae1f54473898481e3188c412801d12063f642c4836509ea11e406897a7095612a409688230056578c14e82db05c20814b2c91230e260f143818c21030a02fc0aa8073019a03dc0d2836116ca2d1c0788b2086c31f440c981bd10ca25949ab91e918d906966928aa11a55017e36f844d06ca007427a80c308f2017c25884a9034a0dac1b2836086d718341b589ff1316476409a973286d70dac54f828917bd0dae3b5836b158a2bbc1a484650daa26b481241a586ca13d402f84a9003a030c23c86df2f4e56840a9c12f10de47641c8405f803a030c1b284f5089a1b7c02f81a509b611e41f58153025e59942d191d91d5e104457743eb87d627fc4c991d9026a2a521f5c299037e0dae1448974837f4f64577853d15c5069602f801d06ca13d423c86df089a12ac04b80c30ed624940df409786ca13d42559565003a07e43fe80970afe5e7c9818c8d034906fe0618299037e2a344b98b66853359345e98a9f0822497a0dfc365039e2b8c562840f297a0d24440405f803a030c1b284f508f2113436f805f09b600744818fd90b125e9c06181bf130e264c1c841bf803a030c3b58623104a240c7ec836510de22ec610818506d6057427d93a52bc60a648d382e080bf188c412801d12063f6406897a706ca13d423c812d104600acaf1829d05b60b8410296590e26448c38183c5017e308406681550ed658d40df8193037a217c88d916700be59a21b0c1f907d60d8236fc81b2ac911361b284ff06ca007440d84f5018625c42268b57000e119465584a9117225740e781b122362b4cbd393df1971113600e881b01860d9427a847912e2113400388cb12d9113630697a712de47644c5812f0899088e36f822287e70dfc1f94901911a3c7a451c6151145235e7de8e4304ae3d5a45ccb571946493c66246e18dc2106c2008b648dc32d2c2078b56874f07e448086e12f3e06941d388d686c307e41b083d5135e51f4646977911725a3497743ebac960facab1415383f2054c0d2969292e3206c49f490d872e468c1d1479788ca25fc65591d919591b86bcf86eb2d8224320e0c7970f95025e0fc83610382555404b857f2f3e12ac14b940d2156054a2bfc67125463234acc41c183f20d840e081a528ea0e9c9de84ab281a31ac2bf43a78dc2187c2a68097191a05344cd83a70246181a4b6c97112d902260449860935f0f5409383ce8b6f16dc72e49ad9e2640aa440c0c31e2622024d5c49b0802317a4d4c23f1c65269e7d1907f04ae3a1a4d2c9f72651268ebd98aec81e3127439480f093432144c14486f88ca21bc003499d89ea13fc40d84da9327183436a898a93231f6c4118454931f17d4b9d498b8f221dacbb2842e931301d473b4987af4e5d645eb49859a4a5ecc66f473b8b624a0439d93749307260c09a8eaf30da333a4c1d2bb15dd25fe82b8fec92eb073c5b949738daa16d2295c5990b3614ac251496d92da2b524b8c1cf16b125be65d9759198925b6061896b829e4e324b4c60f0b91259e5a3895b924e1274c41493f88ea001a012c02500320044010893e92af3fc45e286d71971254e23b87ec92770f5449d83d0927f0e04ac045d9878a45cc2ec493b878a610a49ac76b124924b60a18185008a010c1ea4925a3b206c492a434b8a4e251c1a549218e524c9a078c0f12461229e0a3877d114e45cc1ea491983ce4a42428c7bd10a11fae0af87eb039524561c993a48dc7084c37145a3999a4764667431d863a168a487c00f0036007a486c6732ac5241e70b8ec304c63b62481c1e70cf207843458781079d240633e92a3290923fe30181c691f700b42328ae491ef00b42328cf491e700b42328cf291d700b4a6448d9805a119467748d7a8ea4ef2466c02d08ca331a465c1b123b11c76263871c8f673de4836471d89ee1c74c0d47a78b4a61da0c3d0d9030d191e1348646883308ec20c4551ace61542282c505286d107e20f87a68c5b) (q (ReplayFast.packedGroup 6 0x42820f5c04b00be16bcaa680ca82971bcc3c282e90052255a06ec05f08c2052c3148825030a03741af92d7047608c495881e90e3207ac11fc2c51cc608fc72042c584ae09047dd41eb9c623d541258f8883d31b9c637414b88c203741af823b00be052c0688f1d03d21bcc45f8627161e180c1b0952f03d60b1430c8e29047e38e2162c23b00be0b1412b824b0e2e3d52162c23b00be000c16582c50e2e38c2165ce0f047e38420f5c23b0b6e0b2c0f58e1286c30444af042cb847607ac74c82411d4507ae02f8003058a1c5c7c441e981ba07a4279814b08c20d7c11d805f00060d840f58391074e093c12d857b1f063d2c0f187eb07ee3a6415e964505963d721fbc1030bbe520c77043a79c4e397415c82c51c8e384c7479644872307ac1b080dd03d213cc0a584610476017c0018e2b04c609641268e291c42078c3f58e310596388c15e8e0f0206044470c9087290507ae1b080dd03d213cc230814b030a4ac4068835f0476017c10581eb0d520e44131824d1c810e467dd824f1cc50d860a580d108c208ec02f8361290e082c3548fd11d06092c83d436181ba0d7c11d839106c208c21c8c4610de107ae1e297f30ae907a602f823b01ba0d7c0a5846108e2034410586a300063e6408880c5120d052e0f4846101ba0d7c11d805f0006020423884f3072215ec0f5814b20ca095c735414b80be08ec040814b12ad09ee0c2805f003a3c420f4c0dd04f604441c88461210e0e440f4805f088a000a13dc39103d2118406e805f00060e9c13d84f3088a052e230818501ba0d7c11d805f2726508492b85cf02962ee438c86d52c8a2d5c4d58e2a874f08ec02f800322ae3b549429567088909ee11d83a704f611341628e331ed2093c1658f56872308ec54786f283d3118406e835f0476017c001839107ee07a4a388fa283d307a480190e90e0a0b221fbc46101ba0d7c11d805f000602041fb82b90d0a095cb228e8f1fd11a167418e8f1c990fde00b801501ba13cc230818500924b1402f823b01024ac40818f871f3a3b8c0dd86e102c64dcc1fb861d031d0e4611d805f000602041748391057a0b147b18e2f1f0e0b2c1258f5288c31004230439184763b1c74e8ebf057208fc1c882cb1d49118606e809b0226043411d8ba1003a1bcc4f1846121ae3b5c2bb90ca88c3026c11d8ba101ba11842798113020e56e4086805f00061bd442a81bb018a3a3233bc0171321118623080dc88e308ec33b88bf134e11c412c825b1cc911c69468f8e888b08ec238895688370ad471140dd8476017c06e808101a2082c35486a308361a1422290168d0b1a14122824920f51a167e8825f1f7512c602f9110888b40ec1268fb08837037411d805f0102034410586710836292c37885748837037411d805f0102034410584f50ce212c411b83618c46209206ec4f50476017c001840105ba416405897c70ce619ec06e86ed133e0c9c11984a906c10376058823b0c52209420d899f11ba03740c2441b864e08d2200c05f0e310d8602f836100050586200841b19ad052e1d18395072e43d47d2805f22fd00a61ca83a3072e049c014814a817b000c16f946920b100a6014956f002e0e5400a83a3072e049c0b08fa9005500a600b8395002a0e8c1cb812702c200ac48690f50fba00a422291c3002e17fc32586bd017a0b7a222c3a3072a0e5c8d390f48053005c00a844510460584014448189025db45be44898d4a5cfa20aca65082a2f9a196c4890659177e088810d0ac2177c16991568bbf04440868f871aea3e1430f85df063e1d0c7c545df8bbe159233fc2d304ca549a33bc8d70cee092c4d446779cca09047c7427b8cee0ae413d46779f360af4750444d9f4e42d41628edc82ef05dc0bd8e0c886f14e445543c18d6e0b8a021c26d0bc9009e021935e802b00b421b83c11416005401388df102e4682013d461002b0784013801503ce0544226839e886f24fc21b464983ca0784b388e9500050b7616e8f650005113634586790f1110de22683c18d16078401380150cf2079c21b864928c23b7c1e04649886e1a2c0f0867903ce20743c18396886f1924504805f0d0e079433c81e70e2a10da324c05f00061a1c0f281e10cf21c547b284f30955176633894528b47131c8cb4593802e07949d9458d805a316211cc05f06ce4d8404c85930b1a4ef411c86712e19164e00b8019121d1636140971704f1117602f8003051711dc003428782220b7a00bc287051641c400b86850cfe19dc38985a30dd600b452385af227d0a2e2c68287803a00b42c9828b08ba41c400b89d5050d0a2e2c99071051629522d1d0712b25164e83885a32b26164a2d1c6770d0a1c4c34490710f0243c440d8fd88b2741c452a8a512eb2291a2c6d071005a2952277c58d09da13bc833458da04e13ac80b457f902e606229ec5351ce912de75982e185c2000a256c4ad20850b4616891b6896733cc2858cee85c706ec24242df85c651fc001422b86fa0f3c25e822b2caa1b9a001c2df005a000c8a8802d13ce14c400182df306612cc40e84ff26da0444285909d03663b4a16fc4b705be12cc4f3853d063630ca29ec4b313ce00b40018fff11fa314a25bc7e105be12ce01680c3000512b685a82b5201112ae85a8fa70572402223dc02d19e911360168a0a884b00b44df429f83ca0a7a210c02d1631) (ReplayFast.packedGroup 6 0x129615884a488d70ac4235450f8562143a3d1c2b12a391e5e158952687f70ac41fd478f8562483a3c1c78f00051d6e15889488eaf27640014751ade6000a2b7c56f0005125624a800287ef0fdc001473b85623e4239bc2b11fcd1c6e158952a8e330ac4c314209856208222b6c56d00051c5e15891ca8e2b0ac4aba470d85624b9a382c2b125151bee158962c8dc30ac49c746df948a000a368d71500051b26ba180028d8b5cdc001439b8736000a35ec90500051a3697280028d170ac4b18436b86d6000a344c2b12a3d1a161589528845b08b40014619856254b22efc2b11fc5176e158946e8b9f0ac4a3645c5856252aa2dbc2b12775163e15893f68b130ac48c7457b85621b222bac2b122ad159e158915286d30ac488742d985b2000a16ac2d5000507ee0fd80028407080c001420f8562083a166c2cd00050b4e1698002859f0b3c00142c7858e000a14dc29b000507e60fc800284170ac410542078562081a1b1c2b106d10d661ac800281970ac406542ad85620ab2155c2b105550b961728002840b081400142db85b6000a1aac36300050a761aa8002852f0a5c00140c7818e000a064c0c9000502ce14e800280cf019c05980028a9724044304525897a58ea27dd21f005513d61e487c889e71b043d144f1a0ce1eb485444db896a227c1618ed11db6170c74844cb8bea180c30088c8897705ec0eb44b59e5242642e190b284571c2c0574017802e08aa14fc017053d03d600b80f48963005cba844a9802e132a250c0170a95120e00b880288e3005c36843fb802e0fea22fc01708bd118600b8ad088bb005c278443d802e10f2150c0170541111600b875687ef005c2c443c9802e48621dcc0170791007e00b801e81ef005c07b43a7802e30b21c8c017305d0e1600b86c486f7005cb984373802e3f321b5c0172bc50d8600b894085d3005c41142cb802e4b12153c0170acd0a9600b85248533005c60a427b802e385211cc01709f5080600b925a83db005c92441eb802e484a0e0c0172241066e00b910a8263005c89140af802e1a32015c017005502ae0bd906680d7017c0018477015e01ac1af80ab0e7e0d9c38c819b026260ca0cdc4770de643f4098c11103d902be055801d0186020402f800321f216c440e8719015e11dc09890a10b4a2c1a098c4770e1e42842d28d2a815f007403580ab21f220742d880c300be1c641af873f000611dc87e90b10d9e1ca439380af192102ae0358367003a16bcc19837b0b5e60cc0358367003a030c040805f00061bcc38c80ab026244fc5808135018a11dc0c1413197fa2c340788d248157017c0018081003a030c03583670b5e60cc1af89d50de61c64055813108ee42a437a84a106d504c6098913f30da2a62098c6d5015f11dc0cd40ab8de602ac05786d7227e2ed2057cbaf0daa322a055c477215101ae00e80c3010213fc27a89c301561174098806b015e017c001847703820a645fe41c180be000c1a6848320561dac676840d161901ae27a84791386020402f806b000504c602f964b0e3604c40e086ad0416549c00897c7096d070602f800303d64162098c05f000651f49fb97c71ec902ae27a847913860074061808100be000c055806bac0e2fd4254813100d624d4576870d158501ae23b8135039e01ac5a38b9d16e104c623b8131158a2e7457741318e1e1f5a055c01d018604c404089c309ea11e402f800303822c340e78b91211202ac5ce8d068383017c0018477010218343b5870f12a64f644aa895124fe24242e28c5b0f5e142458086cf013a28120a9c13510fd04c600e80c309ea270c04080af88f2017c00187d12fe2252c49a91d326ae1fd45708729039e02ac5b2408181020d9c05784f5026207046fb809902a5070696580808263005c040862326b6057402f8719011202641b38003015e13d425c97a508ba034405c95c520be3d94098833f04d211dc0a5d02701bb42c43a290a8815f02bc2ed801701020264886815d0c52022496b92b106ce5e949b0805f04721ff49de8201104600ac1e293f72e0e0e141528456815f005c0408099084e4d8409783672f4a017c0018623151e00746fb92cb09fe13d42ed808926b61c6406182390ffa4ef40ae8823078a00ac1b985af0cae0ee425b84570182277c3e7873f08ee0bbc0c188e71915020600e80af0296017c27a862309f2209438c881d08ba03444818080815f017c38c80af09e603720a9c8e909b5052e02f87192f1a12ec25c84af096a206c4ce80dd9f3204440a540af89ea11e427f80dd00be000c4e18a8f003a206c06184770c6a1dac92a975917e1020600b80dd06be0d9c040801d0186052c088810d030a04f401580af0162307c3118a8f0de2196c7cc983309e6206ca1e8ba902a618d20a5c05f2fce000a040c081021a09ea040c05f06ce020400181c1030a026c00e95a118422e840a541c1825e017c1af836701020b7c06e801d1f52054415382ab02ba049409386730cf61a0c58793d70f121bbc27984af072e188c0e097aa83d7017c00183d52d76592c2588f64826304c4025805f06be0d9c088810d0416263c33886730196553439e413180be13fc27a8805059607ac39f833513862a3c09882e90ce2549c04c828085d31ce43399527013244e2165c05f08ee000a0f5c05f0e3207ac2c7898f2a3e260485482c58e92))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2f986c12a6e0c7c4fe952526e605320dac5fb0be61574089856282430eb401e83c5079617ec2f981b5039a158c1ee83ad007a0f2c1e281b5039a04846f081c9008a458400041cd8d461c120e4c3ad007a372c1e28db91b0e0f6c2fe85ff07f20f2c2fd85f30ac61f246ad8dfd04e2254c5e841b5824200f40da893b0392355a0dac5f3036a17ec4b741c99bc20b0c6d541b5807a013c2dc85bf0bfe1a8c10598110299048601e804f03c217ec2f981210dc2232c05883bb020a043c3ee856304d21a12090c03d0bf617cc49d812104e60f742b14121807a24ec1d683c5079607842de81211baa37ac6d38db50a021a5c3aa81b50d12028c15282691a72379c37b8d7f039207320dac5fb0be606d2090c5fb0be604840dac96d0ac5048601e893b075a0f140f086430c8217ec2fe85ff0be61a2497080a304d2157ca4581050002115c19f82b51b4236b46bc983f1aba10e41868c62808b0af46ab403d92e600f402283dd1ad2369c09082d912e904861d681b5078e00f402283dd1b42369c35681e10c8617ec2fe85ff0f461a241338d7907f260fc38b8dad0d9a16ec0988001056e10e418091b1067e318a022c03d036a1ab402287151b5501161d681b5007a07e420d96471b5500f61d681b5078e07842df834512e60e840008045007a22fc1d7408b89d2097c5ea403d83c246c40ee82d913ba0ad434482671ada37546ee8db51ac635fc01e8501024202a441681f0808b190432183ad036a0f1c1d08457000225cc02289f3068a18fc2dc85bf0bfa17fc6a68d4f08b2351425b82b7087213a420081f919e62f5409a85c304be2b942418d6707f2355404580bf066653d21d0c97313e606d435685fb0bfa46ec6ab85bb059e0e843d182670e2e1b32370c5fb0be63ee40868562836b06d42d883bb83c216fc2fd85f30abe157434483af810e0daa0dac1b512e5085e10b82d5057a00020dac3ad08360f7422c84010c8619042dc802d036a0eec1d781f9059e2f94479845706fa170c4c68d4a8b8727cc6a7825f048a3554a838d46877727cc1dd441b91da355a1ddcd450b86354a1d7c0c508ee35420dacd711ab206d46f543ad8bf617cc1d68fc903a90eb61d7805f0be617ec2b186a31802106c37090750b7225fc1d6802d094632cc09a81b31a890ebe2f985fb0ac61a8c20d89710dc216f42dc8209056e1ba400087872916136c17543ad875e35c41d68dce875f0ebc1dd8d6a92ff16e422085d1101525d60da8d4a92e325c44b9c5f30bf616c42af49718bf617cc7e481130ab925be04e85628dc3012c0f085fb0be625bc2b1855f234a1a8c13486e1020a031c3ee496f8bf617cc7e4896d821e157215bc2b71aa20ad46a542b7857a0adc6d3480b818600b457a44a3805a2b2a20dc04f2efd0afe18c84a28573202cb4a42b385660ae44b6817508363892159c2bf056605d478642b39c8a0acc72442bf9e0a05d471442b9857e0ae4785496d9dfe0ad477e43a5828e0e924b3c26314e125963a487431ece40a415c8f74872f0e541cb91d7074514b68828995074d03ee29680fb0b310b066e082c11bd5255e76b8ec1049a3a9a4a9cdcb049a361a4a4d067049a3f023eec5ff0bf616fc3ee4941a15218c4736493b8d52013c105444d889a1c6e6cf806a889b1134255c81b00d5113602f806b06be3ffc8e4844d0e3612aa3d9c7b31dba0af47f54925818632ca48ccf7f000d163648c8ab50102163248cc02d18b201ac8fe81cf167116069ef93090b01243e40b935c8a4b0a5c29247df839208721a1c5b10c3e026c1a1447186b211c227ac7df09e9005e3ce80168b471f6c2d1490d8c3637b2001c3550005241e30f9756920b523c16e48b781ce22da1b6c24d06d9240e00e800c87330bcc1cc4901810200320fbc03f03ed21e60f188788457079411548dda1fe005216dce9505b51f7e48c8014838312f41c081c108a61f7c1c480ae91af079c3ae80ae8eb319343f8417388ca05ca00fc015003d126611d84988e0b2464382444582d6111237ed6fd22de4d9c172d05905c91b0e31d8758883f00b468444098d861bf420f84089197000445fcde1056a36aa45dc4e92991107e20f8af68b2700b42c948b9805a3432455c395127d227e016893f196d1f76038802a8a4b12f4c0e85250fba113a336c4bd23e5164e49f8b4e80c301842c94415825a00aa127d2b923b108fea438415047e093c1318f4a882b08fca438e27049a38821bac4151ec108061009548801745ac8da837506ee002c336829291031be4054974e90f302b4034802a8c530ba422b422b8d7608aa20cc1630f3a18a44cb4415872a106420a44dd8d421372437c62926c2574487a4865a962450242ac2511cad0ef67b48f0f077a402a41acf771e2e0ef48234803963a200c12d8f6a90470d041f3833e903b0274a82480384c22c72013c603004d1ff60168352827f04fc015434b813618a42d6834a8feb017c1f5451d8c66201428e47eb806607ba3f0c02d194d1bee35186fb0dc212da3eec38700551f6638582aa8fab0e9c0e246e78dce1dec1e741bf8c361df43ea83d107aa1ba40df42b1856245e205ec2b101791c76158871c83d30ac4a384133856207a2001c13300050a7e14f800281e70ac407947d7a81a000a3eac2b112750096012800280bf017c00147cfaee6000a238c4710005) (q (ReplayFast.packedGroup 6 0x1e638586ff05b901c640b926d121e46ac8fd85dd0ce60b741978904807307940f088170c4200e471b82dc807307940f088170c42198471b8286801712ac27c400180160434213800b0b7216fcbbc80390002109c2dc8056801700e400085b900e2002c83a80579e42202a005c5b9001645c401c811300ad01c62dc800b22e200e402b8113009e01e202bcbab1aad00e631b85f3076e17f42ff82d500fa24ec132804f07ba07842fd85f300ae01c4511803880fb0f74354808b0ba2028c03e82171a9d028e03e83dd0ba20f74354821702ed022e1ee9075000216e44054001ac7e000203cc5b90b7e109c0a640398c8618fc01c407184ca09cc16a85fb0bfa16ec2ed86cc80af0b5434583c50c861904a458456807302fc3ee4001800216e40059171007232246a440458e760b4a01cc5b90b7e013c1e28150800336e40228de10072000420d91611b0e01e46e583db058e077c2dc800b22e237d4280858f1c0a1a5c3aa805708664704450882b10f620c403886f70b12359203cc5bd0d721adc7018dfd0d4608aa038cd8700ba002c2fe85f3043a086c186823b12a6380c09984671bf9015e3aa83db0bb61c647018d650d720c3402e821d0fbe21dc37b91650552470418a84351be100e66f08db91b9616e400591711bea190c3208285007210e422b805f09d612ca022c05705a6012c0f086430c8216fc2fd85ff08ae01148b080b10ce600ac38a810300e1015e16980570b1e17f42f98fb90f9201e400082d30b7236e46f08e05087211b409d84ab1c11015e03c80011f7216e40059171011641d46fa8dcb1ade36e46fe8d3f0a7205e402b843915cd022e169969707a216da03cc2d3009607848b080b1123e1c6433987150fb9015e7dc85b9001645c42fe85ff1b8211046ea8db51bba1ab4b4b867f20ea34e42e883f91afe14e41ed8ada808b190c320845708a60c54164403d818633ca01cc0451bc1002e26f81b50242002c00082cf1b560eb401e8dcb1bc213a41e58e050bfa17fc1e2803907f2359c0fc805f0b72147470180572a82097c2798dfc80af06d4090800b00020b3c6d583ad007a372c6f084e9078a00e46b385fd0bfe0fe419381f900be0f2c2f987c90dba5edc5258d651a7e0bec12e8bac80170eb401e83c500720f5c0da8121040a017c1e5839503c2190c320828508ae015c0058dc11b9e372c6d88755087207341bb80a310563734443897a80af36bc6d38da11b561d5421c82d906ee352c41580a7110e46cc149400b8c82190c1d6803d078a0a1422b85fd007204840fc83cb009e0e5429881e10be6002c6f082d900ae1f246ee825f0581015e14285fd0bfe0fe46b386430c7e16fc05186c102fe02fc24181dc801717f42ff83f907ae017c02781e10b7217cc274800b1b7a36e416c80570f9236dc12f954080af0a142fe85ff07f2359c321863f0b7e028c3608dbb02fe1be405f84830495002e274805f0b7216fc21c808b19e6002c458814d02e210ac3d5876b1bfe545c7024039836a0eb4090820503f2017c01e83c50796078432186410b72015c000845700720b646f08e051b56372c6dc84e908720f64045813b198e37c46fe86dd07b62244a9b4057836a0eb4090820503f2017c01e83c5009e0b3c6f08dab1b9636e427480570cd6361a02bc5bd0b7e17ec2f9822d2a4a53dc2b14039836a0eb409081f900be00f41e283cb0a62078432186410bf617f42ff85f3050a0b8422b81c9015e37046a78da31b8a36c40538039087207340518fb32a4a543ca838dcd1ac20b9c02b8d3710a62214444883b1096194c03c41cd9b9e16e42fe85f30f9213b409d40af83c20eb401e83cb078a04840fc81b503920a1417082050a6217ec2f981cd015e158cb2c9504815f1904321828508ae017c0f085bd01461b047d995252a1e541c05782e700ae1bdc0ee84e9049610e40ed8bd504ba350a125cd351abe0974a6341dd9baa354469c8de71ac600e4053825d10a65484a7941db8c7e17ec2cf81dd051e221441d81db1aa234e412e922683b7017c2dc84e919e233cc5ea8a2f0ee21da412e891d0e4a35020e6c1e1075a00f41e583c5024207e40da81c9050a0b841ca85311b5e36a46d38da11a961d5401c8439039a028c7d9950f2a0e36b46ae80571a662204442889d10760ddc913840d00f107361d681b51b4e00f41e28da108720f2c6d781210c82190c142845700be16e42fe85f30f9200b409d41c98c82190c142845700be17f42f981c90f92073401681db054a369a0edcd310b7222ecaa08dea839b17f42f987c90c82190c14284570b7237046d18dcf1b9236c46be843904922f6c3b58bdc83930a14170805f014607242ac81cd1a9e368c6e28dcf1b6235f46e680a70a021a5c3aa86f903b6222c42941cd839a1904321828508ae0a9412582671a8d0a963208643050a115cc1f88cc84cf1904321828508ae092c6c085771b05092e12288ba839b369c6f387471bb1072612581c91b4e35446bf8d39039a379a125cd4f1b4635f469b8dcd039b029c12384488393017c0e486410c860a1422b8439005a2f54663983f07b6097469741c99b4234d46bd8dbb09d21aaa0dac3ad024208140fc803d078a013c0f086430c8217f42ff82d3058e0b540008457036a07241fc8de11b9636e46ab8d8708720f6c5e48bab0496156469f41c98b72) (ReplayFast.packedGroup 6 0x1bf2085d0a10102409c3a390b1027e426485a84ab005a042c0f7801f0aee169410b8ec9001a04043da4217810242d485090270e8e42c4255813f021644c40f788050c7a187c01690990aee169476481012dce157c47f8b7683df00b48548081204e0d0c40f86e9066e419c7e08245152e2fa40e78157084203b45f1410b805a45248508081027e42a481387472162426485a84ab1bbe378c0df810b102e542c0c985a91a1e5bdc3e885731215042e0858216837f03b40759455102e1cfa085c0810a6e14d473690a902021bcc13a82e4810342d4156828b1f2e06fc18b810b2142041c7368081095642a41b1825b0576016c7e0833721f90206156828b1f2e06fc0838e6d02063b24017810b2f6e3f0402d8241057a017c17085310c0a20dc41c822f10d607bc87986630d32535c85983d70f7e020483342e18de61efc83390b3299e538c60742bd862e16241b198332d110ab61458f97037e041c73681031d9200bc085823b06aa171438c90b121fa47b47e0906700b61ae4a678837045e0c2ca6b908d07b6110c829428b837e040c764810b21420b1c1df8577213215d413990fc837f040c764810b214206fc104c577213107860058362837f040c16f810b031745248b7416f848a419a065c04d019501ae29885390a364262005c00b00d504660a788c281eb0d3c44d40bb829a4e9205bc69f07f6235c22940578416082402783d106fa015a000c001216a02dc804400185be12dc139862106c61a8c10586fb0d12015c336929d0176004c0078001125a44c40b786bf101102ee32b943d0642045a05bc2bd1db9015e05b8209037e1a8c10585750d12015c23b84b480af24b402b40b78d461a240f08273096e159c0c585bd0d060ab400880bb016e083c1e887610c96046432b862101e9062e0c583d10515062e34486e904e60bdc17087c122e2136c8c383390726062c1804339825245b4180ce1f10150bde351861b121a06fc3ad42e188ee42d203ec07d05c10876401821c85c3521c170844b1c4d0b8612d89bc85ab14c494d42cf874e565a164d1e3051d0b0e17b81bb09ce2cfa160c01f000d0aee019858a85730d541ac87f4856f1e74070833301720d84a7542b581ce08a419f42b1a046305c81442a98cf21a1c38980c4854b17dc9bd428b803e0a2a07ac6a301e90a4e2d8851a8263185c32682970fae510c1c4838728821654a2491d502610a1e1c9838f0166080c01542678562176c172426384c639cc85c85392179098e1318e710a7642ea131c5370a79097e1c1802a84b31c2c8e3424da0ce097c854413f8e92409a044c13f0c3a0222125c2af1c5a229211fcec10aee41ca038c69300e101f6a43825900f908b6400971a843b3984a598e26842f22e400687e6840b0bfc21b41ed80b614e401a807b068e144441b41dd80b6199cc23400b9036002a0edc1950ef104fe0a2813e839b012c351820e8393057c8ae41b584d213ca0bcc02d1a2d05de37a800d11721b5c016878c82e35cac32d8621031905862d981ad01f9055e3e881568267320c67a84971a3501c629c86b700e21b6a098c2df096e163c14e9496824321f442594dc81eb0f243e340c583c2079416e40c388ee472485040af9b2a1fda053c2ad06b20aba051c64d22625b346588caf0a46169c2b585e9196e007c65a885b1a3e184472a85092ade518440f864d0b7232d4a239131001a32bc5a792450a8a3dfa045c0f50e0d02060408413082e0ffc5e8408182c22f9c2028bca80fb09341318e2080e314e4491883f0c090076349869121a1002e00e85f70f4a17f402f801f21f21c6c1b3835f0cc21bccb3b84010222029c02f871b003a17dc33081110cba18e43d2879f003e002c15c8807080243e41b386f31ffe028c1af844d0c321c443d986ad03d9007600f807121f21c6c1b386f30802007422686ad00f9007603886710e360d7c1b38eeb0466100487c801f0de619cc045801d0d5a0b7c086823f0c690076200871b21f2007c1b386f31dd6007404080710cea585c02f80af26ce1ac439b878f122a07a2057c0710ce21c6c1af83671dd608cc20090f9003e1bcc02f80a78c6a03144ab408bac2e017c04595870551028e040801d11b901c603884fe80fb421487887ad21d101c6226807d00e1022eb0b805f0bb6204c25c850e80fb017c1b3879680e3017c2009590807311d47bf401f81160ea438d8621102e38dc04593470f32007cc1890f905762754a5b863b121e231c2ec878900721f2c2648071095a07e201cc0791209007e31088171c6e022c053801f05ba52dc31d926d065e243a00fc817014e4d1c01c86ad0772007c197807c803f4d1c3568817014e188471b808b007212dc00f8777138a01f200fc04b014e178440b93470f321884b9a96a90e7619f406380a3109a4d8419c801e814715fc2d88817060a243c38f80a70bc2028c43640a79402226431088171c6e022c9a380390f32029c419927d09a218f43dc88c70bb21f2c245822b05ba322409840a7b0b600b431088171c6e022c9a38765121e231c2ec8789014e2a0c5bb87f110da15ac2d281350c1e4f942d88f3901820f2c17240a7921e1c7c40b80a3805a073c87c880b15e241a4579408b902e188471b88173032205c3cc8621022216c42d794b70c76243c2f388c70bb21f2c245822b10120b7a03ed85b121d))) (q (ReplayFast.packedGroup 6 0x20e44358837045e4ebc0fa90a90cc609b47e094d3228e42c41f28ff2807f005c0868e6d20ce05ec00584a320ce3e5c1ab83b123ae3ca201dc03b1f2e005c0868e6d20ce00cc08890a100b63bbc02c8257299e20e44358c0f2166002c1b190b5084a031c15d81f30fd642a484c839505c21efc28183748077005c833810d1cda3e5c01981112142016c777805904ae533c41b884305ce00ec7f980a901b203542c281bb21620c8c846403b802e419c0868e6d1f2e00cc02d8eef00b2095ca678837045e0f9418990b129a63f0200bc057007600fc13c8077002e42c4813810f0e8e428201fc07700ae08ec02d8eef002e42c401d8fc129a621f4425883f10ee460c02e902705f600fc7f980a921ee03642c290a1009607b203bc03b1f82015c11d80808077016c777807f1cda016402b823b0076409c00b90b105f603143a3814b214242d41348f9705ba0b9483380330162153c255909909de05ec34d8abb00ee4d8441c808910d607d41ca818f06ad01fe02b801704de052a02bc0170296409c02b8fc102de01fc7369027002e42c43a390a1021e0206172803f096d01fe02d8eef0076409c00b90b105f6091c85a84ab01ea1fd202bc03b00b63bbc813801721620bec6f086c1046a1794a7c8647003219cc7368f9705ba0aac12987f48077005c8589027018a016c777803b1f2e0b7417287470296428485a810f095639b4129805700fe3f04193908d09ce06ec58c95b718720a9a03fc03b1f2e0b9400b90b1204e1d1c850810f1cda00cc09f405780763e5c00b814b05ca42c481387472142153c84c869b021e39b4129805b1dde016413c8f970066087c833817b00ee20e443581f51f4a0d5c1d897ad1e5100ee02d9027002e00ec7e0833f02de00fe02d8eef00ba409c00b90b105f6534c43e822f107e223c3a3814b0096015c01f868901b5015e34282cc8097428413a90671cda00fc2a79099006a533a01fc05b022900ee01d803f1d92016c7779027002e42c417d8de10e8e052c85090b5036a09a435187230c4a1efc3de85310ab23c6c736805701ba4d1201fc23b204e00fc391824c807f00ec2d8805b023500ee00b814b0096005c8589027018a37840da82690d461b0434286ef018e189485a87bd1e360d843a385492141005e81380c51bc200fc7e0807f0102191c0da826906560cd42ee84b7211a189402586850076017c06390b50f7a005c8338f1b04ba0d844288e6c802f18946f087bf0f7a419c78d84e30952005c222874c810342a403f803f1f82409c04084b703de01fc01f8fc10102016c7778ff30152409c1768e6d00b202dc19a908d09ce06ec06a884910ce12ec83340b7a04e01fc01f8fc101023fcc736805b023a02dc25b804b0bb2066414990988333409c03f803f1f8202047f98e6d00b6047405b86c70e7a1bdc2d082611dde016425b80c101520bb46ef8501006a14e403d883722d6210c410829501b2066442b40b784c2016c777805901520bb42c185ad01b245cc4239099107600d423140818d8e0cac2a9846f14965aaa03fc03f1f821b1c81380c500b63bbc16e82e500f20cac05886330af60324157805f059e01fc161979d0982423203fc03f1f820b742a9805b088d00fe813805b1dde01fc04080b71f2e0b740e68893006600fc736948d2131073627390b5235e423205bc08100b63bbc81382f3016e39b408a8247059a3fcc48d888f01b713bc1a940b780fe1a8c04080c500b637847e4837104ea0f8c043855b08fa046c85a836b0f7e2684094812307a1020603f90270102091c11e8e6d0d123e5a040c07f0d76409c062805b1dde0204736868905ba0b9403c82670162177c0878041253a0cbc85a908d0956139c0dd8b190132021454182e920ce02dcb2191491919020603f805b1dde0174039811d022a153c84c8035010202ac03b408180fe016c039811d022a153c84c86bb1dde409c179805d106e210c45e808105ba01e413385df08660cbc84684e70376129c06d87ef0b061ce2040c05b1dde017481382f3106e08bc10a83d7107a22d441c88d300e608440e68685072a419c277817b07b6020421890531e521eac1b49139168642ca06ec83f112a1ff2040c3950d46091c02d8eef05e601742c783c52166414c1ed821510ee21ec43e9165116a20fc1bc8429000a1eac89d94f280ff016c777902705e6017485481f110fa212c0408ff3015203642c182490d6e121425b82dd009608bc447883f10ee460c171908d01ba043c73690b5100a07b41a9829103a61bdc03f87390ce201aa0f6c10f1cda409c8548249042207b484c82810ae9037616290268103409c85480811cda03740f7c10f05890376813805b1dde07c443e884b05e6017476480a5073203542c181bb211a0cbc39f80cb900a42d2040c0730e16409c02d8eef03e221dc435811501620204273908d065e0aac23786e51f2d0206058805b1dde07c4117888f04920bcc1a981ed0196426202dc081204e037408481051cda12dc85a81ef06220cc44e085c50b22154c35990a9211a3f0413084e700b60bc42aa41ef81ba042473681051d9200bc04084b705ca409c6f090b1029607bc7e0813f815604fa0f7c3290c8d04fe123805b05ea1992085c76b2b6903760409027021645248b782dd05ca0134080813f0c3e5be48d486710d424dac06e413fa292) (q (ReplayFast.packedGroup 6 0xaa025d0311ca614e4817404583621602021c6d7131100fe05e8354807719cc7be4037833e130c22a403586c656dcae74033805a2f52018cf2505d500be0168a52803b51ec812823d1f29005e255881e800b05740c44001806639b4017805b1dde0164018801d2152001476480011f2e00dc05281170b4200d400b805f0dca21a44388843107e01ec82583eb0a6614e40e780d70e5624e200bc035006639b401781e1002d00d602d8005006639b4018801d21523b240008f97006e0b7c77780351f82419c0bd904b107220f44358867275e0d5c468908d037613940eb403580660074000821104fd00ce018800500020b7c02d8eef1d92029400b8113214200cc1ae826b06ce0d547e09067007e42c42ed84a50e3a00d4065908c806b0c240dd84e5167d00ce00b8113214200c4002800105be016c7778ec9014a00cc7e0803f216200d401d82be806b005c002800105be016c7778ec9014a00c408990a100663f0401f90b10632007485486b700ba3e5c01a873f007742d400b800500020b7c18c803100b63bbc255880506c6423418482b8806b19f4338869503ca00dc05285830532129402f92f910d221cc421891101ae16a400686da8067005c089801d006900c600e90a9000218bc7cb401d80023e5c01d8e6d003a095c833401d80660074338801700623f04136823300b6001400082df0ce608d400c80a724b211ac02f803b1cda1a8484c8ec91f2e3bbc0f98871107e10840e7904a806300ec7368033003a1a7c85980011f2e00c44358c0f20cd00c602d8eef000a3b240008f97007639b41208839006100ee00b80330226428400e86a1213200142bb8ec88067001476480011f2e0b7c02d8eef014a005c18c831321623f040178e6d022642842e5803e805f016c777800500020b7c00b83131f82017418a908d063242c41738f971d920294120812129990076002800105be005c6f080431f82007411d835504ee39b4833802f2162124c35d80bd2252251c00f86ea805f016c777800507563b2200ecde1002e010c7e080011f2e172c00b802f1cda044c8508de100863f04002800105be016c7778ec9014a00fc00e90b0805f016c7778de1002e010c7e080011f2e00147648241005e42c4a69887d107e00c6055904a805f000400282df003b124c00f918a8003378402b80010d46191c0188fc08003015c022804b000a3b2401d8e6d005e016c777805900663ca4027801d002e42a400080311f820994a809497041a0f5c859839520ce13c4038806b00f501c60528837107a210c45a80d7039e10b2000c057008a00040028ec90d5e42642bb85af2141015e02580051d9200ec736802f00b63bbc02c80331e52013c00e80a5002e0b9c1ac835d01b2082c2ba88470d46426441d90a90a7201ea025c03b1cda00cc794804f003a0014764801700b63bbc2c18001216201141ac835d0416081c2c785750d1e1a8c1e290b320ce4264854905302f6140435a81df0eaa412c390866e808b42c401d8e6d000a3b2402d8eef008a3f04018830d0d5e1a8c84c843721510116858801d002e016c777826522c23fcc18390b509560faa000c0331e52013c00b8de1008a176439f88c700623f041329161000253643638731292e083400d806d00de1b2c1e2816d100a1f148958623017500c600b804b06aa00c2025c0051d9200ec736802f00b63bbc02c80331e52013c00e80170416163c107827321660e541e2906709e242a482980710d6e1a441ed87552132086c0ee88770a62244c3ba9170808b00ec73680331e52013c0028ec9002e016c777835906ba0c6418f857504163fcc7e090990d460814854403b803a016c77780051d92029400b8113214200ec7e0803f2162012c022858300ae3fcc03b835906461a2484683c1215101de00b803b1f8209c40184057990e0c6433891288097016c77780051d92029400e80170226428401d8fc1007e42c413882e705fe0c247f9908d058e173c25284af06c5011602d8eef00763f0402e801d000a3b24052801701b2211c422914f2306086433486b721521a8c3448c8705223fca01fc05d061a455201dc017022609c48b08001006b27f487e4033800a06bc76440318016007400b805b1dde0d8c1f582c709c100760028ec9003a06bc794401d802e00747368113214208ec0028ec9006213741044031802e00747368113214242a43a190b113fa252200ec01700623fcc8b0801c806318c4854823b050a000400ec5ed1f8100063518005002e37842f285e306b20d7c105804f00021efc85a4005802e04340198fb91282005c0868e6d0222428402d8eef00b200cc00e8fb921520b4c01d8005006200d479490990b1e0f1435790672166414c33f80ab0f5a45d47e0403b802e0444850810d1cda00cc7dc90a90a760b4c005805b1dde016403d8837045e00ec1b182e7122e43f418f8fc08077016c7778017021a39b402c8111214200cc7dc90a90a7601ec41b822f04ca419c7e081dd0d6e0db41ed9147211a414c7f984430ebd00767dc90a90a760b4c022870d03d242cc00e909904760994278803520ce533c7e088410d6e6122019c05b1dde005c0868e6d00b23e5c019906704ae533c41c886b181e42cc01d804b072a0d5c1d8803f0eba3ca496590f4809700ec00b9067021a39b47cb803300b63bbc02c8257299e) (ReplayFast.packedGroup 6 0x11ec0ca87d300be000401a965923925b042d48359014e308c2d7894b010228dc0528e7c815329742d28dd6814f002c8a48179004a23dc02f8035063611ea02fc00b004a11ec0ca805f0a82237c0408a5d0b6605e2052cda50e8a376a040c00b005a344a02fc00b103e002c02f802d004a11ec47b8def0016065452e89d51a25017e0058025005a23dc5bd881f001637bc012847b032a29740e7805f1a250096005802d004a4a745bd81cf15ee619428c881e80fb002c5bd81cf0b5e05c202fd86515ed0096005802d00be335c689929d16f600942628d1b2b3e5d7401a402580d6002c012802d0102346c1a2802f00fa012c38f8297287a002c0168d130ad6169494e9131006a05dcadf4081801600b494e8b7b1a26017c66b8795093e1c9c3fb895d11ca1694040856b287a313414b405f80160094016805f196a24fc0058025005a017c65a84bd005e1f6c23a80a500660d343eb838906f6000435386a50d5255bc36f8d17031e2512052c00b004a0d14017806b00f9017eb6e86bd069a00ca012c00b005a009468d805f0e4e344c2d780a680bf002c0528359004a017c40f9044814b002c01680a9004a346c05380a50b5e54fa054c5a1014f002c02f802d004a346c017929d22922dec68b8193039e2bdc0b886390c7618f41da88ab1a261f4465a9091054225749278cd680bf002c012802d0e3e017c94e8b7b039e2bdc05285a1103e3e62052c00b005a346c3a7892b22ce0fd202fc025052e10cc02f4081801600b45bd849f039e44c40b880350b5e064202fc00b06b20b9c40f902d1fc2410c23a9659293e1bfc39c86a90d4e03bc7bb90371dd207dc8f1828c80971cd426296ff0f05009600587db098a01ac14b943d005a15bc5bd8025005e0d6403e85191a2616940dd9131006a05dc24389330ea50096035800b098a1f6c016802f0ade0a5c0128b7b08aa50f40d081cf02e22bdc2d8835900fa08e401a86f300be012a03ec2970fb613143eb88b708aa04ac33b836b00f901de00f975905d501c601a801f00ee0bac18d807080ef01c4232801f00ee19340af96012cea051c462800080ef185ca30802d00ee2754040807300e211940ca801f006a029403a80330c9a185c232801f00024724b2d9659118a11c41aa88af2f3d0296005803515ee2bcc3698a5d0002596c6ed4081801600b400f8035014a2bdc3088080814b00d43098081a29216844ea864d0c2e01c423287d3005a007c01a8c2312aa000447091c92ef61f0c3b2808101121b4c3e685eb14b502260058d131022320a03bc16b099a01dcc2040818c9a185c267835908b901fe0fc828280fb07ec16d4077839601dc0e3407b8f5600d4a1d82ea80e301c42638381091a606c0cf87db13aa1cb494e8e1b0e3a4904a1184f70596507431580c902d206fc9b588c7050e59642d182e50f9e041c03e803280e3002c01a801f13aa11ec0168cf100f601c4663876f308101ee00589d519e25ae48268c7080e3002c00f847b0f2600b436989d519e228b457285870b6a04e439582eb17aa31c430b8460809f1284008824a806b00b40058a4301022bc403d8035009e34341c8893f195d013e005807b1a1e00d403f808115e2057c3118a43049e10f46854035801601ec68787d10fce064c01a82e7065a02045788623148624044558d0d195e229cc078d0b104a273c8ac807112ba16bc8b3972b18460fd43f2863b0c7a33bc3b29535125a013a03dc00b01022bc400f88b900f624043f34081801600d40e78b7513aa01c40408d0b0b72193423988111a1e151467740818016073c5ba89d500e215ac2d980811a1e1f442d280fd0f4e238c4a5857d035a5bda040c00b026a16cc0e78b7513aa01c42b5864f003e22e45cd88f9109e33bc70d887f19a101fe0058035092e12746778e1b19a101ee005801f117200d4248926b19a233bc24781950f76342cc1e8147195e1db45d24035801631f4005807b16ea4a744ea95b719de23640388cd1032a01fc01a8def14b901fe005801f2f66343a01ac00b00f62dd4adb8cd1253a236467780eb103e133cb5c81cb15e200d41c58819195d01ee005807b1a1a007c4558caf00fe01ae23b806a80ff002c00f8d0f0fa218840c98a4306b2073c57889d31a162094c0785b306d603f403885af2c5d01ee480807a806b002c03d8b7511722bc4521929d01d62754677918900e206541448d0b0c9a185c45781371a1e133c192846108ba052401a835880f7002c0e78af080ef190c11640718016107a02ec50b2dfa16040d890968067002c016805d00662f9202ec05d229100ce005802d006601c45f189d51632064c3e88651084a16cc03b87e5129625548e988c124fe47a42b4925107d64a045f0407780161704016807117c6275458c87d12a82073c4738a9706962f82038c00b0fa200b42b585a50f4e11cc471894b17ca15f40b096f680bb002c019802d0b6216bc5f085e917c500ce005802d17d201c403b9149001600b45f48071003e2f9cb8086f300ee19342dc85af0f1a2f8c58d803300ba065477b407780162f8400f8be72eb22f92038c00b005a2fa400f8be722621e3446f91cd17ca2f2c3c99257152e102492f406ba392000202fc6fd0d1a45cc30b80c900cd017600588ea80b700747d682551e99016684e8e6f0a6e429a02bc4431912122416e404f8166)))) (q (q (ReplayFast.packedGroup 6 0x64210bc02d01f1078e3b582ea836f158c01a4103839e0352050c2e50d4a08fa034c0690142394412b8f6c814309741288e2880d339747c08253201d016e8a496de805300044ee806900520b5c08e805b0066101c36085b123ed016e16b8249005304340878103008201a44ee80c105a2472406396590552016c8a4817f2a86028434e86ed293e007c177802d0051028601982b1204a091400e80790daa00d4a7c8025042e0cd455785270ffd016e15489dd0082472406382d10066043c081806901820d441a4914902fe00a400f802505d61c3c0c64029a2920aa4b2c8033002e075c31086370c7a078c050802b00525414a7c836110a20aa41b0879d0056469c43285250eca5c2c0ed87ed1a7a25540978859036d00a6154801d0d3a26843df949f06c200a44d7833f0b19007600e805b1f7d078e043806523ee090a0bfc0c7021e01048c483a706d60714043863d00e2075a081c03313ba043c04d803506de1b5cb2c91f7048a3e54128824680d327740808103020a01a401a836f0a0e47dc360817e80d3040c08089dd049601a40bfc407006501a608081050ac227740f197b700d20cdca8795170d8253d40bf83850f7e040496b81e3072e44c48e4943d01920adc005424b91be550a124c9dd083a00ca123d06120c614d48324245a046409429a90208483462427d405d806a00b402e8924847f0b94b2e82da847b149c01a4239806a16bc2eb95ba846b1b3c3698b25006908ce3a88032845f005ca30422d8c3e00d210dc02d02f508660168196842f187c2ae4215847e41e2108cd9b240e050c015420f804a4764106c14b039e07ca005c00b1231076e00581da8393002c0e44171801605c2105c00b0945028e00580a28413002c20442078016164a102c00b113d07ee00587e083ef002c24041f5801623ea0f9c00b115107c600588f283df002c40741ed80160ff20c6c00b031907a60058708830f002c0c340f9801603e20f0c00b0f6d033e00580ce8277002c09d41df8016542a0eec00b06b500e6005803883af002c52f41d3801648ca006c00b0019073600596c28397002c7fd41c7801652e20dfc00b149106ee00589f08373002c4cc41b5801625da0d5c00b19b1068e0058a18833f002c6884199801632c20cbc00b1a2906460058c7e831f002c5794189801633c20bdc00b16ed05e60058cd282ef002c68c416f80162bd20b6c00b19a905a60058a4e82c3002c56c414b80162be209fc00b194d04e60058cc6826f002c5724133801628b2096c00b193904ae0058aca8243002c52b41198016135a089c00b09a504460058c7081ef002c64040f58016319206ec00b1575036e0058b5c81b3002c5b440d780162cfa06ac00b169d032e0058a828187002c26c40bf8016135205ec00b196d02ee0058c84816f002c67b40b19c6a09f401940ab8fa24b0499340a58132191204fc02b05d20dac05980be811b026c01a4089801600b4a308cb321f200d404484a3039e155c5a789d51961022600590f9006a5184659927d30ca18ec65897b920d217a4097871f196e2564406408184f6450203ec5610069017e005802d19e101363d2816b129900fe04f8034804f5b342d78623007e065a012c02d00160094641804d0102009c03e8b7b0b6200d40388d1b0d024d943d488f508f6258470d805e80fb002c01385a1009a02040128c830326073c2d88af7006a1e2c39588ef281224a466b92cb034a00ca017c00b0372073c0b840278016009c0178163009a0204012807d1a361a043e8914902f22c3c0d5803480fb00bc013800b009a02040128c83259612440198b7b0692034c727402f8016009c57b802f002e0234029d1cd226201c2017c00b004e2bdc32c8179039e2dec32f800b009a02040128c831c36473423d96c31a3604cc0ca89ce804f002c03e914902f200bc044802700a500be0058af702f204d465a862d0231009e0058cd700fa02945bd91310c7a18dc30f8af7229205e409a8025190600bc01984092cee02ac1098f0908f20b2c01381c68113002c8a4817900a643e440f800b00fa02945bd914902f2014c04e804d010200942d28089018611ec1aa856d303607e427b88cf087609f2055c00b19ae02945bd91310c6e187c57b8025190600cc204967712b6084c7db8d1b1f6a131c47b40a580161fe203ec00b19ae45240bc8053013601f44748b7a80fb002c0268081004a320c0c9815b09364caa029c00b009a02040128c830db200d2026c00b004a320c01789d516f6013405285af00a601f457b86232e5602c465a80ab19ae126c05b80cd012e217c4309167125e308c061847b092a04b401980f7069200fc0bb8752816f002c2d7972b0c7217042d9859d222a166401a85210c16142c9c58d1b100a42e4b7e90be8157002c2d7972b0c6e188c2e092cb02c602ac9b98b0f11ee278c9cf8034816317041ca84750ee61e1485240ab801632d41be812d26e6132caa6823880a7002c2d789d500a62dea053c5270b5a189c04d846912fa157c31b863f0c861a841b940a580165b340bc404d809a16a401a407d8016275404640539f321fe2026c0a50b42275403e803f8c3e149c049855f00a6013428a92d1128e18e49ba918b293e00fc17240a5801602944ea8b7b03461fe2052c9d50c9a01f202fd23119ad009602f800b004a23da02fc00b004a) (q (ReplayFast.packedGroup 6 0x22ac31082e7005a03e40248219033201e4918876512ba1f248b3879b07ea0d540fc979e81130b9c01680f92b8208643ca849d0b5202ba03cc2190f2a02aa037c9d505ce00d4038802d01f2012403789290da616a43a5406f85ce03e447791d324624d940cb406daeb200d2001c06b0006054202bc6a123150126016804913aa05e402b802d009227540bc872b03460b9c46f85b102da169440885b30272016c0d5873f00d31f4407e81a92145016e4ea84c7091a606c92084f705961d0430185d90456024ca014057805a00d403885e903550126024805700b6036c01681a3039e058400f85b100d20d2c2d281788093036c024802480af00d402d80db032600b402b81790e561e2c2d39263209a23d42f7802512c2248400f81aa80af00d402d80db005a16bc2d4805700d30b9c06181ab217e1ca4b2c91992181015e016805680bb007c006802480b700b406d82e7038e06ac02bc01f03b90126480802d01b6073c0b0403b839e04da01bc3cf21560f52010c0c306fa046200dc5ab0069002e14d800a80270a7413c83290016467c16e400b85b601e400580130036145c01b801f0b62008201bc01300f2006c19f867b0d060b7416d800b00d219cc06080372a0e207401a801f229200943c096bb0da60e8c02e4037823a006e16e801300161c0403c82db02020414075801b01620ccc40a8571054a0086012803514660034bac87f0803719ec00982db01ce041416e810100d21c0403c801b06660b7433d801f04f205f200dc8150ae217dc300805b2d81004e16e80790d0e0b6c009801b2cde47241b5401b803601e40108037076625947ed40378036004c03c868705b60dac073950d0239008600d8013001601e4343867b0ce60b6c16e82fd0dde18840e0836b0192543429495e12dd21efc32c401b80f20b6c082833f021e0b74009868723920dac110803a80270b74343801b002616fc01082e923360b7438080210036004c34382e908aa18a41c1843305b619ec005806900f21bdc33982e70e6e00dc082833f046e08ec32682930cae015c0d0806d00920a3a036c3bd011101268b5888f011220d42768352806f0b6c16e86870036004c38080210c521cdc1748455070600dc219867b0d06002c03480790dee0b9c036833f046e08ec326805700de005c43783a3009101be16d82dd2a86116c7cc81a11e0e00b40958135124901b616d82dd0e02008400d80130d0e0ba422a8629070604a401b800b02020ccc05882dd0c9a01bc02b801707464434024c02d020604aa010c2dd05b61a1c34180130042002c0348079009218f405c806d017e07a41a081050c9a550c11f806f002e090c1c681f080df606487c965a80db004c00d8165013d01262df806905ba1c043818049282602fa024c2db00f20d0408281d6801701a416e870100f21a1c16d804900da006c01085bf024a049c314806f0172002c8cd40b98d0e04041a087d5017d002e34382dd0cf60b6c03680b900de006c0248701024e18a409185bf00d21c0c03c800b076a188404f80bf03d20cf41a09785020a460411f98190f7a3c0a005c6870d060b7416d806d00de006c0248701024e18a433980170c9a1e041ce89af0015027e075824080df01b416d82dd0e0204942df812f0e0601e433980c10c9602e403783412c1a15c4080810501d6151c012864d006a00342c087f080df19ec16e82db00de040419980b1003e09e417e406f85ba0b6c03681250e0216fc381864b0cf61a1c341873700360124093862900d201e4339833f046e027c00f80250c9a16c432b80350da601bc1fb96c1007242ba04fc01f013d02e62e69542813f006c09287010b7e1c0c325867b046e5d1c34186730c9a01be3c08c8c80db19ec343868300f20b74380806905b6012405c833f013e0d9426281c106d65434037806d044200cc0a682fd043905363cc84fd26ba519410e87bf2909027e04f802500f20b6c024868701720cfc16e87030cf60ed40e0836b002e5434037822128c200cc17e814d1262500c151890103dd027e0bf807905b6012434380b9067e01a416e87030cf619cc8e4809f2a1a01bc03682210066091424c87bd0dde13f4483814c82ff01e416d80490d0e0d9403480bf00f21a1c05c82db05ba47240bf836b023a45dc01dc5b1006600ec10e41f1ae160e7c00541a1a05a42747fc8f9b05924f8a0bec033046e0bf471a406985b601a408786830cf619cc34384b100d201e4a8682db02020cfc1a0821f097a07041f88041034252c41f781f10f9605f401c802883e319ec16d8041296219cc377854d0c0e1a1c16d85bf06d507068e482dc83430b74012803300f219ec17e80170daa3e8cb1b8251207d01a633d82452daa01a40f882f880d301e416d8069079e26bc1ea882300921a1c05c4069adaa00cc034824500f21a1c33d867305b600e40e084bd03420cf4227834110f208a41f68049074600b4377911f02560acc1b541f1848a00cc3df8e5882fb01e415a82dd0d0619ec3398687096219b416d8101067e0d048a483ef07ce0f3c1e687650f0204bc8e481d70c4260641b58637134200a409e817d09da07d40e687e512aa49fc4b481f082fb07d412384eb02fa07344d981f0848f405480c8743202509161418033043b08744b38b1d10aa38ba06dc02d01b5090e3df89ae847f098c03e4191805a) (ReplayFast.packedGroup 6 0x622085c08d013200cc36b802d0b5e0624596810a821300b4081808d013200cc36b808f00e604242d78189136a042e039803d27ce06bc414410980060444b9591491f3218e401e91cf020a017c904801711aa4f9a082d55f036620a2081c0030222023403980cd021203bc8a48189154200f204fc083011e057c04f40db81be090206cc1630106023c205824101be00aa06ac15f255a0714075811281a7182430980890cb5030e01a95df014102fe11e82388173183408540b783ca14b2058c3810ced02be3f781cc814f14c437940358aca00d2052c55d006902862af8034813b144c01a4093812600d204dc09d0069021e0438034812f14a401a407b805a04da03cc02d027101c601680d880df00b40c7406d805a052a02ec02d016d014e0168132809300b40dd403b8fa605ca006c3830d85000e001803b005a012404d87670019012601d800d00a61d9c0f9400380920094001800d08660b9c029803b023200b40fb84651ba64b2c20c4049801a11943d5803b001a10cc1738053023200b40fb8017212500ee00f802500a60124016803b043601c4480818e807700ec00f8025001a014c01696cd05d60a240c6403b803e003400196cd004a188c41782ea804f009403c81e280431b540374015805a009c0c7400d80a600b400a807b0b5e003406c802100a607cc39487d100060df417381d70c722e7c361852b08f20a1406696eb12ba25848b3888d07ea1f941878765069208ca010c5af00a6000c00f9289004a18f48a4913100da1fc2006c05d05ce000c029801500f6008401d800306fa0b9c0298021032616bc8a481d7001a237431b86390c7618f4012941f0c421e74441981908a6115c373809707de147c035829e812f18e4173852b01c603343ce86e707f2117c0aa860302ce165c38f870b04b21f6404b84f506d6080c1a280a0812f18dc173847907d204640de854b0d8500862d781630c464b2c378972b0c6e240477680251faa007c010882680f700540248003005a01c40c781630c464b2c5878b2d006600d40cf86d72b4d01c60298049004f073c10d4015804e005402e800708ea073c1054027802a012400182e7005a058c31192cb00e20664051813f0b5e6194013865b002e18dc3ce87f32fd101c600a8475000e009e00f8026802b00540298049000600b410d80d901aa16bc23a8007003e5bfc012872f0e6601c405396cd00f501c601680d5229225ac3f8403b805a00ea029c049000627540298e1b00bd014e024802d13aa000c3b38053032d019e8988034809b013403840498092019c04b409b839e052a04bc0250b060b9c10b873f002e169482690e3011316c401a40678006014c024802500ce413401a406780ce16c42b5872b0b4a4fec72788f111de0d244728929006615e43a5809d2239019e2d880030f4a160c173802d01a6169440880d92dfe13042ec960d217e0c0c1848ffd0aa63f3a024c0670b6200d42f480030b4a019c2d88035003e1cac9b288ef1252069401992cb040a20440244067803e160c173873f0b4a1cac8518df900b60814016801f0e56160c173873f0b4a428c2328df900b602dc6fd80030f3a1884024837d02c64b2c464405b8b4a15ac3e880fd0f4e06b46174049800600b40a580b7039e12fc0f9402792020092001c02d0092016c0338003004a0bac0a9818d0006009403382eb0092016c3b5842305ce00b448080d52eb200d4898802700d6086c3ab872b0b4a00cc0c397a280df08d401940038112019c173806f26c26114035815d0eae000a037c089013600d4024805b00ce0b9c00f80c3012e00b401983490dae5c9c037972b0b5e086447e819e80df012402d801f00de0b9c06186210066084c6f9809b006a18dc32b96770b523f1a04dc0890092016c00f806f05ce030c310806722620d0c04d80a50c6e45bc01996770dc5025e04b8035003e07cc394802d037201bc173834b015e169410d40af803e16c41a5873f2181025e00f81f311fa1fc2044c01f00ce016c024802d01121fc406581f30b66183c0ac86510f2a48c44ae895f223622b42f89033124e148401981df12ba446c81985090c421ba40ea40898092016c00f806f005a022401a81cf029648c44b18863012e44c406680d30c7244540c7408980ce073c00f802d101623f40a5406780b60124016864d11be00d40578089004a007c03381cf029648c44b088f5005e1e2c2d7818e80cf007c30b864d005a032c0f9923112ba081c4ad87d111ca459c3be80332fe255bc0fc850906aa019c2d496e4815f02ac0448024815700b400f89d3000e11d4051408991be00d402d89032d9a413410d40798c9a00b421f876d014501be24e849b03e5016e02482e7005a01bc46f91310c7a01e400f802505d6108c044815300b649ac8f087bb2f5e04cc0ff81fa80b70b9c01681b51022016c09b408991be007c175802513aa00b40df925700b6063c144805e80f301bc87c85b111be0b9c4ea8049005a03e439f80171156022410c8199037e48c41c8895f031e22b449380330dd201e2044c0890f2a48c44ae91670fa24b3c0d996f6811300b4090820502ee0e442b585a50b66052c851860f026a06cc0d493e50fc631a2037c2e713aa0124016803500e203e403780250c42022436786d7006601e429185a72c920814834893902ee1424326894e80f3))) (q (ReplayFast.packedGroup 6 0x2242d7804d003e014c03480778bd202ea034c009009a007c2d7802d00a6168403580eb252601ec01381cd032a11943f481e1129616cc51b404d801201ac01d802500d201dc03d82eb2526009c044804d004901ee1ac86170c9a5dec03d85d500161c4a03dc3590112100c2a8810280ef002404480250c221b4c2d785a10076000c01680f50086193c2b585231caa142428580f70c2e19341d2977b01ba104459796592276371a034c0090112184436985af0b42000c01680eb01ca037c02480430ad6148c72a85090a16080407b4009801201568a4806b000600b407b816906b203ac028862105d50026035802d0b6600240128621003e013c029805506b203ac154805080ab5964001802d0176076410b85a500d1014608d8aab018e03241d3404f8cb618e407685990c062aaa004c06b0076000c3d58009283a56e406680eb01da039406f8049008600ac0648203009e047c0398aa10125013e1aa8107063a00ccb3185a503f900263b5806b0076000c0168479126a00241aa8359006603d405d86d5081e131c1ef8026801311e449a860d0ed6452401d8003005a013c08e811f01d603b40e180c12a8603d405d804324821e4c1e1802700fa1f4c2328008809f11e449a8003005a01cc027811b019a03ac07681c30176010c9208aa1004e023414480dc809f452403580c7019204048c482a90faa00ac31e808700ee075a026c6d30ed61704308802d08ca1f4c03b81cb14b500ee02684bf004e007c03d816b000600b4adb80dd0176194423f803b01ed0136adb802500f600b400180dd009a03dc1448e1b004d013632686170b72000c024802502d608bc3d288b3099a009c23280cf009a5ba4ab787b100a2050436582250336013c01581f9016a02b454e82de809b22cc013816b0f4a44ac26686170b720134326807b005a000c06e80490eca1dfc9768951121238740199193044e4cdc29781eb06fe015499a802b033a4bd203dc00307a605ac02480d9310101e6232802680e3603c068802a800b0014015405f8736009a02ec06f039e05ec029c01f032e010c07595b7252605e4bd980268087000c0c8403d86b258ba002c13d000900c611e85af0141009e03d8031004e08b408540278062009404e8027008601e46028943007a44cc03840438062009403d805d0f22009c2d480430066228c4a1913300fd010e021895f007a01ec02e809d0062009401386150ff6017c369879100a6005c217931512423a0485390db08f21c7c06a8091007209bc1f9808a80ff00c4012809d007a01c679f8108808700c401286d300f601743c880270c2a027448492b52bce1ebc2a187650a1255bc09d403d80620094369807b00ba16bc0ab805e8063188403d805d006200f432680430cb500c601886210222024c043807f012a01ec02e80530006035403880eb0482180c28280a500be1b3c0ab407f80620444049807f0b821884029949d22de46a433886730cea1dec0409484822301ec47e805c808f011c8e7410f8d4e527a04ac07b00ba02242d78a4d00bd01fe03d805d012a009a018c07b00ba009c03f8031012a00f204ec07b00ba009c039807f007a0274018809583f600e404a410b811202be00b8660813b009c0ba802500f601fc01e920500b901fe03d80af00b901ee03d8027003e00948a480890b5e017c82695c301aa1c7c03f80eb112d01ee0388027003e0bac012807b2eb208b432d91cd02a601e2038c071039e009a03dc01f004a5d640444055a862052489e945b013a0152013c02700f503ce36786d30daa00cc10f829d007e0a02067c0f3000100f6016803c815f4524021c5af08e6017a018c01f00ba010c016803d29321df40a4956f015e042c2d080890b5e017c013807b0c2614240188033019e01d429f410b808604260169149007900c603593330061010e035802700f6014c2e0800301aa0d64021803303f2088c00581cf04f601c401b810381d6032408a404380060354013807b026a010c03fc1cf00e1010e0358359004e01ec075811d0b42010c044403186aa01fa013c1030c46009c2d080890b5e017c2b585230062009430886d30ba6017482697591caa142406a96b900e2074401e864d2ade0e94a2380390001035601681108063188c00f92d700ba01e49a8959f00e1009e081972b0c7218f4013801f25ae4434084805d00f203544c78155039216a43e8879500e207a4845906f2b3e13ac02f81db08a1009e0168f99002e00948a480270066188c0818053007a000c035975902220d54975811f023a01e406480c701ce108c061802b03f604f494240278206009c0448109004a452431186d526e601e43c9840f005a009401e813b00624bec0978509250a0282084c0892e5618f48a486230206007c96b805d00f2035403883e103f6443430181850286030a013c1030dae009c00f92d700ba01e43ca81092e5618e42d4810b1b2e017c38f898f0b2d04262d7810b00bd009e08185a9004a188cbac897903f64dcc03c9363127a23948b382eb028e55240139238820701cc04c808d0066040c0fd81090b421b5c2d7805f0a46042c01287cd11b6459c01c95ea8217007c0ab805c8213040c0fd808d011e45248e78039005a00f416087730a161e1484d4103805a0234039862302060424301818110ea042cb959149031618e401e8599020a) (q (ReplayFast.packedGroup 6 0xb400f80ab00ba22ac23980bc80070024003806b000a000c016800b08ea00e42c68199026211cc262820480130014003802d0012028a005c0070c9a185c00282c10002511c54e96e9024a5112004c009000e193430b800508ea000416094472ef65ba416a956e8013001c00d9148800f00140168009124a16cc0038039001602f402d8199001a1884007812b0022006c002804f039e081a008c009005a00140038039001624942d980bd00b60664006800f03da053c001858d0b52142c9dc85af01de3ce47998569021e166a007c005005a02f43e8892500061634c1d820711ce188400180050b1a01ac14b802d047a003c0968163097a1e7496486070c861152007c23d0036064c3e8802d0f2a056c24f87a1005d0036002802d004a074c30692052eea00840f6400b80060014004858d00d600b40038039052e249400f84c5004a074ca1e971900cd001e0168005124a000c2c680070582000401281d30f0a1834b8c80b90e1e1fb41168509025625544a8927f12121724097800b025a4a943c980330f5e00fc3679285036d002e0128005060a01ac97596d701e652bc8564009800a11d4160802505d649d471e89512ef9001600285af011200240059759004a007c00688fd0431003600280890b5e00240059759004a007c285860b0b4215ac2f485230aae5ee472a806d025e1b5c9b08032801700b4175819f003e17a40bb4009800a01ac2d080890b5e00341ac8009005a193400580330dae2cb400780d3039e01d40bd92990bd2143446d81f30e3e459c0258c23004d003e01680cb032600cc016818f0bd214340a5871f003e012c053802703ea3bda005c64d0c2e01ac0fc800b146a01a402f400d8012000c01680d7008601342b58523003e0094bac86110da603dc72a864d0a120e9400740058012000c0169149000a035c07b800d002202340074011a292011c2d4850b212a06cc022400d801200140068025002201ac06380c9005a000c8a480f70012035c0249759045a030c04b802b240e003a008c11f004a01ac1aa80330daa045c0668345005a000c8a480f72eb208b4008804301fe15ac2d280c30ea614842e38928802308b401880bf047a015c01a400d805a000c8a4800501ee16cc00480d70326012400f80bb0fa203f40218011022e038c0064011800a00b4001800901ae064c8a480f70b66007c05d87d101fa010c310865b0c7200442cc88e70479004603580c7000a00b4001800901ae064c8a480f70b66007c05d87d101fa010c024800d81d201c40074005800a00440358359018e032408e80e7002611940138297002a188432d82a9001a00aa00ac011000a01ac0648359023a039c0098465004e0a5c00c80170029006626280b0802b11940139149001200b47cc865f05d606c436486d108f2083a009d1490026198411691cf00b1004e035802903f2004c1414011800a4524004810d00820054008801905520004b2c91c905b2002c13d80368033030400c86392292040401282eb003a1984bac809b00510076012914905d601cc01685f5045a166402383c30076073c0bd4019a29200b432d8621004a0bac0c1813502e1004600a80050082452423b8465018e009c008865b0c420bac00c801d03ce097a00ec0250ed60a5c004802d0d8a113c10684792c690066008847708ca009c14b800502020434032833b098a075a008c47708ca009c14b8005018e00540209149001200b431d863d0d921b44361800d2a7211e4855802b03620044c0c820f05d50046043808500661b5c31c80fb0c6e005432a801100c602bc2d387bd1e6d005600280411f325cac04c80830c7618f4014847708ca031c013953908290016035800906b200f408d8649023e039c070800500ce024c046809b005600cc00a8011003211940138297001900662d280011d8a522c0d3800d0152009a00ac00b05ca0b6c14b8763004e11948cf801c800b0d6408f80730236038407380cd0c9200f48a48009002a00640118623011e0012011d149005a008c3ac81cf02dd008e0168023039e00ee082806e80472a840bd4019a2925cac32d862105d62a840084015808e473c064811e8023002400a400f839e0372004c00900a6004402a806b0076000c016800f0192006402483a70046037409a80512b2e01da028c06b0192030402a9149019a03b408080430b4a15acbdc822d0186148449b40238c462aac0728101042100661ac80eb018a462408e80510056027c0438621010a029c1049124801f014c035800f06b203ac08d400f8012014c0088055229201ac01d8003005a03d4007811b096e0b9408f80cd01da07e4101916f00e601840218019283a2a840898215011a007c104400f800601240048053002201ac01d83550066008c0348027001e0b7c006820300560394167402380aa000c016972b00f2019a007c06b058e0d54019802d000603d400880550032003c1188023022e5fec049807981e20372011c06b06aa00cc1a2802d019a03b408380430b4a07f43678e3f0e3e13dc07c40198006012401682cf074e02dc06680ed248211e4021885d0175004603580190022008c06f80c701b617e432d9007016601da029c009011216bc02980eb252601de013806988ca0002029c043009a007c01295c30e3e000427b8078809b010c001802d00ed0026001802d0012) (ReplayFast.packedGroup 1 0xe193430b8005005a00240058003014611d400091a72ef6511c2ca956f028a100c033400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40543 : (runProg 6 (evenMask 217) (s40543,get4 s40543 0) p40543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h64 h72 h78 h92 h94 h102 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s40543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3242,Z7624,(R u1 Z3 1)⟩,⟨Z924,Z4412,Z924,Z924⟩,⟨Z1415,Z5419,Z1415,Z1415⟩,⟨(R u107 Z2238 107),(R Z6685 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z167 u8 8),Z3517,(R (R Z7763 u54 54) u92 92),(R Z167 u8 8)⟩,⟨(R Z1040 u92 92),Z4926,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1576,Z5545,Z1576,Z1576⟩,⟨(R u113 Z2514 113),(R Z6873 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3713,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1161,Z5028,Z1161,Z1161⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5735,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2712 113),Z7191,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z593,Z4098,Z593,Z593⟩,⟨Z1284,Z5279,Z1284,Z1284⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),Z6374,(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,⟨(R Z2993 u126 126),(R (R Z7444 u92 92) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,(R Z7653 u94 94),(R u65 Z28 65)⟩,⟨Z968,Z4490,Z968,Z968⟩,⟨Z1431,Z5444,Z1431,Z1431⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6779,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z191,Z3561,(R (R Z7783 u54 54) u94 94),Z191⟩,⟨Z1082,Z4952,Z1082,Z1082⟩,⟨Z1592,Z5591,Z1592,Z1592⟩,⟨(R u113 Z2551 113),(R Z6945 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨Z1784,Z5804,Z1784,Z1784⟩,⟨(R u56 Z2790 56),(R (R Z7253 u54 54) u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4230,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1313,Z5321,Z1313,Z1313⟩,⟨Z2049,Z6450,Z2049,Z2049⟩,⟨(R u107 Z3041 107),(R Z7479 u54 54),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7683 u54 54),(R u65 Z62 65)⟩,⟨Z992,Z4553,Z992,Z992⟩,⟨Z1491,Z5474,Z1491,Z1491⟩,⟨(R u109 Z2323 109),(R Z6802 u54 54),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3613,Z7805,Z247⟩,⟨Z1107,Z4973,Z1107,Z1107⟩,⟨Z1611,Z5640,Z1611,Z1611⟩,⟨(R u113 Z2605 113),(R (R Z6997 u54 54) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1198,Z5226,Z1198,Z1198⟩,⟨Z1862,Z6018,Z1862,Z1862⟩,⟨(R Z2838 u120 120),(R Z7288 u54 54),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z764,Z4276,Z764,Z764⟩,⟨Z1330,Z5345,Z1330,Z1330⟩,⟨Z2155,(R (R Z6534 u92 92) u94 94),Z2155,Z2155⟩,⟨Z3095,(R (R Z7535 u54 54) u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R (R Z7734 u92 92) u94 94),(R u65 Z115 65)⟩,⟨Z1008,Z4620,Z1008,Z1008⟩,⟨(R u62 Z1526 62),Z5520,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6843 u92 92),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u72 Z329 72),Z3658,(R (R Z7839 u54 54) u64 64),(R u72 Z329 72)⟩,⟨(R Z1145 u94 94),Z4999,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u16 Z1628 16),Z5679,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2664,(R Z7072 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z547 107),Z3884,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1238,Z5251,Z1238,Z1238⟩,⟨Z1886,(R Z6130 u92 92),Z1886,Z1886⟩,⟨(R u113 Z2937 113),Z7417,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1383,Z5373,Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R (R Z6586 u54 54) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3153 u126 126),(R Z7577 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3252,(R (R Z7629 u54 54) u64 64),(R u1 Z9 1)⟩,⟨Z931,Z4426,Z931,Z931⟩,⟨Z1419,Z5424,Z1419,Z1419⟩,⟨Z2242,(R (R Z6698 u54 54) u64 64),Z2242,Z2242⟩⟩,⟨⟨Z175,Z3524,(R (R Z7768 u64 64) u92 92),Z175⟩,⟨Z1056,Z4931,Z1056,Z1056⟩,⟨Z1580,Z5553,Z1580,Z1580⟩,⟨(R u113 Z2518 113),(R (R Z6880 u54 54) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3719,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1165,Z5044,Z1165,Z1165⟩,⟨Z1731,Z5754,Z1731,Z1731⟩,⟨(R u113 Z2719 113),(R Z7205 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4118,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1293,Z5295,Z1293,Z1293⟩,⟨Z2018,Z6402,Z2018,Z2018⟩,⟨(R Z2997 u126 126),(R (R Z7449 u54 54) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R Z7657 u94 94),(R u65 Z32 65)⟩,⟨Z979,Z4510,Z979,Z979⟩,⟨Z1435,Z5451,Z1435,Z1435⟩,⟨(R u107 Z2278 107),(R Z6784 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,(R (R Z7787 u54 54) u94 94),(R u1 Z206 1)⟩,⟨Z1090,Z4956,Z1090,Z1090⟩,⟨Z1599,Z5602,Z1599,Z1599⟩,⟨(R u113 Z2555 113),Z6959,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1186,Z5210,Z1186,Z1186⟩,⟨(R u107 Z1819 107),Z5842,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2796 56),(R (R Z7261 u54 54) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4249,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1317,Z5328,Z1317,Z1317⟩,⟨(R u56 (R u38 Z2061 38) 56),Z6466,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨Z3047,(R Z7488 u64 64),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R (R Z7688 u92 92) u94 94),(R u65 Z66 65)⟩,⟨Z996,Z4562,Z996,Z996⟩,⟨Z1507,Z5488,Z1507,Z1507⟩,⟨(R u109 Z2327 109),(R Z6809 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3617,(R Z7817 u64 64),(R u72 Z285 72)⟩,⟨Z1124,Z4980,Z1124,Z1124⟩,⟨Z1615,Z5656,Z1615,Z1615⟩,⟨(R u113 Z2616 113),(R (R Z7005 u54 54) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z3868,Z505,Z505⟩,⟨(R u56 Z1208 56),Z5234,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1869,Z6050,Z1869,Z1869⟩,⟨(R u56 Z2859 56),Z7399,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4292,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1343,Z5352,Z1343,Z1343⟩,⟨(R Z2178 u46 46),(R Z6550 u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R Z3102 u92 92),(R Z7542 u54 54),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R (R Z7738 u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z1019,Z4682,Z1019,Z1019⟩,⟨(R u62 Z1532 62),Z5525,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u49 Z2495 49),(R Z6850 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z333 72),Z3675,(R (R Z7845 u54 54) u64 64),(R u72 Z333 72)⟩,⟨Z1149,Z5005,Z1149,Z1149⟩,⟨Z1636,Z5695,Z1636,Z1636⟩,⟨Z2674,(R Z7117 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u107 Z556 107),Z4056,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1249 u120 120),Z5258,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1890,Z6186,Z1890,Z1890⟩,⟨(R u62 Z2952 62),(R Z7422 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨Z1398,Z5381,Z1398,Z1398⟩,⟨(R u43 Z2217 43),(R Z6593 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64),(R Z7592 u92 92),(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3261 u111 111),(R Z7644 u92 92),(R u65 Z20 65)⟩,⟨Z936,Z4466,Z936,Z936⟩,⟨Z1423,Z5431,Z1423,Z1423⟩,⟨(R u43 Z2250 43),Z6717,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u72 Z179 72),Z3546,(R Z7774 u94 94),(R u72 Z179 72)⟩,⟨Z1065,Z4939,Z1065,Z1065⟩,⟨Z1584,Z5569,Z1584,Z1584⟩,⟨(R u49 Z2524 49),(R Z6913 u54 54),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3737,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1173,Z5194,Z1173,Z1173⟩,⟨Z1771,Z5768,Z1771,Z1771⟩,⟨Z2731,(R Z7229 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨Z1305,Z5311,Z1305,Z1305⟩,⟨Z2032,Z6418,Z2032,Z2032⟩,⟨(R u43 Z3005 43),(R Z7453 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7662,(R u1 Z37 1)⟩,⟨Z983,Z4516,Z983,Z983⟩,⟨Z1439,Z5458,Z1439,Z1439⟩,⟨(R u45 Z2310 45),(R Z6789 u54 54),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R (R Z7791 u54 54) u94 94),(R u65 Z226 65)⟩,⟨Z1095,Z4963,Z1095,Z1095⟩,⟨Z1603,Z5610,Z1603,Z1603⟩,⟨Z2574,Z6966,Z2574,Z2574⟩⟩,⟨⟨(R u14 Z466 14),Z3830,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1190,Z5215,Z1190,Z1190⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨Z2828,Z7270,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4254,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1321,Z5333,Z1321,Z1321⟩,⟨(R u112 (R u72 Z2093 72) 112),(R Z6494 u92 92),(R u112 (R u72 Z2093 72) 112),(R u112 (R u72 Z2093 72) 112)⟩,⟨(R Z3074 u64 64),(R Z7508 u54 54),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R Z7700 u94 94),(R u65 Z70 65)⟩,⟨Z1000,Z4568,Z1000,Z1000⟩,⟨(R Z1514 u94 94),Z5498,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6820 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z318,Z3632,(R Z7828 u54 54),Z318⟩,⟨Z1131,Z4985,Z1131,Z1131⟩,⟨Z1619,Z5663,Z1619,Z1619⟩,⟨(R u56 Z2633 56),(R Z7018 u54 54),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u56 Z1219 56),Z5238,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1876,(R Z6066 u94 94),Z1876,Z1876⟩,⟨(R (R u56 Z2865 56) u64 64),Z7405,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4312,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5360,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2201,(R Z6569 u94 94),Z2201,Z2201⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7557 u54 54),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R (R Z7744 u54 54) u92 92),Z139⟩,⟨Z1027,Z4692,Z1027,Z1027⟩,⟨(R u14 Z1536 14),Z5532,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2506 113),Z6856,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3682,(R (R Z7851 u54 54) u64 64),Z340⟩,⟨Z1153,Z5012,Z1153,Z1153⟩,⟨(R Z1647 u64 64),Z5710,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2678,(R Z7142 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨Z1258,Z5265,Z1258,Z1258⟩,⟨(R Z1939 u102 102),Z6226,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u62 Z2963 62),Z7429,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z905,Z4382,Z905,Z905⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R Z6614 u54 54),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),(R Z7600 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3297,(R Z7649 u92 92),(R u65 Z24 65)⟩,⟨Z959,Z4474,Z959,Z959⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨(R u107 Z2270 107),Z6733,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u72 Z184 72),Z3553,(R (R Z7778 u54 54) u94 94),(R u72 Z184 72)⟩,⟨Z1071,Z4943,Z1071,Z1071⟩,⟨Z1588,Z5585,Z1588,Z1588⟩,⟨(R u49 Z2531 49),(R Z6936 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z402 72),Z3763,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1178,Z5198,Z1178,Z1178⟩,⟨(R Z1779 u102 102),Z5778,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7238 u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z637 45),Z4214,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1309,Z5316,Z1309,Z1309⟩,⟨(R Z2044 u111 111),(R Z6434 u54 54),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3031 107),(R Z7459 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z7673,(R u1 Z42 1)⟩,⟨Z988,Z4532,Z988,Z988⟩,⟨Z1471,Z5466,Z1471,Z1471⟩,⟨(R u109 Z2315 109),(R Z6797 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z7797,(R u65 Z233 65)⟩,⟨Z1100,Z4968,Z1100,Z1100⟩,⟨Z1607,Z5622,Z1607,Z1607⟩,⟨(R u49 Z2588 49),(R Z6978 u54 54),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3854,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1194,Z5222,Z1194,Z1194⟩,⟨Z1853,(R Z5994 u94 94),Z1853,Z1853⟩,⟨(R Z2834 u120 120),(R Z7279 u54 54),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨Z1325,Z5340,Z1325,Z1325⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6518 u54 54),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3078 u64 64),(R Z7526 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R Z7708 u54 54),(R u1 Z89 1)⟩,⟨Z1004,Z4588,Z1004,Z1004⟩,⟨Z1518,Z5511,Z1518,Z1518⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z6828 u64 64),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨(R Z323 u8 8),Z3652,Z7834,(R Z323 u8 8)⟩,⟨Z1140,Z4992,Z1140,Z1140⟩,⟨Z1623,Z5671,Z1623,Z1623⟩,⟨Z2648,(R Z7030 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),Z3880,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u72 Z1230 72),Z5246,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1882,Z6094,Z1882,Z1882⟩,⟨(R u113 Z2921 113),Z7411,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4322,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1361,Z5366,Z1361,Z1361⟩,⟨Z2205,(R Z6578 u94 94),Z2205,Z2205⟩,⟨(R u109 Z3145 109),Z7572,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3501,(R (R Z7755 u54 54) u92 92),(R Z163 u8 8)⟩,⟨(R Z1036 u92 92),Z4922,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1572,Z5539,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z3707,Z344,Z344⟩,⟨Z1157,Z5020,Z1157,Z1157⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5719,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2694 49),(R Z7167 u54 54),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z579,Z4083,Z579,Z579⟩,⟨Z1278,Z5271,Z1278,Z1278⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),Z6354,(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,⟨Z2982,(R Z7434 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z920,Z4388,Z920,Z920⟩,⟨(R Z1410 u92 92),Z5405,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),Z6661,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3237,(R (R Z7604 u64 64) u94 94),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3244,(R Z7626 u64 64),(R u1 Z4 1)⟩,⟨Z926,Z4418,Z926,Z926⟩,⟨Z1416,Z5420,Z1416,Z1416⟩,⟨(R u107 Z2239 107),(R Z6690 u54 54),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u72 Z172 72),Z3519,(R (R Z7764 u54 54) u92 92),(R u72 Z172 72)⟩,⟨(R Z1041 u92 92),Z4927,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1577,Z5548,Z1577,Z1577⟩,⟨(R u113 Z2515 113),(R Z6874 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3715,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1162,Z5036,Z1162,Z1162⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5740,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7192 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z606,Z4100,Z606,Z606⟩,⟨Z1286,Z5282,Z1286,Z1286⟩,⟨Z1996,Z6378,Z1996,Z1996⟩,⟨(R Z2994 u126 126),(R Z7445 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,(R Z7654 u94 94),(R u65 Z29 65)⟩,⟨Z969,Z4492,Z969,Z969⟩,⟨Z1432,Z5445,Z1432,Z1432⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6780,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z194,Z3566,(R Z7784 u94 94),Z194⟩,⟨Z1083,Z4953,Z1083,Z1083⟩,⟨Z1593,Z5595,Z1593,Z1593⟩,⟨(R u113 Z2552 113),(R Z6949 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z5207,Z1183,Z1183⟩,⟨(R u43 Z1789 43),Z5806,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2791 56),(R Z7255 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4232,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1314,Z5324,Z1314,Z1314⟩,⟨(R u38 Z2050 38),(R Z6454 u92 92),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u107 Z3042 107),(R Z7482 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R (R Z7684 u54 54) u64 64),(R u65 Z63 65)⟩,⟨Z993,Z4554,Z993,Z993⟩,⟨Z1503,Z5475,Z1503,Z1503⟩,⟨(R u109 Z2324 109),(R Z6805 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3614,(R Z7808 u54 54),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1109,Z4976,Z1109,Z1109⟩,⟨Z1612,Z5642,Z1612,Z1612⟩,⟨(R u113 Z2612 113),(R (R Z7000 u64 64) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1200,Z5228,Z1200,Z1200⟩,⟨Z1863,Z6022,Z1863,Z1863⟩,⟨(R u56 Z2846 56),(R (R Z7289 u54 54) u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z767,Z4280,Z767,Z767⟩,⟨Z1333,Z5346,Z1333,Z1333⟩,⟨Z2175,(R Z6538 u92 92),Z2175,Z2175⟩,⟨Z3099,(R Z7536 u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R (R Z7735 u92 92) u94 94),(R u65 Z116 65)⟩,⟨Z1009,Z4652,Z1009,Z1009⟩,⟨(R u62 Z1528 62),Z5521,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2490 49),(R (R Z6844 u54 54) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z330 72),Z3671,(R Z7841 u64 64),(R u72 Z330 72)⟩,⟨(R Z1146 u94 94),Z5001,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1630,Z5687,Z1630,Z1630⟩,⟨Z2668,Z7077,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u72 Z1239 72),Z5252,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1887,(R Z6134 u94 94),Z1887,Z1887⟩,⟨Z2942,Z7418,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4331,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1384,Z5375,Z1384,Z1384⟩,⟨(R u43 Z2213 43),(R (R Z6587 u54 54) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z3165 62),(R Z7579 u94 94),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3255,(R Z7632 u64 64),(R u1 Z12 1)⟩,⟨Z932,Z4430,Z932,Z932⟩,⟨Z1420,Z5425,Z1420,Z1420⟩,⟨(R u43 Z2244 43),(R Z6709 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z176,Z3525,(R Z7770 u94 94),Z176⟩,⟨Z1057,Z4934,Z1057,Z1057⟩,⟨Z1581,Z5556,Z1581,Z1581⟩,⟨(R u113 Z2519 113),(R Z6882 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3722,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1166,Z5046,Z1166,Z1166⟩,⟨(R u38 Z1742 38),Z5755,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2720 113),Z7215,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z615 u92 92),Z4120,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1301,Z5297,Z1301,Z1301⟩,⟨Z2020,Z6406,Z2020,Z2020⟩,⟨(R Z2998 u126 126),(R Z7450 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R Z7658 u94 94),(R u65 Z34 65)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z1436,Z5453,Z1436,Z1436⟩,⟨(R u45 Z2306 45),Z6785,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3574,(R Z7788 u94 94),(R u1 Z213 1)⟩,⟨Z1091,Z4957,Z1091,Z1091⟩,⟨Z1600,Z5605,Z1600,Z1600⟩,⟨(R u113 Z2556 113),Z6960,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨(R u107 Z1827 107),Z5851,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2797 56),(R Z7262 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u14 Z676 14),Z4250,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1318,Z5329,Z1318,Z1318⟩,⟨(R u112 Z2080 112),(R Z6478 u54 54),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3052,(R Z7502 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R Z7695 u92 92),(R u65 Z67 65)⟩,⟨Z997,Z4563,Z997,Z997⟩,⟨Z1509,Z5491,Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u111 111),Z6812,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3618,(R Z7823 u54 54),(R (R Z298 u78 78) u102 102)⟩,⟨Z1125,Z4981,Z1125,Z1125⟩,⟨Z1616,Z5657,Z1616,Z1616⟩,⟨(R u113 Z2617 113),(R Z7007 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3873,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1210 56),Z5235,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1870,Z6054,Z1870,Z1870⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z7401 u92 92),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4302,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1353,Z5353,Z1353,Z1353⟩,⟨(R Z2180 u46 46),(R (R Z6554 u54 54) u92 92),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R Z3103 u92 92),(R Z7545 u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R (R Z7739 u92 92) u94 94),(R u65 Z127 65)⟩,⟨Z1021,Z4684,Z1021,Z1021⟩,⟨(R u14 Z1533 14),Z5526,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u49 Z2496 49),(R Z6851 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3677,(R Z7847 u64 64),(R u72 Z334 72)⟩,⟨Z1150,Z5006,Z1150,Z1150⟩,⟨(R u16 Z1637 16),Z5697,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2675 u120 120),(R (R Z7128 u92 92) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4070,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6194 u92 92),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u62 Z2958 62),(R Z7424 u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨Z1399,Z5383,Z1399,Z1399⟩,⟨(R u43 Z2222 43),(R Z6594 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R (R Z3183 u46 46) u54 54) 62),(R (R Z7593 u54 54) u92 92),(R u62 (R (R Z3183 u46 46) u54 54) 62),(R u62 (R (R Z3183 u46 46) u54 54) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3262 u111 111),(R Z7646 u92 92),(R u65 Z21 65)⟩,⟨Z941,Z4468,Z941,Z941⟩,⟨Z1424,Z5432,Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R Z6721 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u72 Z180 72),Z3547,(R (R Z7775 u64 64) u94 94),(R u72 Z180 72)⟩,⟨Z1067,Z4940,Z1067,Z1067⟩,⟨Z1585,Z5571,Z1585,Z1585⟩,⟨(R u49 Z2525 49),Z6933,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3738,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1175,Z5195,Z1175,Z1175⟩,⟨Z1772,Z5771,Z1772,Z1772⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7233,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4206,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1306,Z5313,Z1306,Z1306⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨(R u43 Z3009 43),(R Z7455 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R Z7663 u54 54),(R u1 Z38 1)⟩,⟨Z984,Z4520,Z984,Z984⟩,⟨Z1466,Z5461,Z1466,Z1466⟩,⟨(R u45 Z2311 45),(R Z6792 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R (R Z7792 u54 54) u94 94),(R u65 Z227 65)⟩,⟨Z1096,Z4965,Z1096,Z1096⟩,⟨Z1604,Z5611,Z1604,Z1604⟩,⟨Z2575,(R Z6967 u54 54),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z471 14),Z3831,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1191,Z5216,Z1191,Z1191⟩,⟨Z1847,Z5982,Z1847,Z1847⟩,⟨Z2830,Z7272,Z2830,Z2830⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4256,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1322,Z5334,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6497 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7511 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R (R Z7701 u54 54) u94 94),(R u65 Z71 65)⟩,⟨Z1001,Z4578,Z1001,Z1001⟩,⟨(R Z1515 u94 94),Z5507,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6821,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z320,Z3633,(R (R Z7829 u54 54) u64 64),Z320⟩,⟨Z1133,Z4988,Z1133,Z1133⟩,⟨Z1620,Z5665,Z1620,Z1620⟩,⟨(R u56 Z2645 56),(R Z7021 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3877,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1222 u8 8),Z5240,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1877,Z6074,Z1877,Z1877⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z7406,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4314,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1357 u92 92),Z5362,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2202,(R Z6570 u94 94),Z2202,Z2202⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7560 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R (R Z7750 u54 54) u92 92),Z141⟩,⟨Z1028,Z4726,Z1028,Z1028⟩,⟨(R u62 Z1537 62),Z5533,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u113 Z2507 113),Z6857,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3683,Z341,Z341⟩,⟨Z1154,Z5014,Z1154,Z1154⟩,⟨Z1660,Z5711,Z1660,Z1660⟩,⟨(R Z2679 u120 120),(R (R Z7144 u64 64) u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4080,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1267,Z5267,Z1267,Z1267⟩,⟨(R u38 Z1944 38),Z6298,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u62 Z2965 62),(R Z7430 u54 54),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z906,Z4383,Z906,Z906⟩,⟨(R Z1407 u92 92),Z5397,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),(R Z6626 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u64 64),(R (R Z7601 u54 54) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3300 112),(R Z7650 u92 92),(R u65 Z25 65)⟩,⟨Z960,Z4476,Z960,Z960⟩,⟨Z1428,Z5440,Z1428,Z1428⟩,⟨(R u107 Z2271 107),Z6742,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u72 Z185 72),Z3555,(R Z7780 u94 94),(R u72 Z185 72)⟩,⟨Z1072,Z4946,Z1072,Z1072⟩,⟨Z1589,Z5587,Z1589,Z1589⟩,⟨(R u49 Z2532 49),(R Z6937 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3765,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1179,Z5199,Z1179,Z1179⟩,⟨(R Z1780 u102 102),Z5787,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7239 u94 94),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4216,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1310,Z5317,Z1310,Z1310⟩,⟨(R Z2046 u111 111),Z6438,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3033 107),(R (R Z7460 u64 64) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3353,(R Z7678 u54 54),(R u1 Z43 1)⟩,⟨Z989,Z4544,Z989,Z989⟩,⟨Z1477,Z5467,Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z6798,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z7798,(R u65 Z237 65)⟩,⟨Z1101,Z4969,Z1101,Z1101⟩,⟨Z1608,Z5624,Z1608,Z1608⟩,⟨(R u113 Z2602 113),(R Z6983 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3858,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1195,Z5223,Z1195,Z1195⟩,⟨Z1856,Z6006,Z1856,Z1856⟩,⟨(R Z2835 u120 120),Z7280,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4270,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1326,Z5341,Z1326,Z1326⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6522,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3080,(R (R Z7527 u54 54) u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R (R Z7729 u54 54) u64 64),(R u1 Z91 1)⟩,⟨Z1005,Z4596,Z1005,Z1005⟩,⟨(R u14 Z1522 14),Z5512,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6833,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨(R Z325 u8 8),Z3653,(R Z7836 u64 64),(R Z325 u8 8)⟩,⟨(R Z1142 u94 94),Z4993,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1624,Z5673,Z1624,Z1624⟩,⟨Z2652,(R Z7032 u54 54),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1232,Z5247,Z1232,Z1232⟩,⟨Z1883,Z6118,Z1883,Z1883⟩,⟨(R u113 Z2924 113),Z7412,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4324,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1362,Z5367,Z1362,Z1362⟩,⟨Z2206,(R Z6581 u94 94),Z2206,Z2206⟩,⟨(R u109 Z3147 109),Z7573,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3503,(R (R Z7759 u54 54) u92 92),(R Z164 u8 8)⟩,⟨(R Z1037 u92 92),Z4923,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1573,Z5541,Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R Z6870 u54 54),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z345,Z3708,Z345,Z345⟩,⟨Z1158,Z5022,Z1158,Z1158⟩,⟨(R (R Z1675 u80 80) u94 94),Z5722,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2699 49),(R Z7168 u54 54),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4084,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1279,Z5274,Z1279,Z1279⟩,⟨(R (R u38 Z1965 38) u46 46),Z6358,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨Z2987,(R Z7435 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z921,Z4396,Z921,Z921⟩,⟨(R Z1411 u92 92),Z5407,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),Z6662,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3238,(R Z7608 u54 54),Z3238,Z3238⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,(R Z7627 u54 54),(R u1 Z5 1)⟩,⟨Z927,Z4420,Z927,Z927⟩,⟨Z1417,Z5421,Z1417,Z1417⟩,⟨(R u107 Z2240 107),(R Z6694 u54 54),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u72 Z173 72),Z3521,(R (R (R Z7765 u54 54) u64 64) u92 92),(R u72 Z173 72)⟩,⟨Z1042,Z4928,Z1042,Z1042⟩,⟨Z1578,Z5550,Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z6875,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3716,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1163,Z5039,Z1163,Z1163⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5742,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7193 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4110,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1287,Z5284,Z1287,Z1287⟩,⟨Z2006,Z6382,Z2006,Z2006⟩,⟨(R Z2995 u126 126),(R Z7447 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,(R Z7655 u94 94),(R u65 Z30 65)⟩,⟨Z970,Z4502,Z970,Z970⟩,⟨Z1433,Z5447,Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z6781,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3569,(R Z7785 u94 94),(R u1 Z195 1)⟩,⟨Z1088,Z4954,Z1088,Z1088⟩,⟨Z1595,Z5597,Z1595,Z1595⟩,⟨(R u113 Z2553 113),Z6954,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,Z5208,Z1184,Z1184⟩,⟨Z1807,Z5815,Z1807,Z1807⟩,⟨(R u56 Z2793 56),(R (R Z7256 u64 64) u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z665 u78 78),Z4242,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1315,Z5326,Z1315,Z1315⟩,⟨(R u56 (R u38 Z2052 38) 56),(R Z6457 u94 94),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R u107 Z3044 107),(R Z7484 u54 54),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R Z7686 u64 64),(R u65 Z64 65)⟩,⟨Z994,Z4555,Z994,Z994⟩,⟨Z1504,Z5478,Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z6806,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3615,Z7809,(R u38 (R u14 Z267 14) 38)⟩,⟨Z1112,Z4978,Z1112,Z1112⟩,⟨Z1613,Z5651,Z1613,Z1613⟩,⟨(R u113 Z2613 113),(R Z7003 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨Z1201,Z5229,Z1201,Z1201⟩,⟨Z1866,Z6034,Z1866,Z1866⟩,⟨(R u56 Z2847 56),(R Z7291 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4288,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨(R Z2176 u46 46),(R Z6542 u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z3100 u92 92),(R (R Z7538 u64 64) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z7736 u92 92) u94 94),(R u65 Z117 65)⟩,⟨Z1016,Z4664,Z1016,Z1016⟩,⟨(R u62 (R u14 Z1529 14) 62),Z5522,(R u62 (R u14 Z1529 14) 62),(R u62 (R u14 Z1529 14) 62)⟩,⟨(R u49 Z2491 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3672,(R Z7843 u54 54),(R u72 Z331 72)⟩,⟨(R Z1147 u94 94),Z5002,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1631 16),Z5690,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2669,(R Z7098 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u72 Z1241 72),Z5255,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1888,(R Z6154 u54 54),Z1888,Z1888⟩,⟨Z2946,(R Z7419 u54 54),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1385,Z5376,Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z6589 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64),(R Z7584 u54 54),(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3258 u111 111),(R Z7634 u94 94),(R u1 Z18 1)⟩,⟨Z933,Z4432,Z933,Z933⟩,⟨Z1421,Z5428,Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z6714,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z177,Z3540,(R (R Z7772 u54 54) u94 94),Z177⟩,⟨Z1063,Z4936,Z1063,Z1063⟩,⟨Z1582,Z5558,Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R Z6897 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3733,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1167,Z5055,Z1167,Z1167⟩,⟨(R u38 Z1743 38),Z5758,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2725 113),(R Z7218 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4192,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1302,Z5300,Z1302,Z1302⟩,⟨Z2021,(R Z6410 u92 92),Z2021,Z2021⟩,⟨Z2999,(R Z7451 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R (R Z7659 u64 64) u94 94),Z35⟩,⟨Z981,Z4514,Z981,Z981⟩,⟨Z1437,Z5454,Z1437,Z1437⟩,⟨(R u45 Z2307 45),Z6787,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R Z7789 u94 94),(R u65 Z221 65)⟩,⟨Z1093,Z4959,Z1093,Z1093⟩,⟨Z1601,Z5607,Z1601,Z1601⟩,⟨(R u113 Z2557 113),(R Z6961 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,⟨Z1188,Z5212,Z1188,Z1188⟩,⟨(R u107 Z1828 107),Z5861,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2807,(R Z7263 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u14 Z679 14),Z4251,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1319,Z5330,Z1319,Z1319⟩,⟨(R u72 Z2082 72),Z6482,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z3067,(R Z7503 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R (R Z7696 u64 64) u92 92),(R u65 Z68 65)⟩,⟨Z998,Z4564,Z998,Z998⟩,⟨Z1510,Z5493,Z1510,Z1510⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6813,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z300,Z3619,(R Z7826 u64 64),Z300⟩,⟨Z1127,Z4982,Z1127,Z1127⟩,⟨Z1617,Z5660,Z1617,Z1617⟩,⟨Z2626,(R (R Z7008 u64 64) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z507 u78 78),Z3874,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1214 56),Z5236,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1873,Z6058,Z1873,Z1873⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R Z7402 u94 94),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4304,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5356,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2199,(R Z6558 u92 92),Z2199,Z2199⟩,⟨(R Z3104 u92 92),Z7552,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R (R (R Z7740 u64 64) u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z1022,Z4689,Z1022,Z1022⟩,⟨(R u62 Z1534 62),Z5529,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2499 49),(R (R Z6852 u54 54) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z335 72),Z3679,(R Z7849 u54 54),(R u72 Z335 72)⟩,⟨Z1151,Z5009,Z1151,Z1151⟩,⟨(R u16 Z1639 16),Z5706,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2676 u120 120),(R Z7137 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4072,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z6198 u94 94),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u62 Z2959 62),(R Z7425 u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z898,Z4374,Z898,Z898⟩,⟨Z1400,Z5384,Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R Z6595 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64),(R Z7597 u94 94),(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u111 111),(R Z7647 u92 92),(R u65 Z22 65)⟩,⟨Z957,Z4470,Z957,Z957⟩,⟨Z1425,Z5433,Z1425,Z1425⟩,⟨(R u43 Z2252 43),Z6725,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z181,Z3550,(R Z7776 u94 94),Z181⟩,⟨Z1068,Z4941,Z1068,Z1068⟩,⟨Z1586,Z5574,Z1586,Z1586⟩,⟨(R u49 Z2526 49),Z6934,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3739,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1176,Z5196,Z1176,Z1176⟩,⟨Z1773,Z5773,Z1773,Z1773⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7234 u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4208,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1307,Z5314,Z1307,Z1307⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R u43 Z3018 43),(R Z7456 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R Z7669 u54 54),(R u1 Z39 1)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨Z1467,Z5463,Z1467,Z1467⟩,⟨(R (R u45 Z2312 45) u46 46),Z6794,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R u65 Z231 65),Z3585,(R (R (R Z7793 u54 54) u64 64) u94 94),(R u65 Z231 65)⟩,⟨Z1097,Z4966,Z1097,Z1097⟩,⟨Z1605,Z5614,Z1605,Z1605⟩,⟨(R u49 Z2576 49),(R Z6973 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3833,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1192,Z5219,Z1192,Z1192⟩,⟨Z1849,Z5986,Z1849,Z1849⟩,⟨Z2831,(R Z7277 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z688 14),Z4258,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1323,Z5337,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6498 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3076,(R (R Z7522 u92 92) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z87,Z3452,(R Z7702 u94 94),Z87⟩,⟨Z1002,Z4580,Z1002,Z1002⟩,⟨(R Z1516 u94 94),Z5509,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 Z2473 112),Z6823,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z321 u8 8),Z3641,(R Z7831 u64 64),(R Z321 u8 8)⟩,⟨Z1134,Z4990,Z1134,Z1134⟩,⟨Z1621,Z5666,Z1621,Z1621⟩,⟨(R u56 Z2646 56),(R Z7023 u54 54),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1228,Z5241,Z1228,Z1228⟩,⟨Z1879,Z6082,Z1879,Z1879⟩,⟨(R u49 Z2902 49),(R Z7407 u54 54),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4316,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5363,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2203,(R Z6574 u94 94),Z2203,Z2203⟩,⟨(R u45 Z3121 45),(R Z7561 u54 54),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z161,Z3498,(R (R Z7753 u64 64) u92 92),Z161⟩,⟨Z1031,Z4728,Z1031,Z1031⟩,⟨(R u62 (R u14 Z1538 14) 62),Z5535,(R u62 (R u14 Z1538 14) 62),(R u62 (R u14 Z1538 14) 62)⟩,⟨(R u113 Z2508 113),Z6858,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z342,Z3684,Z342,Z342⟩,⟨Z1155,Z5015,Z1155,Z1155⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5714,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2680 u120 120),(R Z7159 u54 54),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4081,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1275,Z5268,Z1275,Z1275⟩,⟨(R u38 Z1950 38),(R Z6310 u92 92),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2970,Z7431,Z2970,Z2970⟩⟩,⟨⟨Z907,Z4384,Z907,Z907⟩,⟨(R Z1408 u92 92),Z5400,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6638 u54 54),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3235 u64 64),(R Z7602 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3309 112),(R (R Z7651 u64 64) u92 92),(R u65 Z26 65)⟩,⟨Z962,Z4480,Z962,Z962⟩,⟨Z1429,Z5442,Z1429,Z1429⟩,⟨(R u107 Z2272 107),Z6758,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u72 Z186 72),Z3557,(R (R Z7781 u64 64) u94 94),(R u72 Z186 72)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1590,Z5588,Z1590,Z1590⟩,⟨(R u113 Z2549 113),Z6941,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3769,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1180,Z5201,Z1180,Z1180⟩,⟨Z1781,Z5796,Z1781,Z1781⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7246,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4220,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1311,Z5318,Z1311,Z1311⟩,⟨(R Z2047 u111 111),Z6442,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3035 107),Z7463,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,Z7679,(R u1 Z44 1)⟩,⟨Z990,Z4550,Z990,Z990⟩,⟨Z1489,Z5470,Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z6800,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3606,Z7803,(R u65 Z239 65)⟩,⟨Z1103,Z4970,Z1103,Z1103⟩,⟨Z1609,Z5635,Z1609,Z1609⟩,⟨(R u113 Z2603 113),(R (R Z6992 u92 92) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨Z1196,Z5224,Z1196,Z1196⟩,⟨Z1858,(R Z6013 u54 54),Z1858,Z1858⟩,⟨(R Z2836 u120 120),(R Z7282 u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z750,Z4272,Z750,Z750⟩,⟨Z1327,Z5342,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6526,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3083,(R (R Z7530 u64 64) u92 92),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R Z7732 u64 64),(R u1 Z100 1)⟩,⟨Z1006,Z4600,Z1006,Z1006⟩,⟨(R u62 Z1523 62),Z5515,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R Z6839 u92 92) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z326,Z3654,(R Z7837 u54 54),Z326⟩,⟨(R Z1143 u94 94),Z4995,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1625,Z5674,Z1625,Z1625⟩,⟨Z2662,(R (R Z7033 u54 54) u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u72 Z1233 72),Z5248,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1884,Z6122,Z1884,Z1884⟩,⟨(R u113 Z2928 113),(R Z7413 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4326,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1365,Z5370,Z1365,Z1365⟩,⟨(R u43 Z2210 43),(R Z6582 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3150 109),(R Z7574 u54 54),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z165,Z3505,(R Z7760 u92 92),Z165⟩,⟨Z1038,Z4924,Z1038,Z1038⟩,⟨Z1574,Z5542,Z1574,Z1574⟩,⟨(R u113 Z2512 113),Z6871,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z346,Z3710,Z346,Z346⟩,⟨Z1159,Z5023,Z1159,Z1159⟩,⟨(R (R Z1676 u80 80) u92 92),Z5724,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2700 49),Z7189,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z584 16),Z4088,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1281,Z5276,Z1281,Z1281⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),(R Z6362 u92 92),(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,⟨Z2988,Z7442,Z2988,Z2988⟩⟩,⟨⟨Z922,Z4400,Z922,Z922⟩,⟨Z1412,Z5416,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z6674 u54 54),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3239,(R Z7619 u54 54),Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3250,(R Z7628 u54 54),(R u1 Z8 1)⟩,⟨Z930,Z4422,Z930,Z930⟩,⟨Z1418,Z5422,Z1418,Z1418⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6697 u54 54) u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u72 Z174 72),Z3522,(R (R Z7767 u64 64) u92 92),(R u72 Z174 72)⟩,⟨Z1044,Z4930,Z1044,Z1044⟩,⟨Z1579,Z5552,Z1579,Z1579⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3718,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1164,Z5041,Z1164,Z1164⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5751,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4112,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1292,Z5292,Z1292,Z1292⟩,⟨Z2017,(R Z6386 u54 54),Z2017,Z2017⟩,⟨Z2996,(R Z7448 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R (R Z7656 u54 54) u94 94),(R u65 Z31 65)⟩,⟨Z971,Z4504,Z971,Z971⟩,⟨Z1434,Z5448,Z1434,Z1434⟩,⟨(R u107 Z2277 107),(R Z6783 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3570,(R (R Z7786 u64 64) u94 94),(R u1 Z200 1)⟩,⟨Z1089,Z4955,Z1089,Z1089⟩,⟨Z1596,Z5598,Z1596,Z1596⟩,⟨(R u113 Z2554 113),(R Z6955 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1185,Z5209,Z1185,Z1185⟩,⟨(R u107 Z1815 107),Z5840,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2795 56),(R Z7257 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4244,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1316,Z5327,Z1316,Z1316⟩,⟨(R u56 Z2055 56),(R Z6458 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3045 107),(R (R Z7485 u54 54) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R Z7687 u64 64),(R u65 Z65 65)⟩,⟨Z995,Z4556,Z995,Z995⟩,⟨Z1506,Z5480,Z1506,Z1506⟩,⟨(R u109 Z2326 109),(R Z6808 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3616,(R Z7812 u54 54),(R u72 Z276 72)⟩,⟨Z1122,Z4979,Z1122,Z1122⟩,⟨Z1614,Z5653,Z1614,Z1614⟩,⟨(R u113 Z2614 113),(R Z7004 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨(R u56 Z1205 56),Z5232,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1867,Z6046,Z1867,Z1867⟩,⟨(R u56 Z2850 56),(R Z7292 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4290,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1342,Z5351,Z1342,Z1342⟩,⟨(R Z2177 u46 46),(R Z6549 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R Z3101 u92 92),Z7540,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,(R (R (R Z7737 u54 54) u92 92) u94 94),(R u65 Z118 65)⟩,⟨Z1018,Z4672,Z1018,Z1018⟩,⟨(R u14 Z1531 14),Z5523,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u49 Z2492 49),(R Z6849 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3674,(R Z7844 u54 54),(R u72 Z332 72)⟩,⟨Z1148,Z5003,Z1148,Z1148⟩,⟨(R u16 Z1633 16),Z5692,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2670,(R Z7109 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z554 107),Z4054,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u72 Z1244 72),Z5257,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1889,Z6182,Z1889,Z1889⟩,⟨Z2950,Z7420,Z2950,Z2950⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1397,Z5379,Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R Z6590 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R Z7588 u92 92) u94 94),(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u111 111),(R (R Z7643 u92 92) u94 94),(R u65 Z19 65)⟩,⟨Z934,Z4444,Z934,Z934⟩,⟨Z1422,Z5430,Z1422,Z1422⟩,⟨(R u43 Z2246 43),Z6716,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u72 Z178 72),Z3545,(R Z7773 u94 94),(R u72 Z178 72)⟩,⟨Z1064,Z4937,Z1064,Z1064⟩,⟨Z1583,Z5566,Z1583,Z1583⟩,⟨Z2522,Z6898,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z392 72),Z3735,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1172,Z5193,Z1172,Z1172⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨(R u113 Z2726 113),(R Z7226 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4200,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1304,Z5302,Z1304,Z1304⟩,⟨Z2028,(R Z6414 u94 94),Z2028,Z2028⟩,⟨(R u43 Z3002 43),(R (R Z7452 u64 64) u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z7660,(R u1 Z36 1)⟩,⟨Z982,Z4515,Z982,Z982⟩,⟨Z1438,Z5455,Z1438,Z1438⟩,⟨(R u45 Z2309 45),Z6788,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,(R (R Z7790 u64 64) u94 94),(R u65 Z225 65)⟩,⟨Z1094,Z4960,Z1094,Z1094⟩,⟨Z1602,Z5608,Z1602,Z1602⟩,⟨(R u113 Z2558 113),(R Z6962 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨Z1189,Z5213,Z1189,Z1189⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨Z2827,(R (R Z7264 u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4252,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1320,Z5331,Z1320,Z1320⟩,⟨(R u112 (R u72 Z2084 72) 112),Z6486,(R u112 (R u72 Z2084 72) 112),(R u112 (R u72 Z2084 72) 112)⟩,⟨(R Z3073 u64 64),Z7507,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R Z7697 u94 94),(R u65 Z69 65)⟩,⟨Z999,Z4566,Z999,Z999⟩,⟨(R Z1513 u94 94),Z5496,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6819 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z315,Z3620,(R Z7827 u54 54),Z315⟩,⟨Z1128,Z4984,Z1128,Z1128⟩,⟨Z1618,Z5662,Z1618,Z1618⟩,⟨Z2628,(R Z7012 u54 54),Z2628,Z2628⟩⟩,⟨⟨(R Z508 u78 78),Z3875,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 Z1216 56),Z5237,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1875,(R Z6062 u92 92),Z1875,Z1875⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z7403,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4310,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5357,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2200,(R Z6562 u92 92),Z2200,Z2200⟩,⟨Z3105,(R Z7553 u54 54),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7742 u92 92),(R u65 Z130 65)⟩,⟨Z1025,Z4691,Z1025,Z1025⟩,⟨(R u62 (R u14 Z1535 14) 62),Z5531,(R u62 (R u14 Z1535 14) 62),(R u62 (R u14 Z1535 14) 62)⟩,⟨(R u49 Z2505 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z336 72),Z3680,(R (R Z7850 u54 54) u64 64),(R u72 Z336 72)⟩,⟨Z1152,Z5011,Z1152,Z1152⟩,⟨(R u16 Z1642 16),Z5708,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2677 u120 120),(R (R Z7141 u54 54) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,Z4074,Z559,Z559⟩,⟨Z1257,Z5262,Z1257,Z1257⟩,⟨(R u109 Z1931 109),(R Z6218 u54 54),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2962,Z7428,Z2962,Z2962⟩⟩,⟨⟨Z904,Z4378,Z904,Z904⟩,⟨Z1403,Z5387,Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7599 u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3296 112),(R (R Z7648 u54 54) u92 92),(R u65 Z23 65)⟩,⟨Z958,Z4472,Z958,Z958⟩,⟨Z1426,Z5436,Z1426,Z1426⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6730 u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z183,Z3551,(R Z7777 u94 94),Z183⟩,⟨Z1070,Z4942,Z1070,Z1070⟩,⟨Z1587,Z5576,Z1587,Z1587⟩,⟨(R u49 Z2530 49),Z6935,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3756,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1177,Z5197,Z1177,Z1177⟩,⟨(R Z1778 u102 102),Z5776,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7237 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4212,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1308,Z5315,Z1308,Z1308⟩,⟨(R Z2043 u111 111),Z6430,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3028 107),(R (R Z7457 u54 54) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z7672 u64 64),(R u1 Z41 1)⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨Z1468,Z5464,Z1468,Z1468⟩,⟨(R u109 Z2314 109),(R Z6796 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R (R Z7796 u64 64) u94 94),(R u65 Z232 65)⟩,⟨Z1098,Z4967,Z1098,Z1098⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6977,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z3843,Z475,Z475⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨Z1850,(R Z5990 u92 92),Z1850,Z1850⟩,⟨Z2833,Z7278,Z2833,Z2833⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z4260,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z1324,Z5339,Z1324,Z1324⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6514,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3077 u64 64),(R Z7523 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z7703 u94 94),Z88⟩,⟨Z1003,Z4586,Z1003,Z1003⟩,⟨(R Z1517 u94 94),Z5510,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 Z2475 112),Z6824,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z322 u8 8),Z3651,(R Z7833 u54 54),(R Z322 u8 8)⟩,⟨Z1137,Z4991,Z1137,Z1137⟩,⟨Z1622,Z5669,Z1622,Z1622⟩,⟨(R u56 Z2647 56),(R Z7027 u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3879,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1229,Z5244,Z1229,Z1229⟩,⟨Z1880,(R Z6086 u54 54),Z1880,Z1880⟩,⟨Z2916,(R Z7410 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4318,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1360,Z5364,Z1360,Z1360⟩,⟨Z2204,(R Z6577 u94 94),Z2204,Z2204⟩,⟨(R u109 Z3143 109),(R Z7569 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3500,(R Z7754 u92 92),(R Z162 u8 8)⟩,⟨Z1034,Z4921,Z1034,Z1034⟩,⟨(R u62 (R u14 Z1539 14) 62),Z5536,(R u62 (R u14 Z1539 14) 62),(R u62 (R u14 Z1539 14) 62)⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z343,Z3686,Z343,Z343⟩,⟨Z1156,Z5018,Z1156,Z1156⟩,⟨(R (R Z1673 u92 92) u94 94),Z5716,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨Z2681,Z7164,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z577 16),Z4082,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1276,Z5270,Z1276,Z1276⟩,⟨(R u38 Z1956 38),Z6350,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2976,(R Z7433 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z908,Z4386,Z908,Z908⟩,⟨(R Z1409 u92 92),Z5402,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6658 u54 54),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3236 u64 64),(R Z7603 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3312 u120 120) u126 126),(R Z7652 u94 94),(R u65 Z27 65)⟩,⟨Z967,Z4488,Z967,Z967⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6760 u54 54),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z187,Z3559,(R Z7782 u94 94),Z187⟩,⟨Z1077,Z4951,Z1077,Z1077⟩,⟨Z1591,Z5589,Z1591,Z1591⟩,⟨(R u113 Z2550 113),(R Z6942 u54 54),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3773,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1181,Z5202,Z1181,Z1181⟩,⟨(R Z1782 u102 102),Z5799,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2787,(R (R Z7248 u92 92) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z660 109),Z4228,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1312,Z5320,Z1312,Z1312⟩,⟨(R Z2048 u111 111),(R Z6446 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3037 107),Z7474,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R Z7681 u64 64),(R u1 Z45 1)⟩,⟨Z991,Z4552,Z991,Z991⟩,⟨Z1490,Z5472,Z1490,Z1490⟩,⟨(R u109 Z2322 109),Z6801,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3609,(R Z7804 u54 54),Z244⟩,⟨Z1106,Z4972,Z1106,Z1106⟩,⟨Z1610,Z5637,Z1610,Z1610⟩,⟨(R u113 Z2604 113),(R Z6996 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z3860,Z489,Z489⟩,⟨Z1197,Z5225,Z1197,Z1197⟩,⟨Z1859,(R Z6014 u54 54),Z1859,Z1859⟩,⟨(R Z2837 u120 120),Z7284,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z762,Z4274,Z762,Z762⟩,⟨Z1329,Z5343,Z1329,Z1329⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6533 u92 92) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3089,(R Z7534 u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R (R Z7733 u92 92) u94 94),(R u1 Z101 1)⟩,⟨Z1007,Z4612,Z1007,Z1007⟩,⟨(R u14 Z1525 14),Z5518,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R Z6842 u92 92),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u72 Z328 72),Z3656,(R Z7838 u54 54),(R u72 Z328 72)⟩,⟨Z1144,Z4996,Z1144,Z1144⟩,⟨Z1626,Z5677,Z1626,Z1626⟩,⟨Z2663,Z7068,Z2663,Z2663⟩⟩,⟨⟨(R u107 Z545 107),Z3883,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u72 Z1235 72),Z5249,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R u113 Z2934 113),(R Z7414 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4329,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1371,Z5372,Z1371,Z1371⟩,⟨(R u43 Z2211 43),(R (R Z6585 u54 54) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3151 109),Z7575,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3506,(R (R Z7762 u64 64) u92 92),(R Z166 u8 8)⟩,⟨(R Z1039 u92 92),Z4925,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1575,Z5544,Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z352,Z3712,Z352,Z352⟩,⟨Z1160,Z5026,Z1160,Z1160⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5732,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2708 113),Z7190,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z589,Z4096,Z589,Z589⟩,⟨Z1283,Z5278,Z1283,Z1283⟩,⟨(R (R (R u38 Z1968 38) u46 46) u54 54),(R Z6366 u94 94),(R (R (R u38 Z1968 38) u46 46) u54 54),(R (R (R u38 Z1968 38) u46 46) u54 54)⟩,⟨Z2992,(R Z7443 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z923,Z4410,Z923,Z923⟩,⟨Z1414,Z5418,Z1414,Z1414⟩,⟨(R u107 Z2234 107),Z6682,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3241,(R Z7623 u54 54),Z3241,Z3241⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40543 ok40543)
