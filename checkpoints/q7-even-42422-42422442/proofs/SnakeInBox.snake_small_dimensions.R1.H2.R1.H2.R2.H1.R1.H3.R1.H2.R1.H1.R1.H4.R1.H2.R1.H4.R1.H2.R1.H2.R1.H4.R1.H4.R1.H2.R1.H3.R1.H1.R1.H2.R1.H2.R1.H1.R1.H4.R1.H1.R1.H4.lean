import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 6936804525309719674918) (lf 57349)) (node (lf 31339370061833) (lf 8855364976076177129488) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 8855355999663247949896) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 90169483231246) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84122371432581) (lf 3506557) (lf 8560118009296671146032) (lf 84122371432581)) (node (lf 97318390292645) (lf 9371702681051725103134) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 140753462091886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110621361578709332567834670) (lf 8707601874500905631764) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10035389090457605750796) (lf 94568939208748) (lf 9002947960054632546364) (lf 10035389090457605750796)) (node (lf 132503030800529) (lf 7084369471799921393704) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353737) (lf 8781442887394336833544) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 134151828045866) (lf 2007157) (lf 2007157))) (node (node (lf 12684845205) (lf 1144026468625399884) (lf 12684845205) (lf 12684845205)) (node (lf 12953526455) (lf 1008911876090232878) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 801731996492808204) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 8560054952304818077732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3457359) (lf 6567833617236861780010) (lf 1597579)) (node (lf 128104984289445) (lf 6715371531134182948888) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912811079) (lf 122607894986764) (lf 6912811079) (lf 6912811079)) (node (lf 15638241449) (lf 8560036925811680657422) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 1144021517400522768) (lf 9003083061446384140336) (lf 1006739467)) (node (lf 3288719403) (lf 1008893184392413214) (lf 3288719403) (lf 3288719403)) (node (lf 131405666967755) (lf 140746615259144) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 7674647256766074994708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 13086703662) (lf 1153051262549065832) (lf 12013723795)) (node (lf 4094107699) (lf 9371954888128416448552) (lf 4094107699) (lf 4094107699)) (node (lf 16376168596) (lf 1153051256106614792) (lf 16376168596) (lf 16376168596)) (node (lf 17249001717) (lf 134152364916786) (lf 17249001717) (lf 17249001717))) (node (node (lf 352291) (lf 711647909854298128) (lf 352291) (lf 352291)) (node (lf 4094124077) (lf 7379562420672666271798) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 1098971775351734284) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 6936777502612443775012) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7674674290458467172394) (lf 11074183301)) (node (lf 58827026571307) (lf 7084369463003828371480) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527527676485861384) (lf 2097375) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 7231970431693979353102) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270329483268) (lf 1144003925751349272) (lf 9002947954557074407474) (lf 9887797121270329483268)) (node (lf 7449468967) (lf 7527136360068471586846) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 101164197019656) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363565) (lf 91270471270436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 1008913531129298998) (lf 10671546515) (lf 10671546515)) (node (lf 4093943829) (lf 864785690750566444) (lf 4093943829) (lf 4093943829)) (node (lf 2023575) (lf 792714901499052044) (lf 2023575) (lf 2023575)) (node (lf 1007675) (lf 17181409340) (lf 1007675) (lf 1007675))) (node (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 8523358239) (lf 927847081589604410) (lf 8523358239) (lf 8523358239)) (node (lf 7047258181) (lf 1098976173398310924) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707709969688055742500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3375473) (lf 9003056036550084984874) (lf 1122313)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1004403883784994864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823917) (lf 1153055654555844622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 8781587028970692018232) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 9371954882630858309662) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553901283135817486237712) (lf 6494001586253917896712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314353) (lf 101166210285606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094462613) (lf 139651063988282) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107986675685277862) (lf 100059450884142) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826971) (lf 15972810764) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 17181818990) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 26940786663461) (lf 7379562399781945344016) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 7600959383852160712768) (lf 35738222010417) (lf 35738222010417)) (node (lf 9003074085041038983332) (lf 1044942872669356044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 1153052357497307172) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 7231970444888118886438) (lf 77978150488493595035746308)) (node (lf 89462576903014139050622984) (lf 6346391613663047041048) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681079912863791333380) (lf 9371954905720602493000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 101164599672846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261111941) (lf 3473791) (lf 7231970450385677025328) (lf 110512261111941)) (node (lf 130303739125925) (lf 7084324430306089467934) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 738665108095467528) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 6567806583544469602324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114908697059465) (lf 878307491996762156) (lf 1153052359107919932) (lf 114908697059465)) (node (lf 1080961228892078224) (lf 900812289283145768) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966728) (lf 1153019370268934152) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007269) (lf 103365904662576) (lf 2007269) (lf 2007269))) (node (node (lf 12617728148) (lf 1144037463741677664) (lf 12617728148) (lf 12617728148)) (node (lf 12953526441) (lf 927853678659469358) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457348688) (lf 1044926379994693644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 1153014974101405732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8560081977201117233194) (lf 1089541)) (node (lf 101716705222793) (lf 774702701878804504) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1004417076045676564) (lf 15503843527) (lf 15503843527)) (node (lf 132506789159081) (lf 6936741461720796839950) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403045515) (lf 774708756306296856) (lf 7674674294856513683506) (lf 10403045515)) (node (lf 26941189316623) (lf 7084369466302363254814) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717255) (lf 6272532570977943535624) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 6936804515414115024916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220755) (lf 112163272884270) (lf 1153052362329145452) (lf 1220755)) (node (lf 4094058533) (lf 900814488306303020) (lf 4094058533) (lf 4094058533)) (node (lf 729111) (lf 738668406630367244) (lf 729111) (lf 729111)) (node (lf 16577798329) (lf 114361557975096) (lf 16577798329) (lf 16577798329))) (node (node (lf 1400995) (lf 7600770206279531741200) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 8855301946572114755638) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 846773490995822604) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 8781451909986754379812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1153022671085568042) (lf 2617319431)) (node (lf 129204227498123) (lf 9371765728147973521432) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614601) (lf 1004400584444756004) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7674728318260832927758) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 878296495940796446) (lf 1153049059901898802) (lf 43433863553039)) (node (lf 26941189365777) (lf 9371810767442782191646) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412305) (lf 129751499767816) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 101166076067876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 1144021519950659638) (lf 12282159239) (lf 12282159239)) (node (lf 11363716799950966112276) (lf 1144008871808286764) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5973286937) (lf 1098959680723648524) (lf 5973286937) (lf 5973286937)) (node (lf 139654823035114) (lf 17181474884) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 88859811084653856798556166) (lf 864770297587679248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 3959808031) (lf 927851479636181050) (lf 3959808031) (lf 3959808031)) (node (lf 7852564517) (lf 1044936275599491084) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 8781532974780047196196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 1153052357899960362) (lf 40133852274697)) (node (lf 59926403964941) (lf 8855364980474223640600) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 1004403883919212594) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 97866467393556) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394254614662) (lf 774711505823563816) (lf 8781695115361749106744) (lf 927828394254614662)) (node (lf 91880723694654925561987088) (lf 774711498777133096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858316945) (lf 1153012773199069192) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107210014896) (lf 130853024677926) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 101165338640532) (lf 927848738507571264) (lf 101165338640532) (lf 101165338640532)) (node (lf 1107986125593821334) (lf 1080963973643681838) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 137453853294746) (lf 765702099425329164) (lf 137453853294746) (lf 137453853294746)) (node (lf 1148555360443678942) (lf 6789149506826970382372) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31339370061863) (lf 8855301925681393827856) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728433) (lf 7600977398250670227520) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 1044949469739221004) (lf 7449927719) (lf 7449927719)) (node (lf 3522869) (lf 8560054953404329705510) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 8560172046994641551398) (lf 1335429)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 8855446073854818779212) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175145191) (lf 129751902421006) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261243017) (lf 107212047761424) (lf 1153024870511509552) (lf 110512261243017)) (node (lf 130304812916909) (lf 8264916051025648255006) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756131049668) (lf 828737101985054728) (lf 129756131049668) (lf 129756131049668)) (node (lf 140203773485263) (lf 6567833605142233874452) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114358941237384) (lf 1008913530458210348) (lf 1153051260133146692) (lf 114358941237384)) (node (lf 3959873587) (lf 7527136365566029725736) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 1153022668803866632) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089207) (lf 130853695766576) (lf 2089207) (lf 2089207))) (node (node (lf 87421577519247) (lf 684626312090026000) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124083) (lf 1144037459110920238) (lf 4094124083) (lf 4094124083)) (node (lf 140752589668560) (lf 801734195516096524) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293449) (lf 7231916400593078714404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 6789203553321033809962) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 7379472332187444281368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 14966669354) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1153014972625010702) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 89620398686232) (lf 1153022671622438962) (lf 13624500363)) (node (lf 61026184060943) (lf 864777994169171998) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191291231262545068174) (lf 8559928836122088685576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 1153022669609173012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220741) (lf 139651063988270) (lf 1220741) (lf 1220741)) (node (lf 7852154917) (lf 1080958476085477420) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 828740400519954444) (lf 581655) (lf 581655)) (node (lf 17248886969) (lf 134152767569976) (lf 17248886969) (lf 17248886969))) (node (node (lf 88255274378863047984037892) (lf 6715371526736136437776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362559535) (lf 9371846809433940754486) (lf 4362559535) (lf 4362559535)) (node (lf 1925283) (lf 1062946276330831884) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 7674674287159932289060) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 8707709972986590625834) (lf 11208302727)) (node (lf 1053936882281627786) (lf 1008889885857628184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044949476249747652) (lf 1062972118612672548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194637) (lf 8781587005880947834894) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365067) (lf 878301993499017246) (lf 1153055656971763762) (lf 87420906365067)) (node (lf 62125695688745) (lf 9371846796239801221150) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388905489) (lf 6125057697579801018376) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507191877809) (lf 127554355527716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 107215269134394) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655847) (lf 8265006130714777223212) (lf 3825655847) (lf 3825655847)) (node (lf 680011) (lf 11408850956) (lf 680011) (lf 680011)) (node (lf 1711434936395464764) (lf 134154378182736) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 127004935774343) (lf 819734300911386640) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523276335) (lf 927853678659469370) (lf 8523276335) (lf 8523276335)) (node (lf 15638241477) (lf 140749836845068) (lf 15638241477) (lf 15638241477)) (node (lf 3506473) (lf 8781587017975575740452) (lf 3506473) (lf 3506473)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 8560090987698906873904) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 756691601904173086) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1004417078461595704) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 129752305074196) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361898509) (lf 107213658472488) (lf 1153051259327840312) (lf 44531361898509)) (node (lf 106114751766697) (lf 819747494782418984) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 7674611221371986198536) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 97867943788586) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 112155286781998) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 846766893925957644) (lf 794719) (lf 794719)) (node (lf 141304358904001) (lf 8781397866791225835556) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57728185999399) (lf 8265042144118633463824) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 8265069192104676802624) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257831) (lf 1062977062656868364) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 6789194543922755797030) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1153049059096592422) (lf 1335431)) (node (lf 101716168335497) (lf 8855148807692109463576) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758931077) (lf 1004403881100640264) (lf 13758931077) (lf 13758931077)) (node (lf 128108608430249) (lf 8560027918612425900046) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793297612932) (lf 900827137522073616) (lf 9003056039848619868208) (lf 7379454317793297612932)) (node (lf 1062952877965025450) (lf 86865311285278) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100949364644900102929465414) (lf 1044909887320064008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374734) (lf 9002803822876323872788) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3422724115) (lf 1144021519279570988) (lf 9003074071839315427408) (lf 3422724115)) (node (lf 100067571941522) (lf 9371810772940340330536) (lf 100067571941522) (lf 100067571941522)) (node (lf 1999044) (lf 1153024867827154952) (lf 1999044) (lf 1999044)) (node (lf 16577880247) (lf 103366038880306) (lf 16577880247) (lf 16577880247))) (node (node (lf 122056462221454) (lf 6198817656675055681552) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362575931) (lf 927841584031416374) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 936842186350477324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8781442902787499622436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 9002812842170206535722) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 864774695634190360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 14966784056) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 8560081961807954444302) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797105876965343236) (lf 900827138058944536) (lf 8560172053591711318066) (lf 9887797105876965343236)) (node (lf 3154468879) (lf 1008893184392511518) (lf 3154468879) (lf 3154468879)) (node (lf 44535523156041) (lf 90169080578056) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 1153049057888632852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893331) (lf 878307492667850806) (lf 10268893331) (lf 10268893331)) (node (lf 7852236857) (lf 7527091331768779194412) (lf 7852236857) (lf 7852236857)) (node (lf 2023647) (lf 1062927584632881164) (lf 2023647) (lf 2023647)) (node (lf 140753999036600) (lf 127555966140476) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1026915284316102818) (lf 9371702673355143708688) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362526751) (lf 9371954895824997842998) (lf 4362526751) (lf 4362526751)) (node (lf 8929278100447367282850) (lf 828760191729549324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 9002839860469435924516) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 33538393350187) (lf 7527136356769936703512) (lf 33538393350187) (lf 33538393350187)) (node (lf 1044949476249731208) (lf 1004399485067329574) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315497005) (lf 1153049057485979662) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 878307491057238046) (lf 8560172056890246201400) (lf 113810124972175)) (node (lf 26941055115281) (lf 8265069173412979130398) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 7231862342004387381256) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347153) (lf 17181212708) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84628054252196339615170568) (lf 123156241842234) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802102669491) (lf 9371846803936382615596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007643) (lf 13153894412) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 17181769832) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 864770297587777552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1581121) (lf 1144027563506122810) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1062952873400696844) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 1153049058962374692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 1153019372953288752) (lf 110510650499207)) (node (lf 59927477723173) (lf 7379454321087469649950) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 140752455139384) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 6567779561946705330196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 1144021519011135528) (lf 8560172059089269456956) (lf 26939175837705)) (node (lf 132504104607917) (lf 927833887449923624) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 6789194527430081380360) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 114360618450986) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 1080973874818842696) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 139646432919598) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 1062939679260966924) (lf 1843423) (lf 1843423)) (node (lf 1157564758318907584) (lf 6789167521225479897124) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57727649128485) (lf 8265060158517142978576) (lf 57727649128485) (lf 57727649128485)) (node (lf 1597507) (lf 9371954901322555981888) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1099008059235991564) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 6936777503711955402790) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 8560118003799113007142) (lf 90117)) (node (lf 57728186064937) (lf 9371873810140984098832) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 9371864833728054919240) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 91268994875406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92918464454789) (lf 3539325) (lf 8707691961886615994416) (lf 92918464454789)) (node (lf 103915728511147) (lf 774706000413687838) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 140753864745076) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 9002749779680795328532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10035389090457605750792) (lf 864785690750451747) (lf 1153035866433257532) (lf 10035389090457605750792)) (node (lf 132504104607889) (lf 8264961092519480180776) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 9002803816279254106120) (lf 123709085524113) (lf 123709085524113)) (node (lf 958579) (lf 17181261866) (lf 958579) (lf 958579))) (node (node (lf 1261716) (lf 1008919579315667022) (lf 1261716) (lf 1261716)) (node (lf 101717107875993) (lf 1080969471201902638) (lf 101717107875993) (lf 101717107875993)) (node (lf 12986944728738600517712) (lf 828753594659684364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 8707628904894762926116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3490127) (lf 6789194546121779052586) (lf 1335443)) (node (lf 101716168319113) (lf 756688304174596120) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 17181696012) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 1153012773601722382) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 734173610880778264) (lf 1153052358302613552) (lf 2885787659)) (node (lf 26941189349391) (lf 1080950779504082974) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 78074452492296) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946257) (lf 8707664924895688933396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 105564055535662) (lf 9003083092232709718120) (lf 12013756563)) (node (lf 3825623077) (lf 819749693805674540) (lf 3825623077) (lf 3825623077)) (node (lf 729171) (lf 1153052355618258952) (lf 729171) (lf 729171)) (node (lf 16577896633) (lf 17181327410) (lf 16577896633) (lf 16577896633))) (node (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 7527136373262611120182) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 140748897206284) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 7674647265562168016932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 8560118005998136262698) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 7600878297068635340824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1004393987374891044) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250155) (lf 7674692289463813898254) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1153035865762168882) (lf 1171471)) (node (lf 61026049777679) (lf 7600923336363444011038) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 103363220307976) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 93469494558756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 7852236837) (lf 900814488306401324) (lf 7852236837) (lf 7852236837)) (node (lf 135254830006422) (lf 801722100888010764) (lf 135254830006422) (lf 135254830006422)) (node (lf 8523833403) (lf 114362363281476) (lf 8523833403) (lf 8523833403))) (node (node (lf 30239724216359) (lf 7527046280379342618640) (lf 30239724216359) (lf 30239724216359)) (node (lf 3959873583) (lf 1008911876090232890) (lf 3959873583) (lf 3959873583)) (node (lf 7047258149) (lf 140749434142732) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8781496945983028166692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 1153049059365027882) (lf 13745036271623)) (node (lf 59926403964965) (lf 7600977376260437671960) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1044957720908464176) (lf 13893214411) (lf 13893214411)) (node (lf 132507057627309) (lf 90169885884436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927820697673220230) (lf 1080953531370700830) (lf 9002947957855609290808) (lf 927820697673220230)) (node (lf 62126769446953) (lf 9372026940224896368670) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 6789149491433807593480) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 103365233573926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 1107986675685277846) (lf 864791188308672558) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056395) (lf 16375513100) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619870) (lf 17181868148) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 31338833174565) (lf 7527136352371890192400) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452080) (lf 8265042170506912530496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892455) (lf 1071964470836232204) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1153055656032239652) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 7674692302657953431590) (lf 1106053)) (node (lf 97318121824421) (lf 711652307095502872) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 8265069198701746569292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 103363622961166) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001391241) (lf 3506559) (lf 7674692308155511570480) (lf 92919001391241)) (node (lf 130304812884139) (lf 7379472335485979164702) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062963875027697860) (lf 765686706262343688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192090831) (lf 6789167512429386874900) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114910844559503) (lf 918841537910636588) (lf 1153055657642852412) (lf 114910844559503)) (node (lf 1080969475564863632) (lf 1008898681950650408) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8265082710607389065360) (lf 6936804508817045258248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800691) (lf 114361021104176) (lf 8523800691) (lf 8523800691))) (node (node (lf 1540244) (lf 5829855753602429288464) (lf 1540244) (lf 1540244)) (node (lf 12953526425) (lf 1008918473160097838) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457315920) (lf 1098969576328445964) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 6567833613938326896676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8707655929791062081578) (lf 872488965)) (node (lf 128105521225897) (lf 6715389545532692463640) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 140752454844436) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 7674611224670521081870) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 878296495538143256) (lf 8560118010396182773810) (lf 11476787339)) (node (lf 61026184060967) (lf 8264961087021922041886) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 6493893499862860808200) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 7674674278363839266836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876933) (lf 113262784528430) (lf 1153055660864077932) (lf 10268876933)) (node (lf 4094058517) (lf 918828887084220460) (lf 4094058517) (lf 4094058517)) (node (lf 680007) (lf 765690004797243404) (lf 680007) (lf 680007)) (node (lf 17248985321) (lf 127555697705016) (lf 17248985321) (lf 17248985321))) (node (node (lf 1466531) (lf 8855148803294062952464) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 9371810780636921724982) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 882802288551657484) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 9002812838871671652388) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 7231970447087142141994) (lf 2617368583)) (node (lf 94569476931722) (lf 864774695634288664) (lf 94569476931722) (lf 94569476931722)) (node (lf 128107132035269) (lf 1004403882979688484) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194667) (lf 1153029266276384782) (lf 7584194667) (lf 7584194667))) (node (node (lf 43433863667727) (lf 89620801241118) (lf 9003074055346641010738) (lf 43433863667727)) (node (lf 62125695688749) (lf 7600959365160463040542) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 130851011411976) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 103365099356196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6715326495144419672198) (lf 105557411708963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 140747420631052) (lf 761931) (lf 761931)) (node (lf 7852630077) (lf 127557308317776) (lf 7852630077) (lf 7852630077))) (node (node (lf 88859811120682653817520134) (lf 918813493921431568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523309103) (lf 1008916274136809530) (lf 8523309103) (lf 8523309103)) (node (lf 6778560549) (lf 1062950674377408524) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 1153029267752779812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 1153055656434892842) (lf 40134926016521)) (node (lf 33538393350181) (lf 9371873814539030609944) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 1044957721042681906) (lf 13893197963) (lf 13893197963)) (node (lf 8855504637150434525356) (lf 101165002326036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187857) (lf 878296496611885096) (lf 9003056044246666379320) (lf 1187857)) (node (lf 91882494649641645491191848) (lf 7084324435803647606824) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085573321) (lf 6494019600652427411464) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 134151559610406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828746454143238280) (lf 1008911880586788928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 1144014369366392878) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 792723697592205324) (lf 6510321741) (lf 6510321741)) (node (lf 17249067249) (lf 6936723459416915230756) (lf 17249067249) (lf 17249067249))) (node (node (lf 26940786663433) (lf 9371810759746200797200) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695665) (lf 8265060184905422045248) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 1062963868517138444) (lf 16040927463) (lf 16040927463)) (node (lf 3162431) (lf 9002776811174164250662) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1153029267886997542) (lf 1597573)) (node (lf 101716705222823) (lf 7379409281792660979736) (lf 101716705222823) (lf 101716705222823)) (node (lf 15369576645) (lf 8855446074954330406990) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 130851414065166) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 878301992559493136) (lf 1153029268558086192) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 8855211861385427648542) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756332400836) (lf 846751500762972168) (lf 129756332400836) (lf 129756332400836)) (node (lf 140203773452495) (lf 6789194534027151147028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 936845489248256136) (lf 1080971124496269356) (lf 1153052359644790852) (lf 936845489248256136)) (node (lf 3691405331) (lf 7600923341861002149928) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609772716176) (lf 7231970428395444469768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023655) (lf 134152230699056) (lf 2023655) (lf 2023655))) (node (node (lf 999886538786652302) (lf 7084234350616960499728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094124075) (lf 864791188308705334) (lf 4094124075) (lf 4094124075)) (node (lf 843877) (lf 828755793682972684) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 6936777505910978658346) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 9371720692151699734552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 14966718512) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 6936768483318561112078) (lf 7449960491) (lf 7449960491))) (node (node (lf 909820593553129611) (lf 107212584730648) (lf 8707709977384637136946) (lf 909820593553129611)) (node (lf 3154468903) (lf 900806791725006878) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125265038) (lf 8707502788712033533960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 9002857866071852417044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 100066497347638) (lf 1237015) (lf 1237015)) (node (lf 7852154901) (lf 1144008871808188460) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 846754799297871884) (lf 974871) (lf 974871)) (node (lf 140753999134952) (lf 17181376568) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 95119098552453) (lf 756683906128085008) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362559519) (lf 8855355989767643299894) (lf 4362559519) (lf 4362559519)) (node (lf 1990851) (lf 1071953475719790604) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 8781496949281563050026) (lf 13355786375)) (node (lf 128654337392778) (lf 1080947480969297944) (lf 128654337392778) (lf 128654337392778)) (node (lf 936859236700815496) (lf 1071979317867429924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584194605) (lf 1153035863346249742) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431691) (lf 89620801339422) (lf 7231970454783723536440) (lf 113809185431691)) (node (lf 35737416622097) (lf 8265060166213724373022) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 6493992579054663139336) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 129753378816036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428896601853558792) (lf 109964249595962) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3691405351) (lf 8855301941074556616748) (lf 3691405351) (lf 3691405351)) (node (lf 1007699) (lf 11811553292) (lf 1007699) (lf 1007699)) (node (lf 1711434935858593852) (lf 17181573200) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 127005875298439) (lf 7084369458605781860368) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523276319) (lf 1144026463994478650) (lf 8523276319) (lf 8523276319)) (node (lf 15638241445) (lf 882808885621522444) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 9002947946860493013028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 8707664940288851722288) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 6715371534432717832222) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 1044957721445335096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 134150351650836) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 1153052358839484472) (lf 26939175854089)) (node (lf 97318390276241) (lf 92362869424168) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 8781415865796572561416) (lf 123709085573265) (lf 123709085573265)) (node (lf 111830139851395719213236274) (lf 101166478721066) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080595987) (lf 1144021520621748288) (lf 2080595987) (lf 2080595987)) (node (lf 35737953558553) (lf 113254932627502) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 882795691481792524) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 1153012775078117412) (lf 17248952545) (lf 17248952545))) (node (node (lf 57727112241161) (lf 8855337954478412857360) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441906352) (lf 8855365002464456196160) (lf 140750441906352) (lf 140750441906352)) (node (lf 16040911047) (lf 1071984262045827084) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8560081975002093977638) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1153051258119880742) (lf 1597575)) (node (lf 128105521160359) (lf 9371657641756916432920) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 1044957718224109576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 8781388847497343172622) (lf 16175145189) (lf 16175145189))) (node (node (lf 7379454317793767399558) (lf 918841536031588368) (lf 1153049059767681072) (lf 7379454317793767399558)) (node (lf 1062952877763674276) (lf 864777994169073694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 1062924286097981448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341966) (lf 1153018271562596372) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 100066497314862) (lf 1153051260938453072) (lf 10134659219)) (node (lf 133053122240674) (lf 9371846801737359360040) (lf 133053122240674) (lf 133053122240674)) (node (lf 1605780) (lf 1153029265873731592) (lf 1605780) (lf 1605780)) (node (lf 17114783975) (lf 107764085456946) (lf 17114783975) (lf 17114783975))) (node (node (lf 999886538786652302) (lf 6346391609265000529936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575931) (lf 1008906378532044854) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1044928579017981964) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 9002803831672416895012) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 1153019372550635562) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 1080947480969199640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 14966816828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 8707655914397899292686) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 918841536568459288) (lf 1153029268692303922) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1080950779504181278) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 93467615510536) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 9003074038853966594068) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671562903) (lf 900827140072210486) (lf 10671562903) (lf 10671562903)) (node (lf 3825508373) (lf 8264961094718503436332) (lf 3825508373) (lf 3825508373)) (node (lf 1826967) (lf 1071934784021839884) (lf 1826967) (lf 1826967)) (node (lf 140753864818872) (lf 129754989428796) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8412490009117514285188) (lf 774698303832293392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358263) (lf 9372026953419035902006) (lf 8523358263) (lf 8523358263)) (node (lf 1876069) (lf 1044932977064558604) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 1153022670682914852) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1153029268155433002) (lf 11208417415)) (node (lf 26941055131661) (lf 7600923333064909127704) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 8781713106670514438158) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 8707746009480191049784) (lf 113810124955787)) (node (lf 35737416605713) (lf 8855364983772758523934) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 8560027915313891016712) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347121) (lf 93469628776486) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330573028832560988168) (lf 123158389325882) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 13959299084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 130857722298476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 900799095143612432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575929) (lf 1080987063388209210) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 1071960072789655564) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 9003074047650059616292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 6936804530807277813808) (lf 92919001325703)) (node (lf 59926403915789) (lf 7600815249972386922526) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1004417078730031164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 6789140490831622602772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361882121) (lf 94568939110444) (lf 1153029269363392572) (lf 44531361882121)) (node (lf 132503030833297) (lf 1008898681950552104) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724066449) (lf 6936768480020026228744) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 127554758180906) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 900825483422728238) (lf 3825541145) (lf 3825541145)) (node (lf 1827023) (lf 1071946878649925644) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 6936741473815424745508) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 8855355968876922372112) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 9372026958916594040896) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 140753326931980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8560090982201348735014) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 8707691956389057855526) (lf 90119)) (node (lf 57727649128457) (lf 8855446040869469945872) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 96766553096206) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 92919001325701) (lf 3359103) (lf 9002839867066505691184) (lf 92919001325701)) (node (lf 130304007577771) (lf 6715389548831227346974) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 639585914816921608) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361578709332567638062) (lf 1153011674492731412) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10035389090457605734408) (lf 864785697394393132) (lf 1153049060572987452) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 9371765736944066543656) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178546321) (lf 1153018270757289992) (lf 132505178546321) (lf 132505178546321)) (node (lf 958565) (lf 97868346441776) (lf 958565) (lf 958565))) (node (node (lf 12617728148) (lf 1144027568137027662) (lf 12617728148) (lf 12617728148)) (node (lf 12416639145) (lf 1144019866924613678) (lf 12416639145) (lf 12416639145)) (node (lf 12986944728738600517712) (lf 846767993437601804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 8781415881189735350308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539279) (lf 6936768498711723900970) (lf 1597587)) (node (lf 128105521160357) (lf 7084306412609045069848) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 14966439950) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 6494019603950962294798) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033271307) (lf 878288798956634136) (lf 1153055656837546032) (lf 5033271307)) (node (lf 61026184060971) (lf 1144001175226794014) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858267791) (lf 6051171642093026263048) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946225) (lf 9002812830075578630164) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 801725406134829203) (lf 107215269134382) (lf 1153052362060709992) (lf 801725406134829203)) (node (lf 3825623061) (lf 94561892679724) (lf 3825623061) (lf 3825623061)) (node (lf 729159) (lf 1153055654153191432) (lf 729159) (lf 729159)) (node (lf 17249001705) (lf 103366441533496) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351843) (lf 7379409277394614468624) (lf 1351843) (lf 1351843)) (node (lf 532541) (lf 7600923349557583544374) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 801737494051029004) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 8560090981101837107236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 8707691958588081111082) (lf 13221798021)) (node (lf 90068884532267570048622626) (lf 8264961083723387158552) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595147973) (lf 1004396186398179364) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 8560136005003482988558) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 756694358199435294) (lf 8781695112063214223410) (lf 25840603766799)) (node (lf 7449468943) (lf 8265006123018195828766) (lf 7449468943) (lf 7449468943)) (node (lf 44535523123217) (lf 114358336749576) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107185) (lf 96768029491236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 1080971125167358006) (lf 10671546503) (lf 10671546503)) (node (lf 7852236821) (lf 918828887084318764) (lf 7852236821) (lf 7852236821)) (node (lf 6510288969) (lf 828743699054886924) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 127556503011396) (lf 17114816755) (lf 17114816755))) (node (node (lf 88858040197222780681601030) (lf 819734300642885648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 3959873567) (lf 1080969471201902650) (lf 3959873567) (lf 3959873567)) (node (lf 7315693637) (lf 846777889042399244) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 9002857874867945439268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 9003074050948594499626) (lf 13745036271621)) (node (lf 33538124898317) (lf 8855355973274968883224) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 1062946276331118640) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 93468420816916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927828394321764490) (lf 1144003926154002462) (lf 1153035866164822072) (lf 927828394321764490)) (node (lf 62125695639569) (lf 774711497971826728) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573325) (lf 6936723444023752441864) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419117745) (lf 114360350015526) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 900819985864507438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 2097164) (lf 1663131) (lf 1663131)) (node (lf 1153061709118554334) (lf 6272640672762163413028) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 8855337980866691924032) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449944167) (lf 1098986069003108364) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 6567806593440074252326) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8560136018197622521894) (lf 1138821)) (node (lf 101716168335525) (lf 6715326495137909162008) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 8855365009061525962828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960348811304) (lf 114358739402766) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110511187435657) (lf 13086703651) (lf 8560136023695180660784) (lf 110511187435657)) (node (lf 103915728511141) (lf 7527046288075924013086) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362968260804) (lf 792708304429219848) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 9002776801278559600660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114910844559497) (lf 927848737165393964) (lf 1153035866970128452) (lf 114910844559497)) (node (lf 1080969475564830864) (lf 1144006672785031208) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8855378520966094717072) (lf 8560117987306438590472) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800631) (lf 127555160834096) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 684626311284719632) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 1008919572671741998) (lf 12416524441) (lf 12416524441)) (node (lf 15101313232) (lf 140748628738060) (lf 15101313232) (lf 15101313232)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 9002803834970951778346) (lf 2483101701)) (node (lf 128104984289417) (lf 774702702684110872) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503777927) (lf 11006533668) (lf 15503777927) (lf 15503777927)) (node (lf 8855486620552901755048) (lf 8560054940210190172174) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 107212584632344) (lf 8707691962986127622194) (lf 13624270987)) (node (lf 3288719375) (lf 8855256897381701435422) (lf 3288719375) (lf 3288719375)) (node (lf 131405532717199) (lf 6936615357632695353352) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 8707691946493453205524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253525) (lf 123158389325870) (lf 1153055660998295662) (lf 1253525)) (node (lf 7852236851) (lf 927836086473179180) (lf 7852236851) (lf 7852236851)) (node (lf 974931) (lf 792711602964119564) (lf 974931) (lf 974931)) (node (lf 17248985273) (lf 129754720993336) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351717) (lf 9371657637358869921808) (lf 1351717) (lf 1351717)) (node (lf 12886450348) (lf 8265042165009354391606) (lf 12886450348) (lf 12886450348)) (node (lf 1990891) (lf 936845484885409804) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 1153019372147982372) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 7674692304856976687146) (lf 9597689991)) (node (lf 128654404575394) (lf 900803493190123544) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455598217) (lf 1004417077119418404) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 8560226076996030562318) (lf 7315742797) (lf 7315742797))) (node (node (lf 81604190059559036492267526) (lf 107212987285534) (lf 1153051258925187122) (lf 81604190059559036492267526)) (node (lf 35737416622121) (lf 8265042151815214858270) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 134149546344456) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363537) (lf 107763145932836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 105564055535674) (lf 1253401) (lf 1253401)) (node (lf 3825655859) (lf 7527136367765052981292) (lf 3825655859) (lf 3825655859)) (node (lf 1007709) (lf 11006148620) (lf 1007709) (lf 1007709)) (node (lf 1711434936395595868) (lf 129756331606096) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100616656707719) (lf 1008885487811018768) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523309087) (lf 1080973869248479290) (lf 8523309087) (lf 8523309087)) (node (lf 15906709733) (lf 1071957873766367244) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 8560226089090658467876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 6789203556619568693296) (lf 40134926082057)) (node (lf 26941055082509) (lf 9372026936926361485336) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1099000916571226162) (lf 15772246155) (lf 15772246155)) (node (lf 1080994218401956012) (lf 103364025614356) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9346855575561) (lf 819747502097350696) (lf 1153049060304551992) (lf 9346855575561)) (node (lf 91882494582086001678942224) (lf 8264916056523206393896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 6789167505832317108232) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464106941382832) (lf 17181229094) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101165338640520) (lf 1008913531800387648) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543159) (lf 105557411708974) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 801730896981164044) (lf 794717) (lf 794717)) (node (lf 17249067233) (lf 7674593222366639472676) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727649128487) (lf 7527172381168909221904) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115490054320) (lf 8855355995265201438784) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577798375) (lf 1071971067906097164) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1153014974235623462) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1153035864956862502) (lf 1138823)) (node (lf 97318121824393) (lf 7526983234382605828120) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495621) (lf 1004392885984198664) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 17181032462) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379382255801213173892) (lf 107212047859728) (lf 9002947953457562779696) (lf 7379382255801213173892)) (node (lf 846773498580123812) (lf 9371720695450234617886) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 882780298318807048) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374758) (lf 6936768486617095995412) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114361021636750) (lf 1144008871808172067) (lf 9003056057440805912656) (lf 114361021636750)) (node (lf 7717969971) (lf 8265006128515753967656) (lf 7717969971) (lf 7717969971)) (node (lf 942163) (lf 7674692286165279014920) (lf 942163) (lf 942163)) (node (lf 2023607) (lf 17181311024) (lf 2023607) (lf 2023607))) (node (node (lf 122056462254230) (lf 7526956208386795044880) (lf 122056462254230) (lf 122056462254230)) (node (lf 3959840811) (lf 900819985864540214) (lf 3959840811) (lf 3959840811)) (node (lf 876645) (lf 846770192460890124) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8560090984400371990570) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 819738698689396760) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 14966734898) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7231916388498450808846) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 864780748853870616) (lf 9002857882564526833714) (lf 42334217707533)) (node (lf 25841409253391) (lf 918821190502924318) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 8781289765007005958152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 1153024868632461332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080579607) (lf 107214597996598) (lf 2080579607) (lf 2080579607)) (node (lf 4094107685) (lf 819749694074175532) (lf 4094107685) (lf 4094107685)) (node (lf 103367511432038938879508502) (lf 936826793187459084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140753999134904) (lf 107764756545596) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 125905692598437) (lf 7084306408210998558736) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358267) (lf 9371864823832450269238) (lf 8523358267) (lf 8523358267)) (node (lf 1990819) (lf 1098975073886666764) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 8707691955289546227748) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 1153024870108856362) (lf 10134610055)) (node (lf 1417261) (lf 1143997876692008984) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1099000915631702052) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 8707908115977032499214) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 107212987383838) (lf 7674692312553558081592) (lf 87420906365063)) (node (lf 62126769446959) (lf 8855355976573503766558) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 6789140484234552836104) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856721) (lf 130852890460196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573011789929414664) (lf 112163272884282) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 9371810775139363586092) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 12348489740) (lf 1007691) (lf 1007691)) (node (lf 14020074998952721350716) (lf 129757942218856) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 819747502366670982) (lf 8855256889685120040976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8523210783) (lf 1008919572671742010) (lf 8523210783) (lf 8523210783)) (node (lf 16443613413) (lf 936852081955274764) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 1153035864822644772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 8781451916583824146480) (lf 84122371432583)) (node (lf 59926672416781) (lf 756691602709479454) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1062972119954849848) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 17181081620) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44531361898505) (lf 900827139132686376) (lf 1153055657374416952) (lf 44531361898505)) (node (lf 132503030833321) (lf 864783491727212584) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 1153014972222357512) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 103365502009386) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080595979) (lf 918844288233209928) (lf 2080595979) (lf 2080595979)) (node (lf 31339772715033) (lf 123151745237038) (lf 31339772715033) (lf 31339772715033)) (node (lf 1040479) (lf 936838887815544844) (lf 1040479) (lf 1040479)) (node (lf 17248952513) (lf 6494019616045590200356) (lf 17248952513) (lf 17248952513))) (node (node (lf 31339370061861) (lf 9371846788543219826704) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441873584) (lf 9371873836529263165504) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911015) (lf 1099005860212703244) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 9002803832771928522790) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 9003083055948826001446) (lf 1204363)) (node (lf 101716705222821) (lf 6346436649659320827928) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 140752454746120) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1153011674090078222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 9003074054247129382960) (lf 7379454317793767399556)) (node (lf 1062952877965025444) (lf 900806791724908574) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929465358) (lf 1071931485486940168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 6789203541226405904404) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 107214597963822) (lf 1153052360450097232) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8265069178910537269288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1998996) (lf 1153035862943596552) (lf 1998996) (lf 1998996)) (node (lf 17114783927) (lf 114361155321906) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 711647909048991760) (lf 303139) (lf 303139)) (node (lf 4094124077) (lf 1080963973643714614) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 1062942977795899404) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 1153018272636338212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 6936804527508742930474) (lf 11074084997)) (node (lf 32438747504683) (lf 1143997876691910680) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 14966980688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 8781442890692871716878) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270329483274) (lf 927848735823216664) (lf 8560226096787239862322) (lf 9887797121270329483274)) (node (lf 61026049810447) (lf 1144001175226892318) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434573) (lf 96766150443016) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 1153051256911921172) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893319) (lf 927848737836482614) (lf 10268893319) (lf 10268893319)) (node (lf 7852204069) (lf 8855256905078282829868) (lf 7852204069) (lf 7852204069)) (node (lf 2023623) (lf 9932275724) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 130854501072956) (lf 2056315) (lf 2056315))) (node (node (lf 1026913085091496068) (lf 774698304637599760) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362461215) (lf 900825483422728250) (lf 4362461215) (lf 4362461215)) (node (lf 7315726437) (lf 1062947375842476044) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 7674692301558441803812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 8560226092389193351210) (lf 13356032135)) (node (lf 59926672416811) (lf 8855301930079440338968) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 1044957720237375526) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 1153051256509267982) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955783) (lf 927848736225869854) (lf 1153029269094957112) (lf 113810124955783)) (node (lf 62126769446957) (lf 9371873817837565493278) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 1153011673687425032) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057660081) (lf 96768163708966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560971784) (lf 131954482479162) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669479) (lf 9371954890327439704108) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 15570108428) (lf 1827019) (lf 1827019)) (node (lf 141304358985967) (lf 134156257230956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1035927981061849222) (lf 1008885487811117072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362575921) (lf 1144037459110920250) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 140750105313292) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 1153051257985663012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 7231952435987167510576) (lf 110511187370119)) (node (lf 59927477723149) (lf 8264898036627138740254) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 1099005867393450088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 6936714443421567451156) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44533509398541) (lf 107213926809644) (lf 8560226102284798001212) (lf 44533509398541)) (node (lf 106114751733905) (lf 1144006672784932904) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 7674638242969750470664) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 129753781469226) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 918839882200645678) (lf 35737953443865) (lf 35737953443865)) (node (lf 2089183) (lf 1098968476816801804) (lf 2089183) (lf 2089183)) (node (lf 3227907) (lf 7231889378995314442276) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999397) (lf 9371864802941729341456) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7600977402648716738632) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 140753863868428) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 8781451911086266007590) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548871) (lf 3375433) (lf 1153022670817132582) (lf 548871)) (node (lf 57728185999369) (lf 6198817661073102192664) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940561512800755778) (lf 8855446071655795523656) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282160193960349040680) (lf 97866064740366) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110511187370117) (lf 3383707) (lf 1153022671488221232) (lf 110511187370117)) (node (lf 103915460059301) (lf 774706001218994206) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 9126903816) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332299202606) (lf 1153012774004375572) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 97316511015049) (lf 864785690951942188) (lf 1153051259596275772) (lf 97316511015049)) (node (lf 1080969475564863656) (lf 864783491727310888) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353681) (lf 6789203534629336137736) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007283) (lf 101166881374256) (lf 2007283) (lf 2007283))) (node (node (lf 1540250) (lf 1080987068958376032) (lf 1540250) (lf 1540250)) (node (lf 12416639129) (lf 1008916274136809518) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348696) (lf 882796790993436684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 9002776810074652622884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7674638261661448142890) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 9371702677753190219800) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 1004399483456716814) (lf 13490512007) (lf 13490512007)) (node (lf 16175145129) (lf 6789167509130851991566) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885804043) (lf 878294296514854936) (lf 6936804531906789441586) (lf 2885804043)) (node (lf 3288719399) (lf 819741997492781086) (lf 3288719399) (lf 3288719399)) (node (lf 131405666967695) (lf 6124958618387998687240) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 1153019371074240532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 109964249595950) (lf 1153055660595642472) (lf 1220629)) (node (lf 7852204083) (lf 864785690750468140) (lf 7852204083) (lf 7852204083)) (node (lf 974937) (lf 9529573388) (lf 974937) (lf 974937)) (node (lf 17249001657) (lf 107764488110136) (lf 17249001657) (lf 17249001657))) (node (node (lf 1368227) (lf 7526983229984559317008) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 828759092217905164) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 8707664933691781955620) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 9002839863767970807850) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 8855256894083166552088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1004399484933111844) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 8781496933888400261134) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 774708756708950046) (lf 9003056040948131495986) (lf 43432789811215)) (node (lf 1450033) (lf 8855301933377975222302) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 127552476479496) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363561) (lf 97867541135396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282224791) (lf 1144014371850010678) (lf 12282224791) (lf 12282224791)) (node (lf 7852040213) (lf 1008900880973905964) (lf 7852040213) (lf 7852040213)) (node (lf 6510288921) (lf 1062930883167813644) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 129755526299716) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120685952419553314) (lf 79168729890832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523309111) (lf 1144019866924613690) (lf 8523309111) (lf 8523309111)) (node (lf 7315693605) (lf 882806686598234124) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1153024869706203172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 1153051258388316202) (lf 22541666230281)) (node (lf 59927477723179) (lf 9371864807339775852568) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 140752455073840) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 96766955749396) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927828394321764486) (lf 1144021518340046878) (lf 8707908139066776682552) (lf 927828394321764486)) (node (lf 62126769446929) (lf 6715389554328785485864) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 8560036922513145774088) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014928) (lf 129753513033766) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84122707067016) (lf 927847087293972544) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986675685179542) (lf 927841584031383598) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2056347) (lf 747687700647411724) (lf 2056347) (lf 2056347)) (node (lf 1153061708850118878) (lf 6494001601647080685604) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 9371846814931498893376) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 140750642249740) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 6789167522324991524902) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1153024869840420902) (lf 1204357)) (node (lf 92919941079177) (lf 711652307900809240) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758963909) (lf 9371873843126332932172) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960214593576) (lf 127552879132686) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110512261177481) (lf 878288798419763216) (lf 8707709976285125509168) (lf 110512261177481)) (node (lf 130304007577765) (lf 7600833264370896437278) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332400842) (lf 801715503818178568) (lf 129756332400842) (lf 129756332400842)) (node (lf 140203907735759) (lf 1153014973027663892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96766755192968) (lf 1008900885470511148) (lf 1153049061109858372) (lf 96766755192968)) (node (lf 8855301943827363070096) (lf 7379562412976084877352) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906966672) (lf 8707691939896383438856) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023667) (lf 129754184122416) (lf 2023667) (lf 2023667))) (node (node (lf 10551960965571011592206) (lf 6715299469142098378768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 1080987063388209198) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 17181712606) (lf 792726996127137804) (lf 17181712606) (lf 17181712606)) (node (lf 3227913) (lf 6936768495413189017636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1153018273038991402) (lf 4630585349)) (node (lf 128105521160329) (lf 7084324427007554584600) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 14966620196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 8781415869095107444750) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 9002839868166017318962) (lf 11476885643)) (node (lf 7449485359) (lf 9371765731446508404766) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 7674485120582419595272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 9002839851673342902292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 131954482479150) (lf 10268876933) (lf 10268876933)) (node (lf 3422855189) (lf 1008900880973807660) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 801718802353078284) (lf 974919) (lf 974919)) (node (lf 16443580601) (lf 130854232637496) (lf 16443580601) (lf 16443580601))) (node (node (lf 3020234789) (lf 756683905322778640) (lf 3020234789) (lf 3020234789)) (node (lf 4362559543) (lf 8855337975369133785142) (lf 4362559543) (lf 4362559543)) (node (lf 1925315) (lf 1044931877552914444) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 6936804524210208047140) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 8560136020396645777450) (lf 10134560903)) (node (lf 1053936882281627786) (lf 918817891968040984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 1044957720103157796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 8707800029585975410702) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 819744752982736926) (lf 1153052358436831282) (lf 81605370723237347941498886)) (node (lf 26941189333009) (lf 8855337962174994251806) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843418185) (lf 17180983304) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 114360215797796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759301641) (lf 105557613084730) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772796967) (lf 7600923344060025405484) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 11140382732) (lf 761883) (lf 761883)) (node (lf 1711434936395595836) (lf 130855843250256) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 127005875314855) (lf 1143993478645399568) (lf 127005875314855) (lf 127005875314855)) (node (lf 3691372575) (lf 1144024264971190330) (lf 3691372575) (lf 3691372575)) (node (lf 16443580645) (lf 1098979471933243404) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 8707800041680603316260) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 7231925414389403238448) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 6346436652957855711262) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 140752455090226) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 114359142055956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 878301994170105896) (lf 9003074058645175894072) (lf 26939175854093)) (node (lf 91882494649641645356941328) (lf 9371720700947792756776) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 114912858284177) (lf 6936741458422261956616) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 96768432144426) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101165338624136) (lf 1080971125838446656) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825655849) (lf 109955995090990) (lf 3825655849) (lf 3825655849)) (node (lf 761933) (lf 828752495148040204) (lf 761933) (lf 761933)) (node (lf 17249067201) (lf 8560036937906308562980) (lf 17249067201) (lf 17249067201))) (node (node (lf 31338833174537) (lf 7600959357463881646096) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901296) (lf 9371864829330008408128) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257863) (lf 140751447654412) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 6567833615037838524454) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 9003056034351061729318) (lf 1204359)) (node (lf 128104984289447) (lf 8264852997332330070040) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369609413) (lf 1004399483054063624) (lf 15369609413) (lf 15369609413)) (node (lf 15638257833) (lf 6493992582353198022670) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454313395251101828) (lf 878307490117713936) (lf 1153035865627951152) (lf 7379454313395251101828)) (node (lf 1062946280693907620) (lf 819741997224280094) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028331806735) (lf 936823494652559368) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796814) (lf 8707655917696434176020) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114361021636744) (lf 1144008874291871788) (lf 1153049061915164752) (lf 114361021636744)) (node (lf 7718002739) (lf 8855301938875533361192) (lf 7718002739) (lf 7718002739)) (node (lf 16443285653) (lf 8560136001704948105224) (lf 16443285653) (lf 16443285653)) (node (lf 17114783987) (lf 101167015591986) (lf 17114783987) (lf 17114783987))) (node (node (lf 122056462254222) (lf 8855121781696298680336) (lf 122056462254222) (lf 122056462254222)) (node (lf 1548349) (lf 918834384642457654) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 882798990016725004) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 8707655926492527198244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8707664936990316838954) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 83566776401944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 12348710968) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 7674638246268285353998) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 878307490654584856) (lf 1153024870645727282) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 927828389891883038) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1153002877594271752) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 9002947938064399990804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691192343) (lf 864791194952532022) (lf 3691192343) (lf 3691192343)) (node (lf 4094107669) (lf 7084369473998944649260) (lf 4094107669) (lf 4094107669)) (node (lf 1827015) (lf 1044913185854963724) (lf 1827015) (lf 1827015)) (node (lf 135256306679992) (lf 114361826410556) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 774711505958748292) (lf 8264898028930557345808) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362526767) (lf 8855446061760190873654) (lf 4362526767) (lf 4362526767)) (node (lf 1597603) (lf 140749299908620) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 8781478931584518651940) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 7674728333653995716650) (lf 11208351879)) (node (lf 26941055131685) (lf 7379562404179991855128) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747592) (lf 140752454975524) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315693645) (lf 8781695092272004923406) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431687) (lf 864780749256523806) (lf 8707709980683172020280) (lf 113809185431687)) (node (lf 62125695688721) (lf 9371864810638310735902) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 6936714436824497684488) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 134151425392676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988180) (lf 113262784528442) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 614427) (lf 12616957964) (lf 614427) (lf 614427)) (node (lf 1711431637323710524) (lf 130857453863016) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1035927981128999074) (lf 9371765723749927010320) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 11732696719620588355630) (lf 1080977167783411770) (lf 11732696719620588355630) (lf 11732696719620588355630)) (node (lf 15906676933) (lf 1044938474622779404) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 8781695104366632828964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 9002812845468741419056) (lf 92918464454791)) (node (lf 33538124849165) (lf 7084306415907579953182) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 1099000916973879352) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856897103) (lf 6493992585651732906004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 44533509398543) (lf 1008913530189774888) (lf 7674728343549600366652) (lf 44533509398543)) (node (lf 106114751766673) (lf 918826688060964904) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 6567833598545164107784) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 107763548586026) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 1008916280780783688) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 131948912001070) (lf 4362543145) (lf 4362543145)) (node (lf 778271) (lf 1044925280483049484) (lf 778271) (lf 778271)) (node (lf 17248821441) (lf 6567806592340562624548) (lf 17248821441) (lf 17248821441))) (node (node (lf 26940786647049) (lf 7600977371862391160848) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620096901296) (lf 8855446067257749012544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 140753058463756) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 1153018272770555942) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1153055656166457382) (lf 1335435)) (node (lf 97318121808009) (lf 756688303369289752) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 122606552645644) (lf 5302198343) (lf 5302198343)) (node (lf 15638241481) (lf 6936723447322287325198) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1153051258790969392) (lf 1138699)) (node (lf 26941189349415) (lf 918821190502826014) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 1098953083653816328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 6936777493816350752788) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 10939220014) (lf 1153055658985029712) (lf 12013707411)) (node (lf 133052920774802) (lf 8855446054063609479208) (lf 133052920774802) (lf 133052920774802)) (node (lf 16376168596) (lf 1153049057083326472) (lf 16376168596) (lf 16376168596)) (node (lf 16577781943) (lf 129754318340146) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 6715326490739862650896) (lf 319523) (lf 319523)) (node (lf 499771) (lf 1144014369366425654) (lf 499771) (lf 499771)) (node (lf 1990885) (lf 1071950177184858124) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 6789203550022498926628) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 7231952432688632627242) (lf 13221568645)) (node (lf 25841543503883) (lf 819738698957897752) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135754527527676485877768) (lf 15839518828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 1153019370671587342) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 1008913529116033048) (lf 8781587025672157134898) (lf 9887797121270128132100)) (node (lf 3154436111) (lf 7379562407478526738462) (lf 3154436111) (lf 3154436111)) (node (lf 44535523155985) (lf 97865662087176) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107241) (lf 1153055654958497812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 1008906383028650038) (lf 12282175639) (lf 12282175639)) (node (lf 7852204053) (lf 9371765739143089799212) (lf 7852204053) (lf 7852204053)) (node (lf 1630359) (lf 738671705165299724) (lf 1630359) (lf 1630359)) (node (lf 1040507) (lf 134153036005436) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 7084324422609508073488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523358255) (lf 918839882200645690) (lf 8523358255) (lf 8523358255)) (node (lf 7852597349) (lf 1071954575231434764) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 8560136017098110894116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 1153035865225297962) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 9371810764144247308312) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181295691) (lf 140752455024682) (lf 7181295691) (lf 7181295691)) (node (lf 130307900154029) (lf 1153052356020912142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 711647915559436422) (lf 1008895937332641822) (lf 8560226100085774745656) (lf 711647915559436422)) (node (lf 62125695672337) (lf 8855446048566051340318) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 6272640657369000624136) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 97867675353126) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 139648916504634) (lf 84122774184073) (lf 84122774184073)) (node (lf 828762948696850582) (lf 9372026947921477763116) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2056415) (lf 15838576652) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 17181802604) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1384489) (lf 1143993478645497872) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 1144046255204073530) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 936856480001851404) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 9003083054849314373668) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 7674674293757002055728) (lf 110512261111943)) (node (lf 90673421238059478307602444) (lf 8855193846986918133790) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 140753059438696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 7674584206371291693076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 8781587031169715273788) (lf 44533509398537)) (node (lf 132504104607913) (lf 819747495050919976) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579089) (lf 8560081958509419560968) (lf 132505178579089) (lf 132505178579089)) (node (lf 1126035163149394098) (lf 130853293113386) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10671579275) (lf 1080976073842098252) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719513) (lf 927847081589604398) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826975) (lf 140748494503948) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 7674611236765148987428) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 8265069165716397735952) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8265060189303468556360) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 1153002877996924942) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 1153019372282200102) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p28806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2086434882095df01a40ad4ae78d1e108c23184ae94df03e478a47438e862bbc573922114dd48a619f815495cf1d0c577922915ce49760bc8aec8b07151426c8582a4b717c43165259825a480a92bc13b025a05a292ac7150e69494e03481548f771fec3dd52519e4a3cfc19e8ecaa49f13f42c6524d86863eb2925c157249320ec918c8710f552bae389870f0b712b96094802691d715fc09d913a91d315f4475474395ca2bac3b787110e8623a439948eb8ec6159c0ca48e995ca2bac3b787110e8623a44759230a48f15f489d52458e8e1d142dc52438e8a1bfa920c0d9096148fe2078518a47b13a4231848ca4771734334445b88b6124291cc6510ead48de420883ea46b04b428e5233823e0c62918c57d0ec61d9c3a387450bd614642e885b895d30e941f14ae595ca2ba290ec145013b109c2a1409b8136002c04e52058c36481290dc311216d2b961d88ae48e871d0c577921d24622bac3b783f115d20e0490d8ae6a4630e941ec874315de48747a0872d0ed63c941ef83071e1148be3a0839b0ea1487e344868d0b712bb62bf8147032928761cf87508e872ba43a183b515d51d0e574839f0e8615d490e870111d223ac9058aed0ada1d4443c887b1072487c50e9225025a0e2c0be817b02d2146c0b7813d007e009a8aec14522b9064e0bf80d1032548b63128738a41715e4905522b910e2212914c3d115c9489e1f9872d07d948960968184a447056c19b8154a43b48742bf857d14de2bbc910c3cd15d1487e2a38586a43b0eb490e8a6f11d223ac57483c515ce487c1e68aeea43f0e0438a87070ede1ce43b187670bd6159c8ff521da276051c5738ae924370f0c572521987b20eb290bc147227548562bc858ea427108c22b521190461d42907c87b10f148361888348a4171ddc2c752098716481e09d81689047208c43c52058e2215f430885b90e8e1a243b05203827e05a2900c0c7020547fe384863d0b7147f61888f16a3f71cfc3a851f98af216320d8c039036147de207851a8f8f01c43e388730f1547d638e8762a393069c2fc91c8a3c3069c8fa835d0a8617e48f051f5834e075c8e3c713238d45d62d685b122e91ebe42087aea3e702bc2b451f18c7609328f7c5ad0cd147b60d59178a3d718cc15e80a7048d47a62f88217235d479e02a8542a3cb029c15a8246a3c71c543158736a3c301740ec51df8156093a8eec3fb08f210328edc7d30f7947660d586f90639200e41a8802a3af46ac3de51d58356167c18e51d38bda16e28e8c427004d473e05180be88170fec20551cd8d3e199a8e5d15b0c59472602e81daa38f17e42a1485190de21428e2c6350cd1470e218847123191e5e43a8796a3831f5c3bf87b28ef71dec00451bf8bb219a28dec5e50d52181a8ddc6430ad144c60d29130a373121c2b447b182b61e263c487b0a36f158c24741bd834a174c0de51b58bb246ce0d281bca36317ac3164bfd8c620684051847917f946be02b81d8a35b17740dcc1a503712ff65fe8246a30700d4051847910bb460c32d47858f0a21728d5c8730f8d1f2e0d280450bbe06f23bfc77f0f95212e2cc8785109546a63188244a34f199c8d2c6370c7215a28d1c2eb23431f1c43987dea33f16e401381d30b72009c38f919d82920d9a0dfc1a50bba1be40df800f0639466e051825b048546663e487d590ea1f528c2c20b034a46640dd859b0b3a46128ccc00b001a07642d2824ea32f18ec12751958db619a28c9c1a5001a06fa8c8c1a5037d463e3e987948ce30694338518d87fe01142ef841aa31706942e981b88fa721cc3e951898c7619aa8c3c7150e6d46160ec8015049d460e05f918190b61e6e41a879aa2ff1e64400c86f100145f60518269017d06de0d281b6a2f7069402285df0375216642c87c190de1f02128c645016209428bcc11f22e71be418f4d018f2a02fa423c77f108e1662602c641049d2ff632d88578fa621cc42b467186320c6c007859f037d19b6336859d0ce11ece0d0804b056a0722073c8870f650396072801501cd27be4f791731a02133c25c8a0093df2ff468089f3097a27ba5fecbfd180212fc6024bfd89ae132c5fe5177835645d60bd831ea2e7137426884c5181934064fb89fb098627b2679c0490bce0722675c1ab0c1e009c08f8182855f0abc15082bb1a010abe67582af19e5337e8b98cdf054e33aa8b9c2b3054233828b8c17d016215a28b7d16f055a0a84654516f99560ae4675516d815618ec129516b8bea18d434e516985f60452406c8691019459e2bc85030b19457606a915ca2cb0b9c1698a3aa2c715e42a1516183da078466d515f8af21dcc2c7515d82f2064a259c57b0965456e2228542a2b3190434b51578c86093a8aac17f004d454e0d285df037d18f631f863d0ad1183e0bd817d004d183630785930c1945460bf80b2904721ec41c447d88ba11f23c3c7871045453e2bd842308c6138c25844b3884612ca8a6c4630915452e37e831ea293338467c81f119fd1a6e32082528d331a6c2d28698a28f1ecc44387a6a28b0e1c0b651438e3e16e28a0c0af04a1209e3ff8875104d44fe2f286330d0544f61888399069144ee0bc8194a27315c426f85470b1544de2b5857109aa44d62a38582a26716c42ce9131808206fa897c11f063933660ce81b0992b3364019802d192933666b9802b19b1) (ReplayFast.packedGroup 6 0x21ec3ee482b910e20aa3f6c7ed10bd20be3f68854900b1fb4402479f906a1e7a3c8c8350f211dee439877a8fd721cc3f546f390da1bca2ccc8490b3120b642285988ab720cc2ad482b905e156a409c8310ab514d641585348f0720b429a446190261182004c78300111df63be8008a3d7179c0e5c19f0395160e2b88582a3d3151c2c2c5710b09478e12685ad0496477e00e831ea35f04ec0ca51978af2493a8c2c387240545ce0d59232a2db06848f5515d8352477a8abc38523c5452e0d391aea28b15fc8ae5141835245b2897c1ab22e522162fa915890f306a48ab483f8356452a34dc1a90d35201e0d49140837706940dd41db834e076a0eec1a703b9092e0d4824a83b3069c0ec41d7834e075a0eac1a703a911be201846e88370ffc20d44b18af612c22c8c5790b2110be200842e84a706a4129424d83520932127c1a9049d12be2bd84ae896b15ec25a47698afa1da23b0c57d0ec11d962be8764863f06ac18f431d83560c7218cc1ab06310c6e0d5831a8fa306ac89747ab827e45120ccc57f033106562bf8194832f15fc0cb47638afa1d8a3b3c57d0ecd1e9638b92428b1f069c8f44251835209422c6c2812309161e2c3915f0e862d4c517858d137e0b94033830f0b1e026c65e458f8e862d4c517858d137e0b9418792a9253116362bc858f253e15d42bc858d096e493c8b384f3169a2d2c5a7854900da180c40346e7824e060a2c3c6e7145e4984517874306f6161a0cdc57f03351bae061857d25022a240bc81470335161e5178743137e019c5a885470ae2465c2c38d110136189439c8715166e04dc969815a8b0f2d448cb8a2f0e8626fc03385470ae21dac5aa856d0e7e161c41b8839107e20ec421888710f6210443887fb110a21e43e887ab0f4a056c0a981330a6604d409b875b15122cdc339857f02f2066c06186eb1696136c94d81028dd71c541b381c1024e1dac5aa873f16a215b43a189bf00ce189495887370e021d3432483410412146c163854308861baa8cbca2f0e8626fc033854716a60c3c89c82e509be20ec630919720fe33e443884490f56056c09981370a861c5459b526196a21d0c9618b4b00da0dec93052d38f5621c441d856d0b0d49862a385710ada49840998135151244ee2bf913aa5871d0c48292c30c4a141496987390a7a1c54389845708a22cdc03c917b06ea076c7dd90ed03ce401a969cb510a8e15c43a1876b16aa15b439f8587107220ec43d887110f21eac1bd92cd0a3a1c043a892cb873e2d02961cb510e864b0c1bd8b530a8e15c42b68587107621c43d592cd23ee2d34336865121e14a8e9518156a5872d4c5a8874306f61de496585470ae215b42c38839107621ec43888170f5615b42a3815b259a018428e851b23ee1cac96152d18cda4b3e3288f2c95cf15f457352cb826a04dc5449217166d4ad621285428dcf2d442b6836b145e151c2b887430b0e20ec43887ab071e1c543738b4b00da054c0ad8127026a2a2490ec17903051b9e5a88a2f0a8e15b42b88587107621c43d5883910f6205c1b5874325961b9c4df806702a6056c0938133026a14748fb851b15121cb45a684150afe487426a85430126110c68e46e786d6151c966851d23ee146c3968b4d080a10543738061088e056c0998135256a150a373c7070a0a18944828909258e115c5a78537084e109422e84bb0c1e47fc23d86490dcd4b2e5a885470ada15c42c3883b10e21eac1b5874316a64b2c4df830f00ce0b9426f815302b6049c099851d23ee4acc396850f212d4b2e5a985470ada15c42c3883b10e21eac41c887b102e0dac966851d23ee146c965872d169a19b422684d30ca2446a966c9051212049c098812902ae04cc09a8a890afe457495c52cb8ada14748fb851b0e5e4b0e5a68405258e134c96152c9831e155c24d52c7884613bc22b52c58ca23d7a961cb4f0ca2117423d52c1966e4afe09b91358a8e15c40ad924922694af6231848ea5771ec442152b98326009a90bc57d242d4ade0988182a56b15fc544526182b649843d552b38af6108c2a152b18eb21cfc3bc87510c4a1c0439b52af8e6e4ab62fe8440a5571cfc5aa4807883e117433c843f100e12620c9c57f03254aa62bc84f70b194a9e2bc8679169e13ac2c652a58af21dcc2808590a54704dc59b52a185ca1aea94fc76d16a92066440884110314a76380873aa5370b3c59340d581a203540135299969a19b43288f0ea52f15c42c3529589824a3a405c87110154a4e9248152a5231c541c3873888b71ad424c864908b549062bf842309de49028fac57f23e9201e40d8806a4ef49dc1f1528f883e10fa946c7390bde150a945c7110e694a268a78b4e8f03002441a8780980b06a46025287826a055a942c06702b54a0e1038cdc95cf12dc26484d5169e2b9c5a65281818a2c9a93fc0cb164d49f6082927b8ff61e9240dc8871035465e3a1809b19f2019c0358a3082bb06a48cb415382ba14a40a94cdf80da337a93cc7332486481293bc15724eb48c43f95273908621a63fc83e290cf21a443352718a821cd28a4cff3040e4522937c53f0a7a0d8a936c4630ad149ae224854286c30e7c7a0435f86be15041b05269894e0392933c60f030549960408075004d20a644388290a69498e38b871b0b714986438883b0b0d497e1948ec88ff31fec3fc52219112)) (q (ReplayFast.packedGroup 6 0x11242268f5d0a36049c0bac76d0e422d548b1873f02661d340aa8789110505ce031800916a604744df8a2f16a2161441d8843246249ec8bc8b3702e62d2c0ba84050a36049c0aa886b258505d62c2883b2462202c41c920f087a14c491187510e822d020b9cb5116a604744df85870c562b9438a873906021de2031c0090e024bac5a5851d0a32049c2028063242a1db45aa806580ca04065448179075a061a032c587145e04d41e98155166e1eb41c28715101a4aba031cb510b0a2b9441d92e710164ab2004c06316a215b4004406396a628bc08e89bf00d22d2c9548b4d0ca219b48fc84eb242a1db45aa92a725c10026517811d137e01a45a592eb16a21614421927b107648c441c920f102e20dc0738b53145e04744df8069169601842c3862b00122a240bc85870c564b545a9811d00c6049c098923323220c2c11d4063a3ee06145a6839724710026517811d137e01a45a5806500c6241c48181350902063c2ac817302ea1d343be80090c9e19443cc8805169a02fc203840f02021abc7a252eb96a61c0428e8519247e04c42098b4d0cda46443288ed306860eb479d52e9828e0662973c73b0e6e1c443bc52e58aaa1d32971c67925c31a647ad52898086060a240c061018e4a240768b4f169a108c3288455080a120296fc40525bb049c28d52db8a62056a96cc1cf0e3e17ea96bc7150e714b5638484130a314b4638e8768a59b18ac310841aa58f013404a486d818e21b2375c8210f710c063758300a58b1cfc3ad52c18b0e18ac91984550a7a1ce295cc5550eb54a2606180c725114ac62dc84690d1612ba927c03b012947c60558c048f6f1edc40f886c895b18f4256846ea353108c258519b8cfa03247285179826e0dc40ad447d823a26fc2c380612352115c202841d08462d3c22e847d01da126a65fc46709192b962c38a2f06d60e149604909883e126a416c607105a213a435c0c30603040c16b8b26823b047425b886b060224163b9859090d70c0408e886b169a2d4c2679167169521ce0a4887290d7465c180c587023a2d444358b53060212dc4828909197e01dc041808f169613045728b4ea28f451c0c74ae58c1e04540c180d315c932fe2c3811d10d62d4c18084b7022d21ae26c84c716962d3c425c08f0c564b1a3c3c84b05d11e063c3886a823b1e0465f84f3169e141c5a984fd169a140c2c38a2f120a24243368651233639c48f88133026e04d459b8a89070a064c8bc814f259201dc0418109004e04740cd51f196a619442b78b4b083e152422e92b10eda47c45aa81550cf2493c3d352b1a58a2d4a8f8c41f08ba1db45aa86790932207440d881710c211ec21b86b4a33732fc3c0850709fa161c51789051212049c8cd917902a24ac4964519b824e4a0490a513d8282009a65fcb51197e44f28b0c6510d7144f6517878125a620ec9188547227a018408492c302a944f69688a2f0a8e2414484813102524b4c41d923124664b341b88b3725722a2489e813502a944f64848905026204a451785470f024b4c41d9231259a0dc459b92b91512161c38a91f1106e206c073814f22c244f45a58b4d16a619b48cd86511ebe101421b85190e563d5289ec4ef0c56455c5a7851708aa107489e516189f613a48b052b9a28a051c95c52d38a8e15c2968cb41075a0e7c7364cbf824e161c4828909197e4ac603b808324cd32fe9588325024e14743838a2f02a2060c8bb8cbea5932d345a9866d0ca23322958c1270b0e060c9588b41075a2cdc1cf83851e494b0e099813503322a22958c17916820f145445179969a4b445a94781a56239bc8bc8780a57f17f439b5179945e24140988371166e1c5495f870923223b3c19191791e394afe1b58f510a321cdc19e85d123223b3a8f8c627060247c439b52b18b0e28bc3c08151024e33140418077120a242493352a38bb6106a94fc463095d1e068fc8780a537170c66c47818f022d4294cc63d0d2d4a06396851c8f0328bc2c38f29070a2cdc09b85470ada161441d923102ae049c28e872d1ea516663c08598a33b07348ce5161969645845a7484b90961f928a9c04522a549fe41b8570a4c3117424c524f90361262921c737080a17f421d52338b0e28bc1b58385254548162aa8752a40714648ffc043083547c638491910475479620791a8890b12142b451dd8cf212628d4c62b08b1466e2b591e9107648c441c920f102e151c328847b0aaa1d343a983450672055a8b0c41f227b49fc4364cf3884611425fec375257d221e01d803f0a3521ee0a4887580a6150a20bc4170a31147e093851e90e7050c0134871889e146222dc57308b521be38391fe90db15cc964485f8ed6481242ac26917f921261b6913c8363172c0d84845835247c2420c19f23c920d62e291dc906707ac8b0483183e633ca3fdc1a12335162e0d091a8838b067c0e245718ae2162a0e4c19f0391071e0cf81c6848f068412342438342090a122c1a1048910261fd8408880f0fec203440d87f6103224dc573093516262b88588831f15dc0c7475b8aea1d6a24fc573093d12662b98498893b15cc24e47e98ff61fa22adc8410ab51e0e4208782901f2104407477d90de1df23c7c86f0f1d20b643a882c8fff21d43ff47bf90ea1efa379c8710de514d643885348f9f21c43e747e790e21f9a409c87b1025205e43d88168fbb) (ReplayFast.packedGroup 6 0x4e0e027815f26f5036e06d9150911715142b84301898e19e4444875b0a4e14bc2c2830109312226444888b104248dc24c85250b094e06040812f02cd4dfe0968182a6fb36a47c7827b211d188631087369eb700fc2e8844f08353d5e7ad8f110d5e3d5a9b0c12d0a353386159891e99a333840fc81ed040a3342670d36103fe079c6705361a6c2334a9bdc03b01314dc69b88fc6a6f34de47de82611ba94de6132825f1ae94dde8268d9904ee3dfa9bacd6504ee3b629b5d37526d636541318d70a6d709a49b553759bb23f041309050a6e74dcc13282771f054dce6ce825f1af1240626c84cd12fd23fe47f831112014dc66ee826120a94dbe6a8825f1a994db67de8dd504da422a9b5c27b1ef54da612d8db89fb735f47ed82751f354d9e7ce8d7f04ea3f729b2c3951e054d8e1918ed8a6c307cc7b3535f843e06da9aed35d26be098c1308dbca6bf3e9c1348d6ca6bb40dc7bb827b1b214d6e9ad935d20e6095c7d3535d84ba098c7c5535ba06e40841378f76a6b3176489850afa15e4d647d5833f1cf14d6619e833b1d4942be8578e9d068e3e7a9abc5d903711ede2fa87b6932b265426a84df14c926564cb84d313294d56228822f08a54d4e24e854b0b094d463b287670e3649129a7c56b0b094d362b584d30b094d2e06e80db004d4d260798e14a68f0104022851aa68b16a42d78696a687167434b53418846129c22b533f85523ba299ec13103154cee0bc818681ab4c9406a51558c1e061a06ac0d5028b4c940cc8197028a455299cd2630ecd4cde0be817b266b020c03b8026a6671d043a853318a8e4a5a997c82f0f894cb6068869aa65714fc22a53298856035c2585317a6524c5c197832b1d954ca67348f1906823b1a993cb5508114c960a0913aa64705e40c24e9784da09ec74b53218c1201c43c88852a63f129c287531d88ba127289ec14522794776267845d083e477298dc6510e821d4a98cc17b03094c5e73683291cc54c563a38768a23f447c86183311fa94c4e3e08798a62319643a9530f852a450414e5309a6124c44987902504ee363a988c25704da09ac6ca530f84be09846d45309a6123e3c6b582651ee94c269848d6904e23dea986c25704de09ac828530b84be098c847530984b609646b8411b8236052a983c041260b17748c85303a6064c141ea83cb154d4c1654b83cd16c14c0e2f783c707a62a622f7c3cf07860f4455e45ed8bde17b42a152fb89c6123297ac1a104ae06c2926c25f04d640ba885d10b25ea493485b52f5865a0cc47e3510b9fc64bd488552f9a5f64bde97b832d25f14c061948ed8a5ff04dc0ab52fb9e7e4bec79052fda46e16123e8c6f90fa11d5643e8754a5f70ca476b52f986863b1a97bcf1906623b2a97ac32921a148361cf920ca5e710dc7a447d58faa1f82978cd27194603e470252ef89be1622976c4150262146a975c7850cb54b9e32d8857048d4b961c0871524594b860338152a597189422852c9801a025292ac38124a919ee16b867b0d754b0e055802688c3211c23051bf8c7646fa960c37102ad2d5e26a84db16ad4abe2018568a55b210c93d8102a45b1dd491652ab8d1e12ba953c5eb248948ce1c087630ece48cc39c87470e8a17ac2e785b8a47349143b052338ede4a2a50ec741143948868bf840882e7031c0b9849ca3cb18ac39c514d818e063a7a2c1bb0016076261bc1f7210d2ff60338bfc96ab20143e24b538c4e1cea348c6930d2216e25a8c5d708352d3e0bf80db03352d36396816e969719f435c4909818e2422415c74110552d062338490880f04f404b4009801204b42034b37a4f6220a593c13f02d92b9e21184ae95cb04f40b3447f8aaa11fa544c65125ca11ea517c881246e1622240c07b027a12024dfc45d1055241e38786fe92071594247486d883e4982435c627071a1ce2414c0d7004d1ede02b81dc8f4f107c436478389ce45323bec76b0c9f1c4439c4629909a181a2c3c6210b71155e23184b489030e340b5447d8a8205b2180c821107905d633c849f093a14c40b9c557031d0476211850e820318d433540658aea04dc386878311161d6a004c00900ca2d4c080811d137e136c5a58ae716aa2c9c1e58b4080cb12dc08e89bf09be47e45a84009945e002429285270a92151c5a58b51255247e49529215169a13ac5a9876d169e2d5422e86790e7e018e24c92210eb50026004806300ca04068af8b5080cb15b42c2883b246220e49078587145e189c572917925962cdc38a87370e721c043b592ab0ea1018e517811d137e01a45a58009254a2d442b68585107220ec9188817106e206c2c3862900c24b542038127026248cc8c8823b00c62d3423e86e52582145c39d406389f24792004c11d137e28bc00480630ada15bc5a88b4d23f24aa42728b4b080e2d3c093841f0c9e0402031c00902e60c042038131024e48540318b53023a28bc0328b4d0cda4b24328809500a605d47ae406582e648543b68b55001247e418084070252049c5a5811d137e28bc2728b4f083e019428c872d0e42120459b864f1512051c0cc9163225e016421785f906c9193e09a80c702aa48c43db44818aea04dc8bc83710e1a1e9c61b882880cb05cc90a876d16aa00241808407024e2d2c202851700c9101e1d6818a860305cc90a91f900c600245a98a2f25522d3433692c90ca2))) (q (q (ReplayFast.packedGroup 6 0xd7c1b38143063d453609a914c8d271a4c287547f8e3a1d9aa3ec5d50bae1482a3dc59f0b5a199a415c577105551e625d934ea8ef17648c8482981a620a21fac3030ee20fd2a3ac5dd236551bea3783cd07aa2dd2a37d46f17b951ce2138450a8e34154817826b1f1151be1e48b90a8db0eac0c5546b90462872a03c7190b6a501aa33c74128cd51a632e85b8a8cb51944ef546787424c42a32c3c9139d518e25d8bf2823b115408e8458a4fb210c26a927ca80f108c959940710e54c569c393150ccd518626a934e93e713344f9545f8e0248d2a2ed28724924cc2a2dc88702cd1fd643387f4a7d70ee41d98b9ea7bf4f7c9f58abc8f0319f498e87810d71516626b867d263a1e048b0531d8cfa4c72909c00b001a037a375c4eb2425153622e80c7031e1bac24d42dd85c60b743a1447f8a9a11faa2bc31f06d151560948131004d514e328874ea8a33e5c379902aa89f05f40c350b3a16641441c89036a1670e541c990b2a89b10042a1544ba6c24a8c91a544988561422a23cdfd0662370aa22d0dd21e211e46e84125827204926a3c567030535060be846b016534fe6a38d3f04de3502a21c1ab034e0d929f5c3b327d527fe26b84d3097a27fa415c17710554e069b0923527024a8a468c8cf11a2009aa20c13d00fa059a8d4c4ef235150fe27591f8a81713cc8fc53eb875e0ed4557485984f62162154c1ed05514c6e2b7931aa7af18eca0553d387764f5a9ced3eb27a54e3612d938ca73307f49ce530b8c764e62379c2572615145628a86f2a86b15f4a1a415f809e057a06dc46b01b54d7e01e935e836302ac125419d833a06c241ac035106950f637d85ad0b4e1a5c37e8768a877160c26c883d10ce1af238dc71b0e2e491490f8764a873130420f8498a86f15a4256c0ad09594e2e22e938aa86b1004a19c7110a8550c61cd931aa85f0f6c1ee8f06a1a7435c6e2847921a550b61ff936087ef0eac1fb542b8b5e1684a12866925fb0ffc20184ff0919244e97e88809217242c32886591225242e4bf8653121550a690791faa847100c2d784010b5213cca1154278e9215a2a12c3ff08061242a11c695095d508627d848c9d5f42bc75783231d05505634a84b499a3087c0dd483399a250544198f6f03ee339a9bcc3ff080211529bbd37926ed0fde17b83f6a26b019c89a541f835a4dac13c9372a83b15f420094118e3a5042046c3ff08020234229541b89ea505aa0ccda71b9609746c9541788061004955541599a233fc7ca81e51fe54b2e1ff84012595504e2008715282304fc2a1540f871605a2703c0c71c0d50360a38366a8170a1433554099cd20cc4731540781a611ac25854058ed61d928b0c4d722c11d5e2768cf28b0f185c2c3474f8e9e15343ab54038ca61ae2a00d3f918294c0e244918c98b315f42bf930318b250042f783c9173d3d162f8820b0ba63d12a00c57d0afe31642f79303155d4ffe1e48a949063067c4184c1780a2024a60acc15182d4ff69978606a7f706a412785af004d31d662f826118453186630827518e94fe62f881d6a7ef15f42bc93f58c4e1de2631c5d3044e00f40dd4c4f876a2ad260dc25b27290c3e36b830e982b305460d81f7189d30560fc8c148603117439f8300982f311c60b81ff18c54fce4d683b313bd4fc69e88ac8a7df0f345c948558b8a21529f6c631048d4fae2bf8c5b27d60f541e58ab0a7d715f42bf8ac907922f1a60ac20518294f262fa81d6a773015c0ea4c5ba792316a89fc3d5178d31ce317865a98b715f42bf8c5b16f20f0454c4c5b8afa15fc1d983b5154931662be857f26062a949dc8b6a9887125c89f4c1998e6310c60c8c6103c607ec62c4c4398e6077c6238c4b03d2080462193e5182930660ef81e103ea07dc62d93e5183131660ef8c7318b24f9460b53e980a207629f3c05103a94f960288af98be2076253dca7b15f101be076804700dd4f8e9f18a81079e2c129f1c3d507a229ca53dc57b0afe03240628a7aa7c310c428453df87820eec1da8aa6a7bb4f643e153db8afa15e43bc53d98f3602da9ebc3d327ab0f1c55853d38afa15fc5b68a9b079a2e129dac04927694f461e28bc6a79f085402893cd8bea07629e5c2b9014e091a9e4c57d0afe0efc1de83b115794f1e02481caa78b03ac07253c3809a03a29e0c57b0afa1a629dfc633048d4ef62f28608a777012c16193b4a7730f145bc53b795e62bf41e68a70a76b17a40e453038afa15fc98153b38d3e4e1a9d8c65f0b714ebe3d9919922d94eb6055869a95f315ec2bf8a71018e2be29d5c609275320bc3e653a7814e0a8c3eac7d505d14e962bd857d0d3e1a629d1c5f522954e86055805701d131ce9d08c7318c207e462553a1a742318c0fe8c46a74307d41018c4ea1d73ee487581f921094e7e1e583d5150d4e760fc81ff19f1057e0af811a817300d4204917f01714e6e0168cd8a7331764144866ea72f18ec142915c90b3171c9c988590cb54e5605191a0a72700cc66c5391889a46328d0c633054a0bb43eac7d5048d0aa602585e705520bb48d081c8a71f164c2cb865aa71b028c14f82469d3b4e3474e83411f3d4e3619583291cf54e2e20f84c109353aae9c58eab1f620cbc854538ba7163a8419d8fa2a7170c8c1928e7ea7134e2419d83251f4d4e267da832f21594e1e31a8666a70b39d476c833b1e65) (ReplayFast.packedGroup 6 0x56046d8827726f9560613c827b04de36a26b8d5811ae235ac13e937c9ae309cc6b855819f2e35e41388fc0aaff55fc0fc81f51e5555fe78681fd1e0d55f6321824c99e7138c679557b8ad613542c455799d7e43d419d8fe2aa37136ca8d52e3893e127429792b89a03003c0068287049e16b418f4b2d88f23402595c02b0b7a11e4594c4370811212e075953717c613745fb42dd96560f64abb8b310cda19449718f4d099e12f45948b2d10960c1c16e8f0eaaef141c48252e396622cac3288b33137613cc9718b2c90d71c443b5886a93770f6459589bb166219b4185865105ce3c3aabac2e724e64bbaab9c9bb061613941738b2d0d3219e4788515d8c764572ab8c051042a0762ab7c76d242955b60a48362aad724dca92c13f0e2a0e1ca21461f8c3e185492254f3a9e60f341d98bf4a9e72f041e08bd8a6a72f1c33c8bc48a4b1ee49a988210a4a127aa4bc56d0b114fae06380e710361d9c3399524a7bf15b4a7944178e12105a9ced3eb27bd12b62b284ac890f121ca4b4c5b98b64e72058c6450161340601a8d00a2ab4cf48aa47a7898a1e9aa18c56f28612f5e5eb848ca26b0dec89a556988ca191aa35c56d28d65382ab3c62b08a92c260338b08aacb15b42a3883b246220e4907874d0ea654541a29286a50b0dec9424173818e13242c488370ed2039c40d867302e5558e26d888aaac31b7c3698492aabf1094228555da49615c2aadc6270e715566301943a9ae309d46b85429a85220e2aabc587047555562e99130aaa7185439c5551a4920552a8ac74d06721d4a914c73f0ea538de914815a9a6b34d407c8e36a4b7174c108925a97cb48dca704be197c254545f24be189b22f821bac06706e92ff626f8bfca8bb151ca2e437586ea056aaa7c01b0042100406f84b0aa9b151ca70461d87922492309c61d0c25552e1e48b92aa930b3c08146138c2616e2aa3c46701655516331848f09261194058829b05320bd43e555438ada1d4aaa0c4df0ae154fe3078568aa6f54dc4f084df17c954f62f98696aa77124424984630a2154e67c48fdd04d235faa66c07b299954de26d84d913d154d62b691faaa671d04a98c56d29c254be4118752a9d30ecca7454f38e82194ca79552d85b60b843a1526d8af649b2a95c3cf15e554a6339841d0aad05d60638174aa4714f402f4173aa4605caa93c7ff109d05ce2648172aa4b05cca91c531093d548632982df0d79547e035843eaa3b118c2718ae6aa3701a4081454f831e05cc2a7881b106e47a29a9c7b901ce208441b9352a557118c27392aaaa3313d4955418983121232a8ac4d92a292f862638be0885310a42a155178086114aa31c12d02dd207e26994628aa71e9490f4535899e477433c845d083e207c03185530a691c6e38d8762aa2b13045f955139db2078477644198902146c20c802687c30f847995511839a017aa87c27b1e1d543626c857087c33c541f08f40aa1720dc4455509808206daa83cccf1db2079477655058356069c1b4449b821e045c06184b7093553a61dc94e8a7d70f049f55311a4624c42a81c1eb27690f6e1ed83df1e1154060209474a9ff0ef45b754fd8bae175428c4bd78bae19a257acb0707922bd25e6c5a50cd12f265e484d909822f5a5e4cbc9098e2f32403c63b100d53ee2b28186a9f316c433454f78f961242a7ac649283209a413a9022a9e70e843a951e780b2479aa78c6db0cd951762b6945c951315bc54454efa302196aa76c2d3020553ae2d08026a9d30ef45b0548d88c613a424752758ca252328b2d27507c521b623d94bf0e9912e625c886c932f45944c682d5132d4996207936095cb4dfc096936102fa05ec20c802724ca2b922bbc40f0aee01e422954e7881e47dc754ccbf1d51539627291f89d534bb47549454a9c7198c24754e18ada4a5a988c127250d11fe32c80b508fe4c42a6fc56f0ea6155423d54dd85c60f8aa6dc3bd146d53669b0944b025a00fc0b754d787a64fbaa6ac2e7171d534616982e115f5533609f94d0a88304b4976944126c20ffca6654d3827e0244a68c38302d5533e2bb8454a99b183c9bf53118ade0e9c98854cb8efe1e62a64c2e707c5531e1d2874ea98b0b5c51c490989a2117448451d1868a3cc23dac3570a8515de20091d0820b1344082454d86163c3a295c57708ba031c25f854d031e14ac40987b4a9870f245c2532989e64ca2a60c8730e3a0272a5fc405297b1c0428c54bb87aa2db2a5cc2571f8d52de39f8741178d1f1e41880490f8d52d6a5a8b8f05c62beaa5ac2cd05aa2c7a0c4c56503114c7625e80cb263952ce34d80b1296305f42b454afa95e2f0c1e08bdca95f0ecc1e68bf8a95b0ef41d98b749f5f0f245c04ea990e6027274ece9d1f5e429c1978ea8a923166ca4854278b6616bc2019426a82b16a420085af08065052366c4b50d9a12c2a55c36706be1c6418f54a980d2333aa53c59d0b3e1d22a52c11f063d528e0ea81d700b6471a951c51d2546146aa50c44d110e106a058c0b104a5527e0d281a9052952761d5866ca937526c1e683c51771526e5ee83d31735526608f8362a92f175c31c8666a92b0eac3368f5ca92718ec33354918b4a199aa47c63b04a54d2666793491e29523632c8b5ea9171bdc3a454898b5a094aa43c04d0125520ea418f2ca90b1d0439f8b0ca90739c40a88cc8a903)) (q (ReplayFast.packedGroup 6 0x28c1fd85e7009201cc3c591ab0ef64f1c08c834b037e3c7a69ec2691cca3bdc77d8ef31db610dc5958151009220143c980728f1b077c12a8d3d2412357c6ac8c872b96082c10e85c51aba353c6aa84370bce01240a880730f1a1e4c3ff882f0812195430455fbabf6355c6a882671abd39262f38e48ac1f33241348cba99a300f4668560da94a45dc0c1560b8a7a1cca187c3e504560c3ab04d6091d8609dc77a560984ca098476555c984aa44c42dd85d92b91581e12a93590315572612a95cb005601040db81df041657241348f551e8e580477385e70092182c42788530ffe1e4420480b500e1572677e8efb1dee3b6c59584370bce5722b02c33f1de5580e2ee8255268e4642b00cf55086e3d1aaffcefb04ca3ce2afdd5fb1dfa099479d55fb84fa09a477a55f9abf2354412b8d4cabf309b412d8ec2ab7709646a85467a68e4c12a02c43101294ae676786d91db14ade42887d6a4f3482492bd25704ea09a477752579dfa096c78752099aa6357c12e8d50a3cb064ca2a40d582f24adc06a515185a632f271bc715070a47925ddc5cb08162d565aa819c976f493c0c14aed95da159c9684bb3a27a150a5d7c41f098a127a5d4c71124f12e76388876b280a1cca5b4c12d24112cf60e18eec955b05e4523c57f284d275695c9438928b25145ce446f8c7e11ba2edd2350e5a176a4a2cb69155a27544a28ba906d60de492b8a4693ab27545db856d16d22ab459e8a1d0e0248d428e8a47024e151ca70883b246256ec0ab4b3d910248dca70854711d6291a4eac9d52ade2eea4eac945076a2ea24a2d5f912874cec9058bb70ada2e743a083ab167a0e5c89d81332bf6291c2a38943128a4a5c41c883b241e48c43a894670e0238dc5d99151247e27540348baeabfb01ac66255fb825a4824afccaad16d22e7209cc13902d157de572944128952da61e48b68abeb53ec24855f3abe60f241e58a80abe729d41ea8b0ca75306ac0d3835e9653170459440058bd218cc15b80048f6746ac3e987b30b2e210282bc22b0c5939260e493a90c0d32be7268caf086e3922678d057086e33c2af8c5cd0ccd57be207848aa7eb1cd49fa8736abdb1bf42b455eba5264a5aaf4c2510c7647cc12755e78646432aaf2c631014602fc8c78246abc71a943a755e19e0e0c9c78255df815a038aaeecd5301da32f2a74d4e92bb62a9c1d88a96abb70ebc1db8a9895eb2bd453b55d9a2fe02faaebc437017150462be9410abab05e446c88d70c1d574e09e8874ab9f573c76255d184d23dd25e6c59b1799573e77782611aa557365b68a9b078a2d8aab9c39505660d4c5b0553d8a8618f4a9e4b2f8dca0c2a16ecb2f242a457c59882dd2ade1ddc8fc9197166655cc00442dda2be55bc16e89bba416002216ec2dd13753f0638a85428de73f0498686f320493f067c78fc104ba3deaae5c22123151a2e3458ae6ab93549c30555c582ca57128ebc02d278e475c66c55c7851a4d7aae2c03b0452041ca434fab9f56528aae1c5c704f64e4a930c67909961cfc8b088610a5f206c91592610a5e1d6a5f2cbe511015706411934eab7f151c1bc927329c156f602e81d8a80b217c3a29404a9bb0ddca6e55bb826644eaa17c88725454f2e2e6873a87b750bc1ed8f24a3834704420533f8e221d9a770c29f054a0a8c7708f2f274638228e8d1d11cda3cfc19f8f24a3a3474473583391ce5474619b91d0a3c318c49e551c988e610d420450b5865e0ccc76b4fc587220e5477a4fab86b64782759c66309253a968e481db00b6150a158c2b11e224cfc70942b19d4a0ac41618edc9d4b38141558e02861f0a441874e839d0642d4759834306523a92741ce831f563f141998fa09f570cac1a28faa9d0739e473e832d1d053ace85a8e9f06623aca85ac34706820cbc85a55b981e2354a9b9c015001a024a9b5d36b26e609f41338d68ab6f1a8c63955b5814e45b4067879f0fb156ce3e687db000b07240028246ab63051c96895af8ace066a97fc37325fd2bbe2a48aee8aef13ec97691f7081e32fc094857728a956b61d5933a8f03194416a8780a94339ac8b98f16880f05a4203816e8bb748d49b085db025a05bca5091f8a70351045729380a6cb4d947914ea79d4e0cec19790b09d4f3ac41918ea6ab5739d41978f22823b04742894eb59d6a56ac742832b1f5956ae1a083291d4d3ad67e38eb5065e42daad4cd19086e43eaad3c42508a9569623484b4ab471aa4357912890b311e442c55838ab21d4aa00d401294555feabf9582ab4346d414c81b6ab3f04ec92354eb834a53ac8d9545ba8b6426c3539096a8b71aac3549116825f04bca2d559d8df20c6aa71c46309ce538a8a8c57f02f2451499d818328aa0eac068846722a255f42b4559b808e00ac0768070ab3316f42f384390d5a1822acbc5c1106210243ff87c8ab2b4c3c02091b523660a642ce937d8156094a6b8c4c9292d14c600680e28a534df46b8443f8a5214c421f414f8a9214c40a7843eaa7f05bc0b6812b0a7604f4a9f52af8afe05e49575593873a0c440d78fa0ab2304ac0c552e3903648ac971437f86fe4962919c71d0ede48caac7c03d0379563604c838f2b171c5443d558983f24e4aac3c0a1017556167c68fb303da3da2ac1cec51d92080c7684e7b9cf60ccc7dc558182f2065a9bed58126fa09ac1368dd8a6fb) (ReplayFast.packedGroup 6 0x16cc012831f232219d4181895707ea0e041c4884707120e043418786908f006c00980990b520774457891d1276337c477468386224d6c34147878e2215f46ac4677930642bc19383311cf519d62d787110ede16a434b87668bff4bf49a2876f0eca50ac2b383ab030d117e30e87e90692004c00d896d112e23f44b184c126f2509432487410ada222c41c920f0ea60e5c49283c92baa061a174c45f0cea19dc3548847252a1f8c03682e888bf130420f943908b6117c30185ff0f0d4de630e87e912da25942b5834911fa258c260942d116e0ffc424d1e9109220e247ed42d0fd222dc30e896d0a8e0d244ab896f098e15b42c28839241e4dac47e8964a6d70ffc2019420a6bb0f2c1e683c7119a497448e52f382f2509a925c0f91835486e2018fb9830215a2757c0910c564de24c2c76f267d24ae19d8f168c3b1fa430e920b11a2236230ec7e924161872424d20f0a321c0450e452b826a14aa3f4c7e9076621223f4c7e9125623ac45f88d18afe05e490a876d284d21263f488e11256229400d8021002600942bc941311a11fa63f48849076626141da88e6930b1004a088013004a008400d83b311a30ebc46848498fd224ac1d988a48fd324ac55689690fd20fbc45747e98ada0ffc28c87010a36049c91788490fd2220a4b4c13b286924ae4958969076a0ecc47349698b6624ac2d78749255d255e28292ca927b4bcc7ac492b876624ac49e956f11c124f61ff856d0a8e538441c920f297a48ba245c3ff0806122a495c92b12ae1db438894690afa513409981271279255e2be8711289a04cca34892b024e485449ec3af1282151c1bc924b29c124ae1ff851a91bb1c54a264349925626141a48969077624f41e083ef11b924ae4ab834912d224ac46e83af242e24f24c1d0af1d5e0c941978fb88eab16a400d8754921b089cac748bda83e4daa3aac2fd03b10d264ab8349130a0f3446e83c7127a0fbe38a9468869300942d9831f073e0d243b783ef243624f21f7c7110ede16bc2d4838128fe0fbc39c86cb0d2d0d261a4893d0e2a51a49e388dc8693255c18883ff0e8200942d9834b063a0e5c90589830ada004c2d780210b420eac9b08519121a093c8c888bd0a361c041b8812706924d743f386490ea951a62bf814728994f1e4ab892b879224aa9dcc55f0a854a562a29294972335bc6c982631b951a1e5c883b117b91a1634285970d0d4eae1d98bdea6bf4d1c0de51ad851a46b2960c66128d14a9e3f687da819f18bc067525fa34a48ea01bc5bf086e00da8a1c6f92b3a44bca40802522852cf6318938c922f049c47fc13725811186aff8d5c8843107c210846091fb0e7c98d48fb81de321a298c00b0a611a0e34188fb11fa0352341c6830ede0f441e18b488d071d0c1a588fb0d062cf247dc7430696245c47f81c311f5245e3b7891707a223ea47fc1a7035623fc7ff52578cf214ba3fac7f50d7128a61de8a28a4a721ec443809296b7078c84049c38e2a0e144e14b578e2a189c1c28738967301848bc49c38ee6556a2a6c4bd0ca21cfc91486790a5e21da16ec54d241600242c08b4307620b722a6cb572416459c34f92a90cda2ce44e180090b02153416a82dc8a9b194434f854c96734aa48b3921516720024173869f0cda494a59cc76d00122d6c1e08a8d077644ec0a38b38a4a719442a64b57a4164a94004858124ae2a4c9298b56a4af0024ab783c116bd494e004921705ba0efc5af4b57928a55bc1dd8b5e9383152492944cd96ae270c26689c08c231c4c3088738a413049c0c54f479e2e497c7924efb8b4e1c7c18f83629ccb0dc478b47178e2e0c6a594c02f1651356600d8025029651326a8d00303f23fc23d0c711267e4a9c3b143758a8e04dc1ba41978332065c2a085670ec51a0e0eb93b903aa16a400581448c0b492497f41b78b9a1afc33440738b8210cc3538605081100a612a864900e606dc9b583ad00e606dc324936b0052097492b8ec4836f06dc01482690ef63562067c6a30bd2125c06786830fda1e82401c33f1dad06de0398efb036e00a41348d5d005209a432482552b9648220dbcd51005209a412e8073036e10dc6a68d532b8e321a0dbc02904d209746a98e651aa200a47a3826904aa200c0db95c70372002c643859b03b2353c69ec1f31a79200e13482b305760ae46a78d612746349a302c80310a6181292bc3e91db13996014826900e639940178d4d24ae09a410f8c86a4af09a412e8d529ccb01cc014825d04d239946a98d4d0bce082c6a74f4780e63bee01482691a9939960ef85c51cca3bde42787ff081539962e2860a9aa31924afd4d3d8bce10dc01785c52b2e20c432a93aa965709540db4037806e102a3bdc25522a500a60398ec304aa00a48a98ef6805319240398ec30ef634f4595821d197610140148f011e8e57246a84b2b9a7a01cc76182551656572c77d4b2b80e63b0c12a95090ef632ec0398ec304aa45ec77b8e651aa22cac3fe91ab036e003c8d681b91e02167c7a383331de20c741a583551db6072e02485e703e6072a7a3d6051cc934f632492788ef719243bd92788f1b095401e81b68ef701cc761825526bd058e027816301250466226944b012901ce131827b1aa100a612a91ad260e4c140ef8029008a00f43c692572c1e572c105821d1a7a3bf47388f472c023d54a418ee70342)))) (q (q (q (ReplayFast.packedGroup 6 0x229e9d4919e8a6b15d429a46418c8252ca452c0c928b12256aa780ca911b1514a8648898a8e4a1a424c3c129ad211e01c840c90431c4c30b87388f73172c993819c8f6f0a8c05393ec8ee31c2c98995c28e1700cc23b80f10175048e091912e8c3b3d7c3508f588bff09bc13a8d4c83df3ed413a8d6e83d307a40f791490406080467341ef83d2338c7f88205200507a60f481ef03d607b468641ef83d233e40f9908083d307a40f881ef19fd152e2ff854b2b0a07a40f88f948bff17fc6a881f503fa3fca2ffcf691ece080c7b7454b83c2079c5ad45278afe15a2292c4bb1401127e0d4800d004202ac0a2445f9a8a35241938d4288b73d5c22d86a50d523d5222dcf0f0d423c321fcc32f12550fd60a394aa86eb0a1c983434986923ba41528eda86930aac14f8efe85d33c7c77e95731dcd05d67b08f530d463d7a0a5c3ff080211440848454819705d40a588d505d2032c0a583c12ade2582174c0cb2416052c4a840cb8196052c4ad41758196052c468895a81970ba406581750296004c00d896112d222cc1a489510ede4cfc1fa8197265a0e041c487b711e224849a289570606254c04c8cde86930fbc49a83b7124105d60ba83f90692052c25d83750cfe2482065c17501960fe60a589548197032c1fc814b069215ac25d845b0b1220dc40d931d1241116e0a5895c87f3052c46a40cb829623541a4814b02ea032c1744301840607f466940cb92ae25544a9854528f220dc40d938b01962482174c17502960d24174845f07f20c021bac73f06e90fe61fc88d509922584388876b27d620dc6b843f989920fe4a4b83d307aa0f0441b881b08b62424492891d25ca249a22dc3d512510fe639f84c911b60dd433f88cc86eb15ac22e88890a5e1d6c41b85270b090c062c0850f00360084070834905d213240a585a10b5e199c4aa88d512ba031c3288e4e85d3052c44a41db8ad60c020bac2e902960d2444a84c907f2257422d8953292e20ec91881751166076c46a88470a49076e2a383ff08020fbc49a837511e218ac59c845482eb0d240a582e9112a0fe44ae845b12a63abc2649497106e16cc2d480250042006c0ba896112d2507407088d5063a24d40ed80c71c0e0d4c70141759036039c0ba88eb11a9116e2c0814b0692225426484310a22052c4ae88950692008400d892101c64d148cd43f985d2052c44a801300360fe44a9845b12a250b4459809500d2127c2bf81790ee2509a24fc14b112a0d24010801b01c21ee446a445b87f2254c1ff92dd0a8a0ffc9b088b30ada0de403495ea87f313e496542e9a5fa052c174936b12a50ba61a4814b12ba131c30e942d116617fc4b082e91036542a174d4250c92107c42384c707b2151c44680eb07fe0fe424f9439018615542a5855100ca161449a8837107620f4974922b1016219c46a882108b61ae4a1583d50e16180412a82e88c3b052c30e8950908f19f449048218cf2275230ec847029650b4459854725fa4dac4a98bc9111620ec41e923110ce208409a88d502f21874523482182960d241ff882125ba055a410d4250c924bf44ae884910422582424c67907be1ae2410d21710422352423c14b285a22cc2a383ff126a4bf49b589531792222c41d923125ba4bfa410c3bd1241153e301928e8a4b04d406384c90a4a153a3dcc0c719451dc6010801b0ee2038c0cb47879fba37ec13090668ecf096c6b2467589fe3aca30ec5af0b521a5c57643f7a3ea051cad7414b8692004c2d7802100361fa4a1683f701d619d430e84c9029622dc2b691e9108649ec3b3892504a6038c064878702060b1c16b896f0ed61ee471b809522dd1ee645b8787127222dc8f4883b2462151c8bc478787fe100403080692ace258a3b3c8b7069213248f4884324f623cc033892502c70324aa4414b8cea50d41fb80eb285a004c00d8163012a19d43b783490c3a132438885a90b421d9c0a587390f0e1ee431686c9198a01a403388f48f7319d4388876f0ece052c39c85af0b521ee23c3c349099216bc2d487870f73189c34b4787917203ac009801b012a16a42d0862d114e1b24afe414b87ee50b400d80250702052c075845e82c719d43b787110ece19d4388857d289a0fdc075934507fe004c200922d0c4a0e240b184548c3b18741fb80eb0cea1c443f4896d069250b43c3876f0ec6159c3dc8941078624b23dcc0210036051c071819a8f0f1dbc388857d0f0e19cca3f8d588f0f238445f813502ee031c0c787b910ce20846ac8381175e25dc9728e370e72261c47b85fd09964a82341d25d128519d61a4861d285a0fdc33a85af0b661d24341861d0f0e49741e389408f0f18741e688e08d070ffc264856d079a212495788a48ceb230c4c484c90b5e16cc2b6874923d220dc07392af11ce05dc8a643f58b5e16a41fa869688bf008400d867487ef0fdc010801b08be223c33ac0e32b01117e1e4889087ef117c9ae83f70cea1a0c17b83ab07d91a0e2d985af0e92168448c942b0cde260432c89190b5e008412780130b6600942d0831f23224e247388c3f243622f233ac0130b5e16cc01280210b420e041c4831d129223e48d983110cea093c48c959307ca50ac337935a8ceb0eac0c383c502f2239a1fbc0130b5e00842d0876f04a619d417b83ab07ee0a541c491b28ceb16bc2ff85a10cde0084a1682530026) (ReplayFast.packedGroup 6 0x363e8158d8f04f657426c7cd6b04c6363a59cc0a31672570a6bccea71af23a12628cc5104ea311a8e9c0910c5608ea8e8d02f04c236da8e4d09f04f636da8dfcd7f1f3a096c7c441ef83de3e327a3c2751f693ac6abc8eb1067a0cfc7424eb19d620d1c7dd4f198b3a167c8ef824e9df7048c2b443ed858e4d9c137826d1bf50bc617883ec95fb137c9569138865b0d7c2fa8efa86570cac196914d23da466a196cafd06570cac1968f19237e0cd419c8ec72a023c82196c323064e0c841928f3f1d965404736432b9e4a3c5c7a3832b065a39aca808f30a37f3c5c78c83371cd1467ea80890d0e75466e8cd8f251d960cec736519ba3363b241a08e6aa3370cd419b8e62a29b49448a6834306723b228a6cf31066a3b5a7e2c56529ed3bee0eb81d90e3a55b2703cecf1e520c8c78e4afd91d24744897800f28e923a602094a50b3e46ca1facfc51c0e0e4c77842f19df623a4178876f15fa0fd45784efb91d20eac1f843f5a64a051c0cc83f51df6452a582c7110ec52bf6af993b695e32c145788af3078e2bf2474c3eb07ca0bc4474914d2be6466638887630ace061a8b7d3011e45453647482f114e22bcc1e2838115e123a61f583e505e223a41b08af291d30bc44748381160b45341e583c31609453657f83d1161923a61f5819707ca1c444748191030d2ebe9f18baf15e14526040816e9f673ecc0fd82011f293ece84081f71f6528be2b6943109a628ba85bc31b2b3a1bec39a502b926a3e5c81582611b6142be3578854a0ab528476483311e613f8e19183271fc51dc613d877091ef53a447b905507860f3c5585055aa962aa27f9cb9104d209ec7bc4f6f9ede3fcc83b83231f353fce19e83271f153fc66d283271b693dbe8428f8d066241b27b5c63d15d53da628c91ff0a3910f62a4880b24624b6c21e4c738d4231ca7abc5c5006a10227aace0d01e63c2a651c0f701fe328a78fcf0b198a03e46ad4eff877e0f0454e4efd8b8607fc66c4ee98c660adc12340cf8146079413080ce8f8f00ac3e34ee78c7e123a76dc5d3044218b2759c21127453abe2ec8293226139ee82a82b3201d381e7e28f189bb3376485b4e038e8a1d1c90f93389bb30e5482a4d799f760c947d64d7189a6570498d4ce5aa0230fa600cc0119c935663288bf69aa353f43334d498802032c45789270d1e12d2673cce70e121cca6a2d5731dd9350ea97858499f30dc49064ce78ba2173c28c4ce3801e025a600cc012019337e2f9842e987f1f2c28d4c17808206f25ebcbd70cd930060ff8f6a97ff4e7c9ff8b4897770a2c4224baf95fa0f4c5384b5b81fa0bb259cd1db27d9165e2cb938c8d0318cc52386a90bca1f6c3f6868095db4f643ec4a47854a4efa500c8050f3a03024eac2250379262610c8c169307170c0f385e70c1125a6086829692b710c404d49578556540a4aac6c512a718d434b4827842a4f92270c409104e1382025c0f10095252612c8dd89287250c4a48d8f04ce36a24a4c27d04d240924a1cdb1205609948474941a9ea506412d9044927753d48414935926a09b413a825b1f0524d649a8d7904ae367249ac25d04de35a2498d18d125f540428c492d867a579a495c84d109e46ac3cb91eb000202fa494c4db09be3002493c01b0042037a492c92509ae134c4f8492593da137c5ff447388e6379c8868477222112ae2bd84ab0ad111ce239911b08ea37ea239c47308f237ba490d53b0a2524762188b508b1707148cc858a819f18cc15b80ce923318cc15b80a3019f4ed48cc82468097012c16180a1019d237638c91d2919b233416994d4919b273416a8a048ae315c42b6952e915b57e4ae74891870a0c6a046c08d01962244498868f0ed64cfa448c8cd124a02343ba80cb11ba13d444884ed124e004c00d8919115a0254a5448dd811a230c4988921124a2336065857b07820eec466891d028e2372490c08d118624c40658403080212c449080d91275248604689212596249a490c891124224b404684db0eea3d4a490c08d120b032c278c4f112090236490956f0119248604688d11213006c01088d5155a037a046c92b124a2424497892d0196100c200808d119a036492084b1124e12dc274888b124224a2046c90901960ffc046923d12510236497892d121224ac492808d124e136444589219072483ca188920811b15b406583ff080613bc8d4808d018622b409a9331106e039c91e818f125215643289564925724d4498892b127723341e68920926b242406583ff247a16842d7892f1252199c328876f1ebd24ae48480cb080616bc2d98025080200842d485a10036036497484b5096223540ee831d09d2094c9c3892b05d12466065857b282624741e38920921324bc48c8649121124ae065840308025464274892f0ca224a248cc891125a137c2b689191072483c496856d12421d041cf875292331624496490988060ffc3288491125123f647e896f124a0b5c44b48fd91fa24bc169889e91fb0b541738890881710dc20548f9857a56d247bd4e92b99229616b88a48f7300e43dc406f805601ba47ac039177523ce2e291c891e30ee4aed48ef84da56222bbd36b0aed211e2e588468f6f09743db48e1851246fa0dbc635036d236e14894f08d1711a434548958806225246ad41501952346a1180ca900f0a2c40348c3a82e032a457d41b0195)) (q (ReplayFast.packedGroup 6 0x56ca108c5f10422452a9dec6a1277933462ec828f19a1488601a80fd08ea48840605435806a57642044a01806a09d423c8a010d1d27ce12a947693db27b426989f2a85705940c5518181824604adb4ea58b7a11e4aeb466d84aa19b24f6c9fb09b227b2394c7291d4929161bc8a44a847129c8ac42d1a96a2c545fb82d117015086ad49104a20f43ec8838ddca5c3190c9be4bb9899e27e24edd2e117ba0ebc5dc49b393b601b44d94a579326295c0358a24a83f18ec05891f304a5506e3288ac0989f313c56b535da6ba506c9d58bfaa82f505c5f7941d87662f4a9aecac726ba2b8aa0dc3c128330f345e2541787820f345df51bb816246eaa0ad18f148d35666ac8bea9c9316f472442e980520ba28f7c59f23dd504e3218748a81b3c04789825b1ac5501e1e694baa7ff00a473853f580523cea9f5c26d1d954b6e79d92db1d954f9612a830aa60353f49804f4784da3d1a9f1cc19254119f612a867ca057454c81551898ca619645f64fc39f86376c13090528cfb14a498494fd2311127633e849ca7b30f544e449e1a7b226d403689e0a7b301a40338b0ea6a74d4c5e053c788c657ba9dfc3cb16c54ede1e88b6c9b1f1dd45ab470d87d63d02031c4c30a921c34031486d897a21b2031c679083e018a29ec4ed0a7a4aca06cc0cb01b2363c46a4bd5a76e2f52978c25b1aad49a604e94490a852cc617382d316610b36a6889cd05a60b344db510788f2441a8ebc65116e1289e034806b144d3d5e034806b14451e0625e87808a9b15bc2a64efd83ca475a5bac5b316e931ce2de8c729673098c59c440b8b82102a3b8c0a10ee11c2e13d870a98871a9c62148f383e65662477c02d1df91a3e23c8f568d1b00bc479468b8b8623ba2aec4ed0d1512b62ae84ac8d131a34344868f019616e2210c10b24d10ff61fe8420846308c4aab4ba98ed62ea25bac4ef280d1c2e050870a8d0f2dd43434c43857a310a47dd2f12bba03cc47d52b194aa0ecc50d453d8a7a1c6495853b7875e0edc4e353b586f253229d8c37902a510a62bd871f085112962528542a73f179441651f18802100c8f8538ba4da4a629c4c447012d4de60a481cd06c94dae1bc8888a6bb0efc5514f059e0a3c4c1988ec4a6b70efc4ce461b8e12186c3995345aad23da294bc545252d4c8638a932106c54ce61df8b60a65b1c541c293f4a64f53f48d3532186d20e147d5531d808a1162986c37d059a0f8a58fc54124e2086c39941c3928a2e3c0e18b1ea60b12c4065451f880a147a91fd23f0c594c068d28668937f15cc4df52fd877e0ed454c52958e261c3c9604b6ba52a2e7c1d88b6aa52b0edc94a52e187760ed45cd52db84f6355a965c6250ead2d4e1c28b52a57f0efc51b4b75877e2dd2956c3bb076a2742950c543238e56f235ed2bf0d792dd61da8b74a52b0ebc5bc479f94a60ec451d40cd8f3e0332118c1a7034a08c2943c3bf077628d2939c1cf046548463018440a2cb19949d8437386e6459497f52058e3a5032853cd490e3501ce2f28072948b0db45224d4988063522800d21129c129c62d3920485c70b541718a7097ab27441d889c486a7429c1a9900097932f245ed8bc917962f242618bd4a40b16b434b454f8986153a5a7c2d509a61aea35bc6510d6d03765a780dd004d2bbe2998aee893b1ae443088631036483c902849c8f63153c03687b1102111a62348646a4a31abc7a545ab8b5616c434b524d86f64b82162c4d3292d0ab615682c50d71380e2f587388e37380c38d4d438ada1d041cf8d42a48300fc248522d81f23c1a906c5d30bba1cda8f8c4b5019543d63888768a1a30b9c93950b190861fe42a8c37907c5019614e829529fa524a031c0630aa20192436c6790e7e15bc328845d0a5e205443b886c8a9f1524036854e92634d1c49894750a3912ae02c85690956577a5aacb55108d42161348d0e9fe73fcc1bc836d14413fce580837114493a4e7499085066641b27dac5472bd52e467f99045172209847da4fa782ca50ba496d0b11f4e09bc49650b186460c9c7ed4fe39fc642c47d6833d21a13e9e6b68f8b04ea3e9a848ced91e4656748b98e759ec60d1c73a4fe39fc63eec19890f4a0a301242f393209b1f100c6c75029a05236bc132908c9f2f096c138904e854f0a9c1508fec9f0730dc7dd8f9d0402337261bcc371a2207d46824c3783f630da732d4711cca52e48484e65a49a09647ce4d958802100c25780ca8de71bcc6ca8e6504b209cc7c14e659f2e099c7ba4d958de64c3413c945089eb100420180cb09ea36526cec3111cc9365625791f104a212c26c7c401241a032a4a4cd8f28de2a841e58ae09287250c6ca8d9d04b625226cecd9520a209c46ce4d9584e609d412e8d94a43f169c38f9456a3171d0c78a8eed243e07b48c58f58a43f544c78a520d89ea12c28fac24b049a005400e85a50b5a076418f835e9f3f41b47cf826f215947ae0148f2c9b1f51bc55c45ff9b1e17fc769826d1abd363e762950f1aa524d649a8d8ea3d300f463193050e753a3612d8e911d320c9c7494e8b84ea4082744ce891d16411c19990309d133a24746832520713a2619f83271d1147461939193a05a368413a9064a2630cfc6e84f19a262167ca524d01849a092c2ce919292833c6468091909277250449d502ba8ce1462753c25704da368a742d1d11f39) (ReplayFast.packedGroup 6 0x3b1206ec82524ba482c06e8a3d178e2eac1e18b84947b497451e93b7172528f61e583c716c5280e660922d1aa927f652583c71481126e24d93f1175521f63c089ea90930f34aad4825a4160374412920b01ba501cab34825978e2066a618ac88fdf21b45614781a7b2268a24dc8490935153e52583cd142114f6093905489374f4c554442f8ca2563a1d6c3b11549064e1e0935a81bb126c06e940b019614f41ec87730af21db48cb91f9075a064c0a38b6a832705e40c191450325037624d88eb09361db48fc93ab0a7a0e5c06e842f0a9e05e40c1812709ee1db43c087e793ae0ebc4ef478186f253243f9923102a601a45e783af176110bea728179028e1c54217819a86e705e40a3819b01860dca06ec77309361db48fc84b702f24eac29e8579072e4c9c06e943f24ba1e04396959d0a9e0de496787bb86f22ed48fe8bd28f031464202850d8a1a153e52483af14a914361bc850d0ade19443dd87f12992280c4ef845d2636206423d450d976a0ebc5e943738f0228f206ec57902f21dcc993876d284e47e41cb850d0306049c09881290fde3da48ff87010e561cb439080dd06e61944a29887d0fce153c5308bcf19f22ec22a7c54f06da343c86d40dd828e510c06e819a8fdf05e42d194a70ad211ac25194b48f77205c90794de8a9f275cab68a4886e7299c4fe8bb518060b9c2a4837289372d343f7853d0eda126c50d8a55079228f224dc3d90eda47e427984b7232e459c9d5853d072e0eb456b87bb157a2b4456e931b083e117443b88811036203c24d854f05e62a023ddc6510ade0de41d98135179e2f642a4841f08ba1ec458682f30936043c40e88250186483c3dd9583031d343e87384371a1d45e6ac98ad709ae4fca3f7c76d275614f4acb92b129ca4aa43b6839706f250743f787f301ce206c405923127e60de4acc8ad115ba01a42a4854f198245e45408385155d56661d9813517b21e9c5e755978eda47e425b93ab0a7a0e5c958959386f22b5c328941d0fe2563e40b920f28a652fca6f541d87c60b9c9f94ad7a83a2b5a9d5d3ab0a7a1dccac2c76d17be49741d78944a75714f43b9876d15df4eac5714ab587b255e2547ca8d0a9a2a3a0c9c19b0326042c9939455034a06a414b453d8a7a497455a442f8af24aa42a18059095610bc2d285a70e912ad61da83bb267114f65a6853c91b72e5c2a68b988a7b56141cb853d23f2465c27983b507822adc2a68ab48a7b14f4a1f94e5076a0f044d08a0f15662ad417380690ca232f446d8cc88a7b0e5c1da873f0a7a0de41e089a1156e0b9c2a6867907c62ad43f787f3255248ac9188ab315de1d6a5a6d235025a2d32ac2c7732b0a56261dd925d128956163b983d90eb24d72abcc255075955b60348cc88a7b0f045074413882614f2ab3cab12ab70f2c54d508581f634b2676cc91210a33b28c0c47723012c6e5138b1aaa9f553c69d80fb1ca1555e051802c90b711dc42d554f81ea03b46f65213a426366407a8d2aa42703b407d8e2a93c7134c4f150f7828e04fc9098092886b10d487b544d86b65132aa5c5251409102e017840aaa9312fc26a8bf091eb3cd447a8ecaaa5f1c44399552782420c62a87c3c514a543de87e8d15086e43da9e5c09b290e00fc2284da99b524f2ca875523807a46caa8cc25b1ba9544e3838732a60b100420193049b5336a4699550f9c6603c48454da99b5203dc6ea52c9802a4b22a86d4692706014c2a18561030d542e227862d270617b29e5c0fd01de390a060c0c119f636a407d908aa473498c91c504f8baa4f2a7dfcfbf1bae09848275503ac12355a001c003148d440688093f8a8ef51dc7c78cfb03fe4232a11c3cb17f1382e7058cc2a2032be402e910098874a9c62146c98d92508aa7bc5412a4553d60348cc2a8f351e478454f188e2144aa6bc4310a25508e2f594229c17355c0768e0aa74f03cc9d349578d4a255aa6ac04f10e939260248e48a9a300040e454bd809252828a1ccc31aae03ec79b510180b63f0287fd44f0d354036805904d056e43fa68bc33d2201249626e89249a27177c02291b305ea46424fdc00b13f510d621a90f90872344a21ac433086a345a73ece9f1f420c9473e4e9f86460cec74f4cd78356450a600c5e70b86181c9979392971330045c481e703e6335a477c5c303fe4ff44774b899f7e345c0f2900c93972e244e584c9171552ee05080ed1d4952e62f38606a9071c1c39a40c18182520a126c25504992ece2bf8bb2a96b44f40cc40c181fe03e46ea40bd817a000c06054b38e2a0e3aa50c02b00e148e62fd9238a907324ca3fc0fd198951e6a3c8c9301de32b2a3cc0f301f234ca8d1c7d30009255e4ab82ab23451ca62f88728a8ef51dc66b82051f7d51de0fc81f71a2d260e218850c8073172c01c84092a4e260a20dc431083551c607580dea39f09848e7546fa39e4c4c0ce539ba6264e6aa0ad1cf26264e4a8e7c033239d215e42b95b6836f09540db4c738b2a4e3205fc0a3282a02fa42dc5bd18e6460442d80030f3602f2154c0ef05514bae318829f25d656caa34c16526f54e8e10693a2a8b30a7c0e4402d805a4f7447754578fa6291aa28c1f9053e170c2f38983109a213c8d587bf0392000466c41018d860402a26c35d0a8527b64f6892989aa24a24fdc59b03b1149629289faa8930a7c2f38609105e))) (q (q (ReplayFast.packedGroup 6 0x25240e18ae10f9e2832570cadf078a2f6a0e1c38b24160e044a2894907120eac1b589850ede2c142b381852792049c506945d03863bb2506caa307862aea4a4d50f1431056e905838907160e041d58949141a48240ad4a0d87d60eac8cc494987120e049138519152e1f2c97c45ef878e0f14570415b92920dac2b68a0b28ba056c2f78bfd1339282e5058a0d14920f3451f4a0b8bde28dc1e28a0a99c72c2ca2e8a7498cb527c2bb80650f9651d428c4aafa6fa043a54bd17326320c624e7c3c5140d20964128c6519720814768499f89120a720adc99f152e29cc0ad8aae8f9f15b41e98c0300ce1d6e1e789ce841327141ea899e82b7151ca70883b24621f3c41b922b0e7e0dac1678067249a1c340ad83410a660824160875a999b4f9ca004c65904a07e40fb8cc6924f249c46a4c4f998633343a58cc89807151c09a92bb266130062a381352aa24cc25f9d1ed225e2fcc0b54bf59d8e0c947644bf3802e338a5f3cbff16492f9619e8e628b5316a42d786951b292f66035921082c701ac0b149e389be278a5d8c4c917e52cce9b18f22869f3ccc791834f1dd92c362bf94a295fb56540874aef816215a256bc713256929966678f1501f23592531c06705ca2bf225dca6309a612ea531ca65098e298a386c70d1e112ade25e925694db013487b419383261e02535c1e71801255e0f589568e53086c3944119807e046212bc25728a102fe12d80be94d30e348e9492581d62492533c3351d3d28f62de93bc93830524a88470f8e1e544a4dfc70f290524b62ce93448f6315243d84913858e24b2456c1f320a1212629c8f6a901f1c4c94644ab8a6e12aa3e3c1f30f8d20261478fc48d030a9434044bb897629a23facbff16651fbe1f488ac87db09543d7884507da47249b347af9d0a3a9c8df4777876a21223b9cda304f63e222edc3c9171d16161de8b248ae715b4800455b8ada2f94999454fa486146228fc4410a3e05520acc1592492161223fd57b104655ec26a8839102e11fa1fec56d27be131c48940a5814a0ff22a6cf0307d23bba295c0291ebd148e1148738893336dc24c909e8a1b1fd41f1449b9a36328423c8d20893311e4849441f83ce33a2040c081242904160348104883304fc1c38364880f4e7424d40dd879228ea040c76d01ba176c040437385ca4982040c081083e1ddc5da40dda32e1db4040877701ba0dcc44392a9093248d49b0812d26fe1cb41ff817d02f6101c20c84b9929a0f24491449986e6063420f80810eee153a224d18512890dce20f80810eee03742bc8373246a221c9bf87212ba657521b9c3731421107e3b6841f22ce02043bb80dd00c215e41cb84490ee647e425b810d09e650bc0c09327296e1264286856f0a4619443a988771102206c297880f02ee14ac5f38bf50a9226fc55b84b88a5713cc4368d0e8a472fec5d88bc48a1b2efc1e48b7c893347e408484f3093247f456387ef1591126656092e90a4511268cb841f8eda11240408777147a12643bb877301ba221c2248135083e053404083970a1a15bc32884d7296e1d4c43b88810f5e14aca1f92a3012a049c96489c10e2a4152295d4b7031a14ac1e6852e8a1b112420f8777282d1266224877301021ddca0c8bfa88931db4040877709321124ab38ac888931ddc3b980dd083e0534040857902f24a3c8fc943f264e113422485190e5a1c842a181470a1a4b3c291cb0d17dd14360a68bd9216a21b460144998eee1dcc20f814d010203742bc839717f62b1c5f6873f251e15bc8fc943f096e113422485190e021c848fd854310ee051c297842f878e251220fc14d01021ddc06e83730eda221c954809525921c5424d4373a5524a3a040c0dd06e6459c8cb808101ba15343b983730a1a1db48cb91f9096e13cc086916700c215e41cb8a6d14c2299c535856f0ca215cc20f845d23fa286ca17842f0302202440e9327093229543a0943102ee22042ad8523156f48b4632450d86e6459c2a680dd00c20e5c2868ab70eda47e48cb84b7285e049c56b842f0f524ec255bc0dd23fa0dca286c3730ee6153406e876d23fa2bba1b9c76d0a1a0dcc46dc12d230a4e723ddc12d2309143647583738ee6153406e839706e62bbc958806122f20de4954941d0fe6221c918809502a64b2409387210a390dce46d80dd251e50fc954854d0a1a29545338a6b06e60ebc524450d91b60374947877323f2112422684b7287e4aa40bc854d0af20e5c993851b0a321cb439091ed22c6051c1bc850d0f763cb423c8d5491b71dcc2a6958481030204a25454d956e1dcc98d88db0eee0e5c8fc84f30a992ade8cb88da8a9b1d641e083b526ba313c2a68ab6a637236c8fe80dc91b7236c97e52a5827e0e0c0b448db91d64bf406e928f254a50fc9548397077656241da925d11b54bf61e092fca593013c0299162a51f05e4947801b176d4a3e0bc8bb72592002c00c804d296948b6354928ea403132c90051fdab0204248fc5055a0aa2f9a297cbc7177e4d4c2978bc0a16b0dc45d14bb594962ed452f452ba96e2fbc5648bc717ea15bc0bb852aa0ab0f4c5d04d0f879a2f0267cc3c512992f665ec8a5e98070dc45d24bd986e22eaa2a7c54f14bd2ed61e58a3881bb1db406e4bb187962e0a5b1d13d22752c365df83c717452b7685a8f21068e3b1a51ed3d913d5209665e8f0d03fe) (ReplayFast.packedGroup 6 0x261206fc15b019615ec2d784010042168400d866f0cd24aac1d692f301bd1c0e17f89268c9702040c34585806a02fa2a7c5af0042093c14d43f192860a6400443ad8196235427393048623032c49384e711290c2e77a92f11e110a6e14d88bd00110b7616e8a9916f20f045b642dd85ba0ef489f42dd957a0efc558413787660eb2052c57d298100261f88009014a243c1c58137025a40ac5b493850ede2d2459f83c5152904de1f8800906fe029648783f1001202945198a2d0ede04dc51583c50622282492395271e4504de45488ab121e48cc51940a585ba15b4487854729c220dc41c883b241e202c815830b122a2d2409b8741143a0dac1bd83712a2a1c043818705067a1d0c59f8d8f0e2a49748ab8b5f24ea2a545ac8c2d1a9a192c41584d9014a153a185c30b05ba0e5c388876f0b0a1c042b9873d0ec516163b787110afa0c2c945873324aa0f941c48729231504de16e854729c220e441d9231241e15b44878b49143a1c0428e812728ba055c54a813724ba2cfa1f8d21906150ca6400884686170c2c194936115c20ffc1f8899b118e1df21f8c3f100120c2c1d28585076626f22c2c32920564d841ff9235025a1df47a08e6d1d9606ac39683f887e30ca4096837f152e0fc2194c3292676282448883290b0a4cec50488a9115648cc51480088efb4cf4afb430b8652243c18581790efa4894519477d86164974194959f248e0504ac081b1145a0c641fa43f1a0564c5a185c3f106520c2c5148a08899b0e94aba430b861604b491a902b2b3a4c5a1f8c30b0b0a00243b783f1071642dc7a08f3306423c8a1f8c32906162444504430b8b0a0c2c1f883a500110c2e2c2830b00121dbc7a0430b8b0a03ac19482dd0b0240ac3fa81df070a0c2c7a0914d23363b2c266876b0a2e23d479a843129e22d52266c2dd0b0a1c442be8329099a232451884db1e6d0c2e1c283d901d604b4435830b166241ec7c7833b1d29133607582dd0efa133479b477d870a0b742c283d901d60ca4315877d0fee0c2c53447f7932a3cda3fac2dd0e2215f43a1952d06ee0f8c3fb92372af6558ca4b84b70fea0ecc5a18b45119349948fb840f115622a475447f5918e232454694e7151516164878329038628ca194c3290b0a00243fa83f18ede0e041f847f5921e0ca492e87f48b0b2a0c1d9858495070ca454283b124ba2a0a542c329121e2d2490b8a8686530ca45428009075e0edc5924a85966a0ca400483b116450ca61948a9326762a12549ca93121e2d2454b902b06224be46ce872d21210ca6487832915260f145a44a938ede3d0454b902b22dd0ca64878b3f0ede3d044878b3f0ede40ac76c832921212a46ad58ed8951f48c441d94e0922328ac1e28a2c921f24443ac890f17fe2a0a4ddc7010a39244692e8911164a0f4459a4911a4ba0f1c1e58b22921f06343ac83cd17cd0b7648789bb12220f041d2890f0102062c549890f05ba10c448880810af22cec5048a9123f22a3c4cd83bb29ea2a14ac5924e951f465c2798a8e96772c0c4874a939636243a548d15f15252446487891101022d241d9933b15292446ab7890f921e00245a383af1676243c0048bdd24ba2a42487c90f16762d1c48883c716b924463b7890f16762d1c188902b2121243e487891124ba2a445dc923316b92f761d98b4697730f345a346bd8e021d2c35e4b218992151c971927e963702040e14b0381024cea0f8c1f129712bfe25580a900b2037a57ecbc31f5e2b12570c12d26452a0602e944c83cb347c0f2901894e7315c63f81ff18391acea2d90a3224a1acc88e4a6798ea315a13cca6704f209dc6af4a679a9a09f47694a2197ca39aa506c465091d1d9e3b38f0294170cc47644a059aa6355c1358d4c93e30cf47b149edac124dbca8149cf8ca655624e6ced91ebe09ec6b249b9963626e2430c417247d1ad62a3856d1802300c19b833f0ae519e625e8ab70cf2218435a49b1999a152a4d6c0cb09de36524cec3ff247a032a3adc75b13da27c45dc8a0492933a745338337064239e2494c7131c0517be683832919a9082610485ee924b4d1c14e488989c64f1a3e7cf530eb724a44928c0709a230421d5c3cb13990bc6a3283cd07aa271a0adc3ab05e20eac0ad81df06550bc60ad82f08e1b46ec12942f988020ffc228420985f226741e882088bdf275c3ad89ac87e7151ca3543618e26554a0fdcfd921da07ec68f42f987a6082217bc135228e22220adc15b0eea0be41d583f2838704b40c5415bab5a056c905838907160e041d5836b05ee51b40e1812706c217bc386945d16060f1c590470d94e60f1c54045ef939e28821b0cce314450bde1c4920b07020bdc5818a7d078a2c2a17bc38107160e2417b85470ada0daca70883701ce17bc1b08a73136204d40bb8c03073e063c079870c86c30f1c1e28a810ede0d822f7caff2a5629d217bca21139e288a0add5ad02b5070ea3682f707560e241c0857d0e222bf4aca815f2a1a49ac08a41598ada151c0ac415b8386056ca36812705ee0eac905838907020dac91383f30ede1c9c39885ef0f9e5174a4d47cf954e0e7c098851918ca1f2ca8694768bdf1f3c2f78ab907a62f723e7c12706d651743e783c707862a923e7c36b024e517455e83d11531070e0ad82f707560e041c583f30ede282a0adc15b07022514905838b06d6)) (q (ReplayFast.packedGroup 6 0x22c4a92836d12650c4647588c086130ebc4a382fd828e0a6217cd0d12a810ba61d783b112350a6638a9504849f257c16989328353093c0d4829905d2237c4ac82d3075e24fa174c3b312b10b4e38e81a70356051c1b44105834a06ac0824299803e25ac127d56f035104160828e9c835f1b7414d41a9803e06a44b8895f075e0ecc4a3925d11c906a600f816d129a0f2c491416d877e0ed448f414b9d6a1cb47414105834a06ac4a48e7c804706a40d2949f2612002200fc5b1003e168c0ad824f020a007c1f4815b001206a40d28934803f007c0ad8009035206943d7401f802604140ad80090b6a16c40d280230022007c2d181ab07ca229c0a5816d0cd2251432990cd21e20c8c7ee416d802616c40118011003e168c2da83e5114e056c00482ff11da06bc48d815b001206a40d28933047a3b0a0a5c10507ca069c0d5834e820b056c00481a903560ea42d881a50b460a640b68105029637647d08263232a42ca0b6c013035616d42d880230022007c0d385a302da247c16983eb114e24cc1a6835285a706a40d38e7a8533056c00481a9034a39940d481a502b6002437985a30b62093e3ba866882db06a40d581a7206633847fc414b872a04160ad8009073a06a40d281ab20663dec191903d07d6376206fc13d0e421cb4ae9816c81b3020499140cb8b364d0a04ac01303524b0a046c2771f010096ab18069252500860ad8009020a0fa44e6401b84a60a6a009c0df01960a6412782c7012a267406c83ff26c2004c4ba88bb12021ca4445401387fe4d842d08095133a03642d786670026052c046401380260bf487f829a8027093c04a8013004a00842d0801b23220bcca75414b81be0a6417482f88197093c04a80cb07fe100c20084ef2352041c22940df85fa19cc12782c705a602544ce80df01b2261c4be856f0ca20c2443f88670d721adc25b84cf0bfa4c140a5897685fb093c04a8d95021647c214cc0df01b20b4c4b78095133a25944b6942d116e151c9a68839241e1944381424f85a60ffc14c824f26c222da127c0df05a60a644b68547053202544ce82d312ca037c4b680d912de093c1cb8d7112a10a66046829905f303641d8895c853350b4046824f072e02544ce82d505320ba4adf88ba85d30b541cb856f05d2160c42187f90aa21d0a174c4d30ade162416a8397108620f43fc886705d2154445c42e9812a032c27789ad05f219cc2fe8b4e8533023416a80df285a22fc1bc80df012a26744be85a10b5e03641ff85190cce194424c872d2105093e127809501b226742d785a10ccd093e12782990b5e0084129424f8b5e0084127894300110b4e06c8095133a16bc2d0815b0cd6004c01082d30eaa0bf4046824f0376153c1f4890b20ce0acc80d42d381b202544ce85af0b42056c33580210e0904160ad85ff0011037e06c8095019613cc468876d0b21036608280df012a023445780d905a60f5446c42d3812a26742d785a102b60c0c27a866f0759041604a808d115e036447383c912c1037e04683bf012a023445780d9077a239a04ac0cb0026006ca1680df05d20c443f48095020a0fbc2d4897712da01a416984e70916365404686c522a10b4e08285a912fa16a41f78311020a037c17487e912ee50b4009801b012a52a44b6806909a20b4c372915101190b4e6ca8d1d0d9e02341698cfc8b53241417443ef820a0ba406584f11139041606f81050b52225c1e0888f07760fbc44945a9820a037c2d485b3011a0f441f789388b670ba43f480df0b52258c18880690ada0ffc46c92dd180116a62d4810581be16cc17487e90622032c201840112f622844b9806909b6222c421927b020a1b3406194ed0119041606f85b311420ba43f4897b09b6222c421927b1072483c4b9831100d250b4009801b012a032c1ff8d1b1a3a139c4c0808d0e060b4c23c81048b670ba42d985b70b421dac344933e8fd3032c1ff92ca8e870ec445945a9877e0232174c2e9062350b406f88b70fd222ca174c2e92ade2422174c0df05d216a44c3831111fa1d0a188c4d509b625fc18889788e8716a44c380df12de525c394c84306f20e9443445a985d2037c1ff85a912da14643808379074a53243f8920f0e9e514c324942512f916a617485472a8220e490785a9284a192406f87038ada0c222d4c0df05d216a44b284cd8ada0de426645a98ade0ba42a395411072483c06f865106130ffc28c87010e9a1d3c3a083a512a10ba644f889d0a8e0ba4188889b269a20e4907865106110c4606583ff08064bea174c89d113e22644468839241e0ba4a1286490613037c44b83ff0a321c04a6342e9913a227c06f88971132223441c920f07fe226c28c8701074a514a0cbd13910861fe49da40df81be16bc2d9819705d21d2418486e3255e249a184cd950d9616a2174c197003600940ad802100264fec06f80090b5e16cc2d083110cd20c2410b870324ba0c7417443118dc6230a0cbc0df02b60c4439487110ede065c39c88c307120c22394caad0623006c012815b0042004c9fd80df019615ec1ff85af0b661c0c3a483112436146a381c15b0012006c012802100264fec01485af0b421dbc6a486691ebd0c460ad8009002616bc2d08703037622f4188866e81bf056c2d7802101be1c1612783ad82b6002400985a1232224d20cbc0cb0af605e4a138197094e) (ReplayFast.packedGroup 6 0x2214ec29d00110a5e14b80088ccb199400441b5836a0022330c66100110a5614a80088bb70954334424b84aa092a179c2f30011019633e806500111126224838b16064d72224d20b07170e2c224868315be176c5ed444997b60f0c5c7438b97ee2f6c1d88b8e827b04f43b7812d08920f145e2413d825a503c09e838b02de062c00f82fd0b5e060c2b292410b6522be2d981868edf23ac217c8af158e1dbc4578ac715c60e2c92c842f157522be3dd88eb11572a8c1db89449153225c39b42739aa609cc6af406b9322288c0358a4c8353056c0d445a98b523ddc7c383271ef10d9e8d591a2814b1c5440c83668027004c05240d5802603523bec0130ef9229e009934a8827004c20948a3802648e2450c01326a1227e0098bb2913b004ca5a489b80264a5244cc01322c9154e0098552912f004c57548498026212238dc0130e35225600988dc9127004c960488f80264cd23d0c0130f4120a60098828911b004c89e4873802657da437c013173921ae0098ba890d3004ca9f46138026184a42fc0132701187e009861e9097004c572484780264cda118c013046120ae00994549033004c43945878026161a403c01322a9051600981448d23004c3484803802621ba3c3c01310bd1dce00992628cdf004c922460f802633aa2dcc013114d16ce009860e8b47004c2dc40278026009a181c3030b65098e3c3953904c61dca17bc18b26b2454cafa417782ee0bda03ac12d002605bc03a9149003e499a29ec5a329f107ee0fd853d03fa07fc688453da5063eea136c26d1fb504ee09d95270a7a19da09dd14d027619bc29dc0810ef104ee0098541229a1cdc29d801f2a4e19dc3d28181234a161c1b7813b11ed1fde3b484a128791fd63fa8d171f791fd619a83391fa51fc64a2865117450dbe7f9836f06ee0dec52047ef886218b23f4c77710310cee00994fd0b5e007c040851b090e0cec3bc93db07f256748978efb02861d1c92291c719ad16d65f08be317e2130c5fb4591a38e0d9219dcd790e0e45dc28d8487003e16d4ace912f0e2a050c39c859106764c9a2c8c01322ca17ac2f6855f0b2116d62da8008867731e462b833b18551db63b687e90676200a3f4cf31068e3b221fcc7e907f22fd23f4ce691cd60c8c731476d944239ca3b3c35f039e0cb23aac1df13611d0e07e8c1a8e0b54dc42589e68e073e74843832320f11bce63c8c57064631ba366cf330cdf27c476c45af9776056c00485af0fde19ba2d7c15b23de58345dd85b300123abca3382d3a81a3a2416985ae8d8b35ec3548d768d6f45fc206466f82b619bc2d983ed001119be2d988e102b60024335c7671e2918466a28f228b6f004c5b145b382b616cca3e851b0cd2454c31d854c8b670fa40ad80091d5e16cc2dad4fd260219a431d8a668b673abc403854d87d20b1c0ad80091aca3b64130854c85a70cfc19982d28b5f3a3422f45a98b52411c19190388b530cf419890308b430f9c1c7459188e215a40c28c571846320414582910066317c05f8c668a9f004c30892c08a573e1413b8d9e84f309e496d45259e6e09f46ad44f5927612fc12e82691fe10ffe1998f3085fb0bf40ad8d0102b6002401483fe897f3a2c6c844b9931a263c1e18990891710dc3e34403891624ea1ffd49d1ebe056c17e915307fe4c1c28d43eb87d6100c856833321dd0ffe1f3949d1e5a0ffca4e9495067e39c2201c3eb067e0c9486543ff87d20bf4a4e815b00123c641ff84030917122c193909d1bf2096c832448ba0e636f412d903688070bf4200c15b1a010ffe1f3949d1e590fbe75e832521990fae75d8ea3064e3ab21d6c51b25460e76223854286a731c419d8c2884f73a5c69f426f98c23082136c26f04f64274136826e869b085c88043099f72314460f42fda93a0082137cdf904de36d2174cf6f12263e7c7a38dcf066235ba169d36920d9093e169824f05d212fc2648c1085d3552c169c9ff05a6131c26589f885a727fc4fb829989be302a127cc130a4a135460641aba09243c41348dd0835314ac004416d8076545a0abd28909250416009914523c9007e00f81050352055c45a854703561474380816c8357041400f81ab11ae06a40ab88b5024e151ca70883b24620bf447f89368357041400f84b882db51ac4a64157825a041400f921d11ae33e4ab54105820a06a40ab816d06a60ed4469416d8352055c0828353049e23920abc18d020a049c0d4816d02ae49741da824f128d055e499952502ad05b6082812703520ebc0968156820b04141cb81a903560a640b688e511d623042a389bb0ab6257a14cc1ab049f1d6414c88d3049e0edc48f4299875e0ec416988ca83570ef41d9891e82973c0c76c82611ac90416082812d03520ba408283530296049c0ab8309074a06940d5854725ee156a0abc34d1162151ca70883b2462055c97f8133053224ca1a9c12707660d34a2e812d1161052e1d281a50356234c3a0812d1146151c1da857311ca1c043b5910a820b06940d5814b02090ba6174891f077e0ef446983b7049d0c4680d82b722510ba6174835286130ebc1d883b506220b4e169891a85d30ed418482d305d10d4e1d981a9074a238c1a988a30a8e0ebca7088cf10864ea43fc838529ba23121a9c353034e06ac1d788cf0e3a10621a9c3b3076a23921a7ced91e460cc47b1434d86f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a499391a50aee1adc1948755090a12243ae87450cde146439583d7021205dc11882f905c6209453f43d7aa8e043c415805100a617ea0bbc15b017e14ec2be8181264e007c14891a50eaa122428c872b0252121441f87450eba03ac2bb849d02621adc1948471024e0a4c04080c3021208c416883d7104a29dc5128177160d0f5e0ad80bf0a321cac24e853b0eb20a2c149836f069620a41eb81f515e90f5e76686c5006a02f43cc879510021fac20685c11f4a3e047eb839505760f5a414c91301b91d562bb87110afa045c08a804d10564dec2338cbf0ad2145c3a285870e6d1ade00f84b7098220a408a432982b602fc29d857d03024c9c149829106521adc244851712811ade0ad80bf0a7615f40c0932708e204a414982910a321cac89787551f223e546b585c1006a1adc05e4755864641c483781fd16a90ca6238907f1f1a369c24480bd20fa0ca43cc449d8d06056c05f853b0afa05e48d2829305224c9c00f833b0e22227423385690e8a485ca7e866f0eba44ec29f813b0e5617eca51823100c2145c24684b70eaa1c04099828b01b604b409384710c92020424e895d119a05664bc897b12fa0b5c0ac8b8092fb05641c5497b82b2279a4bcc0dd298a264a4aec3970e9e220443f923710ce25e406e899314720b5c4ae497981020dc49698ba692bb037452d8b4b147112760ad80bf0a7615f40bc91a505260a44993801f06761c4444e84670ad21d1490b94fd0cde1d7489d853f02761cac2fd94a30462018428b848d096e1d54099828b2a8e030c06d812d024e11c43248081072e2574522837906da03744cb8a35148615b424e495d901e23367c690231b4e51bc83e480f932e0564466433b867614722c2cfb312be07fc7c643619e62282c78b40bf852625744df904f05160a4c148801f0302529437987031fc646948d385170b4611c41b088211252203c9c18f83017e2d547c48d7f0b0a3f824bbc6fb294925be019896e817f3254849905b222602fc6f349758e5a14624b9c1f916a925c664086a918fd25be05191cf0f321e543e087d319b21654123496d98de315c1988c8292d70c8c8724969a1c20c8c85f49659ea23ca419e8ece8ff74c4c05e435386a63132122c7fb048a18cc6bd4947928e35d47bf8f931f9a3f44340c0a30d01258e82c851720c1258638e836892bf08147d9495d86763ac24a8c53b127339d476c432f865e3f4c7d183331cfd0cbe49c90c1065e3ada4a4cecf128f3c741988f5092873c2c6ad80ef1c1925067c99095067a41fa49cc331068e3a82382c93f12721c1249fc93f13ce135c1c5493f89aa134c4f449399272131ca8e89e317d9131e2638bb113d124e61c58beb2a3a131a49bc93709be136c5674937934a13644d54933810229f417c8b14898f131c5f884cb13cd131e26f84c713c9207e0408937103e155c25e8932903f207c2638be8926f0e2c40f8bec898302042da82f9126e0e2c56784c115b524de04089371266130c566493789b2131c565493381022b6417c8bf08aaf020456982f917d5155682190e704d237222a8c33f27fd10ee369853a85f30ecc17c43b9807a483433442f985f20ee41de812d230a2d8220ec3bd15e50f663dd8b9a85f30e5c499893705f20f6406e8a4f0ca2134ca4b958f10710f661de83d916ee0ef48eb43d9aa9a20e4907837928ba049c1cb89bb0e9d0be6a6d893712660ef45bb839706f2151c17c83bd078204d41ec83b92a9a517442181270ff2154441c920f106e039c00f839723ee146c28e84050e02578c2b9874f0ab2155439e86490d621abc0c780c316de20ec4058837103650e421d841d1272155ca7992d1173124e6383841716e6523434889de926f0204a56493392660f640c682dc92671dac0c6801f0e22339c8534927a03e3dcc1988ffe924b0bec08b461b8e221dac30d801f0e352276098882b113a016444f49238a8244ea0bfc5bd0bce07cc30440d181a205fa48fc8990921246e8c9909d04d236d248ac8970a8505fe0bf95468ceb1f2c33a479f8b8210dc4564683803e035206ec0dd02b61e7c52e40dd81ba286448a8a5d0d06294c1e18a3a922b2ad406e933b1431037606e8a5292270dec58b425584aa25022a7c255238914f612a853c8013153c00442f784aa0bda488c9250011243e12a902a92174c3c0044909933e00220adc15b0011241612a8bcc82030954080489b9136002244cc8990011240612a91f491fb0954aaa48f584aa3c62404c809001123b612a8d0091cf09548f448e584aa57a246fc2552475237612a8bd691b325a4004415d84aa057246ac25524bd224e449800891a70954a8448d184aa457233ac6750011233e12a95ca9197095459748c984aa55f2463d4e300112316aca80089187551400448c184aa4d62422c255108922fe12a8f44917b095463148bb84aa301245cc25526ad06c612a81b0916f09548f148b5a2d20022459c25522f5094612a8250837f09540df467184aa19c243cc25510f1197e32f80088cfb0954899429385260022147c28f001106ce0d980088cd309548c8429185220022146c28d00110a2e145800885130a240044287850e0022140c28100110a16142800885070a0c0044249849200220dcc255037106ee12a81ba860b0954182430784aa0c1a32ec65d00110bee17d800885eb0bd400446638cc6) (ReplayFast.packedGroup 6 0x1ade0bb80cf0b8606743e2882f237a05dc0ce87c5105e169c01282310a2e033c2e185fd0cba1a7c14982910c0e18342f184370866172c17686b70d8604ec10c8d1c8d6f433c6918323043243ca2e5c57d0af61a7464042ed83b2075c54082ec8b934dec9c188748b4f08c406782910516145c0bb85a70b8610222d3c5c3109a213c8d587bf033a4e4c66c81e11b0e365c00085e728b11026012869f003e181c2f18707112507860ce93931b5505de0128231019e17f4149829103f2079c0bb854b0e5a3fda0bbc1df02b617240ef85fd183200249cc40cf84620094149829102b6033c0bb81e103be10242e48c1900123ecc68681f583ea33fa004c5170cc2197400f93e90b4e17e448a800927061b6422845c998b63eaa204c1df0812172419890ab18d63eaa2e4c1df21d631f47d541e1819e05dc01281e10b920cc42e591150db2449a2e5c0cf02ee07842e483311bea0a4484c828b20c2009434f80fd1836448c36091268b9307840678177004a0a2c14890c71b7641c481a85c90066028c66c87bd0fa6291c86286c121911026191833d218d078606781770462009414582910a2e07842e583231b7642e483890350812028c0ce86c30f7a515c86245cba10243646e49043033a028c38987bd21be1f4c3618a4721d1102685e8dbb21721c4c83842ed803e016c028823b238e4a8437a889283c3033c0bb8025003e056c0f08c5b05da017402d81d111261bd42a142ed804a1984176801f07ad0bb617680250cba522a176c15b18b608c400f821b2b023ee4117c0ad1055086e0ad819883c308bc10d81d903aa17e41ad81e0845f14e47d5421b80b601740f0c72d18fe150a0bbc02505260a4436982ed004a007c2f888930da6198432e829102ee077c0eb93e903b2225402e814903c21cbc61b41e1a7721bfa0bbc0250da60a4c0bb8fe312da086c7d54177804a1b4c36a82310a2e1cbc09dc17712d6430a067c231004a0a2c14986b702761afc369840903c2033c28b872f02ef05dc1918dc30e2642ea0bbd0dd0e263742067c12701023f8c49380cf02ee0dac0308165045e0aac57d8a1f0ada3ed20f0c409004a1b4c14981e103ea249c397900688130094369829305220bb60fb872f0e0504ee148813b20e20cc4191909921020a44396909a82771adc118802505160a4c148801f02b604ec62e8ffb1b123fa41988323006603f405190172006145c80885cb08ea1c4c05d81df10661e640b28801071e102444d887b086251a209dc6b70462009434f828b03c21b1407e87130eaa0a7c17687e30fbe1f043e9813a8eab40d419889628e2703f423a87fb03391b160f08231004a0a2c6dd8d9b066237d428b8de125ea1ef41b38df30d8237da35bc6b7004a0a4436a86d3212e405401286d30d7e1b54118828b0526078488f911d20be145c1b3910d0f7a4bd235bc0251eb21b647a54611803e1c3c44945b99d9a16d621985c124410b361668b148b2303e405b453b87860f445e343d78ed61c6a118c29304620f5c1fc44ab81ee03c4646449d81ea3d52206cd3501fe42121ebc72d152108c6149823083330b743f4877707620be4552409f82f206642a184ab291619bc2f988a0804b0a4c012809f07ae103404f80250526056c24e83590a76159c091876312a114ee04f8182893b549c89d88f6881b027c940802487af2a4419dc72d04610ca69ee8cd885c73e24747834720d508c656e94091ce507de7ce90a5066241e2067c17703ee0cc481d8dc31a12033c7ff41f7a0d637f480f80cf1a4905de8678331225904ee6399392820b051c082409f830200940ad809f02ee31040ad801f004a060404f817729fa0a2c8d293270b461c1c387851910c246e41c2821b0dfa04ea0bbd4fd003e14ec396857d0cde14648dc9326813f009414985a7294a027c39880d18e5e0d3a04fc5a7294a1c4ca48812d030200941458293052202040ad809f090e122428b840f0e6614ec3ac857d0ad21d74068815902ee14fc94f85fb06b6251c2da8bc9075e2f541d8894509962d9a0bbd1c7264208d42d04159a9aa2eda068c131025a007c06881172b1a02fe1c288f6813f52442388181004a0a2c1498291003e25d405f923d013e0564aa38109197d056638980d110564f0c029804f07ae4f042a1409f81d61c4c0878159013e20ac02a842d00ae150c9e085fa82b305647ce8db7213600b4682415982b2337468d89731a3d05660ac8d7f1f963f642e095d682b307dc5aa8de7005a443a068c0d1113902fe01289750e2604b40c0828b05260a4405f81591e06333c6b28ed91e2a3d6407c955682b32edc029804f1882150a05fc15b004a52444ba84710e2604b4093836b05160a4c148801f010210c421295a719e6114403084b7017e15fc44e8ad726e604cc0ef81591f3a1ee48494159901e056209dc6111e0502fe0728f031c2a359476c8f49014e172ca1a402585160a4c148801f02b602fc29d857d29fa127419d8127030204b4098812902ee4c9c8d2813b0e5644bc38385172afe2264012926d0ad212142338e07105651cc26040258e2215f43ae88f70b2249bc2dc92d92a8e29b4499845515ea0be4503899914f20de4012413b8a7615f4a7e8711003e146439b91b90e8a19bc2f685f1290204ea0bbc0eb093a53f40ad80bf0a761c442be828b05260a4400f81810262)) (q (ReplayFast.packedGroup 6 0xc8c7904161864e3b1a09dcc770662312a09cd2010f46039c40d87a6820b47643e88138819f30bc61c8323186902661598b3880e72ccc79940258afa18f43b240038006009400f866107ae086a004c38524e5000e001913b000f051ca93400588620262001c0250cc2197400f800500121dcc00186bf0da617c43378760800700243ac82930516000c003813b00120a4c0128003000e08c4330801f0d86154c28b8d4d1d9e16e47684009804a001400480730bea1afc36082930d3e000c00386c30cba1a7424a8231020a3f8c28b8fd91afe3f547e580fd086600d42e0816080130a44149828b004a000c0028007020a05dc11886610cba077c067895f033a4f9c0049186833b336c1018cd4819f077c00f8af927f2016c44a93e280e704140018231004a0a2c14980cf1ad216a47c285171efa00d40ce86d90da63dfc0398f80833b0a4c14580cf00063e22067c003052606747f08293000606746bd8231004a3ea40828fb7064e3f7c28b80070d3e0a2c36c86d31fa2033c7eb419d8342041400380030462009434f8293054a18cc0ce8d7f1ade35b436983271aee35f42f285171ae60fec2e0882d0c0e0c5c42687d3048906760038003004a1a7c1498743257105de34f857d0af6307c60c8c4522d6314c3a18c4d0db2315a082c15b18b604120b0c47509c1041600380050006009434f828b05260414396872f05da3eac0ef86110bea3e246bf8cdd1fc2028c07c91a0820b0094330801f07ae041209dcec31da235343408ed4820b00147d58105004a0014118815b16a62c7c0c08195080d04160038005000608c401286610cc61a7c14582930db21b4c36082ed1f56077c1c281d103ba178c2fc845723fe04147e68d771f021d0c7eb4105820a033c7bf8fd124963312082cd7d1af635cc6b68d690b7e1bc431983fb034620b2067c5b501fa3df49ca8fc8800f00140018231004a1a7c14582930522311c6b58f751f1606847ce86d90da61b047c98f951f32179431980cf020a3e6c2df86f105da3eac66981df087203ec4168607000e214c3c894a0820b0a4414980250462000c6b58f9d0db23e4c3698f950d823e6439680cf9ede145c7c8803500e711d40394005804a0014369813a800b0a4c0018ed1019e009400f889b0832000c11886610cc61a7c1458293052205840c0814703360d941c281051db21b64360872d000904162fe801f106600ec082948682c30094001829304361dac76c413b8526000c76c40cf8bfa033c0ad8291052608c409d81df0a9620cc0b2838e827704ec001828b05263dcc7c495731f5904ee012829305221cb43b5823315e1033e012801f113617f4330865d11521ccc43586d90d8217f40018231004a1984331869f05160a4c14880cf03be001609d80050c1a10c49014005905e1f940028f711f0a3f446bd829f16b500160028f6d1eca1d0c6b34005905e1f9442687d3235600141558d6916b63dfa09dcf9b1eea3d9c7cc85bf0bce0d9c31440cf84620a4c148815b071e05944198baf030246ba001c02505260a4400f815b019e17f4001813b033a0584419823502ee0e3c475886b175d05de0b081e10526033c2fe8291033a08d40bb8003004a0a2c00f81d311361ccc43582570d820d220e9c3870275058609d82af059a05841c381d482c30b3409d8231055e05840ce817700060094148801f00ae017447d820906ba074c9dc86ff11250826012801f27922c344378208859b04ec1c682af833a04ec00180cf004a1a7c15781d103be170c1c281dd0bc623bc303884f0f7e4e4c20441d18cc2197400f805d00b6074444989070abe2452157c19d0006033c2fe8231004a1984331801f11360abc02e85190e6647fc36c8456855f007c012866107ae06740bb8003019e1a7c1458291279a07642f188ef055e095c681833119ed095e012815b0102198c324839703f20b344d78af7143e1354a4285470ae106760bb813b046200ec0b28989027608c40b2803b02ee033c012869f051607840fc819d0662172c2d385e714d636fc6c8863304ae470421892c71a5d169e7fe8fe50b4e36022e5c0250d823ffc01280030d821adca23419d819e07841188003004a1984331869f0516067436085cb1bfa1ade06780250d3e29aa2e5c0030526249a0cec19d1fd6362c80e85a781461b14345419d83f2170c2d3819d272637946d091ff0862095a2d3c5e727f9078600180cf0b860a2c14881e10b960cc48168db52142169c7fa45cb8b863fbc83a8da52042169e0f3836703ef1ef49c941e18006009414982910d8207da0bbc17700060a4c1488f0482ef05dc00181e1288d102664f8331191d07860ad81e10d060662176c2191f5507863b5802482ef033c0fc80eb0006170c145803327261f0c3cd80b701463bc41988f008277000c06780250bfa007c44d87368007033c11880250d3e145c0bb80030db21b04396813b0b8606743e2882f0c1a181c21985e512d104ee78d83231e4d000e0bb82310a2e033c2e18291000607843e2882f0811000e2d381770462009428b80cf0b861a7c14586b70276178c2fa8607109a213c3e987bf272633646cb80031bc504ee01286b70b4e05dc1188517019e170c2fe865d05160a4c14886f50b960bb488986c30276416c6f3910d0432028c07e802d1a351bd682d8de701464e4c362d1db148d) (ReplayFast.packedGroup 6 0x46c42f5872b010206940ad93f70ef21d743d285a30b4f18fc7dc851c85a7174c47e866905a6003445d417f8b7a1abc01784371dee05fa2ccc84b288253647d38b4c8abb28545178a0e8aab2ddc5c183b3154514c639f86510cf1141e69f82751d0112fe25f833f064a41da25fce99064e3a4212ec93b08063fc412e91d1097d11262248dc1064a373a224c33f066636e2205c71f0bf614fc90f411d823a1244a9d8467299d0da640c836886270e3441041e98c6e1d2200dc0810af2061c2b3801b052a169c04081870036008ca7d85b32652102c189810f00b2015c02a9167163602042bc85812ade485422485430e2a1c94393823903d20f6c58c8a25161e2c4c580948500c50c4e00d80810046061c189944f02f6223c250440b8a0e249402688b4862755dc040944f04a616748cb9167062648543958f68862715e404081870ace006c14a90ff05121604ab7831286bb4b4447b431388b6112214ac295283e0a7200dc01b01024cf202ec05d00b63f04a51401b81020bcca27919722ce485400d82f306b9006e49880810e5a14647b48b51003509de13b8dac84830904ab789d913a60c4c1c0831513cd0fee34486e8862b0e7c2a3855b29c21c0441d851d2462245a189c9d313b20f1447589a2854b208c16242418482279c18983810a8e0fec09382a513a62a3c47f42a58482279c18983810a8e15b4152831526590a9620583fb024e0c4c1c0824113ce26d4152837b1f69102e96a83fb0262049c12089e706260e042a389eb006e538441d923111fe274c38a89d9079a51ac1cf89a30e0215fc0a3932d0a3216a495089b52366456c5c443fb8482279c18983810a8e147418ac70128d62762189c9eb006e2b843c04241960621f211fd591115d006e2ce801a837f00f498e41b9937206e44fa806714c1064e0c993f310f906e64dc8a2700da0e020d5ce1501e235920d0cfd91ee607cc66e419fa46a033639994b30e7500de1b289ea80172e442aa893b001600dc67695c7019a364c1338dc4819b09a413e903c806f002c066893b172200dc0cf82691fce082c0dc859b229652ec713419f9b06082c0dc89fb165500de00580cd005e0fec2de8b91033e179c0248d3d0342072c1a581ab1b2618c411f8671006e36e20d5c00b019a01240f98437005e24ec134868f0a4620144798793208201c40d580eb07d2232a066c93b172206fc134827d207e033481e41bf92762e446e38d93019a099c2e541a18f9a20bc3e487ff086e2ca432a817e801724ec5c890451b96099405190d72b8e033467690db00560fec2e0800b21de46b4105900503421f243ff840a834301242f381a1039620c41a58241037e42b401bc313062a1662005c26521ae033486d85c10e02157446981b916563ab41f5859b001600dc29887fd069646ac0e581d92009157621b81df041640142f3860b0a4710dc42788530ffe1e4459480b5297912e61328f0287fb34b469982591a550f4610e855c875708b4291406b875601aa1e5c3a5073e2ef21d5c9b31eae2c221c0c38124ba12e21c0c98b131a0f244c8437fa9aa16ca1b2c36507020dfc1e589c487030f1c1bfc36513a20f444e34365a4ba064c1b2925d02b61cfc2b6837f121e0e044d0899126625594324802087030d941c0837f24ba0eac2a383cd07fa1dd49728d8f134a026c4cc806d06f634421fec15b05fa26ac2d7865307fa350c4d48889126d0eae92e83cd13150d9604083ab13b90a8e1bd836481e7088418340cd8ef60a32023c2a30f6e03cc02380cd0fb11576110873886c3366c2ae8dd684ef422c13b8f9282c305841b0452ba09a5464845425f9f8614ac132825f1af514ee2a183572a4d0c061038300861714ec18545298eea16ba1f4c5b907d2178c294815a8bc716e41f485e28a4f44ec29f817908c64a7c3ae85268bcb38bc71686a71c55178e4f6815a828b4c9445381448b97435c1348dc48b730fa42dc85a713e6056a2dcc15b0b720fa4afd45bf8b6a192a2dcc3e902b6061c2dac17d049512ce25b824f09661d6a2d4d4d50125169e020818a8ae321e42b4455f8316061c01d85b28377176402081ba811b3efc046826504be35da0d7c1af0831157612c8dae8aa7094446491f30495152e4f688e504f102360468d9a8a7714ec13895ba8a773bbc1328d528a632cac0dc800f23a914a642282788a3f19fc59044e18a8e1814aa644298e1248d2209c55d256610a438c84130c261d5a012c74700490ee6130896e83bb07741dc44c584c25052052d3a9014912ae26e8bd882c713140b144a1ab421062004c61700110ede1db853a893b03d42554495805e1e7a23ac1dd11cd11beabc800284ab09541434439926a0a5a20cd3090529103621f851e88134f049c543d784ba4baa0f6c1ed28910d9626187b0853b14a414e435d81020caa1a4cb6d01922f0218bc0eb0a610b3698486db05350abe3318492854b278452b4293809a0252148c9430522349c07e8e04852303dcadc428b893a103212bc257140a09c49f54257940a3c2413b8ec482bb05741444245928a0dc406e42319d1e0c9481d42099b860c946a541e19aca3d7c13a8f1483bb088c3c6419b8302051c0cd80b125c23ee20e9c4a108dd0746128848e83474adc0f8419d8ba2542a0bbc177067a0c8c636417798aa0c9c624416182ee058476b8177867a))) (q (q (ReplayFast.packedGroup 6 0x129c288931f243a15a405684830b6e00ec22a406b80d62234056856880d702043bc87110ed24eb40018157095a3ee4035832f0e5a3aaa035c07d00ea06fc0d9803d198a0dbc2d0806b21520e548204087a27614fc04087790e2201f434180df0ed2021cabc8118810f12dc00f80750102149c0a2875b010e4d0208cc003096e064400f8081049e055c24780ad1119037e25b80810ef2158c3ae9579095e000c8db824e810f02249e5407d80fa23ac00f8599010e02043bc82f90ede037c08c413d95420ec455c411985f2007c0408ab9075e04bc55540dfa46a1c043838429025a1c4417c839701be2684517855b134e151493289a481bf15b417c801f072e55d4977837706da20e4907922f0ea21cf45538a750ed25044a6994cd0d22337a043c8eb0ed6236a03ec01f0b3201f404088eb158a021c09f8ba7078a2f0a043d235025a1cb40b4407d91d6517c2b6807d010e1daca9b8589107248d4043876b0e5a01f409e81190e2215f42b6801f072e483c3a8874f26661cf43288bbf13b205cc5e082d308c605f40bd886901be221c01341198ada0e5c55f8583107248d4907870126662ac2043c07d0ada0e5c01b87bb246a1c040438abf1592136ca14888a810f0e5c04393d11755021e39f83d30ae615145d0407d803e01d40408167031a23ac4d18aa9027e07bc1c387150f5601f4043809128ea09b43bc812d26c2499420983ad02322b04aa4835284db021c2be812d24ca0eb20c6c167031a23ac9ea8ac8831b059c3b5876f24ca23aca0d8ac115620e5c3a082a52a85059e0c6834b048249940b3876b027a137c1e794971072483c1cb8b7d0ca209ba0b3d2350e02059c1e98bee831b09b4174827b0ada220491b8589003e02043d5807d010e16cc0c68779027a1c1426389e30eba49b20c6c18d06131dac0cc42e984da15b400f8075072e09ec0f787150f561c0403e80872a6a1d4499985b30e7a0b4c3b58bc685a715b4040877913b22efc0b9926d178109ee9328ba284db11c413682412af620e4907827b0fe21dac9f78baa84f70e5c137d45f0e9d09b603a839703de1c040b3876b027a1944152874e82cf15b41cb80372af620e4907953526662f1a097c13f025a4d8492c885f282204bc1c1816700a64e2212ecd0d273233520f7c387230d002e0058402837b1a1c5c09423178505de5e283c717f5002e27a800b04ba0c9c13a891a82773c5c1ff8e6a825715447ae4121a3da01ca03ac73100ea07bc095826d04de05dc09080810e561c9413d867702760b4c17481bd0ef21b7c31285c9022d0ba616981210e621cac13d813b03de000c095826d052e19dc39280750b4a18542e48aae837b1e9409d8677003e19bc0de85a285a70484398872b04f604ec33b826d04de07bc0bb801f0102185c31387790f4a19bc0de858684f71cac0f7812b04da09bc00181770242007c040890d050e045c36f87790afa1e9413d86170b0e19bc2d3845e84f71cac2f140758e6201d409541b990e6221ca31412b8e561cc4090812b0f4a15f4137801f03721854315861f0b46147413681ef182e06f600182970c8a3ee20dcc12102c214740c0812b0ed604843d2857d04f607bc001801f050e01040de85870e8e18f422f84692ad227bc794412b84f609b40bb80810ef21894313812b0136280c1b281b9198104ae04081770ef2189c09082d3025606f40b042d382ee048433b9207121a1eac203427b8242058413d862b25da06f213dc1ef024205841438003003e09ec3d2851d008206f416985870e8e24b213dc12102ee17c40b0426d83de0484146872b04d909be2e785d3024209b6398816083df55e40bbc12102b60f9c1f4817703de1cac17441ef82ee0fa41f3815b0242580c47e83ea82431cac090815b07ce0fa40bb831b04aa094413681ef294a1bf47dc8309067a09ba0f7c27b03de0cfc2838e76863704840bb83e924f2056a0b6ca031e0e3cbc7798c1b1aa9048618d857d0e561c94398876b2af2164409085eb0eba12cc8b994a503023ee42cf85b90c5a181429f85ed14e21fdc0b68b748bdb1dac18645b98bd60a34040862b05e610243fb85b8896755e42c887310e560a343b641218b221cc418d8121096645cc2fc44b3a40a163cad84121aaf21c9418d857d0242150c2f68591051a000c3b587310e56183408f94a5030220fc2cf85690c0a18ac1798aff096647fc936848309822592259c0812a76248425989648c0b181428c460d851a1cc43b646058ba2472a2c8d57906361cc42be872b0b2204842f6860500060a5c3b6857d023e060441f8aee8c0b007c2e9866f097d04860909527107e4b422c8c7312af20c6c3ae86050b221cac3b6460b82d204fca934591800615f42c88fb88c0b0c6c3ae87310e4a15f439585f922e623a40208fb9233a183c28c8467259917e6395851c887723a421c431b8636066213dc34704f50c6e2fc843b0e561cc412a86050636181e18c85ad003a094a302c57f03361db22fcc0810dc21de221dc43b08721cac2f8c0810ef2189c2f1c7cb0a31172e8ba82528b8345c414b45b98eb625922c8c0b1087112fe3b492d10e2d117e00f80810c56161cab484690a111126015859087d70fac2248275097e3a4a224c44908bd05de1f386d30b5d04ee0bb813b18d1162e159858a85a717ac3638edb0e560dac16985d30d8e) (ReplayFast.packedGroup 6 0x49c40b582271d610216096838d02de001c0428475025a0e3495281051af102160038085121a4a440954085824a02141c6812d000e1be46bc412582b60e340969207000e08b41d592910e22101a042c003025a120400f80850b66001c189813b024a009c14b82490e12168a09dc12d071a182a095c13b11d604aa09dc38d000e1cd439d822708f904aeb01815b11ed02fe3888ce70f421cca03ac2510ae101461fe8e2504ca38ca01bd02704ca36b2014c3611f2e40a2010c3e902b6001c185800702b60fa40058257030e05f40ae400b80163cec78782711abd002e005827d04e5002e78482751aad001e014800707ce0fa40ad80750042580c75788f50cfa09340054021800e0f9c29480208053001c1f38529000e0f9c1f4815b0bfe580c01b82550052014203ec7070a39001eabc800680a304ac8f54037827600dc73983251e4100de193833f1cd1001e03e80bf006e01440a181b3000e007c47b871d233a055e2d981828287001c0cc407d800e01f40cc40ad8b7a068c59e407d82ae01440a185dd00fa00dc05680750afa1cb4390876b047205a428b816682d3001c37b948111ed059ea6a801f01023ee40b3808f02d220ac233846b0a1105a67dc801f045e04520b3c01f0102493c383882b08ce11ac236850f2abe168a0abc143000e06640b3803700a2083c10683750bba077c056807d003e055c0b687210ed61da412281cf0cdd055e2be85f5003e055a0b3c0511d5e02b400f80750d3e116c9e085f502af060440140bf817e00da0a1c037000e01d447b80d3870a461a067c57b0949014601b8051017f0e1400388f680a302fcabc8003006e02b4003801f00ea08cc11d805101a647b414b80cf0286057c8e380de828708ec1198051003e002406fc7070e1220ac12485a281a705848c39172817f034c01b80bf02ae0e14303889081a755e400180ad052d02fe19d83f8806f001c03e80bf0e0200dc4998af505f2281c1f98a74806f02fc01b80ad00ea3394abf40bfaaf200dc056807d00ea02fc0698003015a0a5c058876d0302058461c95ed2c1902fe00182870f9614843e5843b017e034c7958f2d1aaa3bcc7938ee1215d034e8c3836e817f57847894037aaf200dc04080bf0ef215f403e87270b421cb428e85191f5606043e58eeb1d820cc40c88ede806f020405f87790afa000c03e872d06d602b40038075038200dc168851d0a32049c0c087cb052e02c42b4875d25c2116c15880dd28ba2a8a01bc0bf01021de42be800300fa1c9c2d0872d015a01d47868f0f0bce16f42f18f1306963c1476283571dfa0d1c65e8e6729aa00da05fc007061102ce1cb82f929ba281a056c07500fa001c163957905060a3406f80bf05f60bcc04087790e5a168439381690a3a0604093857d06d6000c00f8191032a04cc0a4835b028602cc339875d1f7220ac040839708ce11ac05680d302ce155c57e86510a19059e0b3818d05f21572069c081072e12dc40f811105f20f8c03087f32462054c25d8a168167007c20587690cde158c2f08043004e4b54059810b01a613044a441958afa4c820c8c57d06ae047c0c841698a3a03742aa8181024e15f41b5812902d20d5c0c8d4a5107e150ca1e84bf095215a20b4c0810716151c1cb9321026649dc5e283c9158d02fe003830901be001c05f830c81bf55e414681572af2037c17a818101021de4388800700ea04a439b912f0e1205a400f87690cde23dc0e7840a82d31c4403a87370afa001c00f88030ece23da06fc0df00fa001c0b4837706f6063651c8a4b079228420b4caf505f20de450340dfaaf2037c146815787f21db408cc1230305037e06f830d2af20a34141800300ea0464085810d1aaa3cac7798ec91c12330415c81ff16723cb208cc0df061a03ac04087792af2001c03a815711ee0464196415780063cb46aa8f2f1e56216c79440dfaaf20a0c00180750d3e1b3c3728d551e5e3cac7968ef31e5218bc2de847701460aec9734037a8d20e7428c400781be01f492e872d0e4e001c3b5801f0a3a227409381310d0605e41b5857f003e0204abc803700060654ac08145026602b42b481bd02d2059c25b91b702ad05a65da928716d5059e2a3955c806f00dc1b287e681bf037c03a81470e2a0d8c8c387072c19055e26484d517a2303c1da8be881bf037c0b38157175602045fc807d02d205ce18a8bc682af01d403e80df02ce05a41cb81730a8e52dc0ab417382ce02045d383c7178505a64fe8a5e82cf037c03e807516d60e5c943873f02ce02044ed41678a8e055e2b9870112461cda064c0c90a3d04668f6918681bf1dac00340879bd637a43508dec800f001cac0406b9c1e384c3508e10800f007c06a913b0102007c03a80070ac655e4001806b010e14442898145243a010c2484087803e0204043932b01be0514207850e81bf010c6a340878006158c00f8081089a124428781450076351a035c0810ef2001c3ae913b0a7e1c4403e801f00ea01ac94793cb08a2351c28b92d50e6e19bc10c85fa80d702043bc80070eba44ec29f95790006050441f873d010e051c03e8075072e115c0358f4d1e963d3c78e86a101ba0e2c4a285470ae60ccc270406b8482000c8db806b1c0e0a3478f406b8e5a14648c68948800f021c89d8191028e14fc04087790e2215fc00f80750ed255e4003806b0afe)) (q (ReplayFast.packedGroup 6 0x3463cc8801106902b60038091004a1924131843920b63f2c72586310066561c3ca87d322da210488993cf2025024606880072b8e243401e80ad000602443e591b30b763c547af8f591e9218c4357918281a300940038f02812300940038f032b8e001c0488f14815b27cc0664091ab8e088c06881df121a001c12d8003027a02440ac80ad01de1abc001813e81df1a7c14f825b0006028c0038081224218c459e86b10faa1f4c88b80eb01de39642538511165a113408240ad853e096c00180a3000e0db417380ad22422cf43eb87d90efe1e6c0e28001016d02b63578f5e812304f414f825b0006028cae3822301a2077c4868007010202b489082a90bce39740a08247148e1654894811b08e202442398109094e142c2188609109a20bc8d587e5024105063eb87d30efe1f7c090c1c706da0baa08dc11b05d604843f1411b86da24ac0f840918006056c48695c7000e0204238918d2722023c04886ef223603741bc893e815b04f414f825b2b8e088c068820f03be243400380ad167a1f5c3ed87d30efe1e143ef82eb06da071c2c9811b271d04f610780071dd9046e318826908e211dc8c693910862445c80a81ed212d02b64868007041e046c849910f015a404a090c85103e1046e13486310b8a460a068c025000e421c824825b00060a5c878803d121a43b435780d123661f2c2cd90dd10aa0a7c9f4900681a343c42de86af0c62077c10790070bce07b41eb843108e24634a2240bf800e44c46a540b38446548a03ec33f210d0096012801f227615040a0849f113a0482012c0d102b60664012801f000e02fa012c13d0236009403e870105f2001c1cb808501662c140b085470ab615cc39f8abc82c30be450783b5143502ce042856d05f2001c1cb873d0ea2220444192370ff2553406e8583142638dc059413d804a0be4040813c823753a4012c11b00fa03440ad802502ce05840b6894482cf034410d402582ce01f4068800302b6007c0038081160a1c4499f80bf0ac6159c3a28ce70d22060c012851717c212442848f5282cf046c068815b000e02045d38167267e4eb41fb8afc82cf03440ad808102362e9c0b094af158905862bf81790336060a08dc161029a0d2c03e801f000e059c2be80bf160a1c4499f87090e0e159c0c193ad0d361a4400a953d2b02046a0b3c34b00fa03440ad816d02ed0586068815b010a292c1e18a3882b3059c89291210d4a426a09dc035106a45fc05b40d580660ca2057c0af0b9501f603e8181016203440ad80d5294a1bf462d856881ab03441438007069e01f40c080b101a20a1c00f80070e0e03543c3872f28261bcc2b440d58e0e1c2406880030506056c06a407d81a20a1c001828302b6001c28e807d0e1205646bc872f01ab035409d415981a2056c09191df18b61c32090c0d1050e04760038939225e2a42068cbbb01a20944abc83e5023a092c46480af02420bfc4808c590ad1048617e8b410a2e060a08ec8b701a20f94200816081a32eec47685fe819b001c0f04025810a056c00380cd004a305c0689173071e01ca068c025023a1cbc43880cd023a00943978c170862000c00380d11ebe359476c834f1e920d5423c95070f71047638a80cd004a305c003811c81a31c540668025182e001c068811d82421cd2068c025088a1c540ad80d118b614ea068c007019a009460b80d0819b18ac012409d810a001c0664025830210c4001815b003e001c09d870f25aa15f4388864f004a54bc2d18517084a115422882ed0bf61a2404e80eb021a3c547af8d6514023d2204ec08502b6001c620809d02761c440ac409d8102001c62081830136000c00f807f013a0eac39c87330432088c21c80b10ad21bdca09864304a6339c06f8517084a2d049aa8693114502760ad811c813700ec042815b0126026c027809d023b1c4409d40d5803e001c1fd409f82de027c003871119ce1c3c001801f087208d406a86890d22221206ac007267d027e0ad801f013e035447b409f844a06cc11181b502b6027c5ea8240813f05bc003801f11421c6c2be800302b6020447b8179004a1c4405f809f02d2050490e8517023a1154a9d87ce82df056c09d416b800e3cca09dc13b24ba066209dc007010a101c0b6816b02760bd41c789230e7105b600f840701aa0214040839702da05bc4ed81731492065c4eb4173872e4ab41da82e709be28fc858949682df05b45d593bf172505b600f840701aa0edc0b6816f078e2db20b7c0850102297c0b98bf882db02041cb89db06da0eec1d789df0ada55d20b5c94502ee0eec1d78bde8277316c00180070e1e05bc374816d0276339421c413b800e2d5c09d8179080d04ee00180070dd205bc00f870f0e12200c42485f5125205ac0c1851702750636001843882df000c00386e90dde1c3c00f8733033e147429c81810c7a21243a481b5082e15a42e081d282db504c320416b85ea000c00f8223110e53542d9863d0e92190421c41698be6200a0b3d5a3213e1a8435790a2808301044ea40f381e60a3a0a1c63b0bb504fe0038f5e8257079c77640858256001c0a1813f070e4a4491a8085003e1eac0dc9361089e2fca0a1d2352b3a04ae91a808519ca04aa09dc0071ebe3d647a48f15199e05fc776412b825a001c54841259bf61abc6fb4105a2221abc8874085800e0e3409680850e76) (ReplayFast.packedGroup 6 0x33748f685170b8e342424d8323098a34440ef872f1a3e3eac0954047801e001c66780072af20a3453795790062000c0408025000e3d8c7818517014604ec7a4403188de04fa001c00f004a001cabc8003012e0a3405680db00623484833909f2036027c14f81eb00921e643ca877f0fa6165c0e44031aaf2025c05680db0102011c61f828d000600940038225012200c4015809b205e12647fb809922f9026e012800701f2026c7f690192026028c752409b80060094003809b20b605fc831409b80560a7c05340318006003c012800719ea32dc6828ce909360a7c01895e4812308940d9809b0bba0a340078025000e024467a8cb71a0a33a468f8631053e00c42de86af2bca07b4238841a81230a3400380911e2902660038025205e000c3ca87d3013902461128025000e024480c809920c5024607c8025000e16f435780911fda028c04f87950fa60a9c9f6409180560894146800f115a10c4048918c81b702b4abc8097051a000c023800f004a001c6508da31bf636dc6c6863103d6036c11281251bee16f42f3817f03da0f5c8e18de681b755e404b828d000e36dc0078ca1015a36340018dfb0102011c04d87cb0e5e379c0bf8df6815b02040239579012e026c1068ce4814f028c9f695e50fb212643cd809e81370a34001800f004a001c8358d251bfa429489580a3013e1e543e987b7167a291c730901f274644b204bc081000e3d8c08c8a90808f55e4023406f84b64292023c007270a000c0b58081004a001c146809700de082406d80ef0136011c05383252076028c04f87950fa62cf45238fff1d66433a053c09b051a000c01280071d1e084405640478402000c06d8025000e029c1928e8f008e37fa053c025000e40ec71f80478c62011c17c93a680df02040b5809702320a34001800f004a001c75f906b1a4a42946fe912b02a2028c04f82010f321e543c787d300de2cf45238e61203e3acc8964097851a000c0078025000e025c8358d25214a37f4053912a812f001c04b92d72b39025e1468003004a001c104809701b603bc10186af013603e41ef82ef0fc21e5c04f82308137003c003809b196d03be0038e9b064a41e206dc00707dd025e00380971d710206abc8080817f001c05d8e9b04b602fa05dc025000e412419f833d064e3a3c7c488f52075020601280071e06003c0038081199d02b674d8ebd1d0e0266318809f231e4e32040c003000e02041468099015a359204cc099000e43c419f83271d7a43348b9811f12ee20fc92e87630331020604c8701010102b60518007015a4fb43ec879b013e3c52056c00705423c5204cc00f004a001cabc800301320a346678f031ebe359478a80a78146027c3ca87d305424fb204fc0a3089102766db909f01460acc9f64099aaf2000c380800f004a001c49c8ed91e060d3c7af91731aca0d5477695070131024604f84710696024405e409b801e001c68883251a11025e00390ed064a4322048d4cb0395011e0538046810b0bfc2d74073804a001c0d4400f801e012e0038d64806b009400387af0319003e0128007012202b401a804b00060a5c0398229001e310404d400f804a012c0018091052e01cc1148097015a001c04287231882047400785a880e702440038073012e1be404894a5000e4e1204bc0250096000c048829702b600d404b82290139025e0488081800e1b32025c007012200940a54035815a02440128007006a1ebc131822d0dae0c3c2d78304806b02b4048802502b6000c14b822d006a1b2c1864035804a000c0488297045a02b4025804d006a00fc2278096806b00940018091052e02ec371869f009601342c780ad000e00d48338f8920d23fb482d862f10b2078c82495c50e5e0b8a01ac007000611cc249815b004a007c04080ef006a2df44e582f9153e036c415851a806b000c00381050622028c3188034820b444c15b9012806b171401a885c81df446c88e910d202a0adc42a40bb804a000c0488297045a056c056830c809700940018091052e08b40ad80ad000e0c3434f86e30176209c08280ef20d2417c0258fec820b00940038e311c3a394c72f8e230146171c23b88571dd103be012800301220a5c0ad822d015a0c34371869f000e03bc0788f5281df028c003836501de3f5488e803315da45b2077c63108ee03bc7f085c729de1c2a077c2bd22da125c95386848177000c012800720ce44a472e911b057a45b424b80f10fb60d943f68684815b02ec0018007015a3d7a05dc0bb0122009400387af04c60c0c11686d7060d02ee05d8091000e03bc1308ed881df02ec0568091004a001c001829711b23f7489081072236170c72e80ef22524f3c80d81e70f6607da077cc4322d902ee0568091004a001c833814b000502b60488025000e192421c8263020e043417d80ad01763e24718905f0b8e1dc423b870b0f3a1e14adb9069279e3fb40f381e320c641242e8844f0bd6415a05dc091004a192421c8007021a02ec23b8f52817718c405180ad012200943248439000e098c17d810d020e03ac05d87950f3a1f4c3c280ef0066171c32d91e11ca646043568e5f1cb23d6c2f591b712061022077ce1d22da21047f093cf1ee502ee04880250c92001c13180eb017600cc76c40ad812200943248439021a041c003826301d611cc056803501a2561c05d80a31c61)))) (q (q (q (ReplayFast.packedGroup 6 0x2021e5c42303f10f1e0c08662878b12dc26782ee8787453c0fc40e583ee19d4463806f01c90eee2be89030cbe1dcc2a143b782f2039400d832c81e71dbc0404021804203ca1aec02106b9064e0108192869300841a443b580421fa216ec02105b90ec60108afc875f008420343ab804214ba1cec02126b90e5e010941a872b00846ac438f804246221c6c02111ed0e2601094b6870f00844b343838042235a182c02106090c36010830c86eb00845f7436f80422c421b6c02117d10d960108ac086c700845d1436180422faa1adc02113b10d5e01089a286ab00845bf435380422f021a8c02115850d3e0108ba4869700845f84347804229621a2c021160d0d06010894e867f00844a5433d80422e4a19dc021177d0cce0108a4a866300845e1432f80422532196c0210ef10cae0108b6c865300845be432780422e02192c02117050c8e01089c886370084562431580422b1a189c02115510c460108ab0861f008454d430b80422b22184c02114210c1e0108b84860700845e342ff80422f12137c18104dd0a36481818684f712e46b241ef8ef6029a0cac6d307d906063bd81230ef6027c0c086fd032a061a0c0c77b0302529404f41958ac20a32091c517030a048c0f7418184f606040cb8347032909ee13d8ed7068a398a13dc343068239ca12bc00b04f6095a129c2530db2331217dc45903f10be623182ef95ce07e2175c66d074e0baa0fcc06f05de2acc0fc83af05f507e60fc8b65172a0ec417d41f985f207e45e782f903f20bfc0378ad085ff0ecc17d42f985de485c55982ef242e0bec1d88a9c85df0bec1d994ff05f507e60fc8eff05f505c60b8864a83f32c0c01083cb004207e43ac82ee83f307e416382fb22be0be41e083b505f62acc17e88eb149907e60fc82fb07760ed45ca41f985f60e9417f838501021cb428c87cb03f10bfe0f882fa85fb1ca4aa642fb80de008455f8b7b00420f245de42f9979600845f182f907662b3217cc02117c60be41d78bac85f30be490b8c0885f300845f183bf170d0bde01093e485df1de404042ed86f2052a175c65900e503461d380d085d305e42bf92d1286e4ba2171c60309ba547a0fcc19702c207dc0b686d30d8200d40cf85c303f21a2c99791bc8037008400d42d380420c1a168c3a900e50b361d28080859700841c742bd8ace061a15dd15903310ac61588072857322cc45c82088563042435081a88007000c21a418980060622154c003220d06be00181ae80a3000c028400b8006002a153c0032679097e001825e854b000c1f04029800600a214ac00305290a860018b88853f000c9b8429d800614aa0e1c00303850a6e00188ae811b000c04642978006157a146c0030a95095e0018256850f000ca1542838006118213dc0032c0d09e600182cc84ef000c17b423f800608fa13ac003284109ce001944e84df000c461426d80061492135c0030ef909a600187f48047000c0114263800653ea130c00312210976001890a84ab000c48442538006313a128c0032019030600180c0849f000c6d4424d80065432125c00321fd091600191428483000ca3c423d8006382a119c00327e9019600180648463000c8a6422f80060caa10dc0030941086600183f08423000c1fa420d80065822104c0032be9080e00190d28403000c46241f780060a720f8c00307b507be001931683db000c40341eb800636120e9c0031bad073e0018dd28397000c72041c9800643ea0e3c0032095071600190888383000c79a41bf800643e20dec003201106e60018e42836b000c6ed41a9800644220d1c0031c8d067e0018f3c8337000c7e3419980060a6a0cbc0031d9506560018e6c8323000c63d418d800630ea0c3c003030d061600181848317000c87e4183800642320c0c0031e7d05fe001908a82ef000c8054173800637520b7c003192505b60018d5682d7000c7de4169800634520b3c0031c3d05860018f0882b7000c6614151800643520a5c0031e4905060018cfa827f000c722413d800634ca09dc00320a504ae001904c824b000c7144121800633ba08fc003195904760018d0a8237000c6ee41198006440a084c00322090416001900e81df000c68c40218042000c0ad83a91e8102d689b80b524f9036e13e911a81a3194c03940cd99e2417205fc467296102ee0018f36815b000c9bb40a78006106204fc00325f10276001830a8137000c4f640998006062a04bc39306a2162a048c5e70f821dfca68929a810b000c771408180063d0203ec033253500068b687d90f36028424b80f1016e000447c407380063cea037c0032675012e001823d05964094422908e808f000c9b6800304ee09ac1388d74806b000c79c4031800609e2012c56129a9003e2c2825c800f135c26a838a80070094001800f0006056c00383e50061001e001815b2c06001c01a8073000500d6001815b010a22e2003c04b0006056c0128007019a230401a806f20d500d6025800302b6001c05d80bf04b601f2018c0cd071222e2007c54d0069000e0038d6500060204003800f0a2e3d8a007c00701023d8c0038f49000e0094237804704c600c42e28479001e50d40518f02801f001c0018025008e47b4007802b006210dc0488f892076418c191872f2091024623c80d122f9003e0038003004a11bc02380310102003c67a8c1d1a4a) (ReplayFast.packedGroup 6 0x1e409742f789fe04ba179c4fd025d0bc6279812e8217042c097410d821a04ba041c083025d099e179812e80ef01dc09740d781ae04ba083c107025d039633180e4812f099c04b42eb8ac20dfa16eccaf05f509ee13d8080823b17bc08e41e788e20baa048c1e701210b363ac8388858710c428841f988ae07e215fc45103f10aee22981f8857310540fc42a589c607e214fc4ed03f10a7622581f8852311340fc4283881e07e213fc41103f109e627d81f884ef13bc0fc426b888e07e212dc44303f1023e04781f8811302240fc42038c3207e20ffc62303f107ce22781f880f301e40fc41ef884e07e2079c42503f103762a4840c807b4f0494c401b80260ef40f94013862a22ac009812f0036459c1c5831504b603cc06e839d0e3a238c1bc82fd058e4bb496a857706ae4c5456a91b3070a455c8ce82030053145c0ab401b803600a41c5401b802604bc18a919715aa0bac00d402983f200a418a8ad505d607e42a281ff29c2210c3fc876f01ba004c097825b007a19240f78a7f261a2a8a0f7c38505e607dc1bc918d040500a62a2831503fe1dbc06e8013025e00a401e864903ee0b1c17e40138026037412d842f0101004e0f781f911c6004c1ce41ef862a07bc1ce425b874a0c520f7c0692ade0e2caa684db06f207ba12cc26b025d09261bc8c0283ff0b3418a41e584f20a7a0e7c1cf1a3906860d081e503fe107a120c62b03f108ce0fc8503025d076602e81d8841b14040fc408b811604ba100c953057507d627b81f883e70ecc5bb41ef82ce20ea0f5c1eb1e21044e089812e83d7332c07c8d6083c30d643da4037853a00dc13882591b31074e65e8f1f01f6354a0e7d117086e44320e5d1211a4210dc888408781da021a0e3c3a3004106fe086821f060906f66ef8c971bd206e622c8322835353dc39b41a389d607e20b3d231087a4b7c0a9414186ba040209fc3db021d04f615289d50dd104ee49e8cce801f003c1808fb303ea336a09bc06f024b186c080411ba6ea0202080c101020b0ed416e4101a5fa04dc16e403d85e22aea014c105020200f427f84e9005206940c3810f268e15842d9805900aa09dca1983b6820b041413b82f28203020408081870ac20414179855304f504160c382b91011040601e810502361224080865f034a14649af87070b0d046e01e84ff09f6041492d8101034a01bc10c934726be27544df8587049202941c64105805201bc08282010212015c11c8385071904260d2934705350416014810e820300f427f81e111c219aa01ec03d01df098c2464071a3ce20aa01ec28d005200f41478116807b01144f94029834a00f40c38847236a06940c388471f8900860108845005100860b68021041900be07582f6805300c4010c181005203bc01086dd0dae000a010c1810052050401088cf0005008625b8029058e06b40778649004209fc3ee886302b6071c0f580490302073c01780eb021604f408481d307ce10dc0f980710f1646ac9dd86b8804300a40ad81c701de041401081810052000c080814102160f8a080c5d903f20bdc075810b09f6072c09f816727ae04042458125056e068a082c15b01de17640e3818101da04bc08281b90006046c0fc84fb020202140d482c3056a04ea0d4c0ed0f8e0a0a08dc181030504260108028820b2384077c15b038e06040f7802900e6000c0778183020a073c0de81bf05ee03ac08587c7057e072a082c2f701d6042c082868f100a1e4c084813f02ce07cca5e41098d1e20143c9959b03be0b4a082c13d03a607ac15f8d3c81df06040f7800300521b443728073038e056c07783e50392042408d81050352148c51e41ef80520a440dcc1b90051071e014858d046600a4105818105a622fc36e80028373088416941b781ea03ec09e416982d206e407a80ed02e5050617b8028824311540fc40298016211405381ef04824c0c12081f9108a06dc0148141038e10dc090424183de090427d85050cd906de0f786d5048219b40db88df09fa18dc1f0808083df2114053877b03de211405388c1031107be0f7884507d619b2090c16f04b604820e3c1cf04b6071a1f5c6d30cd507be001884503dd0906097800b0482234404e43e989f207e20e2c75d0659060e0ad8035086e07020a0c141038a060a1f3c1cf092a074a077c10901de07cc08243e5830209d21f1c13f086e072a148c6e1010109360fb85d506ad086e126822e840309341008099233e07dc8278023043618ec012c89703da00940c34287822a0a44097424d84020a1c04c803b05961c5412683e30b5215840c343e3804601e40f641bb8db20cb20d8c1b1043206ec0534201821e086c04c81b104010f8687a832c8437086c9a380a687b707dc8a080a6821f043c47d812e86bf0d7c1c641c5886e07121cdc0bb038210cc01a400388b2000c0fc43818a0a07e21adc01f0b650c8e21b81f880274bb4139801303d904be0978bd506450d5e0fb9493014d0bc61cd9532840b1bac0fc407f80fe07e20c9c28f092504be3dd8381025e1c54191806f074a0de40c6808102960e143968731006a494c28c815b0f96065c0ff8999136e55bc178412f80de064c2be83230e2a01bc00f812f07020a9caa6883b24620e9417e83790102052c1c2872d0e6216a428e803502b6049c102936b13310c8e1ad806f06ae0f2419143d7865a)) (q (ReplayFast.packedGroup 6 0xb943018089060a33fa044c24900520d7419e8715068a01d40d184f10026022418881350a9202d420284ab10221e2494240b5805209240a6807503460c341a280670a32146c1c5872f23da0dec08e4089a5d2051c0674075aade0c0c028833b00520d141a98075041a0dcc009407580a2457c1ac4051849200a41a2806700a2022c8af801305ca2c0c188813500ea07d4272813906a501d602891f901150146124854701125384421927b00520d1416c812f00ce02d403a8103096e060402881b103110146613855300a102d6124854701125384421927b00520d1416c812f00ce053418682a109b6546c67e801309ce0d22044c5810492151c014834500ce0534044830d09b6558c41d8843107a202c93d886701920cac0b182cf06a6231c0098305016a33f2064d563108649ec0618a632a36004c16380e4816b1a7c172860305c60b0ca9486ba81130cac0148345049201d45318013118e186c1a980c9060501d606183c3069100a6014832f00ea0e1438a82730132467441540298052004c1738205049101d61ae833d00ea55bc99c8b9e80eb00a4009824901160d74266833c805301d401480890c3609248af808b118e0494164830281130d745cb814f067501d601480d30c3601d419d8bd3077e2dc203ac0d3030202d431383850e2a05541f482bf197e0bec29f853703de0224a2185b300ea0ea40ee81e482ab034c0c08249016a270c04595631072483c0aa830303ce1e0c164c35301920caa0f3c9c3011615b432483a92451055605a80d3029f270c0aa4031844200c2069c24900260bc40459139107a219c41c920f09be0b7c05a83850ada500ca9086730bfa034c0098653074e1d3c3a987010e7a1cec968832c81a70bc41248013011644e441e886709be54842fe82df280619cc2b686531072483c2a380b5070a034c181814f075254c20a7c73d25a1034e3ac82cd065a4a743a640b5829e0d7419e82db05fa0922014c35d005202d419e847f01a6079a05ac715005211c4124815300c20b2405a808b22be16fc0ee866d005e10e2164c2db05910b5e1788155824a022a0a7c155011500a61248029029e004c173820585e20df20aad56f06ba2e7c5b083d516062a9a0a7c0d300520496092824881a7457c0454029849200a42fe86270482004c03484d10ca2034c045814f2ade0e242b782490a921ea43d6920f101a1d34a5f8440829f00a42fe82410c4e004c069808b2ade0c0c268824900d2053c40588650cf60caa0a7c2490a92110421f840525ba0552069c0290c4e004c2fe82410ca215bca1d82d7065500a601484d1049201a42a4833f0682077c102808b2af620dc41c883b2456483c405923101a61c0417486510c9a195c0b380130c360c0c1c495350642488c299814f258a14549cf40d386ba034c19e42e98ade11c43a6874f0e7a0ba41c44205aade0c0c581831107aa0caa014c35d067a0e1438a832f08e21cdc380856f040a01fc044839d0116270cab780130712135c328874d10ee0eac0d183cb00520afa1cec35d067a0e1438a8737040a0224030870108e209242a3957b107220ec9079231073a186c18183892a6a488c35a8133062215fc1d6854323da49ba1cec35d067a0e1438a87392af620ec9188839241e160439b820500c215bc380847100260cb4328874d0e9e1cf4174c2490a8e0d7419e9223026a0ba41884205840a0e7404542058ade0d7419e8715070a1cdc3808471138655bc009838909ae19443a68877040a0eaa1cec35d067a1c541c28737065e0e748f6937903d90e761ae833d0e2a0e1439b957b1072483c40b84d50e020cbc28d840505722a2400982f5047207340ab435d86ba0e740378310873b0d741e7832a85930b24195438b8f9624bc28d437d85fa022a1bbc3a500e5049609282fc8037118c00d43338dc20c1211fc01f047d0b5603d823e84c30c1410d42598dca0c12124c1c30492004c30d825900de283a12cc33307822952124c33306ba28fc12492bf14a9092619983a50e3a55bc045856d049255d41b583771446467445881ec8493096403794db141d0496037812506fa0404045835d05aa2d8451b8a9904c201842b6824886fb09641738125824a004a198c819293109861ef83dd058e1c540a9801f2a9a517441c8127241e147438087090e9e19240fb82612366055c1c2919c85e301bc080d56f02010bb617891f884ab0954af842e18cc6004a150c56d139d096600f825882a70ea4010408b86620e740458b0b070a0cc41c582ed14a1022e19882a102f2022c198838b14a20df4033815301160cc41c58a5106fa0b8457442a1a95a2ae20a9c7f324621b9c0a9422f87960afa045c08b06620e7438a83311616256411783a5010206343968731054e14640c387cb05d63eac150438b87160f621cec35d1735022e0458b9b07170d74198408b870a022c528833105db0e94176408b870a022c5934381846647e21bfc2f323f10d7603788f0864b0f2c0fc42ffa9aa024a009c06f0025006e1e584b08027006c009832507920bfa075c0eb28090d660758982864703aca6b42c381d60b0a049c0eb01250c56075850e81c303ac07040e381d6038a186c0eb12b50c16075830c825f03ac1824117822e04ba088c111025d045608a812e84f309e4097427784ee04ba180c381025d023e047812e80f3) (ReplayFast.packedGroup 6 0x17607982030241012601d80ea80671a7c182402d8026137426b8033005a012407b80f100da1a8c353805d1be202ec6d8405d80ba0c146a9405d83be022c6d781f303fe089c6d580a700ba35aa045c1df005e0854142822d1b12366c2f493ae80db03c407b81b51b660c1410f82291af60cd46e64049896e004c019802d09ae012469d80fd1c7a0c14017821f03be08b470d8e570d5a170c72d84c5050a1792024c013006600b435586a30d4e012472e8e551c7608b4199404980261a9c35584b709ba00cc01684d700920c14143404983be012471c81f3044e07fc71a80a71c2e01760a187b88093077c009802f042a087c142822d0bca386469b805d1c4100ce00984b7036e03ec07a828b2a9e0c1401786a30d4e34e469b828f045634a419a8d30805b004c01980490d461a9c01680f1093a326c64c8305005e0a3c1158c89066a3242016c0130d4e1a8c65184d7195632146598cb1060a00bc142828f042e077c0168ca5194e017615b83b8809332740788cb4806705bc078811e805b322c0788ca880570bec26e808b019900a607981f8803b1a7c017401589ba073a005c033005600a4016813f00ba00540f5801d00163c3c76e869f14ca1b7c78682c11c91002e014821b001606cc34f80f91abe353c4ab82ab027a1b7c7248d5c80670074019802a803b00540f5805d027e00b40098a6500da238400e80f9009205b2036c02d002a07ac009806d186604fc22d8a65021e1c948f38108809300540f5805d027e086c016801d01f20124112872b14060ce46b1406d81f21a946af401d813a00a400e40338db2299200eceef1dba24646a9401580ba04fc10d802b021e008c03685d90d86153c0d98289002a002400e818d072630c200ec4a7014202a400e803281531b0c18f80270dfa02a424293868143005c02c805506320784a554091912e479a036c10f275a086202ec10f00ae042409f404d8912106a024c0f90d523572016c10f043600b465e815b190e09c412e402d8092333c6648219197a00ac087802d0d921b7c0f586a5002500b66648219197a056c6438271036600ac25b8cc7005a08e435780130e5a094a024ccbd02b6321c1388289011632ea019d32501c100b608780ab0046015c071814528e100ae04b806d00ba03fc08b4001812e000478a802b01fa3592015c0011882026415e82630046045c08a803b009a16cc2b44001816a04dc0008ccf00663594088802b272e3c0c13d80a304ce0a3c05b8ed90f321e54016878f1eb217342c78eed2a0e0d9c02494a11ec201462f587ee8067025c05a813700263d7c3568f590002333c0408d65013209f423b8267017a1e64400868d1e92010c28b85d11ec646cc1a18ed8800302d409b80131882020404b81071aca026470a80a1000205d47af86ad04fa11dc7ac82670bd606747a485c5017201443f740019aca041c70a80a119a23b6408d8033050a02dc78187990f2a00047b08343279e3d8c77682b501221ecc7ac81e30e5e3cca05dc22d060902d604b806f1aca06ac13980fb199e0134a384051810217342e78050812f3d4c0208ecf01760d0c19a8f510e5a3ca2047d1f90659022e1c98008811307bca6a81f88083022477c80bb008209946ad40418116010410f828f1e9a02ec04c950101690106045828f1e9a022477c80bb198a010479480d31e96023c10387cb04163b94024809681a7022c110935e8083034c04780410131034e045821d0f95023e7a58cc503723d0a045c08b043602ec1118f2906720cdc1908f511cde47b478e40898176033c0448ecf1ea6023c1a1872d1ea1023e06780891d9e023c05d40898d3e034c14082891e16022c7a6821b044e0222069c26d11c23d32067c1370025032628b8098816b1d2c7a8408f866a3ca2045cf1f022d0226358925081070e7c004406d990e32f4a3f811680bb074c08b4005a9aa0012028cf5f0e963d8a014c1df043500561088008801b0f2c13b82ba801301bc0048101011500260c38561005200540a9800903be086c00f81ed00ba014408594f7096e04dc0098273054e098c04c82490b0201d440c92d30a8649a441d81ef085a202c918806d0c06003406e4051830e1584014801504e6026400f811100e21c5403a4015803e01bc443818705d61c4438a83ae801300a402880090106007c03b829a801b1c1c28b891e801309cc0288153001206cc00f8075001a00a41338219070a1c5400a8331003e01d402883850e2a009c9bc948929490056014805102a6099c0068219001206cc03a83850e2a007c0c28157015e4de2006c64900a20bc404582490112152403782d7062204d4a708837107a559407388670ab20e240c7861b00260cac26c82ac801300a4028815304ce029c0fb948f0052054c0288267014e02ac089800d002a07dc31d801f00ea055c1c2800901be08ec28c862704a90226014808f02a6099c1208075070a08e40e6801f03d901d6037838c80a301bc53a841d068900a6178808b024a0224028833b049201d4045854728c220ec91884d50ad600a41a2806706ba0cf438a9135249a0dec0998135024e059c188851b0afe096c2a1408980a20cec124807501161354014834500ce3314028833b00ea022c26a824906ba0cf438a8029029a30f4a6a8887012501d68fc824900520d14033814d00ea13c40d18013061a))) (q (q (ReplayFast.packedGroup 6 0x16cc03b806c80630014007810d006209e4041818280a300d40b086a9033d00c6018805100aa174c0d28005001e086c0c393470412089c2b085b30cbe01b202ac005001e0a3c104405180de0014018800f05ee09e402a8267057a08242e680510281015601881870ac2159c14a4031800a0bdc179803100aa029c1f6832d0afa16d446a81f680ab22f40a9403180aa001417b803105a5015600282f704f2173448281430fde088404d40478432074400d403f802e064a01bc04711c200da00dc08b092500161468087003600240028267045a0e840104005810e001409b82d3026e0264131805f0919006e131801b000a04dc246809902a6017a00dc005010e04dc0098cd1030e0264131817d091a523c046805e800b04dc002818704c6240c24686350bae09fc01f8111003601e42d58296807f04dc9e0807506b500160438137007e118c95e848d0c6a175c46e8267030e001404c403f810e04dc2d580cb14e20dfc01f85eb12aa3b9c2d1403f81de024409b85ab01961a643af803f278201bc0c3811102fa240c074805900aa18d448a403f807e02561758186812303bc09b80cb0b5602440c38099052e240c03b86350009024607781370196004c23880810122347488b8def0c02180c04a854f01b5025600b80bd27363f52048c0ef010e04dc00984c309b20d2c0e3805b04ce005c34b8b1d0bea0682035c6d300d65582043c0230436045c05c829680d70604045405f801e123c2eb806f00be016c00b82bd04e6061c2b0829504ce001417c806b022203a403ac019012101ae15e848f283e010c03c860f010d00162b080430a2e48d400f85b30122044444b800480bf003c8fc405b8cbe283202bd4d501d501163768044801f025400782730af2096c02b80d90086007c44689230a85015e035805f012a003c11981a3041a07d414e801700ae004c02d8075018a031c1aa406b84e6005ca47806b014d02860a48fc080eb0c3c1b288a506a101ae04a800f041a068c119825b05220c1458193c50155017e04a800f0466068c148800916064f141cc823c80b74f14035405784960662007c1c300ae017c02d8017001e0c140fb400f80ae016c007801f012a0ae412d829f00ea0b2c38a80a101760784057c27306d102862bf8a7b278a309203ac0170462005c0914057802e0254148825b053a016c02f828303ee066417a831500ea08dc02b81870af615942b38641096901d61c280748117005c0fb405f812a017c0458179053e15ec24485d7234d022e050808b012a017c14f857b00b60a74148801700ae09cc0579471060a479c39382368143025402f829f0912175c12d80a08157007c06981ec8117025402f829f0912175c12d808b0143199c31a95a4811702ac04a805f053e016c1828285052202042bd829d04b6005c02b823700de061c0be817b28e202848f386fb0115015e02b81a703d902ae04a805f053e12242eb801706ad017e04a829100b6122418a86dd0db20a7400b9349035e02ac0718057015d003e02d8095053a0a4400b81df0192016c04a829d04b60a4400b805f002e0254148829d182a003c0ef825b0175032641982590341017e0ef83050dca07ec53980ba80b7025413b827906020a7412d8291002e01bc04c851700be016c13380a72742043a02dc0c9230e07540eb805b0bee061c2b092688193061c2b080bba89a528a02fc017012a0a4414e80af02160264021806f04b604a4139801f004e017c0a4838c815f08d410d404d8bae013204fc009073e020204ac0950bae1224153841a812b032400b8199030e02bc04f40458d66004a01ec08903d9005e01e801700824c2c2ef80451aa218dc9c3947b2c1a021e00483e126c9011600b865d051e01042ef804508361f2c0d281ed030e01fc2b0806d8122043a01ec0410bbe011420d83811606005c14787cb034a07b48fc807f03464f1408740178bbe0114020841b007a0e043e5803d04ce086405d81a5008a177c02080170836021c04a80d703de015402b92cd043201bc0fc830100da061c1c680af12c1021e3e580bb007a099c087406d80260cb4043403d8176069402285df0082005c20d87cb019a344c14082210416037406f803d1a820f2c01389c129ee227c1c6403d8026069418a800703f200a466281ef0b6600f403640df81be038603793c481bf005c2bd83cb114e07e421084a303da0af4323809081bb010402285df034a1f2c20d80bb019a088400b827301b9005e00b812902ad0376581802703de07e40d193c501a727041c640cd801602ee02085df008a106c3e581a5016701fc0f6404180820262043c69902b1010608485df008a1f2c28b806f057a0104244808704ce08641258140810f061c2b082bd00de0694043800b05020874110820b035210848f39569112d021e03781a5010d01060848187050602cc00987cb12060a3c05c84dd008102e603b81168167026402287cb05ea042400b80b30cc6086414981871206002c17b40b38f960bd402285df034a061c087806f010f0bac10780b312ee0d7a036c08700d902de01d82ea816b066c0e482a90f7102860508008815b33140b48393242502a60d2853d0331023612f808d0d4e02b200ac01505f502861c983912075001e009800709960a6204ec01f0e2201c2015c02b0005022e0f0831c80db394472686a11c9d) (ReplayFast.packedGroup 6 0x31043968723008a03a428b872f023602bc396872f008a1c8c074811b005e17542ce8517242a039400080151ec2043409d800c802b02340738014805f1cb4391804501d2145c3978085014a035c0198fab0126068404180b4801b003409080f3005d02d613a80b481af1cb402285170e5e02ba042c72d0e5e0214035808301c1024e0868000811b00eca6a81650125021639685a50b5a1c8c02285170e5e021404680af84ce08a400a921501cd023600f936102620b2cb0680ae810b084c0ec40458e461cbc3968085015217540528045001e035c038c5d5003e146c098808d02fa0bac038810e81af035c63340858e5a1cbc7af8f15010a3d62073c0d301cd03a61e8950080ab025c086802300a901b62eb806d014a0bba073c0c9001e0f2c09040cf87960322023c047019d039630e80ce80a301440674005800a106a069c00501a6033a066c0cf000a0332065c0cf000a032a064c0cf000a032200ac015019d023e04780ce806700cc06740c5819e001406240e3878a033a05ec0cf000a02f205dc0bb019d038615880ce8097012c06740df8a62033a06ec2a3019d036e16280ce81af25c406740ab819e001405540a9800a02a406740d18d7a033a063cab7019d03060028397019d026e002809b019d024606780050121018e03180ce817f21b40674065819e001403240b9a8a6033a05bc1db019d023606780050119021e0028087019d02ce93080ce816314d40674077819e001403b4075819e001403a406d80da033a02fc00500be033a056d161019d029ea1880ce814b033c00293b2813b4774067408b85ce033a042c6af019d01ee32880ce80d700148e680ce80bb00141ba405b800a0dba02cc00506d9014e0028364809f00141b14041800a0d8201fc4bd019d00e626780ce806f134c067403589ae033a018c4df019d00be01880ce805b00141a3402b800a2852010c021019d00a60028328804b001406780a901a1001e00280cf09be135c26e800717160f2c1b0871d0afa0ef456981470a85007601780ce80370f240044019801e1462009c005123900461e68008800b00740598011000a004c01284dd005a0be402c4013800a4e9401a8013008200843af801b00664f3c1148011000a00dc04c803b00de098c139848d014a015c0af826b0031006e00e8011003619940118035008200840098297030e013c02983ba8027004c0148098802700740098011000a005c06e802a8053004c0088039064a00a40354039800a137400e8011082e007c01f87070a2e0a3424680390cbe22642338463278a0c5c44b85f3113d00fe00284dd003e105c01a93a5003a004c008800500b6225c39980d7017e0024038869b015900e60098011000a0b740de80ed198900d600891f8803b004c008818107520e6c12b8005003a0ea409780110302004c001821f042a004c2388197006a021401c81c0806f01ec11f40258022025a009c0130e620102009c013006e00140198013006e090401f8025000900de01b80418022000201bc0370082004400283a9049d00de0098037008f15e42be8020806f011c00985cd008202740088005011605e402e82f909ba00da020c0110162029c02080ee816302c4004800500220e7c06040b1802202c424680470512004c00281f3004b137406d4013804a004c0128047004a004406380b705c232fc0ae866a808f004402340258022009401f81990162123a059c011017202ca01fc011000a0884097803e816f02dc17040dd8022005c144849281b7004406d811902a21cac13440db8022036c8728fb106861cac87140db80220cd4134872b1fa903660f7812080d71a7c10040378d3e00da009c06b0025035e34f81c481a71a7c19140cd8d3e4f82065c69f06b1032634f8314800f1a7c003402d8d3e00b2047c69f011d031e1e38012818b1a7c12640bd8d3e0d5a05dc69f07ad02e61378012816f065400940b3855e004a055c69f264d02a634f866c813b1a7c2a7409b8d3e0e52048c69f071d019634f8064811b1a7c8d3408b8d3e2352043c69f2be101de34f949080eb1a7c98a406d8d3e121a02fc69f28f500c634f8696805f1a7c34a40258dae004a010c69f065900662be9432802300840078005005e07d458d803100220064012865f08ca124200cc021001e19941044011803200440754025804a00c202ed3c5000900c60178b0309ca00149e28030805f00840078005005e007c02e8209051e086c059800a80bb008403681990cbe199404c801f030e017401d889705d50176002802f054a017403793c5197238040768d4c80bb0084007820904e6523c0d680a7000a0024010800f0412197c33282bd030e026400f802f054a0fa4238830503be1ee402f889707c2080405b805c80db0084007820904e6523a02fc1c90726416a02cc0e1000900be002802f00be007c02c82d504c1017e00280590042003c01782c308c6124432f86650af6026401d80eb003210ac027891480b3027c01082730132003c002802f0586118c248857b037602740028031810608f2017c021001e198c1044021800a095c01786dd0dca27340028257005e06041f486e30dca1b740df8021039609f46fb8ca1086e379a002c00505ee061c01885b50152054c0868055852e01dc10d4031800a003c104865f0cca061c2b082bd00620a5410d8023268e)) (q (ReplayFast.packedGroup 5 0x2c009801700f600242bc839f00e6017c0f494fd015602940bc8140802f004c004857d2ade1c44011832700f600a40158017004e1462015c21b0e22001c0628621017900a61d4804a804f004c03d801700e20162011c013001201ec3a080db1072483c1cf9542803f004c03d80370ad620e441e920f10ce1d34068954280371c4403a401181a6033a000c01b00de0004008830880371d6458d800b80120e7c05d400180de0002002c86701590006002801b0002002c01483508017004c1c080b3058e09cc01180990c96002c10d817b007601fc013400180360014009800106a202dc18d40018eb2008400084b7019200a402a801e80530f541aa401f80261cfc2b7807b08ba037c06385fd102a21dc23d874d080a1c04b05812080031d6401080008037004c00280390036033404b401b800a004c8fc85790a9201ec2b7873f0036026409a801f070e01341e981ed069e05248f69320803f004c2ba845d013a02c440e852d02e2204a00dc013017e0d42002c14d0eb215ec00880c10e7e007c00d82ed23f2485400282a700ae1c8402640058eb21cfc00f801b05da01a41c1857b000a33040f6837108560284189401f802615bc060831b006e151c9a78839241e1d3438080210002006405480911ebd006e0d191f88027004c00d83a506f2001c0a5401b813204b4009806f00560ecc004401380de014c00d8028801b1cdc39d87110041001e04f8005004a003428c800f011e00141d2800d004a146400b800f00ca48d400382cb002608a4122401384ce0192003d56f001a027c393851d0a32010c0028025001e0e94023801f070a001c04a81ed23ce0442003c08b000e00cc0bf4005802601140168041006a003404f87310e4e026c0178047003e0012016c00d013e1cc43938013008e007c0188049005a01ec01780058a321474098800f000a00f2016d235005901260188727008e00340a692d30a8e20ec918805b0a3214740988127009223fc1c2804e80b700c42a3807b00b5004e009809f0e4e1cc4023801f001a14640f680790112054c0074013808a004a02cc08300e5004e037800d00b201ec01c8519009a0014098851c800b004c00285df0109016e6a1800880b300341b5804100a615b494b8545246a147441d9311005901160068b1b2ade011403782ed23f20e0402c807b009b146428e8131001e0134168405980ba00b402980590e7e04d4031804f070a037402d4049805a016c17f806702a6003c6624045801a027c023872723f2146458d8045001e068c0a994d500920262042c07322320d0c7e740458196003c1488152805f02a4168401580f20362006c0990e5a) (q (ReplayFast.packedGroup 4 0x2408c817f02a21cac14782688013004c01b803f01c62e32002c013000201ec04180730006021c31c863b0b9a0294006800b00de001401b803f01c60022002c19102fe0d3412840038002004c006800b00f6020c0398077004a0014007817f050a0044001957102560acc0bb40118026020c005800f00f601cc08c80210bae006a007c01300020014005807b010601cc0378039006e00fc007806d0011003e0098001007200fc01b8005001601bc1178009877a2b62002c013001601ec0418073000a00e401b803f00122e32002c0010026001c006800b00f6020c039802502a205fc0c58285051e04ac0b9816b014607f403e85c30f7a03543e98243048e029c319800510fd003600082c7000e07c2005c001002601ec0418073001601ac31c80a5001e004406484b50186022c25b8025002a039c0308007001a1c040818b370171005600780d3048200cc10d400f801e020c040872b0002009400c400f8002004c03d808300e6002c0528025001e00540c1810d00a10056000801300f6020c039800b00d600942d8800f002a07b2005c01300f6020c03985d50b9a001c006400980da08ba000c009000201bc005956f0045002e009806f00160b1c004801f020a1c443a08007002d008e18383c90615007e03783b0802f007c06d400b802e) (ReplayFast.packedGroup 1 0x4009807b06ee01dc00180050c6a55bc00e4005a9fa01ac31b806f0281000e0008013004a01ec04180730016003400185cd010e029431c8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28806 : (runProg 6 (evenMask 217) (s28806,get4 s28806 0) p28806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u95 := (R u31 Z1572 31)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u106 Z2271 106) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7522,(R u1 Z3 1)⟩,⟨Z1006,Z4885,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5792,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2640,(R (R Z7053 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z178,Z3878,Z7647,Z178⟩,⟨Z1122,Z5207,Z1122,Z1122⟩,⟨Z1969,(R Z6708 u64 64),Z1969,Z1969⟩,⟨Z2809,Z7198,Z2809,Z2809⟩⟩,⟨⟨(R Z377 u16 16),(R Z4326 u93 93),Z7785,(R Z377 u16 16)⟩,⟨Z1246,Z5353,Z1246,Z1246⟩,⟨Z2092,Z6826,Z2092,Z2092⟩,⟨Z2946,(R (R Z7330 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z703 78),Z4648,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u124 Z1446 124),(R Z5546 u87 87),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2435,(R Z6948 u70 70),Z2435,Z2435⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7567,(R u65 Z30 65)⟩,⟨Z1028,Z4940,Z1028,Z1028⟩,⟨(R u43 Z1792 43),(R Z6064 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2669 124),Z7090,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4048,Z7685,(R u1 Z195 1)⟩,⟨(R u31 Z1150 31),(R Z5230 u87 87),(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨Z2025,(R (R Z6730 u64 64) u70 70),Z2025,Z2025⟩,⟨Z2841,Z7242,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4380 u87 87) u93 93),(R Z7845 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),Z5411,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R Z6880 u64 64),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u124 Z3079 124),(R (R Z7351 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4773 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1528 62),Z5663,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2509 113),(R Z6969 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,Z7435,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7591,(R u65 Z69 65)⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨Z1863,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7138,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4118,Z7721,(R Z273 u14 14)⟩,⟨(R u31 Z1166 31),Z5269,(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨Z2054,(R (R Z6769 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2868,(R (R Z7293 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z551 107),Z4496,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1324 26),(R Z5454 u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2240 107),(R Z6905 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z936,Z4804,Z936,Z936⟩,⟨(R u31 Z1582 31),(R Z5710 u93 93),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u49 Z2525 49),(R Z6990 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7457,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7625,Z141⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨Z1913,Z6456,Z1913,Z1913⟩,⟨Z2773,(R Z7172 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z348,Z4236,Z7756,Z348⟩,⟨Z1218,Z5306,Z1218,Z1218⟩,⟨Z2072,Z6794,Z2072,Z2072⟩,⟨Z2884,(R (R Z7310 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z594,(R Z4552 u93 93),Z594,Z594⟩,⟨(R Z1408 u95 95),(R (R Z5521 u87 87) u93 93),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2321 109),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z990,Z4859,Z990,Z990⟩,⟨Z1636,Z5754,Z1636,Z1636⟩,⟨Z2574,(R Z7017 u70 70),Z2574,Z2574⟩,⟨Z3546,(R Z7487 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,Z7532,(R u1 Z18 1)⟩,⟨Z1010,Z4922,Z1010,Z1010⟩,⟨Z1754,Z5810,Z1754,Z1754⟩,⟨Z2651,(R (R Z7058 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z183,Z3884,Z7653,Z183⟩,⟨Z1128,Z5212,Z1128,Z1128⟩,⟨Z1981,(R Z6716 u70 70),Z1981,Z1981⟩,⟨Z2815,Z7216,Z2815,Z2815⟩⟩,⟨⟨Z386,Z4332,(R Z7795 u64 64),Z386⟩,⟨(R Z1250 u87 87),(R Z5364 u93 93),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2096,(R Z6838 u64 64),Z2096,Z2096⟩,⟨(R u124 (R u106 Z2986 106) 124),(R (R Z7334 u16 16) u80 80),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4708,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u124 Z1457 124),(R Z5559 u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6954 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,(R Z7422 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7573,Z35⟩,⟨Z1032,(R Z4952 u87 87),Z1032,Z1032⟩,⟨(R u107 Z1827 107),Z6212,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2673,Z7098,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z231 65),Z4062,Z7691,(R u65 Z231 65)⟩,⟨Z1154,Z5248,Z1154,Z1154⟩,⟨Z2034,Z6735,Z2034,Z2034⟩,⟨Z2847,Z7248,Z2847,Z2847⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4392 u87 87),(R Z7850 u64 64),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u26 Z1312 26),(R Z5422 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2214 43),(R Z6886 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3087 124),(R (R Z7356 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4777,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5668,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2513 113),(R Z6973 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,Z7441,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7596 u64 64),(R u1 Z91 1)⟩,⟨Z1078,Z5001,Z1078,Z1078⟩,⟨Z1870,Z6308,Z1870,Z1870⟩,⟨Z2734,Z7152,Z2734,Z2734⟩⟩,⟨⟨Z310,Z4196,(R Z7726 u64 64),Z310⟩,⟨Z1204,Z5276,Z1204,Z1204⟩,⟨Z2058,(R (R Z6775 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2872,(R (R Z7297 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),Z4512,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1330 26),(R Z5463 u93 93),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2251 43),(R Z6915 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z959,(R Z4816 u87 87),Z959,Z959⟩,⟨(R u31 Z1586 31),(R Z5718 u93 93),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u49 Z2531 49),(R Z6996 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7471,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7631 u64 64),Z159⟩,⟨Z1105,Z5038,Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z6496,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2782 u126 126),(R (R Z7177 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4254,Z7760,(R Z352 u87 87)⟩,⟨Z1222,(R Z5316 u93 93),Z1222,Z1222⟩,⟨Z2079,(R Z6805 u64 64),Z2079,Z2079⟩,⟨Z2888,(R (R Z7317 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4564,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1412 u95 95),(R Z5528 u87 87),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z6933 u70 70),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨(R Z3263 u95 95),Z7401,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z994,Z4864,Z994,Z994⟩,⟨Z1666,Z5761,Z1666,Z1666⟩,⟨(R u49 Z2588 49),(R Z7022 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3570,Z7496,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,Z7547,(R u65 Z22 65)⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z1770,Z5828,Z1770,Z1770⟩,⟨(R u124 Z2659 124),(R (R Z7064 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z187,(R Z3996 u87 87),(R Z7659 u64 64),Z187⟩,⟨Z1136,Z5217,Z1136,Z1136⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6721 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2827,Z7227,Z2827,Z2827⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4352,(R Z7829 u64 64),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1255 26),Z5374,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2100,(R Z6847 u64 64),Z2100,Z2100⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7340 u16 16) u80 80),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z761,(R Z4740 u93 93),Z761,Z761⟩,⟨(R u31 Z1467 31),(R Z5580 u87 87),(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6960 u70 70),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3357,Z7427,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7578,(R u1 Z40 1)⟩,⟨Z1036,Z4957,Z1036,Z1036⟩,⟨Z1837,(R (R Z6244 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7106 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u93 93),(R Z7696 u64 64),(R u65 Z239 65)⟩,⟨Z1158,(R Z5258 u93 93),Z1158,Z1158⟩,⟨Z2044,Z6743,Z2044,Z2044⟩,⟨Z2856,(R Z7256 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4420 u87 87),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u26 Z1316 26),(R Z5427 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),(R Z6891 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3096 124),(R (R Z7360 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z906,Z4787,Z906,Z906⟩,⟨(R u31 Z1574 31),Z5679,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u113 Z2517 113),(R Z6978 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,Z7447,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,Z7601,(R u65 Z117 65)⟩,⟨(R Z1093 u93 93),(R Z5007 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1884 u108 108),Z6336,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u62 Z2748 62),Z7160,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z328,Z4208,(R Z7732 u64 64),Z328⟩,⟨Z1208,Z5284,Z1208,Z1208⟩,⟨Z2062,Z6779,Z2062,Z2062⟩,⟨Z2876,(R (R Z7302 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z579,(R Z4516 u93 93),Z579,Z579⟩,⟨(R u31 Z1365 31),Z5468,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u45 Z2306 45),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7386 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z972,(R Z4838 u93 93),Z972,Z972⟩,⟨(R u31 Z1590 31),(R Z5725 u93 93),(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u113 Z2551 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3514,Z7476,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z7638,Z164⟩,⟨Z1109,(R Z5194 u87 87),Z1109,Z1109⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨(R Z2786 u126 126),(R (R Z7184 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z357,(R Z4272 u93 93),(R Z7765 u64 64),Z357⟩,⟨Z1238,(R Z5328 u87 87),Z1238,Z1238⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨(R u26 Z1416 26),(R (R Z5534 u87 87) u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6937 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3299,Z7408,Z3299,Z3299⟩⟩,⟨⟨Z998,Z4871,Z998,Z998⟩,⟨(R (R Z1674 u80 80) u95 95),Z5769,(R (R Z1674 u80 80) u95 95),(R (R Z1674 u80 80) u95 95)⟩,⟨(R u113 Z2605 113),(R Z7027 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,Z7502,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7560 u64 64),(R u65 Z26 65)⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨(R u106 Z1775 106),Z5992,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2664,Z7077,Z2664,Z2664⟩⟩,⟨⟨Z191,Z4016,Z7680,Z191⟩,⟨(R Z1145 u70 70),(R (R Z5224 u87 87) u93 93),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2017,(R Z6726 u70 70),Z2017,Z2017⟩,⟨(R Z2837 u87 87),Z7236,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,Z7838,(R u1 Z414 1)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5381,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R Z6855 u64 64),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨(R u107 Z3041 107),(R (R Z7344 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4768,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u26 Z1520 26),(R Z5656 u93 93),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2505 49),(R Z6965 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7431,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7586,(R u1 Z45 1)⟩,⟨Z1040,(R Z4969 u87 87),Z1040,Z1040⟩,⟨Z1856,(R (R Z6256 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z7113,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4088,Z7713,(R Z269 u14 14)⟩,⟨(R u31 Z1162 31),(R Z5263 u93 93),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2050,(R (R Z6764 u16 16) u80 80),Z2050,Z2050⟩,⟨(R Z2864 u64 64),(R Z7286 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4476,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1320 26),Z5446,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2236 107),(R Z6897 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7365 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4798,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u31 Z1578 31),Z5701,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u113 Z2521 113),(R Z6982 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7451,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7613,(R u65 Z127 65)⟩,⟨Z1097,Z5013,Z1097,Z1097⟩,⟨(R Z1889 u108 108),Z6356,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u62 Z2754 62),(R Z7166 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z335,Z4216,Z7749,Z335⟩,⟨Z1213,Z5293,Z1213,Z1213⟩,⟨Z2066,Z6786,Z2066,Z2066⟩,⟨Z2880,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z589,(R Z4534 u93 93),Z589,Z589⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨(R u45 Z2311 45),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z985 u87 87),(R Z4849 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1625,(R Z5737 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2555 113),(R Z7005 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,(R Z7482 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z174,Z3874,(R Z7642 u64 64),Z174⟩,⟨Z1113,Z5199,Z1113,Z1113⟩,⟨Z1962,(R Z6568 u64 64),Z1962,Z1962⟩,⟨Z2795,Z7191,Z2795,Z2795⟩⟩,⟨⟨Z365,Z4312,Z7777,Z365⟩,⟨Z1242,(R Z5333 u87 87),Z1242,Z1242⟩,⟨Z2087,Z6819,Z2087,Z2087⟩,⟨(R u113 Z2928 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4608,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1425 26),(R (R Z5541 u87 87) u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6942 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3314 u126 126),Z7413,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1002,Z4878,Z1002,Z1002⟩,⟨Z1678,Z5782,Z1678,Z1678⟩,⟨(R u113 Z2617 113),(R Z7032 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,Z7513,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7526,(R u1 Z4 1)⟩,⟨Z1007,Z4888,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5795,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R (R Z7054 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z179,Z3879,Z7648,Z179⟩,⟨Z1123,(R Z5208 u87 87),Z1123,Z1123⟩,⟨Z1970,(R Z6712 u64 64),Z1970,Z1970⟩,⟨Z2810,Z7200,Z2810,Z2810⟩⟩,⟨⟨(R Z378 u16 16),Z4329,(R Z7786 u64 64),(R Z378 u16 16)⟩,⟨Z1247,Z5358,Z1247,Z1247⟩,⟨Z2093,Z6827,Z2093,Z2093⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4656,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1447,(R Z5547 u87 87),Z1447,Z1447⟩,⟨(R Z2456 u64 64),(R Z6949 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3327,Z7419,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7568,(R u65 Z31 65)⟩,⟨Z1029,(R Z4941 u93 93),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R (R Z6100 u64 64) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R Z7094 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z4054,(R Z7686 u64 64),(R u1 Z200 1)⟩,⟨Z1151,(R Z5231 u87 87),Z1151,Z1151⟩,⟨Z2026,(R (R Z6732 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2843,Z7244,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z449 65),(R Z4382 u87 87),Z7846,(R u65 Z449 65)⟩,⟨(R u26 Z1309 26),(R Z5419 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2210 43),(R Z6882 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3082 124),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4774,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1530 26),Z5664,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2510 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,Z7438,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7592,(R u65 Z70 65)⟩,⟨Z1063,Z4995,Z1063,Z1063⟩,⟨Z1864,Z6296,Z1864,Z1864⟩,⟨(R u113 Z2725 113),Z7139,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z4120,(R Z7722 u64 64),Z300⟩,⟨Z1167,Z5270,Z1167,Z1167⟩,⟨Z2055,(R (R Z6770 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2869,(R (R Z7294 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z554 107),Z4498,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1325 26),(R Z5455 u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),(R Z6906 u70 70),(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨(R u45 Z3121 45),(R (R Z7377 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z941,Z4805,Z941,Z941⟩,⟨(R u31 Z1583 31),(R Z5712 u93 93),(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u49 Z2526 49),(R (R Z6991 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z7458,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3827,(R Z7626 u64 64),Z146⟩,⟨Z1102,Z5029,Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6476,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2776,(R (R Z7173 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z349 u87 87),Z4238,Z7757,(R Z349 u87 87)⟩,⟨Z1219,Z5309,Z1219,Z1219⟩,⟨Z2076,Z6796,Z2076,Z2076⟩,⟨Z2885,(R (R Z7311 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z599,Z4556,Z599,Z599⟩,⟨(R Z1409 u95 95),(R Z5522 u87 87),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2325 109),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u95 95),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z991,Z4860,Z991,Z991⟩,⟨(R (R Z1651 u16 16) u64 64),Z5756,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2575,(R Z7019 u70 70),Z2575,Z2575⟩,⟨Z3547,(R Z7488 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,Z7533,(R u65 Z19 65)⟩,⟨Z1016,(R Z4923 u87 87),Z1016,Z1016⟩,⟨(R Z1755 u42 42),Z5818,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R Z2652 u60 60),(R (R Z7059 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z184,Z3885,Z7654,Z184⟩,⟨Z1130,Z5213,Z1130,Z1130⟩,⟨(R Z1990 u110 110),(R Z6718 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2816,Z7217,Z2816,Z2816⟩⟩,⟨⟨Z389,Z4340,(R Z7796 u64 64),Z389⟩,⟨(R Z1251 u87 87),(R Z5368 u93 93),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2097,Z6839,Z2097,Z2097⟩,⟨(R u43 Z3011 43),(R (R Z7337 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4734,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u124 Z1458 124),(R Z5561 u87 87),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6957 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,Z7423,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7574,(R u1 Z36 1)⟩,⟨Z1033,Z4954,Z1033,Z1033⟩,⟨(R u107 Z1828 107),(R Z6232 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2674 124),Z7101,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4064,Z7692,(R u65 Z232 65)⟩,⟨Z1155,Z5253,Z1155,Z1155⟩,⟨Z2035,Z6736,Z2035,Z2035⟩,⟨Z2850,Z7251,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z496 78),(R Z4396 u87 87),(R Z7851 u64 64),(R u78 Z496 78)⟩,⟨(R u26 Z1313 26),(R Z5423 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2216 43),(R Z6888 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3089 124),(R (R Z7357 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4780,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),Z5671,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2514 113),(R Z6975 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,Z7442,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z7598,(R u1 Z100 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5002 u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1875,Z6312,Z1875,Z1875⟩,⟨(R u62 Z2736 62),(R Z7157 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z320,(R Z4198 u87 87),Z7728,Z320⟩,⟨Z1205,Z5278,Z1205,Z1205⟩,⟨Z2059,(R (R Z6776 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2873,(R (R Z7298 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z559,(R Z4513 u93 93),Z559,Z559⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z6916 u64 64) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3176 62),(R (R Z7383 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z960,(R Z4818 u87 87),Z960,Z960⟩,⟨(R u31 Z1587 31),(R Z5720 u93 93),(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u49 Z2532 49),(R Z6997 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7473 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3831,(R Z7632 u64 64),Z160⟩,⟨Z1106,Z5041,Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z6516,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2783,(R (R Z7178 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z353,Z4256,Z7761,Z353⟩,⟨Z1223,Z5317,Z1223,Z1223⟩,⟨Z2080,Z6806,Z2080,Z2080⟩,⟨Z2889,(R (R Z7318 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z615 u108 108),Z4570,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,(R Z5531 u87 87),Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R Z6934 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3295 124),Z7402,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z995,Z4867,Z995,Z995⟩,⟨Z1669,Z5763,Z1669,Z1669⟩,⟨(R u113 Z2602 113),(R Z7023 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3606,Z7499,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7551 u64 64),(R u65 Z23 65)⟩,⟨Z1020,Z4928,Z1020,Z1020⟩,⟨(R u106 Z1771 106),Z5843,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2660,(R (R Z7065 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z188,Z4004,(R Z7672 u64 64),Z188⟩,⟨Z1139,Z5218,Z1139,Z1139⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6722 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2830,Z7228,Z2830,Z2830⟩⟩,⟨⟨(R Z402 u70 70),Z4356,(R Z7831 u64 64),(R Z402 u70 70)⟩,⟨(R u26 Z1257 26),Z5375,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2101,Z6849,Z2101,Z2101⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7341 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4741,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u31 Z1468 31),(R Z5653 u93 93),(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R u49 Z2490 49),(R Z6961 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z7579,(R u1 Z41 1)⟩,⟨Z1037,Z4965,Z1037,Z1037⟩,⟨Z1849,(R (R Z6248 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7109,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4080 u93 93),Z7701,(R Z244 u70 70)⟩,⟨(R u31 Z1159 31),(R Z5259 u93 93),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2047,Z6744,Z2047,Z2047⟩,⟨Z2859,Z7263,Z2859,Z2859⟩⟩,⟨⟨Z512,(R Z4470 u93 93),Z512,Z512⟩,⟨(R u26 Z1317 26),(R Z5430 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),(R Z6892 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z921,(R Z4788 u93 93),Z921,Z921⟩,⟨(R u31 Z1575 31),Z5683,(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u113 Z2518 113),(R Z6979 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,Z7448,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z7602,(R u65 Z118 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5008 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1885 u108 108),Z6340,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u62 Z2749 62),(R Z7162 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z330,(R Z4210 u93 93),Z7734,Z330⟩,⟨Z1209,Z5287,Z1209,Z1209⟩,⟨Z2063,Z6781,Z2063,Z2063⟩,⟨Z2877,(R (R Z7303 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z586 u16 16),(R Z4520 u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u31 Z1371 31),Z5469,(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u45 Z2307 45),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z982,Z4839,Z982,Z982⟩,⟨(R u31 Z1591 31),(R Z5731 u93 93),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u113 Z2552 113),(R Z7002 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,Z7477,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3866,Z7639,Z165⟩,⟨Z1110,Z5196,Z1110,Z1110⟩,⟨Z1955,Z6552,Z1955,Z1955⟩,⟨Z2787,(R (R Z7186 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z359,Z4276,(R Z7767 u64 64),Z359⟩,⟨Z1239,(R (R Z5329 u87 87) u93 93),Z1239,Z1239⟩,⟨Z2084,Z6815,Z2084,Z2084⟩,⟨Z2916,(R (R Z7322 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u45 Z631 45),Z4588,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1419,(R (R Z5535 u87 87) u93 93),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6939 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3307 124),(R Z7410 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z999,Z4872,Z999,Z999⟩,⟨(R (R Z1675 u80 80) u95 95),Z5770,(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u113 Z2613 113),(R Z7028 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,Z7507,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7563 u64 64),(R u65 Z27 65)⟩,⟨Z1024,Z4936,Z1024,Z1024⟩,⟨Z1780,Z6012,Z1780,Z1780⟩,⟨(R u124 Z2665 124),Z7079,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z192,Z4020,(R Z7681 u64 64),Z192⟩,⟨(R Z1146 u70 70),(R Z5225 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2018,(R Z6727 u70 70),Z2018,Z2018⟩,⟨(R Z2838 u87 87),(R Z7237 u64 64),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4374 u87 87),(R Z7839 u64 64),(R u65 Z434 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5389,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R Z6868 u64 64),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨(R u107 Z3042 107),(R (R Z7346 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z776 u95 95),Z4769,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u62 Z1523 62),(R Z5658 u93 93),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2506 113),(R Z6966 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7432,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7587 u64 64),(R u65 Z63 65)⟩,⟨Z1041,(R Z4975 u87 87),Z1041,Z1041⟩,⟨Z1858,(R (R Z6260 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z4092,(R Z7717 u64 64),Z270⟩,⟨(R u31 Z1163 31),(R Z5264 u93 93),(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2051,(R (R Z6766 u16 16) u80 80),Z2051,Z2051⟩,⟨(R Z2865 u64 64),Z7288,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4480,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1321 26),Z5449,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2237 107),(R Z6898 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7366 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z932,(R Z4799 u87 87),Z932,Z932⟩,⟨(R u31 Z1579 31),Z5704,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2522,(R Z6987 u70 70),Z2522,Z2522⟩,⟨Z3467,(R Z7452 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7617 u64 64),(R u65 Z128 65)⟩,⟨Z1098,Z5014,Z1098,Z1098⟩,⟨Z1890,Z6364,Z1890,Z1890⟩,⟨Z2757,Z7167,Z2757,Z2757⟩⟩,⟨⟨Z341,Z4224,Z7750,Z341⟩,⟨Z1215,Z5294,Z1215,Z1215⟩,⟨Z2067,Z6788,Z2067,Z2067⟩,⟨Z2881,(R (R Z7307 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z590 u16 16),(R Z4536 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,Z5487,Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R (R Z7392 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,(R Z4850 u93 93),Z986,Z986⟩,⟨(R u31 Z1626 31),(R Z5743 u93 93),(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨(R u113 Z2556 113),(R Z7006 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3525,Z7484,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z175,Z3875,Z7643,Z175⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨Z1964,Z6580,Z1964,Z1964⟩,⟨Z2796,Z7192,Z2796,Z2796⟩⟩,⟨⟨Z366,(R Z4314 u87 87),(R Z7781 u64 64),Z366⟩,⟨Z1243,(R Z5335 u87 87),Z1243,Z1243⟩,⟨Z2088,Z6820,Z2088,Z2088⟩,⟨(R u113 Z2934 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4620,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1427 26),(R Z5542 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6943 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩,⟨⟨Z1003,Z4879,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5785,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R (R Z7033 u64 64) u70 70),Z2626,Z2626⟩,⟨Z3620,Z7517,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7527,(R u1 Z8 1)⟩,⟨Z1008,Z4894,Z1008,Z1008⟩,⟨Z1731,Z5798,Z1731,Z1731⟩,⟨(R Z2649 u60 60),(R (R Z7056 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z181,Z3880,Z7650,Z181⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨Z1972,(R Z6713 u70 70),Z1972,Z1972⟩,⟨Z2811,(R Z7201 u64 64),Z2811,Z2811⟩⟩,⟨⟨(R Z379 u16 16),Z4330,(R Z7790 u64 64),(R Z379 u16 16)⟩,⟨(R Z1248 u87 87),Z5362,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2094,(R Z6828 u64 64),Z2094,Z2094⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7332 u16 16) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4672,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u124 Z1448 124),(R Z5550 u87 87),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2457 u16 16),(R Z6950 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,Z7420,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7569,(R u65 Z32 65)⟩,⟨Z1030,Z4942,Z1030,Z1030⟩,⟨(R u107 Z1818 107),(R (R Z6108 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2671 124),Z7095,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4056,(R Z7687 u64 64),(R u1 Z201 1)⟩,⟨Z1152,(R Z5234 u87 87),Z1152,Z1152⟩,⟨Z2029,Z6733,Z2029,Z2029⟩,⟨Z2844,Z7246,Z2844,Z2844⟩⟩,⟨⟨(R Z455 u105 105),(R Z4384 u87 87),(R Z7847 u64 64),(R Z455 u105 105)⟩,⟨(R u26 Z1310 26),(R (R Z5420 u87 87) u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2212 43),(R Z6883 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3083 124),(R (R Z7353 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4775,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5665,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2511 113),(R Z6971 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,Z7439,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,Z7593,(R u65 Z71 65)⟩,⟨Z1064,Z4997,Z1064,Z1064⟩,⟨Z1866,Z6300,Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z7140,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,Z4190,Z7724,Z308⟩,⟨(R u31 Z1168 31),Z5272,(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨Z2056,(R (R Z6773 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2870,(R (R Z7295 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z556 107),Z4500,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1326 26),(R Z5456 u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2247 43),(R Z6907 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z7378 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z957,(R Z4814 u87 87),Z957,Z957⟩,⟨(R u31 Z1584 31),(R Z5713 u93 93),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u49 Z2528 49),(R Z6992 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,Z7459,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3828,Z7628,Z152⟩,⟨Z1103,Z5032,Z1103,Z1103⟩,⟨(R u109 Z1924 109),Z6477,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R (R Z7175 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z350 u87 87),Z4250,(R Z7758 u64 64),(R Z350 u87 87)⟩,⟨Z1220,(R Z5313 u87 87),Z1220,Z1220⟩,⟨Z2077,Z6797,Z2077,Z2077⟩,⟨Z2886,(R (R Z7314 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z605,Z4560,Z605,Z605⟩,⟨Z1410,(R Z5523 u87 87),Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u95 95),Z7398,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z992,Z4861,Z992,Z992⟩,⟨Z1662,Z5757,Z1662,Z1662⟩,⟨(R u49 Z2576 49),(R Z7020 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3551,Z7490,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7534,(R u65 Z20 65)⟩,⟨Z1017,Z4925,Z1017,Z1017⟩,⟨(R Z1756 u42 42),Z5819,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R Z2653 u60 60),(R (R Z7062 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z185,(R Z3930 u93 93),Z7655,Z185⟩,⟨Z1132,Z5214,Z1132,Z1132⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6719 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2818,Z7225,Z2818,Z2818⟩⟩,⟨⟨Z398,Z4344,(R Z7822 u64 64),Z398⟩,⟨(R Z1252 u87 87),(R Z5372 u93 93),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2098,Z6843,Z2098,Z2098⟩,⟨(R u43 Z3018 43),(R (R Z7338 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z724,(R Z4737 u87 87),Z724,Z724⟩,⟨(R u124 Z1459 124),(R Z5567 u87 87),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R Z6958 u64 64) u70 70),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7576,(R u1 Z38 1)⟩,⟨Z1034,(R Z4955 u93 93),Z1034,Z1034⟩,⟨(R u107 Z1830 107),(R (R Z6233 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2677,Z7102,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),(R Z4068 u87 87),Z7693,(R u65 Z233 65)⟩,⟨(R u31 Z1156 31),Z5254,(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2038,Z6739,Z2038,Z2038⟩,⟨Z2852,Z7253,Z2852,Z2852⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4404 u87 87),(R Z7852 u64 64),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u26 Z1314 26),(R Z5424 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2217 43),(R Z6889 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3091 124),(R (R Z7358 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z883,Z4783,Z883,Z883⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5675,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2515 113),(R Z6976 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R Z7443 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7599,(R u65 Z115 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5003 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1876,Z6328,Z1876,Z1876⟩,⟨(R u62 Z2742 62),Z7158,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z321,(R Z4200 u87 87),(R Z7729 u64 64),Z321⟩,⟨Z1206,Z5280,Z1206,Z1206⟩,⟨Z2060,(R (R Z6777 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2874,(R (R Z7300 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z565,(R Z4514 u93 93),Z565,Z565⟩,⟨(R u31 Z1361 31),Z5465,(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u45 Z2300 45),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7384 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z970,(R Z4821 u87 87),Z970,Z970⟩,⟨(R u31 Z1588 31),(R Z5721 u93 93),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u113 Z2549 113),(R Z6998 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3837,Z7633,Z161⟩,⟨Z1107,Z5053,Z1107,Z1107⟩,⟨(R u109 Z1936 109),Z6528,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2784 u126 126),(R (R Z7179 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z354,Z4266,(R Z7762 u64 64),Z354⟩,⟨Z1224,Z5322,Z1224,Z1224⟩,⟨Z2081,Z6808,Z2081,Z2081⟩,⟨Z2891,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4572,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u26 Z1414 26),(R (R Z5532 u87 87) u93 93),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6935 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3296 124),Z7405,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z996,Z4868,Z996,Z996⟩,⟨(R (R Z1672 u80 80) u95 95),Z5764,(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨(R u113 Z2603 113),(R Z7024 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7556 u64 64),(R u65 Z24 65)⟩,⟨Z1021,Z4929,Z1021,Z1021⟩,⟨(R u106 Z1772 106),Z5972,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u124 Z2662 124),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z189,(R Z4008 u93 93),Z7676,Z189⟩,⟨(R Z1142 u70 70),Z5221,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1996,(R Z6724 u70 70),Z1996,Z1996⟩,⟨(R Z2835 u87 87),Z7229,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4365,Z7835,(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1258 26),Z5377,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6850,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4743,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u31 Z1477 31),(R Z5654 u93 93),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u49 Z2491 49),(R Z6962 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7583,(R u1 Z42 1)⟩,⟨Z1038,(R Z4967 u87 87),Z1038,Z1038⟩,⟨Z1850,(R (R Z6252 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7111,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z4082,Z7703,Z263⟩,⟨Z1160,(R Z5260 u93 93),Z1160,Z1160⟩,⟨Z2048,Z6745,Z2048,Z2048⟩,⟨(R Z2861 u64 64),(R Z7264 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4472 u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1318 26),(R Z5443 u93 93),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2225 43),(R Z6895 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7363 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z922,Z4789,Z922,Z922⟩,⟨(R u31 Z1576 31),Z5686,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u113 Z2519 113),(R Z6980 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z7449,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7604 u64 64),(R u65 Z125 65)⟩,⟨Z1095,(R Z5011 u93 93),Z1095,Z1095⟩,⟨(R Z1887 u108 108),Z6344,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2750,Z7163,Z2750,Z2750⟩⟩,⟨⟨Z331,(R Z4212 u93 93),Z7735,Z331⟩,⟨Z1210,Z5288,Z1210,Z1210⟩,⟨Z2064,Z6783,Z2064,Z2064⟩,⟨Z2878,(R (R Z7304 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z587 u16 16),(R Z4524 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1388,Z5472,Z1388,Z1388⟩,⟨(R u45 Z2309 45),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 Z3183 62),(R (R Z7388 u16 16) u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z983 u87 87),Z4845,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u31 Z1592 31),(R Z5733 u93 93),(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u113 Z2553 113),(R Z7003 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3519,(R Z7478 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z172,Z3868,Z7640,Z172⟩,⟨Z1111,(R Z5197 u93 93),Z1111,Z1111⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨Z2790,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z360,Z4280,(R Z7768 u64 64),Z360⟩,⟨Z1240,(R Z5330 u87 87),Z1240,Z1240⟩,⟨Z2085,(R Z6817 u64 64),Z2085,Z2085⟩,⟨(R u113 Z2921 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4592,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1421,(R (R Z5537 u87 87) u93 93),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6940 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3308 124),Z7411,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1000,Z4875,Z1000,Z1000⟩,⟨(R (R Z1676 u80 80) u95 95),Z5773,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2614 113),(R Z7029 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3617,Z7510,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,Z7564,(R u65 Z28 65)⟩,⟨Z1026,Z4937,Z1026,Z1026⟩,⟨Z1784,(R Z6028 u64 64),Z1784,Z1784⟩,⟨Z2666,(R Z7081 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z193,Z4032,Z7683,Z193⟩,⟨(R Z1147 u70 70),(R Z5226 u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2020,(R Z6728 u70 70),Z2020,Z2020⟩,⟨(R Z2839 u87 87),Z7238,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4376 u87 87),(R Z7841 u64 64),(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),Z5398,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R Z6873 u64 64),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨(R u107 Z3044 107),(R (R Z7347 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4770 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1524 26),(R Z5659 u93 93),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2507 113),(R Z6967 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3380,(R Z7433 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,Z7588,(R u65 Z64 65)⟩,⟨Z1044,(R Z4978 u87 87),Z1044,Z1044⟩,⟨Z1859,(R (R Z6272 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2718 113),Z7115,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4096,Z7718,(R Z271 u14 14)⟩,⟨Z1164,(R Z5267 u93 93),Z1164,Z1164⟩,⟨Z2052,(R (R Z6767 u16 16) u80 80),Z2052,Z2052⟩,⟨(R Z2866 u64 64),(R Z7289 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4488,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1322 26),Z5450,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2238 107),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R (R Z7367 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z933 u90 90),(R Z4802 u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u31 Z1580 31),(R Z5708 u93 93),(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u49 Z2523 49),(R Z6988 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7455,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7618,(R u65 Z130 65)⟩,⟨Z1099,Z5017,Z1099,Z1099⟩,⟨(R u45 Z1892 45),Z6384,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,(R Z7169 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z344,Z4228,(R Z7753 u64 64),Z344⟩,⟨Z1216,Z5297,Z1216,Z1216⟩,⟨Z2068,(R Z6792 u64 64),Z2068,Z2068⟩,⟨Z2882,(R (R Z7308 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z591 u16 16),(R Z4540 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1395,Z5502,Z1395,Z1395⟩,⟨(R u109 Z2319 109),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3239,(R (R Z7393 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R Z988 u87 87),(R Z4854 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u31 Z1627 31),(R Z5746 u93 93),(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R u113 Z2557 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R Z7485 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z176,Z3876,Z7645,Z176⟩,⟨Z1115,Z5203,Z1115,Z1115⟩,⟨Z1965,Z6684,Z1965,Z1965⟩,⟨Z2797,Z7193,Z2797,Z2797⟩⟩,⟨⟨Z369,(R Z4316 u87 87),Z7782,Z369⟩,⟨Z1244,(R Z5339 u87 87),Z1244,Z1244⟩,⟨Z2090,Z6823,Z2090,Z2090⟩,⟨(R u113 Z2937 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4632,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1430,(R Z5543 u87 87),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6944 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3321,Z7416,Z3321,Z3321⟩⟩,⟨⟨Z1004,Z4882,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5789,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,(R (R Z7036 u64 64) u70 70),Z2628,Z2628⟩,⟨Z3632,Z7519,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3652,(R Z7530 u64 64),(R u1 Z11 1)⟩,⟨Z1009,Z4921,Z1009,Z1009⟩,⟨(R Z1752 u42 42),Z5807,(R Z1752 u42 42),(R Z1752 u42 42)⟩,⟨(R Z2650 u60 60),(R (R Z7057 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z182,Z3881,(R Z7651 u64 64),Z182⟩,⟨Z1126,(R Z5211 u93 93),Z1126,Z1126⟩,⟨Z1975,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1975,Z1975⟩,⟨Z2812,(R Z7214 u64 64),Z2812,Z2812⟩⟩,⟨⟨Z385,Z4331,(R Z7793 u64 64),Z385⟩,⟨(R Z1249 u87 87),(R Z5363 u93 93),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2095,Z6829,Z2095,Z2095⟩,⟨(R u124 (R u106 Z2975 106) 124),(R (R Z7333 u16 16) u80 80),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4696,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u124 Z1449 124),(R Z5554 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6952 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3337,Z7421,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7572,(R u65 Z34 65)⟩,⟨Z1031,Z4951,Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z6124,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2672 124),Z7097,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4060,Z7688,(R u1 Z206 1)⟩,⟨(R u31 Z1153 31),(R Z5247 u93 93),(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨Z2032,Z6734,Z2032,Z2032⟩,⟨Z2846,(R Z7247 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z459,(R Z4388 u87 87),(R Z7848 u64 64),Z459⟩,⟨(R u26 Z1311 26),(R Z5421 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2213 43),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3085 124),(R (R Z7355 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4776,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 Z1534 62),Z5667,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2512 113),(R Z6972 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,Z7440,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7595,(R u1 Z89 1)⟩,⟨Z1065,Z4998,Z1065,Z1065⟩,⟨Z1867,Z6304,Z1867,Z1867⟩,⟨Z2731,Z7142,Z2731,Z2731⟩⟩,⟨⟨Z309,Z4194,Z7725,Z309⟩,⟨Z1201,Z5273,Z1201,Z1201⟩,⟨Z2057,(R (R Z6774 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2871,(R (R Z7296 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z557 107),Z4510,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1327 26),(R Z5459 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2249 43),(R Z6913 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),(R (R Z7379 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z958,(R (R Z4815 u87 87) u93 93),Z958,Z958⟩,⟨(R u31 Z1585 31),(R Z5716 u93 93),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u49 Z2529 49),(R Z6994 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R Z7460 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7629 u64 64),Z158⟩,⟨Z1104,Z5035,Z1104,Z1104⟩,⟨(R u109 Z1925 109),(R Z6492 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2781 u126 126),(R (R Z7176 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4252,Z7759,(R Z351 u87 87)⟩,⟨Z1221,Z5315,Z1221,Z1221⟩,⟨Z2078,Z6801,Z2078,Z2078⟩,⟨Z2887,(R (R Z7316 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4562,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1411 u95 95),(R Z5525 u87 87),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2327 109),(R Z6932 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3262 u95 95),Z7399,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z993,Z4863,Z993,Z993⟩,⟨Z1664,Z5760,Z1664,Z1664⟩,⟨(R u49 Z2579 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,Z7491,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨Z1018,(R Z4926 u93 93),Z1018,Z1018⟩,⟨(R u106 Z1768 106),Z5822,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R Z2654 u60 60),(R (R Z7063 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z186,Z3984,Z7656,Z186⟩,⟨Z1134,Z5215,Z1134,Z1134⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6720 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2821,(R Z7226 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4350,(R Z7826 u64 64),(R (R Z400 u70 70) u80 80)⟩,⟨Z1253,Z5373,Z1253,Z1253⟩,⟨Z2099,Z6844,Z2099,Z2099⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7339 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4739,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1460 u90 90),(R Z5577 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6959 u70 70),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3353,Z7425,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7577 u64 64),(R u1 Z39 1)⟩,⟨Z1035,Z4956,Z1035,Z1035⟩,⟨Z1833,(R (R Z6236 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z7104,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4076,Z7695,(R u65 Z237 65)⟩,⟨(R u31 Z1157 31),Z5257,(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z2043,Z6742,Z2043,Z2043⟩,⟨Z2853,Z7255,Z2853,Z2853⟩⟩,⟨⟨(R u106 Z500 106),(R Z4408 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1315 26),(R Z5426 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),(R Z6890 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3093 124),(R (R Z7359 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4785 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u31 Z1573 31),Z5676,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u113 Z2516 113),(R Z6977 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z7444,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7600,(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R Z5004 u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,Z6332,Z1879,Z1879⟩,⟨(R u62 Z2745 62),Z7159,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z323,Z4206,(R Z7731 u64 64),Z323⟩,⟨Z1207,Z5281,Z1207,Z1207⟩,⟨Z2061,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2061,Z2061⟩,⟨Z2875,(R (R Z7301 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z573,(R Z4515 u93 93),Z573,Z573⟩,⟨Z1362,Z5466,Z1362,Z1362⟩,⟨(R u45 Z2301 45),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7385 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z971,(R Z4825 u87 87),Z971,Z971⟩,⟨(R u31 Z1589 31),(R Z5724 u93 93),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u113 Z2550 113),(R Z6999 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3510,Z7475,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z162,Z3854,Z7636,Z162⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z1939,(R Z6532 u64 64),Z1939,Z1939⟩,⟨(R Z2785 u126 126),(R (R Z7182 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z356,Z4268,Z7764,Z356⟩,⟨Z1227,Z5326,Z1227,Z1227⟩,⟨Z2082,Z6809,Z2082,Z2082⟩,⟨Z2892,(R (R Z7320 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4576,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u26 Z1415 26),(R (R Z5533 u87 87) u93 93),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6936 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3297 124),Z7406,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z997,Z4869,Z997,Z997⟩,⟨(R Z1673 u95 95),Z5767,(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u113 Z2604 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7501,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7559,(R u65 Z25 65)⟩,⟨Z1022,Z4932,Z1022,Z1022⟩,⟨(R u106 Z1774 106),Z5984,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u124 Z2663 124),Z7070,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z190,Z4012,(R Z7677 u64 64),Z190⟩,⟨(R Z1144 u70 70),(R Z5223 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2006,(R Z6725 u70 70),Z2006,Z2006⟩,⟨(R Z2836 u87 87),Z7234,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4366,(R Z7836 u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨(R u26 Z1261 26),Z5378,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u106 Z2201 106),Z6851,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u107 Z3037 107),(R (R Z7343 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4747,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1519,(R Z5655 u93 93),Z1519,Z1519⟩,⟨(R u49 Z2495 49),(R Z6964 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,Z7430,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7584,(R u1 Z44 1)⟩,⟨Z1039,(R (R Z4968 u87 87) u93 93),Z1039,Z1039⟩,⟨Z1853,(R (R Z6253 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z7112,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4084,(R Z7704 u64 64),(R Z268 u14 14)⟩,⟨Z1161,(R Z5261 u93 93),Z1161,Z1161⟩,⟨Z2049,(R Z6763 u64 64),Z2049,Z2049⟩,⟨(R Z2862 u64 64),Z7281,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4474,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1319 26),Z5444,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2235 107),(R Z6896 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7364 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4794,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u31 Z1577 31),Z5698,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u113 Z2520 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,Z7450,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7612,(R u65 Z126 65)⟩,⟨Z1096,Z5012,Z1096,Z1096⟩,⟨(R Z1888 u108 108),(R Z6348 u64 64),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u62 Z2751 62),Z7164,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z333,Z4214,Z7737,Z333⟩,⟨Z1211,Z5291,Z1211,Z1211⟩,⟨Z2065,Z6784,Z2065,Z2065⟩,⟨Z2879,(R (R Z7305 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z588 u16 16),(R Z4528 u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1389,Z5473,Z1389,Z1389⟩,⟨(R u45 Z2310 45),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7389 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4848,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u31 Z1594 31),(R Z5734 u93 93),(R u31 Z1594 31),(R u31 Z1594 31)⟩,⟨(R u113 Z2554 113),(R Z7004 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3521,Z7480,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z173,Z3873,Z7641,Z173⟩,⟨Z1112,Z5198,Z1112,Z1112⟩,⟨Z1959,Z6564,Z1959,Z1959⟩,⟨Z2793,Z7190,Z2793,Z2793⟩⟩,⟨⟨Z363,Z4296,Z7776,Z363⟩,⟨Z1241,(R Z5332 u87 87),Z1241,Z1241⟩,⟨Z2086,Z6818,Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4604,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),(R (R Z5538 u87 87) u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6941 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3309 124),Z7412,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1001,Z4876,Z1001,Z1001⟩,⟨(R Z1677 u80 80),Z5779,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R Z7511 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7566 u64 64),(R u65 Z29 65)⟩,⟨Z1027,(R Z4938 u87 87),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R Z6044 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2668 124),Z7086,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z194,Z4036,(R Z7684 u64 64),Z194⟩,⟨Z1149,(R Z5227 u87 87),Z1149,Z1149⟩,⟨Z2021,(R Z6729 u70 70),Z2021,Z2021⟩,⟨Z2840,Z7239,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4378 u87 87) u93 93),(R Z7842 u64 64),(R u65 Z440 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5408,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z6877 u64 64),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R u107 Z3045 107),(R (R Z7349 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4772,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5662 u93 93),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2508 113),(R Z6968 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,Z7434,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7590,(R u65 Z65 65)⟩,⟨Z1045,(R Z4991 u93 93),Z1045,Z1045⟩,⟨Z1862,(R (R Z6280 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R Z7127 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4104,Z7720,(R Z272 u14 14)⟩,⟨(R u31 Z1165 31),Z5268,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2053,(R (R Z6768 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2867,(R Z7292 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),Z4494,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1323 26),Z5453,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2239 107),(R Z6902 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7368 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z934 u90 90),Z4803,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u31 Z1581 31),(R Z5709 u93 93),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u49 Z2524 49),(R Z6989 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7456,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3825,(R Z7622 u64 64),Z139⟩,⟨Z1100,Z5020,Z1100,Z1100⟩,⟨(R u45 Z1904 45),(R Z6448 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2770,(R Z7171 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z347 u87 87),Z4234,Z7754,(R Z347 u87 87)⟩,⟨Z1217,Z5303,Z1217,Z1217⟩,⟨Z2069,Z6793,Z2069,Z2069⟩,⟨Z2883,(R (R Z7309 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z593,(R Z4550 u93 93),Z593,Z593⟩,⟨(R Z1407 u95 95),Z5505,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2320 109),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z989,(R Z4858 u93 93),Z989,Z989⟩,⟨(R u31 Z1630 31),(R Z5749 u93 93),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u113 Z2558 113),(R Z7016 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3545,Z7486,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z177,Z3877,Z7646,Z177⟩,⟨Z1121,Z5204,Z1121,Z1121⟩,⟨Z1967,(R Z6688 u64 64),Z1967,Z1967⟩,⟨Z2807,Z7196,Z2807,Z2807⟩⟩,⟨⟨Z372,Z4322,Z7784,Z372⟩,⟨Z1245,(R Z5352 u93 93),Z1245,Z1245⟩,⟨Z2091,Z6824,Z2091,Z2091⟩,⟨(R Z2942 u105 105),(R (R Z7329 u16 16) u80 80),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u109 Z659 109),Z4636,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1445,(R Z5544 u87 87),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6945 u64 64) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,Z7417,Z3322,Z3322⟩⟩,⟨⟨Z1005,Z4884,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5791,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2634,(R Z7052 u64 64),Z2634,Z2634⟩,⟨Z3633,(R Z7521 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28806 ok28806)
