import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s28529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 7527091324072197799966) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 8707709956493916209164) (lf 57730333745221) (lf 57730333745221)) (lf 16846282987)) (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (node (lf 16040583345) (lf 1135039059036438640) (lf 16040583345) (lf 16040583345)) (node (lf 12322785372643846045710) (lf 855781796473192498) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 141303419363505)) (node (node (lf 7748434236364146507923) (lf 13087637624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080977168320561230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1153024870511509552) (lf 1777863) (lf 1777863)) (lf 141304224768237)) (node (node (lf 10805797005) (lf 6715326495137909162008) (lf 10805797005) (lf 10805797005)) (node (lf 12953575583) (lf 801728703729385480) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1153035866970128452) (lf 1990891) (lf 1990891)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 15637880997) (lf 900806794946347038) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 7674584203072756809742) (lf 128107132035209) (lf 128107132035209)) (lf 139104396091621)) (node (node (lf 7453250302387237781643) (lf 900809545872900120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 927841586850152502) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 1071961175657136190) (lf 62127843434573) (lf 62127843434573)) (lf 16443662515)) (node (node (lf 1745045) (lf 900825483422752832) (lf 1745045) (lf 1745045)) (node (lf 66524816023607) (lf 116009886548010) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 1153049059767681072) (lf 8120901657) (lf 8120901657)) (lf 141304224686273)) (node (node (lf 1288063580369010702) (lf 94568201519128) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 141300197744801) (lf 7674638242969750470664) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443580645) (lf 1153052362329145452) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 864791195556511798) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 7674638249566820237332) (lf 13893197963) (lf 13893197963)) (lf 62129856929871)) (node (node (lf 5301854223) (lf 94568940027934) (lf 5301854223) (lf 5301854223)) (node (lf 16308920467) (lf 7822347334334842257472) (lf 16308920467) (lf 16308920467)) (node (lf 16174948557) (lf 140753327358060) (lf 16174948557) (lf 16174948557)) (lf 16443662549)) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 4094058539) (lf 950373881993625642) (lf 4094058539) (lf 4094058539)) (node (lf 2056395) (lf 7231979464182001549372) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 1319065) (lf 9298023787849274884120) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 9002893888271801679880) (lf 1630403) (lf 1630403)) (lf 16577798375) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 927851485944463432) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 846770199171924010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946225)) (node (node (lf 5435924489) (lf 107212987891742) (lf 5435924489) (lf 5435924489)) (node (lf 16443187365) (lf 8855392028460266979400) (lf 16443187365) (lf 16443187365)) (node (lf 134704470204565) (lf 7674701309857208188966) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077753)) (node (node (lf 7969822190145161576596) (lf 954876383787122766) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091053) (lf 140753059340392) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 9003074060844199149628) (lf 843877) (lf 843877)) (lf 3195157)) (node (node (lf 1315106069256880132) (lf 8855392002071987912728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 738678309214519308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175145191) (lf 3424585)))) (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 11208532105) (lf 9297978755151535980574) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 8781505939988143390732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15772246187)) (node (node (lf 1138699) (lf 734173610880778264) (lf 1138699) (lf 1138699)) (node (lf 16040419495) (lf 8855301946572114755638) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967755) (lf 936849888300892216) (lf 131405666967755) (lf 131405666967755)) (lf 141303419347121)) (node (node (lf 1243006692703223812) (lf 900819991971561526) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669491) (lf 1135023662652391508) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 8707718983484380266544) (lf 2023635) (lf 2023635)) (lf 141304224719037)) (node (node (lf 10805747853) (lf 7600770210677578252312) (lf 10805747853) (lf 10805747853)) (node (lf 35738356260921) (lf 882793497022201864) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990819) (lf 1153055658179723332) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 8855355976573503766558) (lf 15637815433) (lf 15637815433)) (node (lf 8560262138234951729288) (lf 1153019370671587342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057627309)) (node (node (lf 1207006482449645572) (lf 927825091356811288) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16174686381) (lf 1135007169977974838) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 1071964474192019524) (lf 7583965263) (lf 7583965263)) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 927847087293972544) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058732695606) (lf 130856044986478) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777865) (lf 1153055656837546032) (lf 1777865) (lf 1777865)) (lf 3162371)) (node (node (lf 105014166282383) (lf 7527091320773662916632) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197728433) (lf 1153019370268934152) (lf 141300197728433) (lf 141300197728433)) (lf 15906676933) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 954863188104085558) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 7674701299961603538964) (lf 59928551710789) (lf 59928551710789)) (lf 7449927759)) (node (node (lf 10671480967) (lf 864777994168983582) (lf 10671480967) (lf 10671480967)) (node (lf 12416606357) (lf 8855392024062220468288) (lf 12416606357) (lf 12416606357)) (node (lf 679955) (lf 7010555471708161441828) (lf 679955) (lf 679955)) (lf 16443547861)) (node (node (lf 31337759301641) (lf 109962102505544) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371881738266) (lf 1098994318964588586) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 6241820749) (lf 7674728343549600366652) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 319523) (lf 8855337958876459368472) (lf 319523) (lf 319523)) (node (lf 42336097181701) (lf 8781587002582412951560) (lf 42336097181701) (lf 42336097181701)) (lf 16040911015) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 1135017068803883080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 801737501433020464) (lf 130305886871693) (lf 130305886871693)) (lf 62129722695761)) (node (node (lf 10035389090457404407816) (lf 107215270019136) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 16443220117) (lf 1135017065582624840) (lf 16443220117) (lf 16443220117)) (node (lf 1098995421161226388) (lf 8707664936990316838954) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872496543862660726840)) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 6493884492663606050824) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 8707746012778725933118) (lf 942187) (lf 942187)) (lf 3408153)) (node (node (lf 11611185285) (lf 9298239960631389061144) (lf 11611185285) (lf 11611185285)) (node (lf 6912860231) (lf 936836692819181580) (lf 6912860231) (lf 6912860231)) (lf 16175145161) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 7822284265248361283614) (lf 15637815463) (lf 15637815463)) (node (lf 110514274869385) (lf 738678309348737038) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930637)) (node (node (lf 9597722763) (lf 94568201084952) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 8855337975369133785142) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717199) (lf 936852087324147772) (lf 131405532717199) (lf 131405532717199)) (lf 9445818464107210014896)) (node (node (lf 1220755) (lf 1080963977066709046) (lf 1220755) (lf 1220755)) (node (lf 105015642742935) (lf 950373879711924232) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 1153029268558086192) (lf 2023575) (lf 2023575)) (lf 1139548161054703804)) (node (node (lf 87971266199692) (lf 9297870665461944008728) (lf 87971266199692) (lf 87971266199692)) (node (lf 1441187619047702584) (lf 7010501413119470108680) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1153051260938453072) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 927828392710619166) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302231115) (lf 1153025967741452302) (lf 5302231115) (lf 5302231115)) (lf 9298240007368016167116)) (node (node (lf 13758472325) (lf 954852741401444376) (lf 13758472325) (lf 13758472325)) (node (lf 12953460909) (lf 8855337980866691924032) (lf 12953460909) (lf 12953460909)) (node (lf 7583965257) (lf 1071971071261786192) (lf 7583965257) (lf 7583965257)) (lf 66528306045013)) (node (node (lf 10268893331) (lf 1080969474624847936) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 950352991003951142) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 1153051258925187122) (lf 761883) (lf 761883)) (lf 3252619)) (node (node (lf 855771900802187406) (lf 819738703118647320) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9445602264933595545760) (lf 1153024867827154952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15369543845) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 900825490133680192) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 855774099891798052) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058063)) (node (node (lf 927828394254614662) (lf 900809546275553310) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443220147) (lf 1135012667536113728) (lf 16443220147) (lf 16443220147)) (node (lf 1728659) (lf 8707709969688055742500) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 10330573028832560988180) (lf 1135017070347386952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389140541) (lf 140751649767472) (lf 8389140541) (lf 8389140541)) (node (lf 14564335777) (lf 8560226102284798001212) (lf 14564335777) (lf 14564335777)) (lf 3375377)) (node (node (lf 1368227) (lf 7822338305145354944536) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1153051256106614792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 3195205))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 11879669927) (lf 112161729740876) (lf 11879669927) (lf 11879669927)) (node (lf 130305886822541) (lf 882802294725836848) (lf 130305886822541) (lf 130305886822541)) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 116559776604244) (lf 1204243) (lf 1204243)) (node (lf 1098981675520901268) (lf 9298086866831360507980) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 680007) (lf 7674647272159237783600) (lf 680007) (lf 680007)) (lf 138555311407338)) (node (node (lf 221203) (lf 131949449314339) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 720654014831771656) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 8707800055974254477374) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 1324114369164140578) (lf 900814494077878302) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503794375) (lf 7674584201973245181964) (lf 15503794375) (lf 15503794375)) (lf 7315742763) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 7527172388865490616350) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 855771899660582926) (lf 114912455598217) (lf 114912455598217)) (lf 13429788193594314358860)) (node (node (lf 10403045515) (lf 864774695634100248) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 918834387595395126) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1071971074416623758) (lf 882809991307231294) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1990771)) (node (node (lf 14295441557) (lf 1135007172595253302) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 140751649488910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 9002947953457562779696) (lf 8120901717) (lf 8120901717)) (lf 25636487230)) (node (node (lf 103364831641740) (lf 918828892184739864) (lf 103364831641740) (lf 103364831641740)) (node (lf 141300197744829) (lf 7674611221371986198536) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 1153051262549065832) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9298113863140357341214) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 792721505279934484) (lf 13893214411) (lf 13893214411)) (lf 9298226494919463764140)) (node (node (lf 1171471) (lf 89620399194136) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7822338327135587500096) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1071984265401319528) (lf 14027448521) (lf 14027448521)) (lf 13724936101522781798484)) (node (node (lf 10671546515) (lf 1135012670153392192) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 950360687853895722) (lf 12953526425) (lf 12953526425)) (node (lf 1558296054108602394) (lf 1153024871048380472) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3318163)) (node (node (lf 1319071) (lf 7600923333064909127704) (lf 1319071) (lf 1319071)) (node (lf 565315) (lf 8707718961494147710984) (lf 565315) (lf 565315)) (lf 7449927719) (lf 3195197))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511117) (lf 1080969475228827712) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 936839992696242214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080995317913796814)) (node (node (lf 3288457225) (lf 927848736225869854) (lf 3288457225) (lf 3288457225)) (node (lf 12685090981) (lf 918844283200045128) (lf 12685090981) (lf 12685090981)) (node (lf 102762974726248130400632900) (lf 7674638259462424887334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880247)) (node (node (lf 101715094446217) (lf 112161125761100) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 950373883335802942) (lf 16980123837) (lf 16980123837)) (node (lf 14497218720) (lf 8707908141265799938108) (lf 14497218720) (lf 14497218720)) (lf 3490065)) (node (node (lf 160531180961796) (lf 7822347312344609701912) (lf 160531180961796) (lf 160531180961796)) (node (lf 117111747289221) (lf 6936615359831718608908) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642313) (lf 3342661))) (node (node (node (lf 4899151881) (lf 3359103) (lf 4899151881) (lf 4899151881)) (node (lf 12819243175) (lf 1135020367338766414) (lf 12819243175) (lf 12819243175)) (node (lf 1062962225558880396) (lf 1071953479075741744) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192107241)) (node (node (lf 10403094675) (lf 131954482970736) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 1080976068808933452) (lf 34638441930803) (lf 34638441930803)) (node (lf 581655) (lf 7674692308155511570480) (lf 581655) (lf 581655)) (lf 1711436585663037500)) (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 7674512142180183867400) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 1153049060707205182) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 1499303) (lf 1080958479173025822) (lf 1499303) (lf 1499303)) (node (lf 8486430125394151096454) (lf 1153018271025725452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3457359))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 12282290311) (lf 7822239229252087496734) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 7231979437793722482700) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819)) (node (node (lf 13490004101) (lf 3506559) (lf 13490004101) (lf 13490004101)) (node (lf 16040468623) (lf 138550008840312) (lf 16040468623) (lf 16040468623)) (node (lf 12322920481182758551566) (lf 1098976176351641650) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303419347177)) (node (node (lf 1220629) (lf 138550009159804) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1135020364117508174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 7231979457584931782704) (lf 2023641) (lf 2023641)) (lf 141304224768189)) (node (node (lf 12684894363) (lf 7084261376612771282968) (lf 12684894363) (lf 12684894363)) (node (lf 12819292319) (lf 828750301493657608) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1153049061109858372) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 9298059819944828796958) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769540) (lf 6936768483318561112078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507057823917)) (node (node (lf 1155085) (lf 900827138058944536) (lf 1155085) (lf 1155085)) (node (lf 167133284139057) (lf 8855392018564662329398) (lf 167133284139057) (lf 167133284139057)) (node (lf 5436465229) (lf 1098982773421408318) (lf 5436465229) (lf 5436465229)) (lf 16846348531)) (node (node (lf 14295408773) (lf 900827140743299136) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136281) (lf 116010289201200) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777877) (lf 8781713125362212110384) (lf 1777877) (lf 1777877)) (lf 17249050817)) (node (node (lf 1288063580368977934) (lf 1135001674298916888) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115557171377) (lf 1153018270757289992) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 1153055660864077932) (lf 15638241477) (lf 15638241477)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 900819992575541302) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1153018271562596372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584211047)) (node (node (lf 10671480971) (lf 107213927727134) (lf 10671480971) (lf 10671480971)) (node (lf 1089971177395601554) (lf 8855365002464456196160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16174948553) (lf 1099009161700474990) (lf 16174948553) (lf 16174948553)) (lf 139104664461525)) (node (node (lf 6715326495144419672198) (lf 1080973872671359048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4093992987) (lf 1044951123436044330) (lf 4093992987) (lf 4093992987)) (node (lf 1663131) (lf 7674701321951836094524) (lf 1663131) (lf 1663131)) (lf 3514795)) (node (node (lf 1581217) (lf 7527172385566955733016) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 1153029265873731592) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 954873083708735560) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 855777398426681386) (lf 130306155323595) (lf 130306155323595)) (lf 62129856913489)) (node (node (lf 5436219405) (lf 1134996726899245086) (lf 5436219405) (lf 5436219405)) (node (lf 16443187349) (lf 954873080219074632) (lf 16443187349) (lf 16443187349)) (node (lf 1098997070630109380) (lf 1153029267886997542) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466164312)) (node (node (lf 7969822186296669536392) (lf 113262784872526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2072765) (lf 140753327775852) (lf 2072765) (lf 2072765)) (node (lf 876645) (lf 1153051259596275772) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 1417381) (lf 954846691940007960) (lf 1417381) (lf 1417381)) (node (lf 8412670172895966150788) (lf 747685508469276684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257865) (lf 3457353)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 15637733541) (lf 7379562407478526738462) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 1153025967607234572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941613)) (node (node (lf 1006739467) (lf 878288798956634136) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 864791192066850870) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 140749837697080) (lf 114912858300559) (lf 114912858300559)) (lf 141303419314385)) (node (node (lf 1243039678052057092) (lf 900827140072210486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 1135039055815180400) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 8781505959779352690736) (lf 1728663) (lf 1728663)) (lf 141304224653501)) (node (node (lf 12684894357) (lf 7822131139562495524888) (lf 12684894357) (lf 12684894357)) (node (lf 35738356260913) (lf 936836692550746120) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 8707908152260916215888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880969) (lf 918821193455861790) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443769480) (lf 7674692289463813898254) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127590573)) (node (node (lf 11610988683) (lf 927831143637172248) (lf 11610988683) (lf 11610988683)) (node (lf 1581233) (lf 7527172407557188288576) (lf 1581233) (lf 1581233)) (node (lf 62127843418185) (lf 140750643003460) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 2080563219) (lf 927848738507571264) (lf 2080563219) (lf 2080563219)) (node (lf 1405189058262908952) (lf 17181179987) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777817) (lf 8707709977384637136946) (lf 1777817) (lf 1777817)) (lf 3187075)) (node (node (lf 105014032031887) (lf 7600878297068635340824) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197695649) (lf 7674674271766769500168) (lf 141300197695649) (lf 141300197695649)) (lf 15906676901) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1080963977670688822) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 7674728321559367811092) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666995278)) (node (node (lf 113810124955783) (lf 864780749256523806) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443187379) (lf 954868682172563520) (lf 16443187379) (lf 16443187379)) (node (lf 1745107) (lf 7674638258362913259556) (lf 1745107) (lf 1745107)) (lf 1135041812513980628)) (node (node (lf 31337759285257) (lf 109959216431171) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371881672730) (lf 140751649718314) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 8389369941) (lf 8707746011679214305340) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 352291) (lf 900803496411463704) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 9002947931467330224136) (lf 55531042086981) (lf 55531042086981)) (lf 16577781927) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 927853684967718988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 828759099197292592) (lf 130306155323589) (lf 130306155323589)) (lf 62129722695729)) (node (node (lf 1225023082331226124) (lf 109962706837576) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16443023509) (lf 7822347340931912024140) (lf 16443023509) (lf 16443023509)) (node (lf 729159) (lf 8707709972986590625834) (lf 729159) (lf 729159)) (lf 13872496542763149099064)) (node (node (lf 2080595987) (lf 116559172272212) (lf 2080595987) (lf 2080595987)) (node (lf 4362592287) (lf 6936606350433440595976) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 8781532989073698357310) (lf 876611) (lf 876611)) (lf 3424537)) (node (node (lf 15369347237) (lf 1134990677303558168) (lf 15369347237) (lf 15369347237)) (node (lf 5302181895) (lf 1071944681640542220) (lf 5302181895) (lf 5302181895)) (lf 1080992019110461640) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 8855301933377975222302) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 792721504877281294) (lf 114912455614601) (lf 114912455614601)) (lf 13429788193594314408036)) (node (node (lf 10403029131) (lf 107213927677976) (lf 10403029131) (lf 10403029131)) (node (lf 16040583335) (lf 900819989085880374) (lf 16040583335) (lf 16040583335)) (node (lf 1071971074416656582) (lf 1062952876890751036) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8892402629997261095088)) (node (node (lf 14295408787) (lf 1080971125167358006) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 950352989259120652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 8560226095687728234544) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153060609204256956)) (node (node (lf 103364831690900) (lf 819749700382408728) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047702576) (lf 7674584199774221926408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 1153052360450097232) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 9298086841542593069086) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7181279307) (lf 8560226076996030562318) (lf 7181279307) (lf 7181279307)) (lf 9298240007368016167084)) (node (node (lf 112711552835717) (lf 954870333587488792) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 900825486644019264) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 1098992669026058320) (lf 114912858317001) (lf 114912858317001)) (lf 68727329300565)) (node (node (lf 10671562903) (lf 1080971125838446656) (lf 10671562903) (lf 10671562903)) (node (lf 12953526455) (lf 950373881725190182) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 7010609525898806263864) (lf 680011) (lf 680011)) (lf 3260675)) (node (node (lf 855771900802154638) (lf 9297978751853001097240) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9445602264933595480224) (lf 7231979435594699227144) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892455) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 918839888643194944) (lf 103915728511141) (lf 103915728511141)) (node (lf 59929625468997) (lf 936838893184614436) (lf 59929625468997) (lf 59929625468997)) (lf 16175194343)) (node (node (lf 1006739465) (lf 900827138461597726) (lf 1006739465) (lf 1006739465)) (node (lf 12013838485) (lf 7600977402648716738632) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 7674701308757696561188) (lf 1744981) (lf 1744981)) (lf 974963)) (node (node (lf 84628054252196339615170568) (lf 954875282128011340) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 173731159212093) (lf 855787288863948860) (lf 173731159212093) (lf 173731159212093)) (node (lf 17248755873) (lf 8707800054874742849596) (lf 17248755873) (lf 17248755873)) (lf 3408145)) (node (node (lf 1400995) (lf 8855355973274968883224) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1153055654153191432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528037642343) (lf 3227973))) (node (node (node (lf 1677795335) (lf 3473789) (lf 1677795335) (lf 1677795335)) (node (lf 12819243179) (lf 1135019267827138636) (lf 12819243179) (lf 12819243179)) (node (lf 1062963875027697860) (lf 936845490254381104) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13577312605488510795824)) (node (node (lf 3422724115) (lf 116561320181844) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675118133396) (lf 8855392030659290234956) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 974931) (lf 1153019372953288752) (lf 974931) (lf 974931)) (lf 2072701)) (node (node (lf 221195) (lf 131952335061104) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 6493893499862860808200) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 8781587032269226901566) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 1324114368157466630) (lf 918828892587393054) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13490512007) (lf 6936768482219049484300) (lf 13490512007) (lf 13490512007)) (lf 7449960491) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 11879620745) (lf 7600959365160463040542) (lf 11879620745) (lf 11879620745)) (node (lf 128107668906181) (lf 936836692953399310) (lf 128107668906181) (lf 128107668906181)) (lf 132507057873069)) (node (node (lf 11476787339) (lf 864780748853870616) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 9298077847537477845046) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071970524325265550) (lf 936853186835775550) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852679219)) (node (node (lf 14295441557) (lf 1135014320695902262) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 950352989795991572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 1153035865627951152) (lf 5973385241) (lf 5973385241)) (lf 210014640652350)) (node (node (lf 1302559) (lf 927836091439497240) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 8707628889501600137224) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852564517) (lf 9003083092232709718120) (lf 7852564517) (lf 7852564517)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 1342130965958639626) (lf 1080950780041494558) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 855771900063236116) (lf 15772262603) (lf 15772262603)) (lf 9298240007367613317292)) (node (node (lf 2080497675) (lf 107212585238552) (lf 2080497675) (lf 2080497675)) (node (lf 11289920813158002606098) (lf 8855355995265201438784) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595529) (lf 140753058922600) (lf 132505178595529) (lf 132505178595529)) (lf 13724936103172250566740)) (node (node (lf 12282159251) (lf 1135014321366990912) (lf 12282159251) (lf 12282159251)) (node (lf 1515673) (lf 950362886877184042) (lf 1515673) (lf 1515673)) (node (lf 1728715) (lf 7674701319752812838968) (lf 1728715) (lf 1728715)) (lf 3326211)) (node (node (lf 10805829785) (lf 7822284261949826400280) (lf 10805829785) (lf 10805829785)) (node (lf 581699) (lf 8781505937789120135176) (lf 581699) (lf 581699)) (lf 7986798631) (lf 3244349))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 105564659974208) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 140748629737510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1974385)) (node (node (lf 5435940873) (lf 954870333990141982) (lf 5435940873) (lf 5435940873)) (node (lf 12685090965) (lf 9298077857433082495048) (lf 12685090965) (lf 12685090965)) (node (lf 102762089264516544363790356) (lf 1153018272770555942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 101715631349897) (lf 112163273244748) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559213) (lf 950373883738456132) (lf 12953559213) (lf 12953559213)) (node (lf 17181638816) (lf 8781695117560772362300) (lf 17181638816) (lf 17181638816)) (lf 3522833)) (node (node (lf 160535408844834) (lf 8855364980474223640600) (lf 160535408844834) (lf 160535408844834)) (node (lf 8412670172896167502018) (lf 7674485122781442850828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196226605860044900) (lf 3293511))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637135) (lf 1080980470345105492) (lf 11879637135) (lf 11879637135)) (node (lf 1062963875027648652) (lf 1098975076840013872) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419363565)) (node (node (lf 12013707411) (lf 11543707683) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9298239989218691383372) (lf 31339772796967) (lf 31339772796967)) (node (lf 974871) (lf 8560136023695180660784) (lf 974871) (lf 974871)) (lf 1711436585662906428)) (node (node (lf 10671579283) (lf 138549404860536) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 738678308946083848) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1153051259730493502) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 1368199) (lf 94568604172318) (lf 1368199) (lf 1368199)) (node (lf 1646665) (lf 1153019370537369612) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 3539279))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 8855256897381701435422) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 7674701295563557027852) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787)) (node (node (lf 13490135177) (lf 3539327) (lf 13490135177) (lf 13490135177)) (node (lf 12819194023) (lf 7527136373262611120182) (lf 12819194023) (lf 12819194023)) (node (lf 12322920481182758518798) (lf 846777895753318456) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507057856689)) (node (node (lf 46730922074131) (lf 138551552737404) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091763) (lf 1080980466855444564) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777815) (lf 7674701315354766327856) (lf 1777815) (lf 1777815)) (lf 139105067245805)) (node (node (lf 10403094669) (lf 7379409281792660979736) (lf 10403094669) (lf 10403094669)) (node (lf 105565935550622) (lf 846764700003172360) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 1153051260133146692) (lf 1925283) (lf 1925283)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 12416589961) (lf 7600977379558972555294) (lf 12416589961) (lf 12416589961)) (node (lf 7969930299079227113608) (lf 7674638246268285353998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091597)) (node (node (lf 5167489035) (lf 918823944382414872) (lf 5167489035) (lf 5167489035)) (node (lf 1450157) (lf 1080963974181027894) (lf 1450157) (lf 1450157)) (node (lf 62127843434569) (lf 936856485370658884) (lf 62127843434569) (lf 62127843434569)) (lf 16577880243)) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 103364831109180) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1153051258790969392) (lf 14564368585) (lf 14564368585)) (lf 17248952513)) (node (node (lf 10551816850382935736334) (lf 7084369463003828371480) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115557171361) (lf 7674647250169005228040) (lf 106115557171361) (lf 106115557171361)) (lf 15638241445) (lf 3195187))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 918834391085056054) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 7674692292762348781588) (lf 1679437) (lf 1679437)) (lf 7584211023)) (node (node (lf 113810124955787) (lf 819744752982736926) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685090995) (lf 927847084408291392) (lf 12685090995) (lf 12685090995)) (node (lf 1080978823360118984) (lf 140753461575790) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980549861)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 4228276267) (lf 1062965521945559082) (lf 4228276267) (lf 4228276267)) (node (lf 2056347) (lf 8707718990081450033212) (lf 2056347) (lf 2056347)) (lf 3547567)) (node (node (lf 12953329817) (lf 7600959361861928157208) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 8560226073697495678984) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1080973873275338824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 936842191719497770) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913457)) (node (node (lf 5436219401) (lf 1135014319085289502) (lf 5436219401) (lf 5436219401)) (node (lf 12684927125) (lf 1080973869785677896) (lf 12684927125) (lf 12684927125)) (node (lf 972894631594852500) (lf 7674638261661448142890) (lf 972894631594852500) (lf 972894631594852500)) (lf 13872496543863466164280)) (node (node (lf 7969822190145161576584) (lf 1135020368882270286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 5239505895649074839560) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 7674728344649111994430) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 1351813) (lf 9298113859841822457880) (lf 1351813) (lf 1351813)) (node (lf 1630279) (lf 792721504743063564) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3490121)))) (node (node (node (node (lf 548875) (lf 3473751) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 7527136360068471586846) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 7674728317161321299980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722712141)) (node (node (lf 2885787659) (lf 94568200822808) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 9298023804341949300790) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 855787294031331388) (lf 131405666967695) (lf 131405666967695)) (lf 132506789224625)) (node (node (lf 1243039678253408260) (lf 918841538581725238) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015642841239) (lf 950352988990685192) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 1153025970023153712) (lf 2023623) (lf 2023623)) (lf 1153060609606975676)) (node (node (lf 12684894349) (lf 8855148807692109463576) (lf 12684894349) (lf 12684894349)) (node (lf 35738356228145) (lf 1071944681372106760) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 8781695128555888640080) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 828759099600830600) (lf 9298077834343338311710) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443753096) (lf 8707709957593427836942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307497500845)) (node (node (lf 13758472331) (lf 927825091357073432) (lf 13758472331) (lf 13758472331)) (node (lf 1974449) (lf 7600959383852160712768) (lf 1974449) (lf 1974449)) (node (lf 5436448841) (lf 1044949473497514064) (lf 5436448841) (lf 5436448841)) (lf 66528306159701)) (node (node (lf 2080563207) (lf 954868685058244672) (lf 2080563207) (lf 2080563207)) (node (lf 12953526455) (lf 950352990869733412) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 8707718984583891894322) (lf 14564270233) (lf 14564270233)) (lf 3219847)) (node (node (lf 720663361889681550) (lf 7822239225953552613400) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7121298999747529801888) (lf 7674692286165279014920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16443547845) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059277) (lf 100067101835318) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 792723705108496420) (lf 59928551710733) (lf 59928551710733)) (lf 132507192090831)) (node (node (lf 13892706439) (lf 864777994370547742) (lf 13892706439) (lf 13892706439)) (node (lf 12685041829) (lf 9298113881832055013440) (lf 12685041829) (lf 12685041829)) (node (lf 1728707) (lf 8707655926492527198244) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 10330428896601853558792) (lf 109964249989192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414164371210584090) (lf 936845485086998576) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 8389369933) (lf 9002893916859104002108) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 417827) (lf 9298059816646293913624) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 1153035862943596552) (lf 46734412128261) (lf 46734412128261)) (lf 15503777959) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 954875282731991116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 846773497706807344) (lf 114912724033677) (lf 114912724033677)) (lf 62129722499121)) (node (node (lf 1225023082331226120) (lf 109964250415176) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 846777896962130068) (lf 8855365009061525962828) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 974937) (lf 7674701312056231444522) (lf 974937) (lf 974937)) (lf 16980599027)) (node (node (lf 2080595979) (lf 116561319755860) (lf 2080595979) (lf 2080595979)) (node (lf 532543) (lf 7674476113383164837896) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1153029269497610302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473689)) (node (node (lf 1368103) (lf 819749700785061918) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 140748226920460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925227) (lf 3440973)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 864777997927317534) (lf 15637880999) (lf 15637880999)) (node (lf 119311039013061) (lf 801728704132038670) (lf 119311039013061) (lf 119311039013061)) (lf 13429734148749317144652)) (node (node (lf 11476770955) (lf 819744752580083736) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 7822338321638029361206) (lf 16040386703) (lf 16040386703)) (node (lf 936862535504150670) (lf 1098981673909780540) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445818464106941382832)) (node (node (lf 10268876933) (lf 100066497855542) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 140751649472524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8707800048277673082928) (lf 1777753) (lf 1777753)) (lf 25636552814)) (node (node (lf 103364831690892) (lf 864785696656195608) (lf 103364831690892) (lf 103364831690892)) (node (lf 1441187619047669808) (lf 7010510420318724866056) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1153055658985029712) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432230536) (lf 8855392005370522796062) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167996939) (lf 1153035863346249742) (lf 5167996939) (lf 5167996939)) (lf 8855504637150434525356)) (node (node (lf 13758734477) (lf 1080953530968047640) (lf 13758734477) (lf 13758734477)) (node (lf 132504104607917) (lf 9298059838636526469184) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448525) (lf 140751448309840) (lf 14027448525) (lf 14027448525)) (lf 13724936103172250681444)) (node (node (lf 10268893319) (lf 105564055994432) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 950356289807319082) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 7674692312553558081592) (lf 679963) (lf 679963)) (lf 3285391)) (node (node (lf 10805829785) (lf 7379562404179991855128) (lf 10805829785) (lf 10805829785)) (node (lf 9445602263833815416992) (lf 7674701293364533772296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449944167) (lf 3506491))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 927847087897952320) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 140748495519780) (lf 51132458639373) (lf 51132458639373)) (lf 16175194319)) (node (node (lf 3288457229) (lf 918823944785068062) (lf 3288457229) (lf 3288457229)) (node (lf 16443138213) (lf 7822338331533634011208) (lf 16443138213) (lf 16443138213)) (node (lf 64327672045589) (lf 7674728330355460833316) (lf 64327672045589) (lf 64327672045589)) (lf 974951)) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 936852082156765244) (lf 12953559213) (lf 12953559213)) (node (lf 17248690337) (lf 8781587031169715273788) (lf 17248690337) (lf 17248690337)) (lf 3440913)) (node (node (lf 1466531) (lf 918817894920978456) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 720654015100207116) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642341) (lf 3260741))) (node (node (node (lf 1677795333) (lf 3506557) (lf 1677795333) (lf 1677795333)) (node (lf 11879669903) (lf 954876382243618894) (lf 11879669903) (lf 11879669903)) (node (lf 936861435992506508) (lf 1044931881311469616) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577312605488242360368)) (node (node (lf 82814444134824463330082835) (lf 131952939393136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098981675520786580) (lf 954875279242330188) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 679959) (lf 7674674293757002055728) (lf 679959) (lf 679959)) (lf 68727329366077)) (node (node (lf 1302683) (lf 131949449314371) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 7674485120582419595272) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 9002947961154144174142) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 10847144912192639614982) (lf 927836091842150430) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 7010555458514021908492) (lf 15503843527) (lf 15503843527)) (lf 7181262891) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 15637815461) (lf 7822320294045380313118) (lf 15637815461) (lf 15637815461)) (node (lf 119310502109321) (lf 1071944681774759950) (lf 119310502109321) (lf 119310502109321)) (lf 139104127639725)) (node (node (lf 13624270987) (lf 864774695835664408) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731336846) (lf 7822347328837284118582) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1712209) (lf 1044939577892864062) (lf 1712209) (lf 1712209)) (lf 16577896691)) (node (node (lf 1220741) (lf 900825483422728227) (lf 1220741) (lf 1220741)) (node (lf 1515577) (lf 116009483894820) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 8707908134668730171440) (lf 8120901705) (lf 8120901705)) (lf 210014640652350)) (node (node (lf 1288046537603203086) (lf 954857689203769368) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 141300197744825) (lf 6936768480020026228744) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 1153052362060709992) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 936836693356052500) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 2080497671) (lf 1134996726496591896) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 918839885153534016) (lf 12282388627) (lf 12282388627)) (node (lf 16174948559) (lf 1071986464424575084) (lf 16174948559) (lf 16174948559)) (lf 139104664576213)) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 4228358195) (lf 950363986388828202) (lf 4228358195) (lf 4228358195)) (node (lf 2056403) (lf 1153029269094957112) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 12953329823) (lf 8855301930079440338968) (lf 12953329823) (lf 12953329823)) (node (lf 614467) (lf 1153025967338799112) (lf 614467) (lf 614467)) (lf 6912794663) (lf 3277117))) (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577741) (lf 1135012670757371968) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 792727003643379754) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856946281)) (node (node (lf 5436219407) (lf 1080953531370700830) (lf 5436219407) (lf 5436219407)) (node (lf 16443220153) (lf 8855365006862502707272) (lf 16443220153) (lf 16443220153)) (node (lf 102762974726248130400632852) (lf 8707709970787567370278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928259766)) (node (node (lf 6789122479188201341064) (lf 1135019267223158860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123837) (lf 140751649931332) (lf 16980123837) (lf 16980123837)) (node (lf 17181573280) (lf 9003056046445689634876) (lf 17181573280) (lf 17181573280)) (lf 3391763)) (node (node (lf 1315106069256880132) (lf 927825094175735832) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 1152999579327774732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282160193960349040712) (lf 3375433))) (node (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 16040468647) (lf 116559776251988) (lf 16040468647) (lf 16040468647)) (node (lf 1695823) (lf 140749300826160) (lf 1695823) (lf 1695823)) (lf 141303419363561)) (node (node (lf 12013723795) (lf 11544060024) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1135019264605880396) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557378146326) (lf 8707709976285125509168) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1711436585126035516)) (node (node (lf 10671579275) (lf 138551552344184) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 747685508200841224) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1153055657777070142) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 1892519) (lf 1135001674701570078) (lf 1892519) (lf 1892519)) (node (lf 57729796874309) (lf 7010609501709550452748) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 12416508069) (lf 819742001653530654) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877828) (lf 8560145011103226118156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846250155)) (node (node (lf 900803497552822404) (lf 107215269134371) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11476983951) (lf 7822284278442500816950) (lf 11476983951) (lf 11476983951)) (node (lf 12322920480632667160590) (lf 855785095008075832) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303419347153)) (node (node (lf 46730922074117) (lf 878307492667850806) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957927) (lf 9298239993616737894484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 8560145030894435418160) (lf 1728711) (lf 1728711)) (lf 141304224719085)) (node (node (lf 12684845197) (lf 7526983234382605828120) (lf 12684845197) (lf 12684845197)) (node (lf 1581121) (lf 855771899257929736) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1153052359644790852) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 15637881009) (lf 7822338308443889827870) (lf 15637881009) (lf 15637881009)) (node (lf 8560226109437932765320) (lf 1153018271159943182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091565)) (node (node (lf 5167489029) (lf 918841536568459288) (lf 5167489029) (lf 5167489029)) (node (lf 12953460909) (lf 9298239977124063477814) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 1044942876427747396) (lf 5436465225) (lf 5436465225)) (lf 16846315699)) (node (node (lf 2080579607) (lf 918841539252813888) (lf 2080579607) (lf 2080579607)) (node (lf 1405158271937331224) (lf 116011631378500) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564368537) (lf 1153052358302613552) (lf 14564368537) (lf 14564368537)) (lf 141304157569216)) (node (node (lf 105014166282391) (lf 7379517368183718068248) (lf 105014166282391) (lf 105014166282391)) (node (lf 141300197728441) (lf 8707664918298619166728) (lf 141300197728441) (lf 141300197728441)) (lf 16443613413) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 927841590339813430) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162635) (lf 8707709960891962720276) (lf 59928820162635) (lf 59928820162635)) (lf 7449960527)) (node (node (lf 13892706443) (lf 878301993499017246) (lf 13892706443) (lf 13892706443)) (node (lf 12416606373) (lf 9298086860234290741312) (lf 12416606373) (lf 12416606373)) (node (lf 696403) (lf 140753864228980) (lf 696403) (lf 696403)) (lf 16980549845)) (node (node (lf 31337759301653) (lf 109959216431139) (lf 31337759301653) (lf 31337759301653)) (node (lf 3422904347) (lf 1071972721200316458) (lf 3422904347) (lf 3422904347)) (node (lf 137453047988378) (lf 1153025970828460092) (lf 137453047988378) (lf 137453047988378)) (lf 3178761)) (node (node (lf 303139) (lf 7822320290746845429784) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 8707800026287440527368) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 109962706485320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 1098971778305130538) (lf 130305886871749) (lf 130305886871749)) (lf 62129856716849)) (node (node (lf 1225023080049508360) (lf 105564660326464) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16443220133) (lf 9298239987019668127816) (lf 16443220133) (lf 16443220133)) (node (lf 1098997070630109332) (lf 1153018273038991402) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496543863466033208)) (node (node (lf 7969822190145161560200) (lf 1080980469741125716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 720652915320127496) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8560172060188781084734) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 1876133) (lf 1080947481506611224) (lf 1876133) (lf 1876133)) (node (lf 5302198343) (lf 828750301762093068) (lf 5302198343) (lf 5302198343)) (lf 15638241481) (lf 3539273)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 7600923336363444011038) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147973) (lf 1153035863212032012) (lf 128106595147973) (lf 128106595147973)) (lf 62129722662989)) (node (node (lf 2885804043) (lf 94568939978776) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 7822320307239519846454) (lf 16040419471) (lf 16040419471)) (node (lf 113813078204559) (lf 882808891795603516) (lf 113813078204559) (lf 113813078204559)) (lf 141303419117745)) (node (node (lf 10268876947) (lf 927848737836482614) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322675) (lf 936823494854443016) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 7674728336952530599984) (lf 1630359) (lf 1630359)) (lf 1153060609606910140)) (node (node (lf 12684796045) (lf 711652312061558808) (lf 12684796045) (lf 12684796045)) (node (lf 35738222010417) (lf 140748226887688) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 8781713142954398154832) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230564) (lf 7822347315643144585246) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 7674701296663068655630) (lf 1663051) (lf 1663051)) (lf 139104127393965)) (node (node (lf 11610988677) (lf 927848735823216664) (lf 11610988677) (lf 11610988677)) (node (lf 16174817457) (lf 7822320312737077985344) (lf 16174817457) (lf 16174817457)) (node (lf 7583965261) (lf 1062963872007028816) (lf 7583965261) (lf 7583965261)) (lf 68727597867093)) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 1515703) (lf 950373881590972452) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 1153035865762168882) (lf 761931) (lf 761931)) (lf 3227907)) (node (node (lf 855771900802187414) (lf 8855256894083166552088) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9445602264933595545776) (lf 8707709954294892953608) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443547813) (lf 3227961))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 1135007173199233078) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162629) (lf 846766900637040676) (lf 59928820162629) (lf 59928820162629)) (lf 16175194347)) (node (node (lf 13892837519) (lf 878307491057238046) (lf 13892837519) (lf 13892837519)) (node (lf 12685041813) (lf 1080969471739166784) (lf 12685041813) (lf 12685041813)) (node (lf 1990867) (lf 1153018272636338212) (lf 1990867) (lf 1990867)) (lf 991351)) (node (node (lf 10330573011789929414664) (lf 1135017068199903304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 950373882396278832) (lf 1548349) (lf 1548349)) (node (lf 17248755921) (lf 1153029269363392572) (lf 17248755921) (lf 17248755921)) (lf 3293453)) (node (node (lf 1351843) (lf 7600977376260437671960) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1153049057083326472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 1080976072298594380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 855780696961564720) (lf 130306155323533) (lf 130306155323533)) (lf 62129454063665)) (node (node (lf 1225023082331209736) (lf 113262785298510) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1098981675520901284) (lf 927853681478058060) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 729111) (lf 8707718980185845383210) (lf 729111) (lf 729111)) (lf 16980599019)) (node (node (lf 253979) (lf 1135023667417153620) (lf 253979) (lf 253979)) (node (lf 35738356211743) (lf 1152998479547695112) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 8560226103384309628990) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 1324087979878400006) (lf 864785697058848798) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13893181639) (lf 7010501415318493364236) (lf 13893181639) (lf 13893181639)) (lf 7449976939) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 15637733513) (lf 9298023791147809767454) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 846764700405825550) (lf 128107132035269) (lf 128107132035269)) (lf 13429788191944845590604)) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 16040583311) (lf 8855355989767643299894) (lf 16040583311) (lf 16040583311)) (node (lf 1071971074416656526) (lf 140750106132540) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9445818463007429755056)) (node (node (lf 1253525) (lf 107214598504502) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651925158) (lf 950352989393338382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 8781587024572645507120) (lf 5973385289) (lf 5973385289)) (lf 25636552766)) (node (node (lf 103364428988556) (lf 900814493675225112) (lf 103364428988556) (lf 103364428988556)) (node (lf 1441187618913452080) (lf 7674593206973476683784) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 8781713156148537688168) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 1044936280432214152) (lf 954849990474891294) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7181295691) (lf 8781695092272004923406) (lf 7181295691) (lf 7181295691)) (lf 9298240007368015970476)) (node (node (lf 918828891447050372) (lf 1080971123154092056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174817457) (lf 7600977398250670227520) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595533) (lf 1062977066146562152) (lf 132505178595533) (lf 132505178595533)) (lf 13724918087124272316500)) (node (node (lf 12282175639) (lf 107215269593152) (lf 12282175639) (lf 12282175639)) (node (lf 1581241) (lf 950357389318963242) (lf 1581241) (lf 1581241)) (node (lf 614427) (lf 8707709980683172020280) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 12953329823) (lf 7527136356769936703512) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 8560145008904202862600) (lf 1597507) (lf 1597507)) (lf 7047274535) (lf 3178813))) (node (node (node (lf 1006706695) (lf 3342709) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 954868685662224448) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 792724804620124198) (lf 59928551661581) (lf 59928551661581)) (lf 16040911055)) (node (node (lf 5435940877) (lf 918841536971112478) (lf 5435940877) (lf 5435940877)) (node (lf 16443138197) (lf 8855355999663247949896) (lf 16443138197) (lf 16443138197)) (node (lf 64327135043605) (lf 1153029267752779812) (lf 64327135043605) (lf 64327135043605)) (lf 974903)) (node (node (lf 10330573028832560971784) (lf 1080976073842098252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581245) (lf 936853181668393022) (lf 1581245) (lf 1581245)) (node (lf 17181638864) (lf 1153035866433257532) (lf 17181638864) (lf 17181638864)) (lf 3457297)) (node (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 6493893502061884063756) (lf 117111478853765) (lf 117111478853765)) (lf 62129454227529) (lf 3293509))) (node (node (node (lf 40133852209157) (lf 3539325) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040468651) (lf 113261241368654) (lf 16040468651) (lf 16040468651)) (node (lf 1062963875027697804) (lf 1062946279820984368) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13577312604388730732592)) (node (node (lf 10134659219) (lf 131952938975299) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298113888429124780108) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 1153022671488221232) (lf 974919) (lf 974919)) (lf 1711436585663037532)) (node (node (lf 1269907) (lf 131954482544752) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 1152999579059339272) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1153035866567475262) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 10847144912192639614982) (lf 954857689606422558) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 7674638245168773726220) (lf 13893165191) (lf 13893165191)) (lf 13355938164705535279146) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 8855337962174994251806) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 140748226936846) (lf 128106595131529) (lf 128106595131529)) (lf 130307900154029)) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 8855364996966898057270) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1062953976402378814) (lf 44535523156041) (lf 44535523156041)) (lf 16846332147)) (node (node (lf 14295408773) (lf 900825489529700416) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 116009618112550) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 8781695110963702595632) (lf 5973286937) (lf 5973286937)) (lf 17249050865)) (node (node (lf 1288063580369010710) (lf 1080958478770372632) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 141300197744817) (lf 7010555456314998652936) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1153055660595642472) (lf 15906709733) (lf 15906709733)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 1134993975838441502) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 7674584206371291693076) (lf 15772278987) (lf 15772278987)) (lf 7584211051)) (node (node (lf 5301723143) (lf 1135014318682636312) (lf 5301723143) (lf 5301723143)) (node (lf 16308953267) (lf 9298077853035035983936) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 1099008062188847212) (lf 14027432137) (lf 14027432137)) (lf 16980549875)) (node (node (lf 12282224791) (lf 954873083104755784) (lf 12282224791) (lf 12282224791)) (node (lf 4228358187) (lf 950367284923760682) (lf 4228358187) (lf 4228358187)) (node (lf 1728667) (lf 1153035866164822072) (lf 1728667) (lf 1728667)) (lf 3449251)) (node (node (lf 12953329817) (lf 864774699392434200) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (lf 16040927463) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 918844286689706056) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 801734202898137130) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946257)) (node (node (lf 3288440841) (lf 1080971123556745246) (lf 3288440841) (lf 3288440841)) (node (lf 12416491669) (lf 927851482454802504) (lf 12416491669) (lf 12416491669)) (node (lf 119311307415701) (lf 7231979452087373643814) (lf 119311307415701) (lf 119311307415701)) (lf 66528440295481)) (node (node (lf 7969714099905612644488) (lf 1135019269370642508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548461) (lf 1071972723750453328) (lf 1548461) (lf 1548461)) (node (lf 140751985574048) (lf 8781713131959281877052) (lf 140751985574048) (lf 140751985574048)) (lf 3178773)) (node (node (lf 1315106069256880132) (lf 9298086838244058185752) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412634141899923931268) (lf 7010429357724455305228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757368004680) (lf 3408201))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243151) (lf 131952939040880) (lf 12819243151) (lf 12819243151)) (node (lf 12322920481182758551622) (lf 846774597218435122) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 141303419363537)) (node (node (lf 12013756563) (lf 11543707715) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 954876378753957966) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 8781496952580097933360) (lf 1777875) (lf 1777875)) (lf 141304224768245)) (node (node (lf 10805797013) (lf 774706007527112728) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372703) (lf 792721504474628104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 12282290311) (lf 7084369466302363254814) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 7674692288364302270476) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p28529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72417e85b903e1394672880391742394e04a809b1be139463ce80391742391c72286051b4e0a8a722c1e31c89391e0f18e469c9f0e845e64e319c86016c5da885503e523de47b86051c9d23de1038b97039208845e2803917422f2433281e305b20b841638bad17962e942c7869b1c9e17fc5e386930dea23dc7184e4f85b22eb41638ba5067a2ed40f180391742073c120828b012a37c2726c8590f75392e0e481f103e60bfc02d8bb505162dd242ac5b910a9392604a8e478bfe39160e782409c87072417e81f103de16e402d8bc9051e2dd26f9c6f30c662f3432d867b0d062f245e286e11be539061428b969c7f02540c38df5048238f630385469c77134c26b8bbf1c730efc71bc47107c50f4e1dc859909ae0f4a71ac2e717951e8e39587a305751dc643387a28e8b1d143b84e33858e2e9242ac28d17911ce635c810b0e7221523e9c7d3173138c62f785b50c2615b441a8867104138be19e8bb49c5b2db404685ab175a2f2c01c8ba1020600d4178835301520cfc37980d5088a2ed45e68b8b16ea38b434186309c5b2db45bc8035039e2c442c18e2d09a6135c1f18bbe9c5b160c2c0810b01e20b0c186830f0aa6095c715c06d0a2538a61df83e280df01bc2894e278faa389641f88529c470a4c5da4e21851637ba70fc8690f3d38761a08bac9c3715b43c688691045386639587950475385e5e48e15852e2dd241ec73d1079384e433878a9c2320d430a4e0f888a02a2704c67b17991e3e398878e904f15b439e88269c0f18c4702c5fb0bfa151a6ffc78b10ce1e72216c78d10d21e5a01cc0391c1200e42168851867e0d145d28761859a2eb2216c271173100e601c8bcb0ec221445da803917960cf4216485180722f2c1738bad04e62e6416a87d28ec30b9c5d6442d85aa2e9201ccb97085a00e410e8bc48e6b38343a540398072381c5d28dff17560bf45da82cd175a07242db87350de61bd45e38bcd0b561a2431985ed0bfe2e6413f8b75011e37b43c6872d0f2e08ea39acdff17561b842c78e0516f216dc3b085df07f61f3c35d88530e6a1f54355885100a2383c5df4051877e01442d883de9c1f38145bc83fb0f9e37fc5d586e10d562c441e284e9007229f2428ce0516f211144288bbf077200f41e948519c0a2c441df80510b6238423e7c4d309ae2efc3dcc3bf00a216c41f047619bfe2eac370858f1c0e2e947028b79105220ac395872d0f161d843dc883710a21aec35a84d309ae15a45df83bf00a216c41f18445059a1f3c30b8bc68f9f2eb42388b6d06a600d45d585b703920c7c084800903e510b65cb81c91c0a2de46ff8bab043a2f142c786e10b6e10b426984d7177e0efc02885b107c20fec2ef8e0f105110b65cb821d178a16dc6ff8bab0dc2163c3558e0516f22c443e78bbf077e01442d8842d0bbe0fec708c3e10a46139a216c1c9105220ac395872d0f161d8421680011c211f3e10e8bc50b6e37fc5d586e10b1e07247028b79007a1f3c32d85db105220ac395872d0f161d842168e118012042a3e7ce0516f200f410e8bc50b6e00e46ff8bab0dc2072470783b90b1e1f3c414884f07a6176c35d84450c221bcc31b8bc68ecb07240f847398e721d92707c72b0f1607c2706c8670f29381e6ff8bab05f6072434d8e0516f203cc15d87a50e5a1e3410e8bc50b6e07c2702c0391c0e2f1c2d5821d05ca0b4c1758bc5175a2e945e5858f1c0a1bcc5e686890c6617fc1a08b989c171e3443487a49c1309e45da4e058d3607346ff8e051755381e6ff8bab05ca0b4c1758bad174a2f2c37a81cd0d36164c702c205043a2e5c5e282fb0dc21ad4427872b0f161e8c216859580120aea12bcdcd032d00e601c8bbf0b62095c5e38253175a09545b68243173207a42ca8341174a0b545e5859317961bd45bc8035011a17c45888e050c2e02a441d874f903a1d3a702c3bf088a0f7c1f18e038a4a139a2cac2d30fa500e612a8b6d04862e640468257178e094c5d6859508ae00e43e9c341174900e601c83b905a60b545bc8bcb09ae02a41e9874d10b21f4a700c08d015137fe16382d9174a2eb41a0833d173209cc5da4dfd907237ee42c87829bf3165c6fbc03b03c137d6304809f048137ce2da85da9be32db46f7c0d516e918ee291855884c7098c31bc6370ae218ea6f6c1cb00b607ca6f5c7511bd321ec3b94aed8b7e36c256bcaed1bd22b5c2518adc9bd312bc2548ad295db12c425684a715d92f061dc803f07a60f3c5e083fd09ae2de25e0cbcb07fa2f026f3c235045a16942f54de586be07a408e82f49bc705e404f85469bc31a842d086ca9bbf0d5c19b83b49bbb1b3c3748ddb872a1d0e42f88610f891d0643188650e821d0c3f1876f081613e40a94dd990c6375e42487e29bab132c29185129ba712d421c84949ba305d40d64ccd999a113c6654dcf8a26151c35186dc885b16dc0fa4427885a140421346018c0618042a34dcd82ee05e40154dcb8a5a05926e4c86f0ffd371e218845a9b8b110424d4dc389f61c5a6e0c3ef087212cc24a4dbf897236f61f784989b770fbc25c84949b7312fc2ab4db78ee621ec3b34db582de06846d9c71702cf1dec40f888282bb059c282815c9b6316842f54daf8c3a18ac2c54dad8a420c8c3734dab82ea06ba6d4c12f033d369e5e48bc70cc22e8204bc093012e151a6d2c1c703b9) (ReplayFast.packedGroup 6 0x2eb20c7c03b006e2de40c78b6c8beb00e45c9834305962f2a2f6c5a700722e4c016803f007600dc5df8b7916da0efc2708e368687071c2cd81da849f2e5c18e82b903aa00e45c981c70f161e5416482c505962de45d68bcb007607643c188591072093c5cc833f06862ed42f685f50de62f3435a8bc90e7f16e42f9873e8d6b0e7470487268beb00e45c981c7007607643c2883f10a6166c58787a3047615942b485f503e207cc35a86b900ba1b4426a83010a721ea443788148f4700e45c9859b038e001c04681f316da159c2db86b9178a135c2cf874b977e013471d45ed80722e4c2cd81c7178e1bd42f885ed0f45093e01c8b93038e2eb401d81d90f06216441c859b049e18142ff8e0b0f45093e01c8b93038e2e845d6803b03b21e0c42c87bb0e9a1e04434879f0f4e2db406a8b75013609043a5826f051e2ed45e4838b0b720a8c0f98665000e2f142cf824e8f4f00e45c981c7174200ec0ec878310b21eec41c859b012a09041288bc70dea1e8c1468bb507160d4a3d1cbc71792369c3b0c5ef0c251d2e7108ba08e7b001c0f9424f80722e4c01d828b048209445da824f16da2eb41c5835301520a8c37984450e5b196c318472b806e081a2d2c33f17590be6292851284431dfc01c8b93006e00e45c98207838e0762044c1c70b22078201cc08910aa2e6401c85f3179215941038bab0b4a2eb41668ba504420be471145a590aa2e642d287308b571cf442b45a5811221545cc80390be60a4c5e445958cd60a8a01cc08904162f1401c85b517921654711403980722eb416685a51749088642a8b9903960b941738b79179603cc34d87a304411696044820b178a21545cc81cb05ca0b9c5bc8bcb0d36163c110872b0f2a208411d800d0ad9088604482071756082c5e286e10b1e20a442785df0d6e0fec3e740398112082c5e28207175600e45d0838f04420b545e5858f0dc216545da85a51792199415185db0f42216441645a5852602222cac85510a22e62110c8550fa5022604482c7174a022442a8b9906820b645d6408990aa2e5c5cc81cb175608840448ba505f607c43c6872d0f4a387442a8b9903960b945bc80f305761a6c71a408990aa2e6404488511769022601c8bab174216541108855172e2e641668bad05aa2f2c0448bc70be21bd43d3873e811300e411a85a5011217e433c81e30c6a08d42df8659052e37046f3408983c6088401c82350b4a2eac0448855172e2e645d08b11179217cc2d582cd0e7e1cac3a5875f0f3a1edc15188f71b4e079416982d516f22f2c7168e3b016e295c23884e88e7f072c3c5879503e616ee003823a8b5700e45d08595871e1d82194c38f054508860f1856710aa2e5c5cc81cb04420ca45d682cd05ca2e945bc859501e6001c6f74329972e16e45e4856510aa2e640e58329047621440478e1517690ca601c8ba117560e3c1108b970b7216ec2de88551732072c58787950f2e1cac39687ad0f1a0ca419381ef0a42017427e880b0e7e21fc42887188443073c01c82350b4a2e5c2dc8bc90b6615945d588551732072c5d082fb05fa2e9416682d5175a2f2c1c7822100520b042c585f9178e1bd42d5823b0f2a1e9e39587b706a516ae5da8bc910aa16ac5cc422190aa2eac2b08565172e16e45e482fd176a2e640e582210e561e542f6c23b0b57023c70a422180722eac11a85a5172e0bec5d282cd175a0b545e582f70f6e20a46f940898112088471940898b5608845d281e30046215401c8b971732072c5d582350b4a0b3416a8bad179602243ca872b0f6e20a42f685610b722f243d38b7500b607bc17b8df380722e841c781cf06a61bd41618bc70b0237ca3d3c85517320a5c398c33f176917b601c8ba1175608845d28013046a0b345d6838f10aa02243ca872b0f3a0a8c3db875f0e960b4c5bc82d50b562e5c5cc81cb03e237b417e8b75176a024414b8e2d1b4d02262d5808910aa2e5c5cc81cb047621442b285f3176a37b470b45ab84422e940f180890026215401c8b9903962e843c5878d0e561cb43a5875f0f6e20a442787970476158c2b485ed0be22f1c2d582c705a60b3416a8bab046a2de45d68bcb071e37cc7168e3b0d7108860448855172e2e640e582210f1a1cb43cb87a504760d042b48bad05ca0b645bc8bab01e60bec15d42218112165442a8039172e2e640e58ba103e237b417b82fb05fe2dd45d58bb50186088414b8bc5179219942f9823b0f2a1cac3ce82a3070e0e122cac855172e2e640e585650ace16dc11d8bc50f2e1e64110872d0e622eac3c687a705f616540f74e418f321e3c6f64e0b8dea2f1a6f7c2bb1c1607ba47bce4f17151ca6394800e90ab00e45d088f7175637bc1c7838d175a2ed417282e7059a2de45e58ba501e61a6c0e68e41172e0bec15d87a50e5a1e3442a81f09c8323dc5d58039174237bc1c68285176937be6f78bb51c8200e45d08e53039237bc5da88f7175600e45d0828d05162dd4718878b0e561e741518e471b4d37be47b8bab1ca21cac3c58def1c862e5a6f7ce551bde078c724820b178a00e472b8ba09c9307e45254def84162f1472a81e311ee2eac01c8ba105f22e9416a8bcb0dc20a1c6f78e49178e19ac53f4def96da00e46f78ba09caf0a243328bc89cab00e45d08e531ca21cac3c58e4511ee2eac01c85ff0c0a2f24349820b172e)) (q (ReplayFast.packedGroup 6 0xa1c00281d91be22e820ecc241176a002c5d283451732074c19e8bad049a2c4471f400d84822ed40058ba5068a2e6401c8b93038e2e5c17f81d916ea0a3c5e485b9001a07c20ecc03917262e5c0058ba504822ed417f81c700b600340f7400584822ed40058ba500722e4c0e381d91796166c34d8345173209d4138827716ea2e5c5e4805b05fe16e40fb878b0f1a219c434877f0f4a0aec00281de83b3098c434878103b1098e3c6826317560b74139426384822ed40058ba50c2e098a139cbad00162e941208e2e84c70d145cc424180722e4c0e38241172e0a14149829117322f245ba873d0f3221643c181d8848309041318b988483002c5d2828d179216e4725800d8b4a1e2a005c0391726071c0058bab03b21dfc433878b001a2e5c1208bb504e62e641458e3116e909ce1208bb5001a2e5c131c1d90efe219c01c8b930e7e11a470b4241801a2e5c0ec877f10ce1e543c5800b175600e45c981c705fa390c0f881ef173215942dd4015809200aa006c00d176a07643bf88670f2a00e45c981c7050a0a4c1488797173100360ec877f10ce1e5401c8b93002a2e840e3800d16da03545ba8295050e2f245cc85f3059d003600a8ba100162eac1c681d90efe1e043c3886710d220743ca879f0fae0a8c1208b9904c62dd414a800c84c707643bf88670f2a2e2c2fa818d1759090600a81d50512369c119c5ff012a0944120400d8cb62e8401c8b93038e2f246d385f3067e199411d8bad178a2f34001800d011a17142cf870b16da17ac13183fb088a11c45df859d079d07863b3814e831f0bf42dc8634802b00541398b9900722e4c13c827f0bda2e5a011ce4d0f0500565da800b175600545d681d90efe219c3c5833f03c1005601c8b93176a008c5e28591001608cc0c7877f10ce1e5400a8bc700722e4c0e3827104f62e645ba85f10e950b3e046823a802b00e45c98bb500462f142c8818f0f0621643a6800b046600541388b99059e2db401b808d179a1a243858e0f0c6d0b3e01c8b93176a008c5e28591031e1e1c40e87d7002a0b441678bcd16221a24385863707c6061c108c5fb01fd063e01c8b93038e063a011c00b175608445cb82fd0f6e2eb439880391726071c0f881ef0b72016c01147b780162eac0ec877f10ce1e2c19f8e4317311cc63c588670efe00e45c981c705a20b3c5e58b790b3637da2d2c8670efe07620c7c18f03bd078630b8b98802b00540058bab00722e4c0e385a503c22e622d2c03917261cc42d28b968e632eb413c87308f2f2f245ba873d8be61d2a0ecc0391726071c0ec40158e7a00545cc45a58b4a09fc2f6cb7508d3016c0e385ed03e615842b281db08d21d2a2f6c1c70f161e3443388690efe1e5c0ed85630e9516965da80150b4907660ed834303b2165c5e585ed178d005601c8b93038e096c12c8bc7002a2db23d3c0690a251e8e41f87bc8e97023c11d473d80162eac01c8b93038e07861238245178e2db42cb803703c21dfc433878b0c2d18d60e381f08c2f09c41398b971c862ed2234ce0d0efd0f8e01c8b931796166c31986370b52167c2228bbf17822f12127c81d0fad0886709877e81ff11a42a3402397920a0c5ba40158be2023470c8220801700e45c982cb1796166c1648b7900760b145d6824f03aa071c0f0877f10ce1e2c31a800b002a0b0c17b8305060e2ed45cb833f173202543db860504ea2f245ba85b900b607da00ac0391726071c2cd803b03c21e1441f876303aa03c407f810b00462c441f1801517310f8e12287b71bea38f200ac4d7177e00e45c981c70b3600ec0f0878310b220e400a85a30b522f145e386f50ec20cfc5e482811769005626b8bbf09a600a400a80391726166c1f18e3b088a2f1c37a85f10c2d002e0058b6c8d0317042c5400b85922de431a80391726071c1658bcb0b3600ec0f08785107e1d8c12781d5044e08341978bc5172e0b0c00a802901e2042c26b8bbf09a616dc01c8b93038e166c01d81e10f0621643a6878110d220ac3bf88670f161cf4054844507c60f742d483fb178e177c2ee86ad001518d601c8b93038e0b2c5e5859b05922de401d81e10f0621643a68839058a2eb412781d50ae616042c386990d4e089c1068bc5172e2f3434087a3178e18d437986310c661114123825d0f4d18d60ea824f05922de41628bad05962f2c2b985810b0e1a643538227178a08345cb8bcd0f462f1c01c8b93038e166c01d81e10f06216441c86810b6e1e1441f88530e9a1dfc433878b0d721d2c5b6873d0152111415286348e7b00e45c981c70e791d2e26b874a8f4700e45c981c70b3600ec0f0878310b220e42db8785107e214c3c0886910562c4437a86b909a6135c5df87a300162db402683e3088a185c04b85f117321ede1228240801700e45c981c7007607843c188590b6e1d343bf886710421e2c3db800b000e15b430680a88f6f16dc01c8b93038e07ca3d1c5dd0c320fec22283da8ec319743b0468180722e4c2cd865b0d021a243d147a987e600aa3d3cb6d1c022e623d1cbc9178e1bd43b046b58772135c1e845f5811e1e8a127c24f042a1e9c5cc86b50bea1dfc43387950f46023c5ba82910e611e9e5e28ba1049e0a241428bc9176a19941628bad0bea0e2c3c08e1f05451e8e01c8b93038e08ec2f9833f1c462f22127c24f10ce1dfc2fa46b5858a) (ReplayFast.packedGroup 6 0x10bc3058476862b07e418a484988c6151a420c5a307b520fe0f381e51c5120de1f784229067010c02384e490630504412c0670a25208e09d802a8e83147c3a0482182de397a1ccc1bf0731207e1bc8db483bb16740ee47618b1a1d823a5c1c90e9520760e38df883df07240f742bb839a0aea0f9c1c903e508ee0e5823a879f0ee41e743d187720f420edc1c703b5137626384dc89b3131c26c480f903e203a3aec81f0eb91d6640f87588fcb207c3f2472f90b21cba3d7c8590f5d204e43488128fa321a43e8478190d21e0240dc869106d17de42485f68fdf21243f7475790921d5a3edc8610fb52066430885e901721bc40540f590de03d23f5c86f0fd5203643d880c8f6321ec3d847bf8f7e210240bc7bf10611f663df87d887db20741f64749903a1d223b1c83f0ec515b6433856c8e53219c39445f7906617da2b6c8210ad92056412856c9027208c2b64539903614e2408c8170a71203e40c8538901b204c29c480b902a14e227ec80d09f9202640884fc8fb7202c27e475d901e13f239dc80909f90fb63ed83ec81eb1d7407a400f8e76003a399c733001d1cbe397800e9d6f1b3c72cc16f1cb13ad62db81f5839207d2271c52509c53ace0ba81b5026606ba6d6c6d11b5937c60e08df08483132c12043d3807a0f4a39ec1cb0e790f6e1df83da87c30efc1f046a9899e1aa2080c4d1020113a626584e889cb132c27244438786110a1eec3bf07b90f7e1df83de87f30f041fc42c383aa0b0a738c5291ce1383e0db8e0e8467074c1194db98a5236e2758c02b0f1604c40af4eaf80260342756c10303213aae1e384089d530674753c53709013a9621c84769d47201c3734ea18996139a74fc34f0df5139e355812109cd3a7609483029c9b132c0908e4c8c43188436287129d3738dc3ba4e71897e15623f0ce710fc13a6643a87f1903e1fc274bc7cd10e9185e1f38dc70812185c3f547e3909213dc3f1840a9cbf049c72f4e9582aa07643744e93896a11ca436c86d0df53a46093819e9d1f1dac0aa4e8d84c60e52745c10302c11dce27787729d131f041c94e878dde1bb42c54e858a8a1c42741c8610fc13a0627687a49cff1c7c2ad4e7d8dd2216c43cc87b10f21c5a3d9c87b10f2369a2e6c5cd0f6539ee36886e89cdf149c7374e7982ae1f72730c7170e2a0d9c3228e610365136e26384da9cef14ac0dd855a8ee70e543e087c510f621843b9885f033e13ec3744e7587ce102a739c1570ea139c643088448e6f003c40e87369cdf1b1c5cb4e6d898e040c26e4e679bae1db2402c6e90c8a399c43147cd903e20123adc7cd0eb51fce0a6876b0ea9055e43d87f2829b055c277814c9cd71c7c71a4e698ed61f12271c4cb09c507de26581f69ccf19d4423c849108d39963e08394972f132c5cb4e638c8a19d26dec4bb1b7939860678a549cbf1b3c72c4e5d864a09ca436c6e7062f0c5c436427386d6049c1c882730e7d396e3b787c29cb30de46d948539c7a1b9a091c12310a5395e2ec840a9cab10e42a34e538162065a728c32d07611ffe2a587fe862f21bc42e4315862a144418b47ff8d9e131c28c86af0ffd37ce6f986e29b6736cc0cf4e4f898e1abc26e4e4d8d8e139a725c351072137c62958331826e0cc46f84e498d9e0db43d24e47833e09cc1ca4e4384c60e4a3ffc4dd0ffe2014437881f10ba21f443a86e30e2a197437b4e3f9b9a064271ecdc910b938ee36785ec9c07132c7014e3790de1eca5e0c4c7078e136242bc041016d0e660ba81330a5636ac6e8855b07320e740ca88570325201e400885a8f2b21ec40384fc86df0dbc3ca8bc09c6b130c719c5290aad1e563b983510f2938c61b88bcb0f9d1f2e3e687ca8f9f1f043b3839102a20d3c3e74e2f822e38b61b181929c4722043fcc8490ff1388603c81548e1b1b1c3864bc786f62f1a70fc33902b93876391855a9c3317643088d589c2f14742ec86e89c2b06e47044e0f82ea2152705c0970055382609f83831b5537de061802a9beb0df41d84df389ee102a6f8c11702c137be26085569bcf01e40a74da78dae0ddc38b4bc7978e36a25e5c87b10f21f4a3bec7cd0ef92f2618087ab90c21eaa3b5c8610ed51f263e48390978f059c3db4853822600aa149c293033d1f263e0887b02de214a3cbc3710f2e1f4a131c26310f11dee3bd87c907252f1626584e689c70f542714bc1825e1cfa5d5cc87071e31ba5d2c4cb09c52e661b1870c972f04642734b939b6e05425bcc1270e7d2db63e08b6c96eb18f433a4b6d86a20e4a588c0b901d92c3e03c840891ef0d4437d485782ca0244030878a90ab0dfc09f81ae90a71dcc43c85ba90a307040c947c9903e1f22416c5cd0ffd200643d88788faf189438747d38dae0dc438b47cf8206064a3dec11903251ede36b837b0e2d1e9638b879790f21e5643d87c107211e2e08a810f00551e0e1f7842a8edf21bc436473f86d605bc0cf4731900a207c43a86fa8e17103431ac7ff0c2f21bc3ef45f590c220022f6c6fb0e2e21b42e6c86f10f9172e3ff886f0ed116ee6e1819e8b4b04cc0b043e3818203b217fc6ab0df50b3e40f877a85270e44139c77304c721ec3e0424d86de0c8464341dd807e0772120c52509c907de1ea84e483e30c94290815483bf17342e5851283b32194006c81f0edd00161208bb500162e941a28b99001a))) (q (q (ReplayFast.packedGroup 6 0x1047ae4a519cc2294252cc0c11dc929465288a5c94af00440684a558a92371c76c84d894a71fc44414a5194ae3dec5298a510a32296a528cf8909ce14ac2ac85491d3e295425c84bd14a229641e38f9109ee296c35785d909b238f4371473b8ede1cea74fc4310a92131c7c484e70a5605bc2ac849d1f220f9c52884c314b2184452d86af1d3e0664051845f101a1fa274fce9f101a21aa7c8c4e71be229042638f909ef7295c2638f8909ce14ac738855914a2127426084b50a2e296452a83e714b6176436786451ef621fc38a4f7b90323a0c3ed86e90816049418e8f7a9f271fec3be81a09f2304bc3db8f8f8dae3e363ed887e9f170cec0b04f898382139a782cf0503393e1e1fb80cd1ba53e1619d815c9f072f14272804d1f030b740cc4f7f90321b9a7becf01032d3dee03881649ef30fbc2494f7780fa04d40af4f7590323a0c4344f73886220327b8c04d07b93dbe28881609edb16b41f04f6b818206827b4c3e710cd3d9e1f085a908ed3d9606180c900553d6e71683631d093d6625b84391db938466e681928adb15b47084f55890a036433a4f518dae1c5a7a6c19d1e9702e406c8b7509353c861768de105e93c6e09981649e0b13e42404ec983ca00aa75fc37502de36a2758c1351d613aee3228485090613e429b819c9cc3045c273499580ca08ba27ec3c50d562e92273cf05132a139c73084fd1cd61c7c528855b0aba01e4291849d098212f452b8a5314aa15241e383e708623afc20486ab0fbe1fac1b18eba9cc33d344ca44fd89fa148c72684e689fb295c52c8a5b1d9229442ec899500f23d54730816902ea27bc27e8a53078e10343ee8de91eb513f652c8e6102ea27bc52d8ec909fa2942730ca591eaa3b24528899500f23c1452d85d91eb21c2c5298e610a0a076452084fd1ea227ba385c3c70a921c2c26d4e61932a3c1452d8ec914a2176403c81d914821b3c2ac8f5509fa12d44f78a55027e0f9c2058f1b1cc13b267828a5b1ce214a42ac84b914aa1b3c76481751ec627ba429c85309b93b267ac86cf09ce3c144ca83631c5a065402480b701223b247a58a41064605443b388011e413d2e78284e706c606540488f631e9627ba7b1c0c1103d3d662738f05020638b2780c04d07bd3ab60518eac8ebb04a436b875d11061c52273ca5d1e0a2654273849d1e02146c31d8a569e033d5452c849d1e0a18ec7ab85590aba295c5288a5b0a02152c25684a70d5e294c52a86cf0872124c31e867b0e2a11cc43e83c51e013d5624e8f0509623d5452844e7932a139c7a6c52114b53c0e23f8e230e29139e78289951e06295c2658f4d1eb23d8c291863b0ab613043478a5b0d16139c77a8a4102420cbc5e284e50d920f7c0288833046d3d8e7828f569eb33d647a64f61824e03040a78f5f8ed63aa27aec091016d3d367818a571e0a3d062918f409e87132c29184e69e0729747818f591eba27bc7a18f4d14b53afe26084bd14a629541e383e71d7e13627a6c1750a963c144ca8ef5148204fc0d783670d9e3d3438b810310fa372426e4f5d94b620844ca4f5b86f23a427accf05132a01e45288f5789863d5629485589e871abc52d4f0394ba3c144ca8f4314b61abc77a8a411c123c0a7a9c13f1ea30e0c0d74f03932a3c0c52d4f4f87ce03047a48ea89e9b05d4782819303223a7c051886b10ea20043ac8da701ce290405c8f4b827e37427a4ce8308153d1e74184089e8b184437b4f439e0a265403c8a510a523d06393855a9e7f0b8c16e81929ddf147c35584e9078a103477784089e7b13e40aa4f3b8a8211e2100c2010db6173a79cc2ad0c161a4279bc047010d3b060b78ec09e6b01840434f338d9e3c82798c87f02521f6a6c2c4d3078e3b8c6c24f2f8dee21ac796c16f10193cae40587749e531fe43bc4e6d8d5639b2793c60b01461182792c5d108153c8e27d86e69e43191438a4f1f8c4a0d8c3eb86211e3b150423b8473009a0f8278dc8010fb93c6636c82bf0d513c5e04b80b69e2b20043db4f138a46393227ec6cf132a01e429085d90962049c263881f0172030452a8dd307ca13f46eb840a9e231b3c40f4f0f8a46155a786c58b0c9b10fc32684929037206c4154f0b8ff2120a784cee31b013c1e36787149e0b265452d81b91e0720844f74f019b9213620eccee703b239ea77fc043010d3bf62918efb8e4e155a77cc74511093bde2bd86ca8c6b103415ec63509b104ee09d82bc887b02b421e4ea98eee1fdc7544ef59dce07646d64ee186f63b843db4ef386f23bc60b78e909ddf13e437081548c03010405b801b010d12463008491088539ee1918e7a9ddb14947264eeb86c61c42774c0ad005510f621e84749dcf04a419181549dcb0f9c2404ee3808e0f726f9c5d91be5208e0a088229dc3220c16781a29dbf38a42d485ad0e213b7632a84969db70f1c26d84591db31fbc4014ed7901e220a76ac1210d953b4e1f38e569da304e40154ecf8d9e1c5a766c6110ce53b2e2828dd09d9304940938dd113dd3b1e038814e857b0af40804ec58b5a0f7a761c43909253b061ba8db29d7f18d42044ebd89d2014417a4ebb88b2182c3894eb99bf6081a72fc737102900e6005803905dd37e62d183de9b6b07e414e486990d21b8a43dc5d9081921be0fc823490d313dc2034867886211fa430c04f07bd217e051845a90b3) (ReplayFast.packedGroup 6 0x561b18e2d022200540ca50ab8d9e0dcc2f650a98242064a853c6cf0c8a3c0a852c4a1086218442ec87eca1471b3c2a486af0bd9428629484b90ab13dd630889f88fdb14742a686af078e3dd43f684589d2f153435783c711ee3a5c26c509f8a02156284ec523213704845e250998c8a12843394e1b8d36386c0f9509790023b3a84ac5491f6903de09e80f700553f4e2a68fd28faf1c7c3eb4ef58a423bd20ecc52103b13b860978ee08e17145c385506f866e41ba773c59103b539ee2908e7a8993148477340f5899203d21f6c3bb07d913862d684e09faf14847eb41dd838e0772849c52309c942460e09030a01314ac804508f86da3b3a19ac335026e409a839c6450e311ed61a487b51c6e0b3c43e9072a11b1dec0d04ff78932125c1fb8ff6a11705d40da8192a113211c33b42f989960be2248cde90e7e05bc27a880c813b0274248486d8d9e21b22d2c1b50b49421e17a82ed0d421b2a842c3bf21070484272508186a23f4a5d5cbab07120e2c635507f8146066283ec87d20f71dbc37b4a538942294a749c3bf07863a4a83cc523174923be477864511f141de1df9016a0eb1bc42a34d8d822e06626c5cd8b1a2619846c64c378c8a030461b507382de16ee1bc85ba9ed70de47b54fa1877e0f0c7d050178a4e405a838c62706c21c4a837c1e3056208da836c927078e24ba835c3251f5941a60f182ee9d9b12bc7664837897620da270c4e107c1419e3678f62a0cb1df444287189f4b14847d28e7a9c7301342d48e388c9f194c327858aa0c707e418c422184423692830c20f06351d263a48da48b5716ac3c4505f865e0e1282ec2e3032d1d263a48786a0b70194030829aa0b308fc13350578be208ea74ac1271d2918562f78614a0ab078c1324a5d8dae2972829c221208540be1fe902ea0a3016481f504f85fa1d92826c05903e9412e3bf8e130ec941260c482eca08f17cc11d4fe78b2219942da8fe703b5411633285b50bb9410e02d903ea083016c0f9503f8b7207ca81ec65b204940ee30f858aa0730cbc74f503780b616dc0f95035902e1e4a819c06101a140c6295855a9bfb37f430a502f8b6a16447f3902d806e3692815c5610aca1852814c1bf0331409e29581c502c140962fc86308ca319441fa8492a047107c2d1804707c140860e08f5681f303e404c802aa03f02d40cb501d8a3a17647ba501b808e168c20f83dea03332f463c866b19713fe63678ff8a02f0464272501587f617aa809c5a90b5a1c4a808c2f5201f03ec16141e783ce1b14177500d854e099a805c4b50aad40260e28e1ca00f148c2ad50058b821b727e3c6cf1f8d400e211822b0849400637e834f1fff06dc7f740c5819603140154ffd83a2073c1184ffb8ef21fe43bb80c107ce1f6c29984809f5b14840a84f7b8a423dea27ec54d0c22148c31d849d08623ccc43e87eb0ede116427e86f694a710c4322845f14a61c521d2c3a51f593fb66d7870e9bef3f847f68dab02ea06c408f813d1bed3fe637388070e293fde220802a83ef14940fb4ff58bfa110a7f9c10100553fc6024804d09c93fbe0ba81949fdb36ac7f081750a0a04f40d8819109ca0244026802a902b12bc40a4feb9a36037c6074fe99b4a3f9e2ee8fe5902e1e2262ecc6918da0d0462e4e9b9d360d227f1c6d706013f8609c8daa9fbf05d40c94fdd8c5e1c3a417c749105d120e21884829fb7189c3874fb182523ec2768c13d1da13f6603c814c9faf146428e89c69fab1f742044fd38c221bf22afc5290986157a7b0c3c7195536a67cb81a4972705bc1ba812f172636a2398c3e71ec113762a586af0e6213727e8c6d110a51d366fd874c9f9f14142ad4fcd8c4e099a7e5c12717263a427e4c04f1c513f1e36b89b09ec301e47b04fc5825e04a44c74fc38a9213727e0c5c30b82144a7dfc65905353ef677c81529f77125414b84929db3152422f8ed909b901ce2d080728047008c1a94fb9825205427dbc6cf10a53ed61e384da9f67152c2a68af49d473a8c38b4fb1824e281a7d7c4bd0ab93eb61d3855a90a71464357854b10a53eae260855c9f5314a42ad4fa79b5a3e964038da697931b5c5e4887e9f232f545b880df182509061eb811f04813c767c884228faf39ac26086251e3a1f5a7d1c63d0d213e863128472875f1abc373433386660eba7cfc76f0ee93e7600980869db7145c76d4f9b813600aa413c081005501ce2cf8712801f209c039800e902b184422f46438e6e190c31f88149f33070c2734695897a195434a4f979e5212127cac82114f93e460238e289f130f0c2a345af8b5e1b2a7c1c0c109093dee03c85d903b13d763d5887f0f6d3b0636786e69d3f07e41174e61829e01c41164e3d8bc6179c2c54a518b4e17e42c54a418146065a4f7c0c103390ebe15583ae842310ec23a847303020842474cda50fb31f643c448e78b520f7a273c4e713de0464473417d82fa03140d648e794a227bc2738f8911ce23a429584e5178a16b452083df10663e0c0ae4a418a562f14272863b07ae1064520815d016e05e479f4dd99bb21b8a52dc3f90a25294647488e709ce3e244f7852b178a18ec272846d07b2290629581991c7e04d416e816093df294427381171f12139c52d86cf1c5a37c40ba8a4113de29760978ec094a3139c52889ef02663dec7c4852b02ea374408b815f0322)) (q (ReplayFast.packedGroup 6 0x277c25780c106f242d2158c04b074a20841ce89e503860cdc1d582b113450eae4e68357075a0d9c1d5840d878e12ac2ec851902de3b3c43e887f1102220c4028e83108e0b3c2178407081a0f9427c8f4b03490eae4e684ab075545a619b82ab22c1459e1ee83db00a2011c2d18236873b0aac1ce5165866e45821cec3370739404e03c8b8e8753404c1ed439da2c2070c1ce87250751397e0828e5ea2c3070c1ae87230769456636783791cf944760bb82c28397072c0e6834ca0df20b47e15011a0220bba7bec5710ae61bc278bc4e91c0644fc7be4daf8db61b646d743a986ae0ed21d2c04b0242148c1d483a50386111431d84cb178a424c0cc81930b5a3fc42a2900f1bf241bc78b50b18a4635f65e28ec521250ea62228d7d0242070c80383a90a46132c0cc81931fe215141538f169afb04846be84450a46070c70e911d06b634ac0cc819302ee148c7f890b0a23b20844d1500f883220cc1ef4db1830a151a6bec1c306ae44721d5c9cd21ae277a1cec82113d10e6e1ce8d7d0736331a1cec3ab073a328a17cc3f305f111860e781d304c9117622e852f08c1209e01182068b9b08dc11685c51b61012e025900f22b2070c3558337104e0d5c8b082b103c60eb4177826706ce0ae411c91650b9a3b3a8b2c16f0699458e4038e16a113422443951618d5e3986410899c904f0cdc0e186ab1cc2196c37984450c6e44f41ad82b11a56209c1d64df9882e37e2807d1610095209e088811d03c60bbc0ea900f061608b4117859f0c6215e42c188270bd5393e28c8e4ea2c339841ab81c322c20d9c2a6861120f9458619b915c8917122c2a3515f8b5217f4318515d85560eb28acc1210095455e01f859d11d20f428a8c5ff0c6144e62cf85eb0af218c2730c3371cc1448e15883b49cc304840e1912306b644d48a891230242040c2a681c306b644d48ac860b0562078c73051358e4a0ad41da5123824244e48914e61a2860eb41338367050a455c730913513c139860938e60a2b70a9c88e512382de448a8acc37920f9455e84b8766a2730d5c0e187252271455634f86f0a2a707ec1184cbf8c2232fa891c379224629ea8a8c6af10422782025c3370095453e2b885810d95450e28c852113c1012e8a182ab03861bcc1ab83ad032605e40bb84450332012c8438f2105da08bc2b9830b058545360f182f4a29716b48a4c04d1c51451e89e9132a28b049c4f751438a462f1484985ad038618ec22283570332064c7f88f0102f2106420b906f016d3a66308854d08c23a6437b430f861e0c34289514185c2442283ed07d1d9d44fe2d385a909d144f62b985810c6144ee15383aca2730abc1da513787e610aa04ac095016d44d6767882d1c9d44267019108a267169c365513186461b4440c87ab1b5a0c0435582b905e144be1fb849aa25b10bc85c512b9b8a1264894c0cd0055449e13380b6932b265411b512589e21202891d10b10fa3b3a890c61b0b1526564ca8086827705dc09d511f86f23b3a88ec37d0759446e2f4911983c640e288bc2af076542e625d90b89d7b0d8c75e404b8096078c05b511586ae064a07bc1751b5606c404880f6a2272444489802aa2230d7c2734e1f837e045c70f510f8b523f22886c3c71b01418683083aca2171dbc6e4854d0a321abc26c880508921bda884c05109d1441e0e782ec972f149c5cb50bf867240a40ae817702f242fa374c52102aa1ba403885d1046944163568e5e9d7b04843638ebca2070464866883302bd4406869835f1c2143fe0938e589f7f3dc47df83dca1fb0d4413950fb8a9a0d4484090f99cb60e4a3c1c52909721e0a69dcc8d0aaa350a643cc870aaa34ea3b9c16f06d61dcc72350f7886203040ce8f29090143868708c6a9a6b34d464250f5900243aa68cc127064a0dcc8778ecf10fe220c3b582cf03e307c406c81a298f734a463d85551a31391e0b7836b1c8d43ce63b85551a29358e6b18c92a1e31b6c1fa8dd4a1df1b3c1b9839510f21f02876c52909720fbc211842b008e209a875c3731d9d43a6307860d1025439e1b68e8d211d439663690e39a02155467c4d639ac615546a950e199ea155467b4db786d6049c7788db703e1437e07590970ea143762919082a1b712bc07786771d2b115c6874d398a423a5269acd350aaa34e286cc1f9054a078c677842120710c5e18b86f6a1af10c41f390a6a1ab074c71f80950055021608b8084a1a702bc1af8fbf823a0662696c57f03a616147df4d2b82f202ac0ca4cef865e078c1164ce999d233bc69683411a8933a66958ceb067a33a2695c345067e34aa868c0c11421433e1e084cd0a25433680b85271d8a2e5a758c5051d61432e27f850b02c13dbe2818f6ea19305e422080a0a18f07540e883188e0715143818192a18b10ac21290c38b4638a27c0c117202e149c5cb85ad07be20cc7f88f8102b943060bc8177022e0cec0ae90bf808242c285ec17703aa0b0c2c38dcc900b131c2a4880a8dd71b3c40242bd8a3a15341e386af057a101a372c6e509da1baa85dc4ab0bb21c2a85cc6551ef142de400908ea16b1b3c859c6450e36388c24150b1830e02dc0f190af85ea0bb435082c29b8b031c6e248c5918a231c01550ad91c623940154f5b826a01fc0af4085810a3e12793c3631eb63c9c0cc4f8b822e3e2a851c36d06a2428a7e7cfcf0365) (ReplayFast.packedGroup 6 0xd3c0f38549100a21a442284571356266c86c82a522f240e4038901b0ba2436a434c4af134e265c0f182a522f240e403885d101de113433b41e7938e26b44ec81e716ea36fa41bceb709ea27244f089db0a9221120f3c3ef097214a418e85d10dc23c7443486c503ce14f41878d748e673adc52e90e709de0a7c1509159135e45f44cf44539cd6271c36784c70a92207c41b80b9018210bc4e28655097a125a15ec4ad0a3a1cbc052882102de1ccc15e908f1d6e21f443f888109ea13e46e48e83108e22744f082a10bb219dc203844908a63b5a44ec51d0a920f1c26c86e1080d226663885551a1d0af6256851d057a2784367908f1d6e439c1e3881f10fe13e406c8f46857b0a8415e4733814a0dac1fd872f02d62084222871f0e660d8c1d488991a9e22741c782ad1a2122760cd919891330f1c83389d88e671c7c1b5816f097a155c2808655093202e40d0877d110a423a206c71f097a3c3a052c821113a22640b586cf081a26e406084a30e5e26ec05289b51cd626f41bc90b2814b152428c84c7094610c41f383c714b21fd43fb87eb1b921f6c22d8fb5025604b405380a50e651036410872f1376131c2a4840d108a26d2434c3ef097214a478e84230b5a465c38848458d9e05bc1bc881f1d9e02e443e8dbb085e202a206c8210e5e26ec0b58845137a0de42064845888a39ac38f84bd136a3c3c25689bb078e36048ca83a8906f05bc76b477382061aac793472f9e2605aa15ec5d90ee505ae15e882102d61cbc4f484af0e4e1b3c1b9884513be20dc43488738a5212e42ab486993ca1b3c42289df081a273241bcf0f097220da422c4af018242ca41bd0dd078a427435589cd203a21fc847472f857a05ac410872f064226cc3678837108a27942a484c7097a1b3c0b7881f1dae02e42178edc906f1b3c41b88459ec6277a41bd09d0d82148c0909171097a22f445f8e59103e049405c90f10c9e125a397c2bd02d6208439789e50a321ec68738a5d22b20a7c4d985d12232268a397c2bd213a1aac367908f1cb221fc2778f7e8793068c794912c877b13644018dc91bae2174434416b857a20841de87b107921abc0b5872f13c105ae222816b0a5217a441b8f1d0b52461a3f8cddb0dcd05ae3f888a9115a276428c816a8fe30304218837321d6220444187f9059e44b427c81a28fdb0d441b588f71cb60e423afc60908850e5e150839687930f2415e47298946371a22bc1e313350f262a6835121550ef615e88210f620ef485189c682d71abc2a686cf06e60f2485590eb10fa21fc6e4910b1032393c26c816b02da1b9c01e810908ae113c1c7875f21be124605e8728877b3f5c1de84910d5e1f944ec44918a9a124447b43bd9fae12b42a6816f06d60d4474b83bd0c1618444ce89e106be12f4154865516aa1a4c7678eb71dae174443f84f908923a0c20347e5818210c42a6816f06d606840ce877509ea202a248c3bd06a20dac0b784ad0a9a21ac43a88771bd212443f287cb0e7e0684224839309f2036420447b18a9a0af41b98ecf10fa1dbc3f6472f85420dac87d43c986e641f21dec35106d605bc256854d0dfa21ac43a88771bd21ec424887f10f96067c0d081cb06960ef42198435072604ac09680d5047611743cc83c90e5d203e1e290dc8fdb3d0c47b42bd904227042a6880f137a18443f689bb098e1abc15e8f2f13710af640782bd0a5212e477d47ed9042270440789bd0c2212bc2a687ed137210c406091ab10d6055c8928f2c8fdb203c15e84b91df90af641089c1101e26f430884af0a9a26d428e85d910e626ec85283c70d5e0af43f689b9203a18d41f284f90a6e10bc3bb88451e9921ce41089c1101e26f44da85d909ce1844257854d235621cc4238677053e46b2407c821101e2702896c4a309012966256843114b1203e410854d02de46bc36783791d9e3adc40f888309ea0304407912d137146be27382a9235b1534410844506f23b3c43e835f0ede0e944dd91ab21ba04843058051233e09ba8d5cf430ded46a62918bc4a34f14a41f784b9084943c621f90f10b151ea61e087a8a34b12b40774fdb8e3e3f6a8d1d0c5009a10928d0c1e309cd467e2918ff12161467619790e0a337304c2aa8c24a33334f482f8d6c9e3b12e41f785291e3a1e0a8cbc5a90b3e108a8cac36509cd464e1e384ad195615446c04f278fbe1fac793519185422b9a8c7c7c50729463619285210d9e0dcc751518b8156208a895c3ef225546260fc832f0459461e15684bd0caa1a4a8c2cdeb01d53b1e0818ec69a730a9488c47e382aa34e43f1876ca3070a948bc44f189e2202a88dc2a52232406c8bc419d8862030425190f7033a13c479542b38566446a797c4311e5d460615484c30bd21a4a399c7330ec604228bfc6d106421b9a1b7c32106dd45f62e89118a2f710c4402517983f233ba8bbc12122e1421e17a85a7210d45d635786faa2e7150c0cb51718d922f128b7c7370f2145b6361862b0e213b5e76b908ea2d715140cb42f990460be285fc32521f9012e222804b037e37c408b8357217e214286ad0d51b9a15dc0e7900d8b0a18c480650cf8afa161c36e90ce9a5b074469650758b0e160c1e19074a24715d42be85ea9e973f042f543ab8e0e09ba1d2c16f22150e76142822e809745a402542b1866e448a025c04b10420e740e182b12142)))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c756845a86eb05bc0978375034912de21c84b7113903de0c480f6a33316342db84050cd217728cbc1232351465627784f9081546160db917c8293147c27c8149081545f60ba8121222945e61508ddc9f1305d47c4416786e61c640b38e909ca31abc8c646e78a420c94373437f86fe39421ecd0170a4e04640df83571f020ce454e819307b205842a281771c1545ce0ba81b094b7077c52d51718dae0c0a8afc48522b313dc38a514d8e2e21fc44187db059e14d40d2512d83723d5a243c1a3034213e427d8537090e388c38e51298386156a0d9c133037606ca6d5c1b91b55392e1b48e4aa24b191465e45af8b5e0bc288cc16f06d6068204ec54301394256233915e9eb7145c84a452d8a5a3d6a7aac4a91ea936161fd8d849ff7129c7fd46358a2e18d230bc49f0c2d42062a6908096ab2d5423a511389ee1c72885d16b1731124605d8490a20f0de483945bb82de20046f485baa1f70de40d050f98c5211e287ac3c3077e11e2878cbdb01be309203bc077020e053a86fc5ad08e5436e0ab8de901823a9e0d181a109f23a9a86cc1270345434608e8196a15713441614edf809a3b7a43dc3c710f53e262668f88a14b049c1928e468b5f16bc1764ee986ca3ba27a6cf4d032d3ce62e88f38a11b07548835089824e41aa3eac7630fa9407626884cf05853ed61508a4a9eff10e425b84769eef17a42114f6b81823aea7b4c1e304cd3d9e06391289d0b18bc742901e9e9b150c0c084788fa31f44415413b822204ea6f9c0791be516c605a862d04de16c423c44b3887212cc7bc433386fa0cca774c4390c5e02d4387871308ee12cc2a285411dd2065a782c0c11e093d1e8b984749e2f0d8c36381210e1a1c4c2a28f169c17142c09a8e0a9e8b07e41164f2f8b5238a2796c5971b493c9e3df8c8a9dfb165c0ed4efb80e208d2774c47909c3013c2704edd809626623dfcc7d071e325a3c9c7bf0f2539f63678e7c9daf045c22b4e4f8096270a1c6c389071a31b271fcbab1919376e1b28d2a9a330f9c24f8408990f16a42d38ba496ab16a43194a9d822e0d5c8144a9b90fe206437149099d9e20b472d48f78a8606523d3c06d0f4d1ec6030802a875f14641d746e98d5e0292149c54d1e8909367748e3e82d7422437c411b82d6046c1c3819b070a1ba419d8293049a23da374c16b0236297441089b282d737c40b542938a56376a0b5c7b10dd20c9408d88bd117e0dcc3678387103e423c05c88850f960e4c1a789a302d6434c69589d70526044401580c113be0fdc6e947b18dd20e3c14f832506e61b3c08d816f103e423c05c887d1c6e0d2c11c81f905360a8406089e90caa277a374c32f070e322c3938df10dd20ab463546e9853e0cbc08d81f90dd23adc27787b08dd31b3c09390f510b61d9c37448f7990e2a6a3f6cf6708e90256020809486df46140d04293816a0d7c0cc417994ba2a5208dcd190a5605e408d8d190a561564260829282373464295811b02f31abc2a588f70fda21ac43a831d1bd21f3439f8b551c9d046e68c852b1be20a4c2ac84b502de0d441b7811b153a2a8a08dc36f1a3214ac2ac849d1ce2046c5e2907721261aac1e283d908da06640c882dd02f205dc0b08f77024a3734889873f121240743bb42939a3214ac2ac8d191be205bc1b5835106de0a4c0258a94852714ac08d9093178a16b4807815f02ba04941494a9d9dae2a726dfc4c10ab1346668c90eb10fa1dbc6df8e638a961abc47b4dbfa1d6220442383730d9e0e1c77d8dbf1cc63b74260816f06a2392472c87b50ab20c7409282b90a06418a77dd0eb11060b3c77e8efb0c7612f402589cf1e4705bc7b54efd870e1c9c8038efa9cc70e1c6df8e71138e1c9c4f0855d0bb2127425a82a11cc6276277dcc8713a13b761b789ac9daf0a84060836b21193a6604b84429d2f0a841ca48538206214a3bdc77b033d3a2e24f8f689cb7152c7274e2d87aa405a6edd031087a15626dfc63b200e10f6260872685f30f540fb843d05f135d62a588f69a9b0d4487c86fa96eb12d484f8ec296ab04947454ac7896a1562543c22b19590be612082f9024522a605a8194913b18a405a8476874b13bc79140a589562272025c0a5074a39bc05283a503821114643804b1f0214ac08c81c1088a405c2ac8bc50b5a403c0af813502ba1aac1e283bf093a3d5c1208f3f05ba37340cc89311272028c74c43a5814a070422281171be22d5402583a5190e02940e0816f1be22a1c1ba812f0da214ac2ac909111522abc28e8727093a066c25e8ac121a23fec0d24293863a0a4a1d2c0a50a5607042ac90910096111464381171be22dd436784bd0e3e0de40b7871710fa0e944028431158d321e05281c1022e14ac643831d02c2049475b4c87814a37c4025819b03820e142958559212212741b9833b190d2dd63938b5586c638b48608198915b0a848734869878e21a2454c1c1010922762a483c70bb20ef243cc431225921be19d914c90d314642a484d8908b0d8c8a6483790f21ff2399cbf91746034c61343c9818210c41e4472f8bd221ba27ac5a907b50ef628e83bc88af0d8c0cc4453878e353215ec54d11ed029602580a483cf1b1435f858a814b1cbc052816b10420af4222816f06d6114c39983210d9e423c75b881f10fa220444284f5017203043ab88470f9620dc25782a10726) (ReplayFast.packedGroup 6 0x3aee36786110a9a3ccc529887d01461dbc80044fd8a5238747388ebb13fa27cc7ab854d214227ec4fc8f7513ea13f479989f710fa1abc83d4ebb8a5239c48c78f57214215645388a6f14d6127475d518f9ce2463c8b54ebb81823ccc75188810ff23aea8c7c5291eae012c850855914fe29dc24e8ea31de545ae4cc804b134144264cb8a6722d627c40ba8e0f1486369c191812910fe1dac8848faca2d720845334ded818237b27cbc3e70c8a03047cb89eea2bf3fec3ed853513dd379e28f8de6a27f0f9c8eb4f5f8182129c1f381271ebe388289dca470646266a7a7c51f00f23d3a88ac9f913f617644f84a5b93f239ac4f8406f80de296a83fc10320fd44260819114a163045c1ab908ca0930f1c30b4fcb82de3f2a81ac377149d37de0db83811bed12ee25d8f789ee3264c097897e8c6b152431a480987ce20226fcc46d1bf11ad601e86b482c303cc0b04f419c26213a3eac4d70fa93c6620c85d7010d380e02683df1c0638a278bc5b72069239e02388e6905f177c417807a9ddf0b948844cc7998e32ec3708c8a8fab1f540864d4787f6021a34dc4d7007a1a6a3f1c1270a420c942ec84b100f21f8a69dcd3b1a8d3b5e8ca8e208f9b05d43e64ea78a5244b472fc72721bd175e86683dc817b070485840778a36049c03c807701da102c0a780bb017a175c72f4ea38efa22143bc87f9018219148af4dc390fa1dd46e1873e80eb1fd43ba8ea6801f01d40074e859dfe021c020819095132a247ad4e2d80f2129c0734b6d86e616ec5b64ded825e1b5c1bd91ce954f0f9c2538484954b38248674aa38a322a7e3578a978d9e3a8a386c6ed1e3113a6363812109d20d8c3868f170e2611c48b54a898ffa055c7454a059cd205321aac355227526be14f83ac922712d423a4911837a387243ac4a71dc905267778103029a053c37081488c070fec1e384ad17d23dc46524349864a439a0dfc349154e0d8c55281bf135e070408b8ed7211628140258a97016a292a0dfc1bf153e28140ba8874837f180c55286ab037e2a240dc918d1409180e1a48aa706c606fc54486030a8a05d43888a05154a423c0258883152e0b3c77989af038242c42378ed68c0721d40dc8a050c06292a43ac349154e3c4c55187cd135e146c0df8a8906da0d8c4888913032a064c0248111154a423c192888310020b3c7798a051eca374409287ce8f9b07047174603954a0d24553836300963adc54b81271d0a045c4d744438c06110a3bdc76b231d0d260df8a8906da1f340dc8a050f9a0d240e089ae869305bc3e681bf15120d445bc812721fa1dd43bd831d1c6e0a7c7da834b06920d7c0f182390572412413247cd954a06fc54486f3023628140ba8ded15461abc6ba88750f9a396c081819306be292a6f6c1bf0de63d02548c727212106fe0df89af1522281454fc1271d6e2a92548c1751222244c1ecc357070244fa0dfc911122606fc54b8ded073228120dfc911122606fc1d2ce2d07b106fe0df9009154d06fe5518eb3140a06fc55286af0a3242c473884b515222a7c1f380c1022e1b3c88f837910fe453440c8125074a0c748134eb19d6205926f6c04b15491d2e47b847881f304cc07c40078b7217cc00345659c2638346f685650e9547660da8dd0a06b07cc81a85daa3af0dcc09383c88e371b3c38d51d58b3e18c271dc54b0d5e38ea7f0cf6505163f826fac7231be91bae25486ea826f06fc09b51d386ce0ddc4f6836d1f32139c1968723076146c61908796875f0dac8d843178a9218441d786af062d47460e08f80a39f3fec0d251cd9202046c46151cb9576284c8e4c04b159d3e1608b8f8497cb2f940698b7ea38f41b44914e0b82ea233c4658dcc88273a642a34099813205d406843f98826019c1fc448b83a2074c14d41318262382a0d5c1ab0915471625885d91a25470e28f8fb8a0c301e46db4137826e0ce41988e1f0a064182826c6cf1536447a474c03f079f23a41e74635895a0f1c31a4da987ce129c0608da88fa300bc2c7840309ae0f443e885de844300c4110904c9d9b19142548ecd108647060ab880122b2219a89fc1bd227d46fe08b85aea22f0e0488b51bd8e4a3eaa89fc1931ffe03de08e80f68f6b0e040db83ac836705bc1bc87b481f306ec29580f90365437e0dc855a81f303e40d750b18a561562759c3811d65372e09a807f1b950546094832302a1390618f87969c7f098c6d347d78d9e0c943d246258982189438f870f0e261f5c2a090de990b0c947244bab906642c21c6ce3f17560e346424e279c821d2a630d13f09d22f1423885251e011ce62cc84d70d6a389c35d469b8d3603cc39c434598c6323419e834518c145262d1914898c70cf41a08c62a0a7414c6d245f1807617c260fc0d717c92fb663e8c1f01aa2fb22f8c5971b4a1dfc70685f10e95185632f8614a3771a7435282f2a373166c01d8da482c30bec0b0400783e6001c11d4e4b863e392a7dcc31f1f71388628f8e20913b1fac6e4889c82f705ec0d64b89888a134c1e38fbf171146de38f8faea36b04740578196a36711b40cc51b182de1dea8d7cb97202e16b408c852703820574807863aa1671284859410981e604228d6c027003202da8d5c5ad1e0142d6332866b1b413ab625090b485ff0bfc8d441619c261dc48268567057503e60b2816100c2010c07c489d878e)) (q (ReplayFast.packedGroup 6 0x27b41d981c309ce07044bf862580f20c7c28f812902aa1ecc3b343b3876627ea30bc2a106e223b473243b386660ecc0e0897e87670ccc01981c5038627b452d84e705420ec619190e68667071401983330a56156424e8e7f2012139c1d889ed037e2934475804b148e12d452243b18a5639fc80484e7010a0fec52e89fb13f2445428e832106e245e2199c1c500660ccc4d0897f13263dc41d887230e3e139c1ba899e8763268402589990da2021428e855d096a266c7fd8ebe866702141fd851f00f20ccc4fd89ed025213240ec86d10e8a445438f91b7165620244fa433393460214199916909cd0cce03b81bf0fc6293203bc1271e2a0c7c534403380660712006c0790bb212c470b886310ca375c0068ed6806737c430b80770066139c39181c306ba44a41be916b0aba3eac04289a1076614541d884b5133e176414f831d0dd6266a019cdf100ee26846f880770c2e012c4cc86cf111a22447898363133a189475b881f0b76267c05c80bb01821f7442182a1133600cc6e0899680ef0ccc2738df10c2e1c2c4d180851e260dcc09390ff1de63adc2dd84f70da61b543be88fb11fe29fc53e87dd0ea21d9c44284b1054201dc31f871886671c8c1ae8332934702141fd871f236e3eac03c8b8f055a18045f6806101323a12385c6170e1639ac38f89a31e1e208453380791e3e29f45338a71095a0f1c78480049347185c0e184e70e1639ac09384c1097a3adc406ca6714e244fc53b470b8c2e049c75b870b14fe185c0e184e711f229dc15088ff11f60dcc7898a7d1de643fc2dd877d09ee1b4c36a87dd0ea21d9c44287190c7e21cc4068a668e17185c0e184e706e6049c2aa813b1e26190c77990ff1d6e16ec3be84f70da61b5447d88ff14fe29f43ee87510ece221415087190c7a18fc385880d896201da385ca7f11f229dc47e890114ce0fbc7bc8dc5087e29fc53388f91c7a43b453b46179be2185c0e181b909ce25fc38589f905420d244fd470b8c2e06e44fd871f0c2e06e438584e913ed1c2e30b81c309ce37c40dc897f064a196c52d871f1cd6134c3858625069e3922385c4d3064a27cc1e3836307520cbc69e46179be23824042897f0a3e268c29189f7098e27f438f91b71f5615744fa89f300f212742188549078e346430b870b0fba028c081880d02d20642385c54908622a243858edb0c7a3ce24fece091be227ec4bf80850a3e0fec88a836323a639f418e83251bea139a4d1ce0913f61b3c6f8897f010a387473f84e713f2216e1928e17216e216a386ca7f009629ba321c6bf0e1900ce096812b09f213bc25885d9080e41348ca867500661664356864286ff0d641bf471b8aaa34122d2c6cf064a458c38d41c5838a268c54186cf21fe16944fe4905820642222d2c5a51c2a293a481c2a1214916962d289fd038a268c0948eb715051e563ca87ce8bab18045c445a58b4a139c0dc81c513462a0c1918129010a38845e587668b4b07144d18a83064606f40428f7b15021c9419b8c8a8a4f04645cb8527036a05d479f85a4838b07140e08e31152107162ea8a73038a38c4540852b0ab212d453c8645010a241448183991be240d44fe8a4f02de04bc6d445d59506241448185d49c6314ac6df8a731506012c4fe8b0f82663e2a54fc52b0e4a44a2534c7671c4129960978f5d22e1298e1e38b0e94c30dc478a831f1cc9297e2dd8e8891f312a447548ed900241ca09bc357026d0dd6150832121dd021605f808506e923ae1b983d88bab0e6402589fc89e304cc8ec4487a0422a421d2d0a709e221f21baca6711d623b405f9091017a127424384e720120e643928a6913e229940258a5f096a0e945308a631d4603043ff8103066a0dd4521448794ce02fc295848714ca36fc73f8a5f14d2012c4f881332206428c5314487870e02fc32d8a91090e1f344f84487817e02f424e8a6700960dcc52f84b514c20f663228ea30182121a05fc0bf0baa29944cb83d909ce299c192852111f213047d58dbf0c761c7c2828a6314d22a7c08d83671b5627c247cc3d909ce02fc4cb8a67064a297c47c8a691c370d447244a6d825238c247cc0bf14ce012c4f881750baa299447588ed1cfe1414061cdd10192030c00a44fd863e13f22eac0bf132e0f642738a67027f0c9445640bf87b223e45368e710a52139c850899b0542156424e888d112226644d0804b0d9e19144bf871510fe220440c87ab0ff2211c24188670cea426405c80bf09f213ac1f485d50c1a37448b9813f06ce264c190917f22e2386c1804a6d91f239c429483d909ce42842ac82a114da0d245384a6d89ce0a84536834914ed29b6273849d14d93aee141828122e529b653681a3824e03041b98ea3034529b653587c105420db41ca8325063e27ec7048a4c94d719148e048f987b23d5c4cf8a6b13f2382447c81be94d7267c4108a7e91f305d42738a7f0a4204a418f8e3089fb0d443cb43d9a21223e427e85291c3a39c470783d9214229c4522899914e629bc5358521064619147fc86ab0d5e427453648f98e4a38d247acf33086219145298ecd1102035478543d989fa14a470e912d1c1e42841ec8a83150229e481a8ead01720e048b943d982ea3aec47a88f907b13aee2a68e0f0c223aec5268a771d9a1b5c529837701aa42ca75dce0f1d76266c89d8a470a420ddc54f918514e9) (ReplayFast.packedGroup 6 0x14a42fb8e0911be0a8487383250662222a320c8d711be160c2c385750f662394365863111b61abc65f45f78b4a068c18081b90382237c09f888a890b068c18085af111a16940d183b7060200640148027004217dc0df88c50a52121409f88968bef16940d183b706020c841b485f711be05d429481b9090a22dc2908129216e1f3a2fbc30103460c8430b85ae8ba70a8419083948b4b22441db44858266433a0d1c5af06020edc0d188bb204225dc32088f911c1068e18083b7090a39ac2d7897709520a841b681a311da23843e081b9072a382418f8916890b0c041db85af10ce25b44be854b090a21ac43b8de90f962de447081b91c12392c48b448592fa0d441df83c30dfa182c242890f097e11ca242c1b9225a39c44bb8fd312b50ede2fb830110b6174c1db81b90b5e25341f384a51026191443f88810ed61fe424280b91ba238243208125122e22ec18f8e20876f174c0dc85af1c1219041b6908f0c8a21fc4408e830ff2211c2d283b71145169632283250b4a185c48545d3928a25dc0dc8e09037e0c841ba88b70a56174a42dc5f7060216bc42d88df12ee22368478883059e3c8a42dc3010b5e216c4a688e107ce1294409864511021fe47c1485b860216bc42d88d3211e191443f88811d061fe442383b690b70c042c185f70afa196489185af10b617642d780270042034461b485ba11e220444187f9059e3bcc45180bd093a3daa2fbc3010bee2362358c0790d5e2f4a2fbc5af07ce00642c185870052009c01085f70e3e1ecc3788f89111a243c45786b106a2257c42d90ac921f256c4be87e511c122be2c385830de23e2400c8029004e0084457895f009642b2457c5870b061bc47c488af11ae428c46d48af8096046c0e088a6911b161c2c186f11f12133483a83bf07861304457847503024732358ce5d11ca23ac46d45f7877e00641e184cd0042424404385f70d62130423a8fab030241d22fbc5af0bee42441f388a71176129c218908f0096220444587f90372437c2408505017237422fbc5af0bee241c192890f093e2232487cf5f11ad22361f383bf00f222345e183c721ba236a483c3e712b6238442dc49f111917de28f85af0372382486f855d200e141424e8dd10172216c4ad85f712d9216e28f83e7110e1204299843110b523ae1b68e3a91b30c044a688d911a6012c49e86b10982254405e90bf114523664a681b91c12242c19081b902ea133483a871f1cee322c05f8f3f20e1221e3fc8881211d219e29290848ef71abc497430191b224cc2d789370c8a3c1c43f8e8311021fe442383b71246220c16784a90ef613e4180816f13dd0c062d789370c8a3c1c43f8e8311021fe442383b71246006401088cf1c1606e47c48ea71c1239c44838301124d1dee4338485124e030473881b9119d0ede254851d0bb20f9c3bd430186ee1b3c2548887077e0edc86b8ead124602e47d481ad0dfe04cc83c889f060224ba46cc9370b5e006426680211122248c28e84a720ce233c70584e7037241d4457862706ca39fc38f89270e26065429186ab014624bc8368a54915f0efc1e180b521f122461df83c10a52130c7bb488d82de049c87b4865991a318c6404853818212a4429486382de451242dc6ad12190676093819c90a71df444287790ff219141bc91130909204e1b690729013375c68c47e38d9a43fa356c1291f1e369a2fbc079056d16be2fb88af0b5e236409386ac8b5f258c2fb88af0b5e24ac1b68e15121e0c7c09487e30a4206e40ba87ce8fc716bc4958801211e258a3edc3c717851ece1df90dc8d6313047d045f79be2243c2fb86418a5606ec2e9c133154916be320896512c6174c48786d10052161c16186eb115e0c8c35888d9036e45f44b088530c82161c2e9802905860d5c2d746eb86ae0efc2c38339202e46fa358c5d3121e04bc356ceb712c516be19b85ae8c83174c48787232252141437585f794ba23622e9cdf112c622bc707882111b110de383863087db049c7a743478c464482180cecf10fe206428c84c70f56220443e8129064636b473d917106021f6c35886ad0ba6017c0f9878d0f22204c87483ed086e19042fb834710091dee7aa8e748e1703545b3433386b644d215bc3e7078e10c468c8e790901030e2ec8e7c8067071419982b7006606e43e680850e46139c38f870b076602144d0899f0a3a1dea019c1c500660ccc15b80c309ce24443cac5050dd70e046d5463f825218fa061c1b90ab614540428e770766030c375870b133e1dee2ec83711cf91c2e37583b306e91bae1d989a114fe04a415083710e150ece18f83211341030e36b80851cee46dc2ad850507660f9c28a900706e2030c4d08a7d025205d4263879481870dd4449888f02ea030a1d9c99b14ee44ec1bac1291c420d6677c908e856f0ccc01981c5056e139c0dc8a4d010a0d6438f8a4b0d9e216c3e6899286b32934042903113260c9403c8c8b171e087c109822b18aa316c65d8ee70b6e412a15bc033038a1c8c80481c313260214526835900f20cdc5c783b504520adc65d85d9037d0cce19981c307660ccc01981c509ce07041ba8a5d038206fc4c98e6b148601e46db8a4c86eb139c32d86eb06ea264c7da90a486eb0dd427346eb85421bac526470b872a39a471046eb825e268418f8e468c7f01e428f831f0ef605521d9c3330066))) (q (q (ReplayFast.packedGroup 6 0x75c2d78b2086370834004822b16710b4606e8b16841b08345868b3505a222ba106cb0d006204240048b39044e08341038b4316621e2440b82d1168246640708b4504ba2c4a168cb4b0aaa2c8214ac53f032d04260048b39052a042416e8b488213042414a83630389042614a859b00122ce40ed87850ec60b6c58d803b02120b1459b410996720b6c58d8b4b074e139c1a780f30212042c13986af13f606e4590429580122ce419b84e716760a541a881c4852b1bcc019400980122cc414a82d10b2a0c6c3c0879f09990e861d08b4a899b2c8459a85c9162e13345a545c981b2085c58644cd8b8a2cec59a838f03a2133c26682a30b92167c2c585f9168e199c46d45c9966a2cec1c782a3168a19843b8459585a22cd414a8b3b071e2d0c2c881db0f021e7c2e485951689172659088a3161a0b4459a8b430b22076c3c48817107a132c2e488d9083238e45a088b781c62c4a2e4c2d1166a0a5459d8b43071e075c59f85c904ca3e622e4c189163617241fe8b41116715545a545c985a22cd42c881db0f0e093c0048b3103a2133c2668fe70d6a2d1c5a485c914a1228e168831d03ae01c411b42d1852a2cec0048b3104f2133c26882d103f20b0a168c8a316790a56590818d05a22c34589829500122cc413d80d3162d0b4614a8009041e2cc214acb21031a2cd40048b3116260a5410b88b6852b2c4c01b8b35040e1e1c12787850ec62d0c14a8b4b11a6062c58d88b3167e23bc1e98b4905a2042459b48ef88a2236e2aa8b409167002459880650b222c4c01b82070f12205c41e81d10a7e14ec26684d1008e00ac05088b311b3011c2658f6d1dc60f845a484450b521b845a2866b2056176a469cb35162622de06f8b0c852b2d0c59a8b130b2200dc10387810f3e1e2440b80091662035458b8295168e19942da85db064a0a8a459c3fb1fce1dc614a8b468013002417d8b37099e0bdc855400986361dfc7098771001122be0728b408ee31d940f785b900b62d1c14b8b168acf1bd40e2456181a6037c58b827f16690c6e18d84cb0acd002626580090f1a1e042b085678b3a165c59f8b451c721cac589456180121e343c0831b9b4a00ec01b8b1b16260aee0c48b2080132cf417e84cb00121dc43bf82bb1d6a07d45a185611b4a00fc0188b3f20462c3215dc4cb000201646d28089161a16745a19023167d002659e82fd0eca2cf417e856706362cdc15d800903dd0c6e284831d0a1607b418d901c91470cf459b47b18082133426880910f61223627f854682c305843a341eb83d60bba43dc4cb0a8d21de28b8bc090d3141c247854690cf14ec2494263872a098c38c402580360094013809104ad08862dc8220885b17cc828842d04751a0636c868090371abc4344023804636923b0c58d0b6a1d8440d85dc8e7300f439c46eb89561baa1e7c03f079d054629081508667070c199469b8b321a6a1aac51f06a9216e2918baa90273bb475e475f867242c235ac5990d69046e379811a813b14ec04e409f813e1d7a3e7ce93017d1e5628e8df28e6304a4898472183024302375c51910f51ac625090d68d1b11146c24641899a41d2319c121228117de38a8e23154d16be117815b046116962c8803b1fd112160a5807a879f16741e743d9a0320f643308665196d0f6663b865d18e90ede1518dff0ec90e8e50b8a110d5e28521cdc1e31e410d56253873086631abc7fc432da1260b8c83c42b590fe3cca158cba505d61392157c3551281068e05a8632830f12a41ec4137863e185a05fc5af017e04dc4bb81a3030e0abc47086450b0615f432c9009122206f42949123129a0efc00c8021195232e4201808717190abe05f813712ee061c0d185af02de070c80487230aba3ea445d849d055e253209bc0bf0346061c80481371175061e05f81a30b5e160c2c384cd030e2a7c4bb86f120ea3e240b488e10182214c87d4187817e22ec2d780bf026e25dc0d181c3030e39c44a684a50b06161c26686f120ea3e240b488e1055f049c7cb4187817e25dc0d181c312fa16bc2c1857d0aea256c31886110cb2449209bc1a3038602fc2d78725076e38d48de8907129902fe0d185af099a0abc09b832d0662070c39291bd20ea02fc0c382b1235902fe39281c30b0e15d43d986cb11223f5c6ef87250386157424e82b50d1a02fc1d18cc6817f066408180bf0e62224a198c32d026e0abc0d18721009600640108891038646f4043893d2026229a196c2af0f6604dc2c3857506621b2c19686cf21fe0df645986af117d0d764b486af12f10d5635789508663068c39181a3055e070c09b85af0b0615f432c835d19890cb60d181c30b06161c014857d0cb2330c1988c8305860cb41be835511dd0d76367864521fe22da198c357192a160c01382b9067a0d041cd8c671c8a0bba09bc1a306620df409b43318052161c16190090dd50abe0d18331153e0cc40d182af22ca0cc41ae888b034600642c385750042239444887b30e4a234c04388db0d961ac2157c2af03450d761db8330836f0d7439081b7222d0ede0d187250f2a437a198c1a3099a070c198817520ea1e5470e433183461ecc2d785830b0e15f42ba88df11b60cc447286cb0d5e0edc46991230bb219643228d9a876f070c7388640866345a40d14301866e0d5c8ae41a383460c042d7888d090a16940d183b70602) (ReplayFast.packedGroup 6 0xec454a41bba0122ae40bc8383144e2a5473b81bb06e21c7c57a8af306420a842d590a115aa14742ec8ddc8b572bcc190861715d514ce2d58533152916ae8d88af482f305e457a4533870603e457b4179904227446f8817887073854513838305422bcc7358df115aa2bd483089d087072bd48528df113a103e61b6835107062744299895512a603e45138af50382046a299c31d1c922bd21c1c3510fae2bd2189c7d3063e3a32188c3830df90ac61378265190e4542037c311062601ba028c05105610e9678185330eb9057e7998431074904ce29581bb0266057a2cdc1c32379165634e86dc8b27194c348453f8a7e0a622c7c3c10786124c05f456d8a9221da2b3c03f0ac31674829453f8caa02fc327445d89560f1c22e45098b561aea266c16f06f23a6c779448d9fd62f32242c29f01ca036487844378ade3bda216c2ed215e064c00e90bc876715147ee4345908619ca10ec865068a087419f8c5e874f1a1c21b43a18e4e15721c1c5930ad90c9e3b587310206054218dce431d9d0bee32f866718ed03ce07983b314990bae0f38e8717310b9683c886123510b7e28f8e830ed63cf420442d985b203740728b7085b32dfc06d8c1285a331cc5c580df17d10aee24684c484bf0234216425385821aa210ec34518fd086e0e881d3053108666438630841b321c34885a30b422e92104c265038908165aa863683eb0dc40ebce8d1ea103e61c180f882c7165c6fe881c82c30bd438390868213106477140f3864a0ecc4c940598efe081a017c5b90ec900260048b2d01e6088c02c8b2103162c6c0178b3f1686002459684cb05ce0b645a48b3909ae1b840f18a7c805f002459680f3005e2cd40e784cb0f7210645a081090f620b42084c4cb00122cb43dc80f308322d0401788b7166903ce02c8009165a03cc16c8b3881e703cc5a18b0d00122cb402c831d05ca2c6c0a584ff0a16058c1738b490dc2078c4d040f3961a03cc589802f01be2cd2079c009165a2c3418e80590a12142c27f825f05ca082c1668b1b02c62cc418c8b3702960bec4c9405980b20aec0794059967601641a8810900124684596405982122cec0178b3500122cb402c8b1b03ae002459682c7166e14f41708b490e220714079800902c22cb20ebcb1b01e6002459684cb1c722cfc0eb82c705c22cdc34d8b4883af00245968109167600bc59a85090a162ce41c781d705aa2cdc102820916620c6417d81f51519081658d81d702122cec0178b3516720e3c28584ff161a058c0a589c103eb1c1c5a541d7967600bc59a8b39071e03cc2658e39167e042458d850b09fe2d240fa84d70b3226ec10c816282132c6c0048b2d01e6132c28584ff070e0cdc59c810905aa2d240eb81f5041a2cfc26b8599040a098410c8163133908660798009165a073c3d8822304122c5c5a18b310dc240dc7a086ba840b0024596810905aa075c29e8204841b002459682d5169203cc0178b35099e132c268883f1c7211142368b451682164c336861910721ebc16182f7064d07d659c80f3005e2cd40048b2d039e132c0a58b0d0f622c5c0fa8b3f0f72106406e8b4083eb2d240048b2d0a7a07d4102c71103c607120fac02f166a002459681cf01e6052c58687b1162e03745a0814504c211bc111860116860fec370873883af2d241c380f31676002459686f5168a09847cc8b2082132cec59b833d02110586265869b167e02d441f40f382c203cc0048b2d0a7e078c19b82090446065c5a18b311672002459685090a160bac1698b49166e0c6437082fb1499058601788d282132c841d08b3c81e700bc59a8b3b00122cb414a82df00b32ce41c791a0805f0024596802f04a62cec12a8b1303ae2c3402c82d3166e0cf42b08b3c80b3002459680f3005f075c5868009165a04241758b1b005e081410c821d16622ce45a180590b6e058459f8403090a1d1c70981f505f60b5459b416180b2002459682eb163600bc26587b907f60b542428161166d04260eb8009165a14f4265850709fe2d241068205043208745988b391686163c370821b107e1ee421582e508d6042210dcb430b6e2c3402c8009165a2cfc20185df1052384c0fa82fb05a62cda106c009165a083410c8b38841b075c5868b1b005e002459684cb0296081410e8b31168601642db858f0dc21f4459f87b907f620ba0ebc00904362cb2084cb3b0e22159c5a240f38a7e095412981968013002459c820d044a03cc58d800916720b6c08481d705760992134c6870c6103ce0048b39041a03cc58b803b06362d0c103877f1c2640dc1098b3081e703cc5a4820d0212002459c81d70a0e13fc1348b2102b613341d380411e6a22cc80144cd80122ce4112820c84d3002459c820d01e62d2401d84cb008e3db41fd822506362d0c2c88b35040e1e241348817166241143b843a785ba0992162c0471e5d03ce01d831b168616446d2820d00122ce40798b3f058a2cc4112826986362d0c2db820d008e1e2440b877f1c2604240eb84cb166a410458b826907c20fec20c810b0cde2d02134c5770b521ec413442c5841a00241098b38821716442db85dc81e7042401d831b168616446d28787049e1e143b1877f1c2608340048b3903ae135c35a83fb044a084c59885b720822c5c1d38f350082042c0798b37058a09921d3c0091672083410982250636)) (q (ReplayFast.packedGroup 6 0x1e400284a7146239543918e0522a91b568d4834f06be0b9c298c273231203ca297d1a90d5607dc1a7898f13960dcc0c882ff0df214c4297860b1efe27740608f9310e9072e0dc81c1038a072c26ac35f13f5072e0938373088a196c1a7835f0e5e23bc0b790ff0b7638dc3b781670696072c36986d50ece23fc53385f31bce0c4453e84d51ae90c4618886fa8e5f09cc18e872f01e507161af89a0832316ec435413395e607140998aeb038a05d45798f57069e0d7c40384c10322321447590a3133923ae47580f8900f18ec55d83670dcf38ec3eb899c832304848cf8190846f423c40386e6838b2bcc7ab871f069e0d7c11b80bd09820db47c081c505bb046c71d89f6846f2bcc1a782ad06be00cc08d8b0d0c76148c84d868b05ce0b7411b4b0d86da38ec3eb898a95ef153407c4af38aaa02f457944dd8a321372579c1b906be2bca57ac0dd01c62d92579caeb0aa60ab4552834f236225fc4c983731c7626748c482e721352bae1af803295ab03845eb49fd93fa260a099c52b02660b6c78d4abb837236ac28285589573152c8ba4aa783723b2c2ac4aa5869e321254ad09f09312a3655984ad15792a261b38e3a90db152c357851910d92a0e39284e68f4302ac6e681891fe5094686887ec812b094404a417b95061e845444139827205ea541ca8317b12a2661180d719f12a0e5f980dd17fd006e00d8f9c8f43038c06a8c2a8f3b02b43c58e1080070a8c3d0879d1bf638340014a8180f22e123c9c79318d9209603188248e1f3cec38745db8b6e16442ed8fe5205929e67688dd094e73a643a647938f26305a537d0070312467a536c75d0a02402a534c09b14b7034452d8e2a8c6718cc41f4a6581820ada52fc51b0a9201e48244a5b80d2034241cce0d000d1e4e06c8b848407080c3c9483587f61312415c15b192520a61fd83de8e9b06042a3464b8bde192a39ac6150e9a40b230ac0371c0102a60468735015100062cb8615106a20e47098dfb207e0004796410b8b2216dc08588291056384c3c081f300023692001d047000636923c9c13b0055192e82887930c950f3e1ff844f079d29462b2877f03b905660ad81590331293e2d48f00949712f40684a2f945e2612523c041032d291675d849a9487419c4e74a2f9c9e272a398ca2b0e6228da513d1c9157527f64db804b137d27be52e81be93a3261c4c583c71309268e8408f9f16f1265e2a686fc92cb28343088a1692c7112440543a588620e924b0c37906da284a4aac16f1e551cd639a90468b1b163478b47f585ce3bba30ccda71411181e30386f088ff10c432284a108fd12968bd887d220d11fe40587f510fa456423f43a590161dd43fa8f0484b7191430c425984b60964391415f8942057a1c0c4a50a3e1b5c32283e707490ad62ec851d09621b3c1c082b507ce11cc74180d908150d861b0870720b2079a4a0d1671a7914fe15c906288e717644a043bd83fa14fa0b5c6af0bb212c41de83c508e6182c0b549539af235bc2aa8c9c9283191433a884310023cca3a1c3910e861b9a3b0c65d0ec124ae1bd8a648c9716e432549118b1e3fda0f5c36103d5243e1af91b4804b004c012408980620222485c04d1bf1052628e8148913b152444e460389a6180a483c3fb17111e56258879491eb163c89548ef86f2370a46dc1d31fc10fb625383ec8e173e445f280d90e151b6619083251301138e36d86d885d307dc17484e291b301e425380048db3143436c8f0c91a703545bb48b785b60b748d448b39a1a035461848af893e39cc71648a3885e14e224fc431093d21de51883e714411f4615087d090cb3a1c7ed41ff828207fc18c449f893e3b92189c371062521862658c871c0d0ade28b849f056d20be32a875c8ee31dc417741eb8d8a07aa3f9c28b1a891f461b98a5e8f730a7c7d147b186c241a23d7cd0f0aaa34421a2c4a90c8a23b41a247719cda0bb23aec4b51d851d1e15290548e7318b481d4731878e2882391c4b51d49119623285468d770da4504417d82fa032c015469b83f20aa41978d39062a17842f282bf0b1608fc29f4653894e2b02327c7f301cd18de61c8c430aaa310230fc7c509f63a3a30cc4a10905185e25882b51d0617de29080791da5177e27b8f488bbb058413345c98abe28ba0b2c13502c916ae52c8f291e45157e36784af0c22153447a453397f22f7406e8c0e876319ac656439f8cc633ea1c0c6450bed0c0e06f8c6a8377187c11f826a836f01e4077417988da09ba07cc179144e06e40dd8179144e25544a980f915722bd436781750732383c4e88a950a420c8c0948da706ee3e9443f85d10ed61eac1ab8303066e3ffc0c981ed020603dc0a9839f1df503e657a81b715ee05e451380f9152a0e1c0dd83210e4e44b456a851d070227441c1c52b161d0e060bc8a2702ea06dc57b80f914da2a520ddc1bb157206dc57b83510a650dfe0dc855c837705e451381bd0aba06ec0bc8a27037a0e047e780cf1f5213121bac1af035a0a8413f8c7c837705e451381b902f2289c2af8ad502ea424486f89d10a0a01e46e88b8f00c23a120dbc1b7144e06ec4e8882115e906de57a81bb13a20dfc1d88af31cd62b540db8ab907060dd454a41b786fe0ec40db8af286ff06ec4e8832506462ae454a8723037a0dfa1d8c6cf037627440068ad50a52244455c83830542) (ReplayFast.packedGroup 6 0x51e83c91a9078a040c26e8d1880370284848835722220d8c00d82a10cb6051c0508db9069e063410882cd096205ac10282bf13b9081605084b50aba346c12c820482d7263c4c88989096a10e4787816b13150b364c289cb057f0dcc18d4211854202846dc84a9042223e4239898e842323e44c2418d8036051c050834f06fe437c0dc8175096a141429181af06ce06344ee89df1c7627620c6c34f06ce0a841c9836711da1f0200dc363069e02840a382cd003612d4787848713d2279c3d289e08037051c16680a100363c3c26089e720ce276a00dc147059a0d3c00d89dd13be1e944ec401b828e0b341a780a1057e084400d84c113d2279c4b08e3b13c1006e25380c1014236e42ae801b186a06347f5827f06da35da166c34f01420afc4c78991131a13047878b0c857f0dfc86f81b902ea13042828523035e27a44f08a8913cd08460508db9139213044e5837f0d9e26142438f631389051e8888211057e051c1a782cd05420d7c47542cd80f2147c192843a84230afc0508db9069e0d8c1af821106be02846dc89f0857f051c05090df0a0a05d40dc837484e703540718c34803703042538bcd186a006c8194211842242fc53342119cba2ba20a3c355028e0d3c1af86fb0721060e1b68a82828f02846dc8fab1bde14fc280882f15d60e141b181830c821304787821100f2051a108c2ad014237bc282850309fe3eac0c684c11e1e14bc0fc832f0632431c15f82cd1d3e17842f290230422162a0a3c35f069e177c0a38273155d177e3738a668a7f0ab457580a11f5606342608f0f1b72121c298834f06da2c4c13981468a63302c6bb80e31a1914be5e68b6f01c62e8a1aac1b906aa02841af880d171d1376733814c890f02848058501105d11de1f384a70a42049c0608f5f07da3aa436f915e887b01e42588bcc887712c41cb800d0bb2177c3e243e38a962bda0a3ca151416284450785210d9e13744368ab9098e0f9c0a3873a87232b3c4108a128143028458d4205896a08121c1c8631bd60f8a1aac1b91ce2187a17cc53113d5018e291883300c6021a16ec35f0e1902a63e989e881430d8c05080a885b708f486440a986ae1c9a050c2db070602a481080bd098212f416e80a100e20be41af82e885f328fc5748afd1606299458442e7897e0be2102c18d03060812054c3570e4e14bc575835f05b626841af82db06da0284038834f1c820e4418e80a905ce12f42ac85030a0a27ec526853f09990b9e7ab801b20660ba426089fb010a29dc06084a7183502a61af82db014201c42aa818d031602a41aa82e710b629f44fd8a7114ce146c87f85bb078e12b427b8fd485cf10e4173847500ce3cda1aac0a90aaa028416d834f1c820d7c47e8a4d0276020c32a88f485cf1c8c33d875c815306342aa80a105b60d3c1af82e705d2111400d903306da27ec53b8a6702de03044778355094e059c71b8bdb069600d405442e786be0b9c174c9fb14e21f9453b42e786be0ba44fd827314f90b7605e852b06ae02845cb901710661c2420c843d1d890b6e16d81c10a560e0c1ab834f06c60d7c393848706da36fc7c082dd00650b6e1b182e706ae1c9c1c1834f06be0b6c019811b16190b9e0c18641031606342a98555070602841a7835f00661b9c8bb8833069e0e0c1af86e7213a1b0417386ab116e43748d886cf01420db4767831b0fae17b443e829f0a9a1dbc37c860b0fea021c42d8995003e018c23b900508761a023fac2e9083e40e44d446e78dce0dcc586406380c6019c6ea47a586e638ea297c1b906ae028430f8f570a5d187e0ba861f00423a121c1c17503720d5c05083630e4e19047ab83830c3f05d4742801b0022007c0308a7887233a041c842db8a4618ec6df87f50a46028441984c30d1e1a2c42d82db13290e461c8861f0f490f8e25483e2965b17648264b2b8a3a395a252c16f094906760b7819c96433b744bf49a59b4e269258dc35722212c5e02580f886072e0c1818be696270de45084a8386f22a0a050c357014244423a0c4b10bb201e43a08e16961f14740614af390a63bca541c37713fd05ae2a5816a93a71b4474e49a38d5e03e24c9c9fb134629c2050caeb0de60e1c050872691d70ebc4fd48599e86262a406c07901091bee4fc8e5d14fd081621c8723040a17e437d8e0484e7131c2a58272900f38544c946d58daa279a386c70d13f11f4e4c6811b13cd1bc62bc857b0de11cbe8478a068dfb38540df46fb8a0e3b0a36ac98d0096274a29cca3d00962bea298c9d700962642297c3630e4d0ebe09383ae89ab21ac37d42ff8cf6163a139c16f06f20d3c0c68e910b761dd4435880b10b21bf20c8c549209102861af80a1150504ce03c84a7171502860508f85032204cc0e28133069e39041af8e151499079670a8a9283971b5c79887d2832302840998f57038a13540c884c1097a0d7c4064191838a13541a78e410ab2140c282835f04e61334526831d0a7d02865758133055a1c7c2aa81c1031a06e40c1818b039602840c884d5069e0d7c3fa853083230d3c4c789d50322153417f40a1838a13547d9834f06e60d7c3208b7911de09cc0b790ff099a1df471b831d01e61b3427b84f3057214e447e8a71231207fc1a5813b23ae10bc0f2802b047229dc06380a08397062c0c181b9031a07040e584cb235207dc29786d51442))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c3b58a7b02a61c942cd82ad066e100c4a042b594fa070c042804b01f246f453d82b514ea12d405e8e60873b0c9474b4333853e0ccc1ad43818702344c68e865f1a3d0e061c086690cc6348a1c0c6e71a290d6e6c586670cda365a199c6650cde363a181c2f50e26098488542db8a7a3f0474342a79d0e3fb2149c0af1bca07a41d5407d80fa0cdc153916080fb0cdc03e835b0386456a0d2c0af031235f20c3c0af231504d605582da824b1abc2a58dc90ede396c26c86f702060f143058f4c80fb17340928337066601f40df81c306b604d47d88aa9140e061c54980790a3e12c415383ad076a43fc2dd84f70fba1d9c2048de7078a040c849839c830f39c48508a9915423b343998186826b049403e81351042282209ac337066601f40df8125034a0c0c1498337066606fc29081c306b606648cf80a307c60e0415386af075a0d9c3eb81350cd241f2181c337066606fc0e1835b016a066408187ff0242208450141a5866e0ccc03e81bf024a070c73881a50527040c3ff81210701069619b8333037e070c73885290ab212741ad819901460a9c1d683671d9e21f43b7813523521aac1498821140104d676788810eae14841f183810ffe1abc55187d720fa052c33580ee824b01f419b8125123604d44d94125866e01f40928917136204d63d281170269049603e8337066606fc0d283030f4a46bc1c087ff0206409c09a81251d6e231a1c0c0f90096280a09ad027026a1ed2181c98104b7012c4d441a580fa070c19b8333037e0d6c05a819902061ffc0d28115023e26b20d2c0b506b60a9c23081c3115205dc7388337066606fc6958771112e269c01582b51f0e26aa03ec5cd034a07dc03e833703860d6c15383ad06ce0c9a03ec1a506b6070c695833704b625ec4be89eb0f4a14ac03e878b0f69096e0d2835b038634ac19b833304b628f447188e513221e9429587711d6228b48d7807114721ef451190bb014a040c243425b834a0cdc199804b04b60c0c17c853915b614742ec904d022e121a181c1a504b60cdc19981c306b622a43b888bd117e27a44e682b513be434c7c38dcc84b7070c73887bd05f106960d28303066e0ccc0e1835b04b60e0452e8a2b144228ec2a68da70c2221f43f58dc90ede1bdc355909d08ba28da1c0c25b034a0cdc0e1835b085a148419186d1066e0ccc0818fd11726048439d8a3484b7069418183370666070c1ad90a107021b5c15383ad06ce3d4444087f914ba28ac51d8a310a9a184412d874101aa294a0cec54d03390e060e190a1034a0c0c19b8333064614842ef81031fa22e4c09080f90b9228d2181c35b038602d40cc88a90a8605a4738833706660c0c5e38a2114760e0451890d3024212d43f6430386b6070c05a8199020604a419b83230a420a9c1d6830306ce01c47de8f50834b069419b833303860d6c40386d50e1a263c4ea87b70a9a184443e88810fd637243b787f90dee1aac84e89e3101a27748508a2f08bb117483f8f5a901b030412d470d834a0cdc19988070daa177c08187ff02421c322efc35b0386064c0bb83370bbd201e08b835b034a40a439083748f7b0cdc1ad81c31a560ccc8508dcb017e1ef43c58577039e074c80647bd866e1e9419981c306b60dd40bb90d48f6b0dd41af8dcc834b0d6c0e188a90a8605a405a81991ce21dc43da898f06f23f143db8883059e434c09081a50fda030425a89dc8f6b070c19b835b016a066408188a902d20a9c1d68367121204845e3898a8ee302d454e473386ce26ba296c52d0f79028639980a101b2037c5ee442da1a6078c21645df83c6177a2e6c35b066e0a9c3da41f78ee22aa20a0c4cb05ea07dc2e68995010e05047a545dd92aa3bc21cec1e30bba0d5c1ce47f58cd233ea0b2c081226d01f603e81648b97172c6f343279d9e0c9c43f44d58b7613523ebc6cf0d5e2a6c76747d399e60d0467347a586b602bc08a90288f2b070c39290068a5b0464120852c8ee3297451f4747824206623a0c1c31ce242845158ecd14611cee3a08a1c8a5b14b46e643318a320cc2386c0f90096262a384cd0d177a037c605417988d605e21bdc12f06f62f243db46fb8bf21962180c3670601177600d85dc8df30d9c48444878d56121a177c1d5039e0bba373c65d1a2d1b7e0ea8577039e162436582ee8d2f078c179464183c602e407580ed014601c42398287045918862508a6a8c07011c78c45f7803640422efc01b215d14fe80781088a5f006c6b144f5803634d201cc01b0071137619189d2890f006c437447380361d1a21dc01b0c410e6e00d91ba8723006c7ed437580362142179c01b05e50bc600d82f085eb006c17a42ef80360bba176c01b05d90d8e2388a4e86bf006c846432780360c9a1abc01b07350d5600d8864869f006c3b841618036058218dc4450c050ba600d8ede85bb006c69d42cd8036439215fc4b10bed096600d90e2840b033c05f8f64829312c403c88191d061dac0a48794838b128c86d4191908213d434b416b8a2e0642050c8d316dd006e1ab80a1212244440b5801b0389063603c91a480370d7c0b5801b01420d3c0c6820514e200cc17489fb132616ec87f82dd0fba13dc25e8f0f0bbe29f4108c51f00f212b475542058372187c5c7807914cd063600d80a10a5221cc86f82e915d505ae552801b069e0d7c59091b1100d) (ReplayFast.packedGroup 6 0x1f400d858700521b2c4af836512b6255c49e85d906a2357203ec02900fa09ac49d407d84d601f43bd893680fb02fc05a807d034609ac49341a38052160c2ba87cf0346070a03ec44500fa009c1358376804f15d401485830c62006c05f83bf00320f0c01391a7097236ec78e858f05060a3c0f88223224d0dde49b892f12461ba4499407d817e12f42c7863d112201f43928937125e248c783882d103501f644880bf097a11142c3857500521b2c1df85831b1236542278da30c7201f48e343659346256a1aec2a500650c0601485d9055d06c6014835d12ed04c665385551b05030e05a80be805302fc01480b5897a04c2014c02904d602fc05a89370d9e012c87f8927113e12d405e40b580520dcc0d88a5d0b761f043ee8751006602d4061896d12b6245c6f8830121fe13dc4bb82a50a3602fc1e182a1072a0c742578a630c8236ec4a640c394ba012c410890d1be2229a014c26b03622384467908f06da22143e588e1003200a40138021006602d446b836506ee237c74b80c3064a23146f8888a86ef02fc1e183c10e3e12f47dd8d7686cb02fc24e84af0b1e195446f41b1837206c405f83c30782033c52241b1806602fc0dc817506ca3e241e183c1019e126c0d88dd1051a14142ad87011ed10ce60ba8074866b05d40dc807486233ba40194301914e22ec025888a816b18bc05a42e78ece37a45bc42ab87fa2eda05ac0b521e909b600d81f084d701f4019424d803636320f8c26b0065070e05f83bf0786244a0a4c0b5006505060e08ac6826319542c740f384da00ca061c3690ba502de41f914b05e9024e00d90a8810b006c3a3407580360652019c01b006601d427381c3018607c4042810312123edc1b3831d22b9021603a84e70386006c0c98175018607c4079808507f600cc04980b7153e0cd488a89ed06ee1f5a05bc07509ce070c00d819302ea024c46188c102ee066401980c303e21abc04283fb12fe01e405b911513f218d430b89f313ea02c47c3824c816f01d427381c3010a006c0c9817512fe01e40cc80c3028207c41fd859b0e4a3efc30087db13e5024e03a84e70386006c0c985450332024c2cd80b1029202dc3af852b06722b1c81380bf0261052606186cf00ea139c0e1801b032605a409383011b6502de01980c303e21abc079807509ce070c0428b2d133d024e061804b00ea139c0e1801b0332064c04980b70082208470f8998818703cc03a84e70386021400d82ab13f6030c4d0852b02920dd419a819902d2024c5268ded14ee2b1c42b8e1e8293030c08b89a0818701d427382ab13f6049c0e1808500360de477985bb0efa1d9c4428de70e32040c31e81990186166c5ba8a7f15e629da061c07509ce070c0428079028a052406183fb0036175453842ab8292030c263807509ce240447e80f30386021400d817507323ffc42a81931342293408180490d5a369c1f283e710fa044453b8dc9018a3d6c6e98a70829301d421640f380ea139c0e180850a2e147428f80c30292268203ac2e708ba03cc1b9803305560c444d080bd0382052424e84c1097a030c53883e314ee131c21880c1074a01d40b4889c862303cc17382ab120223f41b980330036049c03b8a4d02760d441d790fd02de06cc87f88ef0b760a7c18e816705721b3471b876703f218f40ff834b1bce08e4081829b004a3b2417642e780660aac079837314ce02140e089a105ce29dc2368a710a9a11740b78b7921fe1df427988a321710b9e07982ab010a07044d08a6708ba196c48088ff11f623f41b9803301823b8486c8a4d0eea1df43b788850e321c5c32386490d9a13dc36991d714e20b9c061854b06a20c4222ec0f305560e1c01986f3152211744d0446d9b8212cc05c863d20ca4362079c0f3055606e44fd40f380660d4423682ab13f6382415580f30f2e2932236c2ab003627ec08b908a855700cc1b683510555117653f82a1075d0ed672d85f510e2398a0b6c01b0331017e28d84c7063e24ac0e58b93178e3b8402f85bd020a041c0b6916f20810ebe1a883ae875b425c3b39088862b143c18c42ab806638ec0f8c141018506f6875918d10fe1aac3b589052351052600d81c1023202140cc83ab07f6467a0a0c01b03e2050483b81491182070408c852d075a06620a4c5270283050404281b90292139c0f8803303b225fa0a4c141038602120a0c1f107f605040a48033037a27e43ca84e703b30c9470d41bd83720ed20a4c97f03720cda0a0c1f100661bcc291865b028225fc72f8893111e37da0a0c5d90cb607c403c83b50292076443f86cf0c2e3b3c38a800d06ce18f418e832509ce06f415589f5118623044f68db5062a031c0668141232d07c60f8842d89ce070c04283b587f60cda1d6d19f075718ec00d91b321250cde31d801b024243740cc846d233d050629186c905ae0b548498f452072406c419814083e300cc875887f0ed6220c16781530236012c0e0899906a2446479187d10172266c7ac899e82a70dcc09381f12149030e0a989f7018607047ca899c856b379c2dd87668187054c4fb80c30066046c53e415394fa030c00d81b902ea064c47988f1032a03dc1b38103010a3b3c43f876b022e26741928fd88187006c47988f109ce070c0428a7d07f6147415a89f7073205d4707899d032629246d38377020604a41918fa510fe)) (q (ReplayFast.packedGroup 6 0x78c13a8287019a026c32a84bd0036074c00085e50ade0fd42f086510eba461c11785cf0a8608cc281855920ba0df2000c26b019e0f040c181e304ea0a1c14580cd0caa12f400d865b0b5e00042fa80af0a8609bc249850107ca155c3418231008e00840178c0301c63592017c3cf12a630146b98b5719c2334c0858ee70802176c3bf8e13005e40fc76786d700ba3e321e7c3cf01c62fba1e7c0e318122f7c60385b507fa1692010cbf51a0e34146648d03205e342a000c0cd0caa0a2c14380cf04ea078c1e081d3096e16bc25e826b030611f400d865b0042095c16082330c360bb434985d3235608ac0008d09173e341466483cf1a05000634d8001000a35cc670864b1ae100060728bb917762e44227800117291a6e66f8d6b1ad2192c5d945af82220474010437d846216bc1be85f51e3a021a1e0c1d305160f022f2c347054a179434942018bc20802244c4990a02155a035c09100d600aa242c48515e911b62df846c8887122422146978d2e199c3368da08d2f36443308d928d03037406b8b688c57036c3154663a1e2039456a464983ba12ac3bf4307860e0c1414c45c58b7e171414c464198e62fa406a8c1a8c73044c279462f86d61f22316c031040d18ae24290f101a62fda1c0c3511aad0d6e1d981ac86670e04199866b06b518a600d81968c4f006c6a145df8036324a260c01b192d02a6260898d14ba02a40df44c1804e0cd402481b9116a02ac2934311822208120d0c175003606e42ef414182ea049600d85de815302a409283870e4e279c0cd86d51e2203044ed812f829214e439140a98152049613589bc8153279c0cd81250152050436a412593ce04bc26991430336006c36a812513d2050688f8883059e0c4479189da824b43ac43e8149024904be097826b1be227844de852313ce1c9c86f898d0daa0dcc875900b1b72220444189db13921fe416780c110ea14dc0d0412f82323c4c4f04119a012046449880bd0a5613040e08acf033600643678a271592050425f851915862ac406083e712c245340978df1037d046684881191be227ba311c01b0f7d00ce6ed8032890f121c0194135826a00ca149c293006518768b68032830f061c0194303860600ca0d2c1a5006505e60bc80328c371a5c019445d88ba00ca1b0c36100650d561aa80328c2f446c019447388e600ca1e1c3c3006507ae0f580328c031ec401943c1878200ca0ddc1bb006517d648780328bbf22a401945d5908a00ca1abc35700650d1e1a38032896f12dc01945b18b6200ca1c8c3910065174e8c080328b9b460c01945c99a7200ca1bbc37700650ace15980328b7b33bc019459ba1a600ca18cc3190065163e80f80328b171874019426184c200ca0f4c1e900650926124803284ab0954019425d84ba00ca059c0b3006502be05780328497092c0194243848600ca123c247006509161228032847f08fc019423d847a00ca055c0ab0065078e0f180328b0f186c01942a9855200ca2c1c629006509be13780328afb18b401945758c5600ca2a5c623006509961328032869f146c47784cd1b920ae401981e3069d14e631780328983130450942a7854e00ca158c2b1006513062608e768a5b27a403c8ae68a4f0444279c2050859139e1b88fe289c7006c0c944c189823acc54887cd0981114e0588452898304641d5c26b1425046608c824d822e009a08cc0bd003607041c388dd003228d408b824d1be22a4471781bf0e06369c51d887f0642146440c8ec10d561c4423787208033006c5cb9017023200640cc83ab235512ce01381828957384c41c448783c60cbc176407b82961d2403d446d8c0a0a9200cc0190a59061e00c818685b7006416d42a780320a9a230c0191ecd031600c80c488bb00643d0445380321e72101c019040510b600c8a7886c300641b043d38032138a1aac01906a90f0e00c873882fb00640be43c180321a6a175c01905d50efe00c8680868f00641a341e78032079a1d9c0191da10e6600c88da86fb00648cb4377803236ba07bc01901ed0d9600c90ec802b006400a431980324402180c01910450bfe00c8e868247006409142578032095a157c0191b990a9600c858a8057006401541df83be0c62134c7d507a5099e3ac80e883872cbc2a341b18c4e00ca0d1cfcd0065062e1d980328187062c0c480b4817f16142bb85590ab611bc13440b588c200ca03ec267006500a66958032804f006c0dc8fde804300640e98f9a80331ecc05f8027212200640108873010e15d42be80c30bd600a403e81b10346070c03c80b5179e0c044be41c3804e02fc4398029055e253205ac07d0346030c0d884b100f202d20d1c027212200a41be88ba816b01f405f8027212200640108873010e030c00d80290b0615d45e68bb1096a1bd43188bd080fb02fc01390910032008443980870aea15f406185eb00fa161c01486cb077e367c5e98d89080625141508033054a34a2013c0bf004e02d425e82fe816b009c2ba80290b06068c31840278f9e030c05a8027224502d603e802901861f3c00d85870aea1b2c05f8f1d016a070c4a2894d12a2184415783511ac1070e3e780c3005202d41df81c312fa25bc4bc85d9078e12ac0988d7e838701f400d83bf06a2070c3088e191a960f1c4b641c38036161c2ba80290d960efc4b481b108a502d62ba80bf1e3a) (ReplayFast.packedGroup 6 0x1aac18d834f15b2275446c8aee869f4634521431b86da28ac3678a2d130e0c941a8874280a3000429183fd00360144090919f0552099218ac35121fa0c741a74205897a195424441e993aa390454c41c580324084065898f0566043e27e8a068033032c1fe8019212228844a3894b15b228bc2a6810f02422b8c02f8a93065e0d441a7410f86a2133452e82b9090e2a4a00cc0cb07fa288456c854d021e006451781c50aaa07a4571909d0d560d4426a41e99296251c02f8a930fca05bc87f835121fa133456f81e90d9a0c7415c81f9062907a61b981671d2218f43ba8493085e20120e2c3fd15b2252400d8193063205a42a187e502ce2b7c31e84bd07ee124a00cc94907fa2b6405e81c100320dd424e84bd15c605a456f84c70749043e08183fd15b2032c090811d0222045c5718a2f128e28844a5805f15260cbc1b982a903c6265433e868b0a36043c09389490b9a01c40a789110ece071456f410f9e6a1732065c335004e043c0dc912d01962524099c049022207a427940cb840a043c240831104d6032c0138335009244b40dc824d127e04ca126c02702060ed2102c10f06221c7c0138335009206e4896894f0267044408b861f040a0932087c027022e043c24083110e3e09ac06581b9225a0ff400d861f026627ac57e844f161104ce01381110e3e0cd4051810307fa093405c813301f20c6c4f2424d804e0cd402481b9154e1a2c34780ab049904ce0518103017204cc4ae88bd063712b428c413381720124051810301ee03141b3848513ae2bc42538518821f1204188871f004e0cd4081810f0a2e04cc3578e5b1b92217418d86df063a3b0218dc1030df203da099c10f062244b401381b9022e187c099802702220cd402480a303720ff425e8aa7018a0c6c4ac413383d2009c08b8111066a012408181b907fa006c1e58aa7017212dc577813313a90f2e345868f049a02e425b8959040909367fe842c83d302ac19a417d873210b2087c3350156009c19a8049225a0ff4126817d03d24334278810f12d608120f4c027066a01240dc89e3117218e20bec24d004e0cd402480a3037244b41fe8145090225ac1d9842d022202e40be81e8849b09ac06581b9225a006c126861f07960d4454043cb804e0cd40dc817507fa024c02480f9116203dc1d9842d0d9e0d9c05c8717110204443fc817d093e2762188c26b0196009c19a80a3020606e4803855b0aba3ebc8188505093a374405c83cb0622117c281851980f20c94327450387fa03e44ec8887093d117e0dc900706220ff40138335009244b41ee8cab03c6455c62a4311879609ac065845f02ea06e42ad8505035e0d9c28a9031004e040c89683fd00360ed41888adb138606c438983250d5639f466087611ff10c460ba81b90ab614140d783671ba2145401383350092040c8968503129e0c42281c01b03621c4c355906f1d9d117e0dc83fd004e0cd4024912d2062187c80383dd1ec206e42ad85051ba240c4013833500920ff480988a506210f2e1fe8027066a06e42ad85051ba202e489690310c3e3ebc80380a30206006c0f4850307fa44b40dc826b01963ebc22f83350146401c818855b0a0a374405c81e9098e009c2ae849d0a2a040c32d801b15b2251c4a58adf15d2152421883ca88bf0cd405181b9200e40c42ad85051ba202e40f4861f0aba127428a80270206006c1f1850315b2272c56f843108be1da47dc81e488bf1fac6e4845f1f861bd464b4503896e404c4ea44b79eb61ff40ab849f13ba113e03c890683d3278c57180f9115e2bfa065c335014606e489681e91566113c0658ad0889f0ff455e871f1cee46dc80389bf158a297c56540cb837207a40ba80cb01262b2a065c1b907fa07a455e854d225a2acc49a8a8d004e0cd402480a3020605d42698f5b078e0f7440187ef1b8e02ac562842d097a032c05e89bf1d0a01e45df41e9804e040c19a81e90de6113c26989091f6e0d9c18e86df01ed113e0138335009244b40dc83fd090203e44968aaf01ee0d9c76788810ff2113c56084bd154e02440658020889f113c24f80b9027112060ba81b90125113e05584f283d305d40dc81e90d9e113c0498acc889f0cd4051912d02ea06e41fe871f1cfe39dc8db90070a0a145422789bb01f22b045578dd1035e01e41f3843101720d9c24081b10fee1fec3fc8e830eb6220420580e90e3a17443dc41e98a32131c01383350146040c89681b907fa196c00d81e915562ad4490891d0a921c7c73f91b70aba1414556849d1ba210c405c83cb83621c4c3558fc314aa3b643fe83cd0796055c7b98879090605c40b983eb0c8e1cdc41d861283d31b3c0f48335004e040c1fe871f157e24e47ad80f706ce20da0f4c1750372156c28281af06ce0cd46e88091004e040c1fe8485124a07a2242c6cf106e3d6a23ecab51566242455741e981920082059c0b303d10ef62bd856f055a0ef21fec01b03c60ff2227c653155d10062c486cb05e50ff60a48583055209ba1e7c641079e2f540718c12879f037460f42d985b231cc60d80d917150f0605781e983d209ba160c05d000a1a042428b728003006c00084bd0caa12641fb84970a862a5415684410c120fd428781d300420b040cb437d8fb21ad2160c5e50bea00ac160845c80bb18ac331402f9dfe291c0434021823a04440154001847e))) (q (q (ReplayFast.packedGroup 6 0x1f2128c2f307360b0a120c01d07ee1ea4262411f8022047c106419588c244bc015411588a6065408a8198846f01c42e6420d8332064c7f882ae84131c7c389420588c2244207fce0501fe29ca101c03120a507de0ea840083e309dc07941e98c0a17e403e41cd868233c20e5c197066903de0ba8fef01ee064a0e2c061005506ce41282ae834b02ac015419f80360a520cac4530329065e07b8026832b0abc0ca4191808201240ae416b871234120b2c09f1fea01f2017c061005d055e502839482a70dac35d41478292069209ac57f077901ae0e8806a825b074c236410f818e04d205ec1d50d420a9204cc01b04a101ce057845c80df074410140639006202440187ef0ffa055c1e385490e52034c24f405f8a36018c18f837b0776073402f401980de014471a9091062201cc4c28099143a146c468801906da10ec51083251cfa439c2e8829f0362164c1aa409980a213a400c407380320144274806f00a242441fe83111c6a01cc4448019070e006c1d489d107221bbc1b68d6d070a10ec17585e10b9101ce00c839100a238d41fe801900e613a4037831103621bbc2a285410a7a006c1d4807921221c4c3558099178632ac017801f00ce018405e855110621b6c0f340bd9b02125425384ad1449026639886cf046d01ce028801909d20ff4028831100de189450084ad140e0c9403c8a03078e0b7c43f872e80330144848806f062200644c88a3f064a439c028909100de0c4400c8991064a1b3c71a8a230a3e01e41fe8a2d095a0a7c0398a33013228e40a386ab046d026615b80d502d501ce25e8695179a08ac69f406f8032014471a831121220ff400d806f05f220845748afd00f212b489f8b03097a0ab434a80051aae346c115838f1a7d01be0378a5d06e6014471a909100362084779877d110a0e440d882a90e321514376863d0d2201cc2f082a7003e074448a802f0b7901be0288e35062242441fe801b013201bc25e840d075202f44ea86cf103e02e410240bd809612b488689e281330ff4517406f80a213a40288e3521220ff400d83a900de2c5c4f1406f87fa0144848806f2326043a037c3fd00a2424452e80bd00320dcc04c806f021f290c4ea406f8aae127471a90910cb6012c2a483c713ba2d746b683e721b610c41e4806f0fba1fa422c812d19c6163420340bd84b626c204cce3521220ff428a84ef09d6155c25e80bd021e026428e8517212213a44f1410f9c6a148428f851b09d22b8a05ec4eb09de02f4290851f15d102f64eb83c913bd02664e183c91389018e5e385350395006602880191e1e12f471a83fd14de148c00d909d21ba04848bb8ec50a7e065c00880990552028200cc06306e6014471a80bd003242441fe83e3021e13ec27684f702ca054c03880790b9a3f1a0b2c3fd003603e425683c915fe12f41c0415386e61bcc00d8165078e12b420487dd0fbe37a43f58dc9033e3d6c0b485370206290422d410f80c60dcc0288e35017a006438b88810ff2014471a909107fa0aa487f89d513c6296425683c703222772031c0511c6a02f400c831121220ff4515898f095a0aa40318a370e62043c0a98877032312f40c88d8082a7147c2568a630fba20041b68716821f147c03c84ad09f613dc53187df0fce37243a2856d1eb605543558103063a078c17a406380a242441888e3505520ff426585231e1e29bc25e810f0d9a018c0508a6908e5043e0288311017a0ff45158f0f097a28c42188e3510ee148c2a682a9003212b4781863d041a0b94355836d06a217b205ec05121220ff405e8373009643ac43f88830ed60b3c0a983511c7646c407c89a90c2e437205ec6cf00a20c4484883fd06a207644c3836d214615340f44051819607141fe871f00a202f4087836d03ee006c2dd88ef02de21ac71b82090a9a0d445b682bd132e18bc0d9834b053e1aac305831d057208e484e82f100fa07c441f8189191e2c944b142098276014438f83fd00360be44bd90ff09ee475c58182a9065e078c000820900fa02ac057868306ca26520e2c3fd0e3e014405e810f06da07dc51f81c506a20fec25683fd0036172430b868b21ba1cc46a441f780961b3c0de82f90a9a0d4485181e990b217b20dec521064a39f40b1c5d10b91043e38f8051017a0ff40b1831d037a07dc08790fd14ba26c20dec04b1c360be430c8a0902523e9c43f86ab0ed61eac83584e703c6040c15c82f282c71c7c02880bd07fa0e1c1c281830036058c02586d91a660d4417c83271411058e1c38385030607dc0b1810f821e263a0b1c54d00360d442dd88ef02de0b745a9886b1016111c4cb40bd870e006c05e81c10d1e032c6f8838506760e32028c3fd00a20e1c32d801b037a051405e81c1204219fc343868f1f7e032c08b8df109660e141c68c9f1942326461d85ef007a09a40b18ca305c231420dec0cb07fa014407c871f037a28ac5168987064a0db455141bd87fa014407c871f037a07a441082f883d30dcc1a88e3a837b0ff402880f90e3e2bf41f1816595fa0c544ea40518e3e0ff4028902102ca2bf41a882b303d10596028902109021c7c1fe8165145a06f417c416580a2408424083fd02ca07644c3416580a2090481084c30a460ff400d81bd114a04842f4816504ae02ac015813b14ba26a2028c71f07fa120402883370aaa04848e8885b2352) (ReplayFast.packedGroup 6 0x2a4c7898ae30b92152426c88050ba2112433b4097812e288405681e50542196c1b98a6106262a4c087812f015a3c4c09d85f515c6252456c802b08c2131c2a4816f11de0904405842f0b922bb424d4313815a25245498b790efa221409d85f50e3218f410242b78a0e14ec5ac82b7169d0796056809702ba06ce4c288f9070204bc5174097812e03de056815d13960a8418981e4812f02b4150815d012e0d244504097815a06e4150865b01ee0d9c0d984cb012d06ce056815d0d9e1aac7eb81b3152e057405683211c2a269a0d9c3250fe1025e0138335009206e40ba90070c76044c37f8465012e06cc26241979de60de483240ad84d602b4505815d136a049c75b8ab2815b09ac0658ab1123e0cd40cb8367004e040c02481b915660cdc088847d015a2aac06280330859031605c80c51d5a0e02056c26b123e02b21d6c1490a720cc60f1835d04dd069605781a4849b0dcc1d641379442113c1c08453064a04dc50e80190662191450f4137864a0e040138103049a3f4400c813715c109361268e15151d114e0ae89c7049a2612227c44f02ba12044c2405180a21c9a227c26b064a148429186f30702006439390df143e19147508ff887032b7c135815d138a0e0450d8aad00962b4c1fe890315b90e06135815d138a2ab419280cb115a2b721b2c3fb088a0f1c1c08364888f1a9c34f82f2887702ac11e8264881b0a2403e4407845e0a241324405821e06e419a80cf015e10b2201c1491c0510062a18628856f09fc24a401b80360ada1ffc01b1e8d0f2e00d870e84d3006c13442b380360aca106c01b0419047e00d811e8793006c79343c18036394a12dc01b04b503de00d80f683d3006c0f443bd80360f02059c01b0165056600d815882cb006c0b2418b8036062a1ddc01b0b1d00a600d80288607006c18141a38036068a1d4c01b18b902d600d80b48527006c14943a5803618721cfc01b11ed0a9e00d82a682f3006c0bc417b803605ea1c8c01b22150e3e00d87928377006c0dd42b180360ac2012c01b0049087600d821c871b006c3a543898036241a137c01b04dd0e1e00d85b08703006c1d442658036099212bc01b04ad0dee00d8bfc86eb006c6a043658036353a1aac01b191d0d3e00d8d488677006c389432b80363552193c01b1ab503ce00d80f28637006c627407d803601f218ac01b18890c4600d8d5085f3006c64a42f1803633e2172c01b17fd0b7e00d8b6a858f006c5d64271803631b2107c01b17e507c600d8b9c8393006c6ab41c180363402058c01b192102b605680b109e5045600d826508de01f2085c01b022904160ea82f281bb032c525408b8d963b5427240359606030451f402f84d61c9a003c20f003609ac0178cfd000e357c6a980e301ba03946008c2d175e324c04882971a8a06e4819828f0caa01f41118d5903822582017c01b000e357c138801b021630040178cdd000e357c0698baf03e2090c140801b1a8a088c6ac85b719d6022c02d81c90aca389c0f987ad109e158c2b585690f2233a416982d5188e358401a8737058e0bf437086b7020a0caa0f8c01b000e07c46af4271850630b20c7c78d0f0218b2085c01b000e357c13b8ceb005e337412a8cd1050611a461640db82ba02a2017c01b000e09f46af400783c6006c06d8007021601f413785df031e2ebc030828b1a8a09c466e85b919fa33440c081490c06352c2ce81dd0efe1e247098817209e34dc0ad802f07f610848228d58831f006c138818f19b909c600d80db02160a1c03e418f8036042c1378007031e3342085c01b19a2042c5d7800701b609ec13a8cdd01e6063e82882710f19042e00d810b04523562085c01b19a2164406d81db0efe006c13d827519ba12ac675400780360b945d78007044a006c1728baf000e0b7c00d80db1aa60b945d7800719fa09bc333822b19a23564020818f1e6a0fec085418f803620aa003c01b1a6e334417c8c470076001c178801b01b60a1c66e8cd10efe384c0c740078036334417c8c470076001c3bf82f0831f063c3f940078036383470980db19d601f413d800719b90be600d80db05ca2ebc00d80610b5e0d7403e42f18036081c66842e580360b9467e80db19a209ec66e805904ea33aa02cc03109560162172c01b01ca354a138c78100360bc206dc01b01b633f4616820f01ba354a107c49d0a5d036e00d80db175e09c41228ceb185a1cf43cc878f041e006c1728c2c81b701c400d8c2d04e233445d780db1aa60914675873d0f3237ec178c0891ab2242c0ee8d4a84e3006c6168c0104e2034c5d74271803609bc114801b01e609bc138801b19a235642c88c01006e414c66e42e5a0863372163c2c71a6d0b7e1098cdc805f006c01742dd892e124c4348501030215620c8c2f305ea1a9c0c84209803608220e2c04101220712161c2c31b3a36643308d20858742d4692865d0cd6349a15bccf9073e33fa159c5770b0a18c412d42ad99b2336c2aa8c56841b00a4091820c85570aac5da8d65080635ba155c2ab176610146b342ab87fe0aaa14ac6bd0d860a92134c2690cda1fd2134cd510cd633e211ac1fb20b608d20e0c6690cde33f20d9c0c508590666182838483271a5c6928d270cbe346a0c8c32f0585057619d815d022e0d7a0aec117038214ac00d81990326432c7b7815d032206ca12dc1cf03a6)) (q (ReplayFast.packedGroup 6 0x2603e85fb0bfa07a42c282650012416c03781a509a2151a004c06d00fa17f42fd826500b206140c480af03d236c443d84d1001238e40358b2716522c743248b1e80db0164132858500fa17ec2fe81e9053636c426881fb03490166132858100fa162c02c85fb0bfa01b40c0874d10f6407489982f280db099405785850b020164271911d055e09942c285790b0201f41e183470b1615c4039806d22a60bcc89c86cb0a521394485909280e707a40fd829a80df010482d82ae80b309940a4826503d210ec05783130b0a099402c813b038901661be826500fa01bc2c5858505ee17ec2fe81e900b201cc268874c80e7060444680af034a0814035806d00e62b5c43090c480e7060400281c3030222343a6886116662d7c71c82210b3a2d6a02cc26506fa02bc037858503d204ec0d2820500d601b4039800518ca32c4629805918b101ce56b852909c901be03e858700fa0994237858b0bf617f40f484290e9a01bc14d8073019a13140178fa880e71614039406f84ca02bc21d806e8853161413281e909a2069482d918886fb161c03e431380de0a6a16fccaf1962198463942c7854a077e36d81de841f008412b41f186fa46e2072c429012d038e439809681c3038c07282f101c2083a072c0e50625038e0f882c701c60b7a275c26f0b4e1332274c23d00410c26145826485eb0c2417a44e787a6184423644e59ce218ec8d1430986120bca0b2c07d02ca1c042a344d5829214e413744cd84de454413244c18102025a25ec1030c5112ee020816c826706e419a8133004d12de01081f687df0fbc04b44b38a52025a256ce33012d129e147828304c909ae2c18539005d01ce09d81a4800300040f18073055201f20ccc26b0331126e13591ca891f09ac259418384d6060a244c26b1349121613589fc890309ac4b0447d84d625921d1c26b07450e8613583a088db09ac49c446584d6233222fc26b11911176135893088b709ac494445984d6232a229c26b1269113e135889a889309ac55b444784d62832213c26b15790fde1358a8487a709ac492439d84d62b121c2c26b13710e061358a0e86c709ac4dd433784d62b2a183c26b12590b761358ad0855709ac55f429184d626da130c26b137d094e13589c0841709ac50a420184d627fa0c3c26b1421051e1358a16826b09ac4c1410184d60e12063c26b151502561358ace810f1b041524073818e09ac25e80870d0619e4244855d00021a1413281890362033404a81a91e1e155c28281af00e6378417a83070709031e25e80870d0619e424480c7019a073c13085570a02124c2a180210c51025625e80870d06155c280864d0cf215742cf868500020a642e28215041609940c482f5017a0bb2043c4270d12021c0f18380810f021c33d8689097a02540488ffd0202124c2a181350aa6138c0668020826b12f404387830cf60404249853b0d1209847fe80950a960d8c04b8135030e0f4c289413584d608c4067829103060aaa080c0870d1209847fe80950cf612f41fa848f068e04042a282dc8203123c2838501097a151c2ac8189088d025625e80870f0619ec3448499092e2a541fb83f50a82150c7fe850d0a1e1404130854b0b0e0d1c0a38189034a058412982e3017a0402043c4bd073a010419b867b012a0574043409584d60e7419b867b0a96161c1fe84bd012a098434483ef1e3a18ec240818918c204d405e844905da417c10d413584d619ec1008385026911263608346866f0cdc1cec39d084f0aa434a439d8a9612f41fe86890cf602d41ce804502ba021c6de8f1d09760184220812304ad021e0438f3507ee12621cec68907030004132433784ba1a52167c25b08e202d215dcc2701ae346a0fbc1e3065e0bd20d9c427012d06be2bb81cf03ed06ae1438264826f1c6c63740f780f23c92028c26b00a103167bc8096815b0a0c1478ce5067e0bc204bc137012e02b40d581af018a252407b815d06da0a8447c8a5d13960e045498b790b3600cc097806f02761df4230835d07ba315c44281e31826313463885670e3103160d98027022206cc056836d035e0aec0ae88a1004e025c09b8339009200cc0a0842d018a270a15dc1af027e02b20d9c0ad211e22143e5836d035e0e740ae80ad035e06cc09b41af815a06bc8478883059e04dc04b80190482250c5bc8a1f0b3600cc2938026835f02b400c8ae48357025c19b40f781ee288209bc26b0892025c39390070ab6141409b8175035e0d9c6e883a109fe0cd40a082bb098a06ac3788f7d0bd6381c229829f0172028c24e80eb09821d4484b844e88a709ac3938097015a0f24161831d15ca2b9c5518ae0826f09ac2248727012e0e840ae80ad08b212d422d8453026d116e0568ae9139a288c8c890a488b311645748a2300962b6a22cc26b012e11243939007015a114c5108a1921462872229c0ad02361304227c0ad06a22ba2224c01901590de601082f48627037c1724097837202b404b83130032287c4108ae4862702b4120c01901b5025e05680970482057451782a111f22db41c0812f139909060ae8984812f02b404b813f1441025e0568903024e02b42dd8a5d054223e487f876715260ebc723838109da2ba418e80970baa079676385cc812f02b4150809702ea04bc0b4815d0d56272c5108ad916f212bc87f85bb14ba1dd427687fd1086) (ReplayFast.packedGroup 6 0x32d404c84d303c6314c65685910de6162c38382391966017c35c8699054900de65682a9001e00dc173424385520974657800f195a1974658802d18ca02c4140833f193500de0f18c530b2202c42ec8037009a09746578149105209342d684d319661bd42848342806f00b40f18c5318ca03cc5f485a9205a1e143b18037088a1cd201bc1e318a600dc41482b9009e011c2698c3d171601e408642138502326a016c02d048a090c00782a9079e0b441478212848b0d740168c5317d202c463983cf05a20c24253828719361cac6588c5907161dfc3c085b91c261e7c82782a3191219945434243805a090c1258c7305a232bc111830e8427092c11182ee805b09146398233195e09246298275005a3cb43c0879f04260a3c16f833284eb091463982330492084c147828705160e6465882df18b2326c2dc82f5076e0bdc0c1424584ea084e1228c1b18e60b64124823318a632bc77e877f0f02384c3cf821318b2016c821903703de32c4656822b19120bf41468c9a842702c4109821719120c3c194433385ea0a8a187c66d07610bee0cb800e85eb01f40588c53195e0e2c1a8859719363bf43c4883d0c2617bc1468cb085e712cc2ac42df85be0bec63c866d19790bbe1998693001d0bb660a8c6901b22e02174c191095904be1ae810f025e12cc06683ef0aae0adc6828239061e3eec0b381630a8210fc15283bf0d52144c38383bd060108e611c807f012d0b9e25981170ab10af6023824c84a316b413441bf829220a20d6c7c50f8e1dac3ab814d04a203ba0a8c3ef047104ce154800e81cf0fbc24c40db812e430c11b400f81b604cc007815102ea06e4013833521be0dfc08180a30a0a12cc24e81ad00f202e407387550ed6470c37e4151801e06e40138335020601240888e15037e05442798033005d0546099897306b20542128c0a3097904ce007845d026508261f7849481ff060407f40638a2e018a0e7c4d306c9070617a825083171f4c0e040158066005203bc18b00ed047e00b811e836306c41044105839e041215cc3fb07b509a61fd83e0849b0fec1ee40978856025a11cc423012d08de212809683ff0f5c04b41f9882e025a0f6c419012d07961ea809683b3106c04b41bd881e025a0cbc5e9012d020e041809682cf178c04b41638bce025a0aac41f012d0466210809681eb105404b40a9883a025a04cc525012d01ee1f9809680bf0fc404b403b807601ea007c00f00be03d451e405f82aa003c0cb805e812b16ec3fe405f812e055404a811909a60574054800f005e017c25a843914da18f40b3814902d2026202fc15d0152046404a81bd00be06fc7288b0102c60fb20dec00f02ba02a404a8155005e2c2c6dc852d1b6d055604a81bd023205740548155037e0c7c1b8805f154628ea0dec00f147a2bec0258b0a81eb03d404a4155846e025408c815d0152055418f81bf063a134c00781e306ba172403791d504de00bc1ab81890791055604a815d015204640aa8a29012a003c51e8119214628ea0aac51b024e0b9c0aa4197805e36e20b0cbc71e2a05a429b87e910be18a208cc119012b057405483ab1042025208cc15d0152003c08c8161160e0dcc4b3816f032e23bc52e835116da18f471b81bf06960a7c09d81f90472173414d81c508e505860ae80a9024e003c86e909d005e0f143558f0f093a2de43ba87770ede3a0c0b08db9012e01e428f840909ee43fa0b0ceb715f20af45854119801e28f407ac15d147607640544077829214e41e58db90776138419d400f801e0d740f184d50935003e0de81190152049c78980f5160a16ec52e851b0ece06fc0f281bd001e29740df8f13065e078c4778e3702de12040fb816105da0ae41a6823901e602bc055807681eb046441080a880ef06f408c80a9001e1aac5bc87751c6e05bc3838481231a297487f8973037e1b3409d802b03c60cbc0ff82b906ba0d3411c807c801f01dc0de800f14ba07dc0df400f80ee2e640de81190152049c376833b0a7215d4081824d1e2607b418e82ef054e2c144ba897115f218042d990ff02de23bc2dd851b100a152415c86d31b921d9c7e18435086603d426d814f0b32003a0f6c1bd023202a41268481160a146c7e54077837a046405482691e262c141b984c703da2be42a4807710e62c0421885dc80ef2be458280a90d56025c03c863500ee17442e481be83db05246dc8539031607b41e542698d5646320f6c5f51ed906f608c80a9075628ec290832509023b3c8738e7d10fe0a7c0de85d10ed61eac0df84c909ba01c40f68268837b046405481bd075509a60f182308323130c04b415b83c609ba0acc6ab0675045e25f80968103020463c40b784d2001a040cb8d01be2faa03fc081022e020403f815902b6138c2a28e6f05d101fe04080470bae01fc1af82571cde02da040c37d008e02041ef8ec51dc60e940908f37003a0642040c411083a0f0c1be901b008e3bb4714856f0ae615dc3628eeb0a7a10a423786dd01020894289826f0156069401080fd05e511be023901b06fa3bb4714832f08531b142b985c90bed0f0e1628eed11cd0df641f863310250d1e2358f2e862712bc2548aef139e289485284488443376473a41c39b72025a066c4b9012d01ce09b8d0c80df08fc004406d8a3e172c26d406b989a2dec06c8c1080b32ea467980df17f5)))) (q (q (q (ReplayFast.packedGroup 6 0x21e58a8b1901aa2d42042c4b3046d01a62c1815a80cf20946a3406586ba000202cc29d053608f41808100806f3c3c00e8113011a20a200ec167032e0a54017401380fe1332000c06500020a64004801305de086c11e829d0466078c118804700c2083a009c009002600740df80f503c601bc00480130002086c00e81492292019414c8233037e380c0b38197052a003c0178192803b019c0328001053208f414e821b0012004c0f1806f012602140de8037099602640f281ff003a00ac102806904ea01642e083bf0152373c0bf8bc480b301a46ea403782aa06f401b81e304de443c00480e104d60164164822c806f002407080130126078c137819f0802124c06880110f4e38a41df900504d600da042c1e304de019c0328001053208f414e80090026021c15c80850b06170c80a40878012004c0328001053a0a6411e80670126078c10d806f02422f1431485430152034424985c3010d02a626580690f4e3f041df8594813308340308050812714040ec8523010b0ae41348ec314ad019e0008009157500de352805880030194004801303c601bc000843b006e132c033808501fa01340df80990126122c14d842d01ce0ecc119816514e60bbc16d8606812705d40d48092810b004c80d807f05de032c3184067899605d40f1843b00120504042814909aa0b3c1dd81a7035209bc160812309be119c03382d08003000401bc009002600dc07e804d029238a201bc1e30012004c023902304d238a417780a909aa160c017855680030194004801303c601bc21d8179006e05240df901b00fe0264177821904660a6c82d800101a100de0bc804703c610ec0048013016a00740158185203620a401b418583c609bc00484d50b0600bc787417980ca05e207ec00903c609bc07e826482f3002400981e300de08c40bc807d04ca02140df8099032e393410c417983c6132c004801300de074c14582c1029206fc0738167054a0bcc0b2c1890302380c34f841281fb08cc14582c0817b03f47e080bc80cb078c0048065009a011c06ec265050e0b02032c1d10012078c06e8265050e059412b8065058105960f1843b03a207ec01040dd8012004c0df80dd01eb062417940dd8012004c0a48e2903c607440378e0303fa021a009c5a90b460bba004c0dd03f2064400780090026155407a835d07b103d61ae81e3001203d406e81f903da08c2069c28101a503d613e840c8027002406e8191001e07e40f681e306ba0b0c12c807c801303d41a3801300120cd406e80cd0022034408b910f02da15540f681e301fe091c05040f581ba045c2d4819101ea059411f8e4d0c6105960f1800901ff0d74132400981ba045c0bc85a9019a064407a81e31c7208cc12e80ab01fe401c0048165074e06145e241798b52132c71c817885b3380c31440ff9c7206240c080ff178a1c1443041658996059443041c183821a7436540d9983a2e3406c8c7884f331bc5c380d918310966144823084a301f471c826482f3132c7e4819e823f150c0bb819481bb05e42d481bf08d620a415c8523023e011c009801103c6094406e835d1e261332128c555055106fe02681be82f30d740f1817904de0134414824d0b5a4272089c6c704a1023e1ae825880f7059c047401b84f2006c3378667064d00de03d84c103f600da00ec01d0226095a168c51304fe151a154c35d01410a8e0c8800e839b33940e682f084ff1a8c303421d9b5608740e9813d09d108760dc81cb03aa087213dc8b31815035e2988533067a30a406b8d2e84f3006c1888665065509d604f8ff504d90166384833d00b1097e259852304d1017e02f816701c9092638f82e8848b0bbc2aa80808487060c080837b06ea11443134213892a125c1f2863d08161f8433841f389660fbc06d41db8002003a0d9c0431a8d06ae0c881b28347155c21e84b2831f156400184b10965037e2a08eea81a70a3403e40b187fa0064224408f80be025a046c3fd005d01460f1805081030b0c348800e80a31c2c13282870e1609941478081011e315c626808d00a1023e3858265051e020402880df17c22f8c046c18f20a101460f18265011a2df4385828f010216e45b38b7b0e561dfc70981f300aa0142046c70b03c606aa028c70b0b5e05b201bc097036608c404c883e80630abc00a402d8b5e0992001c0031969008e3ac80ea800700b463280b1067e000c6398c9b00460a04658402383c6314c0188ca5005a07743bf8c65095609e462c4003806e000c01781e318a600c4652859d007e02c43798022806f000c150800e8007078c6298031194a16740168c650cb60aa4639807d034632d433d8cb100a2000a018c1e3005a00c401b808580fa11c413240378062052401b879b0e9e00c422281e318a600b4632861517d100de018802d18ca02c401b847117d2023411d85f3067e084c6584037811e32ba018c037005a078c629901b171600c4042807d195e165c6d2877f1c1a023e0168c650162415c047833f183609fc64d4085806e406c5c5802d18ca021412e8be901a6306c13d8c5904be0a0c6584085805a078c132863b1c7100de01681e318a632b42c8803718e601f41328e390b5211c402688291fce076c65a8cb10f0a19ec8128e2500fe3ff4122403783c600b463280b1048603cc5f48037067e326c04282c51716034c13f8c1a848b) (ReplayFast.packedGroup 6 0x64007903c8377294c00c41b5801e3f220d8c665003106ae15080188353191400c41a78c1e00620d0c60d0031065e33580188327184400c4179801e1cb400c40f9801e03e20b2c00f088d056e0078a2a8293003c4ea4141801e229209fc00f135104d600784268267003c1fb410b801e0f4a07fc4a1003103de257801881bb003c4e74087810e006206bc6730031032e25880188183176400c40b1801e0a4204ec00f13ad02660078986811b19d400c402f805e0062031c677003100de007803700c62a640078e15145600b400c800f15fa3c4c07c81e30a362de43bb8e8321fe23e427b8aef06ba033407b9038806f00640168003054200dc00c800f054200b40018063037228ac1b988f915de0adc093895915fa05141ae8d1b025e154c72c8e4700f21b3418e8ba10526019a031c13f003100de0078a99037242945004035864207d2016c019005a12c424e84b3006900b6007801900c612c425781b902ba02341f7802d07a6229446a890312b100b600c800f093a12c4259823902ce058c01b8229044601bc15286bf001e0064031802d0312127425884b3047200dc11585d4805b003c00c8099093a12c42598239006e088c2608229010600b412b40998032018c25880370982020c24e81b902ba0234104844100560444007801909621274259823900c6059c0b181b902ba0234104843f054a00dc11586bf0ba900de00c800f093a12c4259823900c6058c0dc815d011a021404c82090a8610fc1ae82c1031202bc8a4803705b1026600c800f096212740f184b30472018c0b1816705fe06e40ae808d0132031404e835d03d1027615284cf0e9a129a04cc019001e12c424e8085013a0192049c401018a129c104408d801e006425484af08920a84189404d801e01341484063803212c424e82f2809b111c0938eb7084d011e2e482008033003c065815d003209042424019801e018c023804d011a012c23b816500320aaa046c00f009a011c0318019084e0b742d58164809b011c031819d001e011c03180c100323c442134047801e032c0238019088d011e02680cb0032082c29080470aae02340498146808f018c06584b30a46011a049c0cb0032024c10580991dea080400c80990126032c10580630d9e148425185c90ba2088417d40998de6032c7a183a281270064065804d0416018c36784a3086201c403c84b305f6025c0bc83e51e0618f403240638196076c03180190701018e0ed806300320e72031c1db009602c2026c019001e0a8c0ae80cb03b601342238449052211dc213404d8196076c026838100960e72026c2a302ba032c0268a59026a147c03c804701261f9c031409381960a8c0268a590e8a04cc0ae813500f2147c745863d093e02e41058047099208046da83671d9e21fc7418063901e3462026c00f02ba032c3fd877d009a218c242404d8fee3a0c15183e702ba032c09a851f00f2084468c880f030d011e0078447030e15241e3806309b21aac0a083a2808b003c026824d105216b48d4401b8466065a007c15d03c6011400780dd008e052407f806504ee056c2be825f0326155a007c0ff008a052404c847b07fe11d4123839f0036129c146817b080e003c2a982c901ad003e00783ad008a00d601785568037003c1d6801b005e070a00dc099008a003c07f814908f6091c00d8475087203740d083ff008608f40e983ad0962042c6a381fb053a0d9c04982a106a230948e28034812701140d0814907fe03740218d47013203fc23d824703f608bc0e9831d047a11d421c810b020601c400780930a3e05347e5876d0702082c6eb82be8127068400783ad012604d413080c1034d037607f8149013201140d4806508f6091c06e82308353052402284a704ee0b0207fc14901fd069e04c804509621764619419f85060192085c06101a205d40858d4700860f02085c1b509e20184085409986ba003c0c9819f008a155c28081c309620dfc0ae814902b6167c0c285bf1d860264246419f832601140a48533057601141394197851e0b020c9c00f075a00ba007c1330292003a034c27700c901160a48044801f01a400740138cb6004a0c8c65b1069061632d901482f306ac00740b18162003a0b2c249001d055632d84ea8287196c26641418362003a092c65b0565006600c800e8197032c00741238cb6218208bc65b0561045632d83a08227196c70340fd8cb634b207ac65b212902ce32d913c8153196c8a3408d8e3e003a043c65b0cb100be32d802e80ef088c114826e803f007c00b8d46808b01dc1fe802f022e0574046835d096a0cd404c83fd010e2fb42a880a904da04540228223043e351c03382350b8e1bea054c11702ba02341ae84b5066a02645f68551010e06ec1fe80a904de02cc11180670102171c32c40a9822e0574046835d096a0cd404c8bed0aa2118c0048077011a045c0ae835d096a0cd404c808708f20e1c054855b02fe424c0bb824b038203d407e8101030609ea07ed093086e07da07ac117096a0cd40ae808d01320d74043882503760ff432c83f90a26050c6da830d090d03866138d11199e0ab42b08d268153057408b8125077621242a8804304fe019a04cc0611d5e351a046c08d00ef002403b85390aaa0e32046c33503c60234154835d23120c240c187088127277c1a8838480a70084107808300a5)) (q (ReplayFast.packedGroup 6 0xd4c6888d8703c61eec0d88cd71bf60d0c31a40518c160562020c209092a01e41f28258800f0104048814500a2026406780791ba214140678dd1027a1444285813901320cd403e81a503aa074c05f8269174e001c1a08b9a80a3010401383350092024408a8191022200a4279846d0056116a020c091008200bc0098821200e156c0a38187041e12ca020c091008212cc017855a8057004c2a6843103ea092414f80290fd2049413d80a302da01d40288177008613040154041808202440c881148083082c04c812701220454020809502060ad204ac16d008a424c19b4041802601e4093814509a615241e3838900da04240818b27195605b42a780410fc6019a048c0131e26024419c807508ae02c40b48103098e152412f80b704160e7404c80951eb502de0098f1301220ce40588549098e01d40b4825f08ae040c4108381013201e40e0409180263c4c05180f7012202c42a480b70a36026406c88210d9e119422f83810862057c0ed8249037605a40b9817107d60fa43f487fd0342069c271872902060f348828fc281b3004c105822d073902de0098f13012202c407b80af028a01e412683c7016e082c0c78cab07122c9c2a787e300f902de00983c70a920704052877303d102c619b8821030d02460098f13004e040c048809900f202c40e08307080902c622984048133033417940918026009c10e836702ea03dc05780330122114c1ce835b035202e424187f911021c62048c6cf004e08741b38091002615fc2c2845b010e074405c835d091502460138111009b02bc01984f2802701340098091009a1bcc1a880b102ba06e404c802d02b60c9412084f50f8601ac3b7909d1cc603e2058c0dd0099023e016808e81230244058818e812301341a880ab01f2024437981ab031e0ebc24e815b064a1abc27a806b05f102c60268009093a02ac07c809106a2091c19a8027043a028c0d583671a9a0d5413883930d6609543e3831b0eae06dc47440ab8a4618ec04dc009210502460ae86f30292024404d80f9005e401a04dc02702060ed40264091809a026408d8148810313040d2404d809a05940ae80b11c2a04cc0408323026902060268165004e040c08581cb06ce057405881291ea221fc3b58fad026901360ae819b009901f64128067036612ea035c081044e0b840aa82cb05c602042d085d10d560c74013809b229e02a421b86cb00fa06141158215065e133c1cd869f077a02ac25980f50442296c1c785590ab601ac24e82ed067a09e4146815d01b202440d590f3055a304c5bf85970405024611e80b7028e082c0c382010122059205bcef10eee2064372839d026a067416e409b85c2055404085a10d820cb4485863b0302044c03e812d0001020604082e106ba0552040c2e30102169c05481790bf617f4265874d01d10206165816b044a049405580af065e0b8403e823f0102060415784c10136064408f80d3005e123c0d78d79032e343204dc0cb00050206170822505963cfc0168081016e0bbc069802f1aee0cf469740818aaa02040f6809b22aa1d320d7c0071a620cf46bd416b85c205ac0c0835d0462044c03e82890489044e2d380a90996044a0b5c2e101d206bc18c835d22a503a619680090c75035e06680c481372d445b0819716c50246368820c811301f43058ce7199e028c0388cdb08d200b468d80e901121d6c773884d0efe12ac06b4089814634840df8d1100e2333c24e821700c6336c4258a5104cd008e66780cd0966008c04d90df01a20a1c147806119b6349c5d190510f1a1e040448d2103f2077468840238172127403e82650c16028c04880630046212a048c4b3019a09940b5800901222d442e880e50a1a437c52d416b8122018486f80d082831c1c0aa413f835600b46348cf10aaa33ca097cd271a2e155463c40f5819a07ca06ec1ab16da004a04ec5a901ea06f406240358966033401a403799ea05ac178403587de08e200cc1ab006a05741b481ab0372009c19a8033009238fc1ca831f1172149a009c01303560dc40ae81d7063e0c840a44013806e004c00c815d013a385404c409d828206ac0168373042203742dd87dd02923adc27c85cd025e01c412c401982ba04fa009c03702ba0272007c019001e004a13dc815003109de007882884eb471400c41918032003c0c84213842600620d1c1a30031063e0c78018849b003c1264273801e0af2136c00f057108e60078238816f02dc00c4185830a006206dc00f01b509ae007837c80ff003c03f41f3801e07ca134c00f09ce00620aac019001e05520a1c019001e050a092c019001e049212fc47f00310966595801884af0e0c00c424b95e60062124c6210031091e00783e284830e5c00c423d801e1212084c00f021108d6007847d003108be5878018845b129400c4221801e29ca10fc3450031048e00c800f0245057e0af80188437157c00c41178032003c08b4115822a006210cc00f0589044e00c800f0225084647c8018801b003400c420f8dd20062106c317003107fe007910e83fb003c41f41fb90a600620facecd0031027e007809e83db003c22141e98dd60062052c0a5003103f607e801883cb003c29f40f581ea0062059c00f01660062054c00f015200620edd0a700310766756801883a342cc00c41c38d6200620e0d0bb003106fe007901a837b) (ReplayFast.packedGroup 6 0x4c000800309660fbc07b81ab003e00d400b82370452059c0b18223169e02d413282ff1bc6014a00bc01f000600d47898016803f000c1f7801f0086013c042401f800612cc1f7801f007f048406d401f800612cc00f8151013a0cc200fc2290446058c0a1401783fa000c2d181b50125000e0ae803f0036000c00b89910026006c00080f700f200140d5835d147e0c9413a822b19e9000e00980f70006004c000803f01ee06ac0f1835d169e346c2a980410b9a0cbc09d801f006e0a4c102806706ee034a020c1830202341201fc0cf154d007612d801d1dd500e62838866801b00345fb401783c6005a015c001002603dc0d581cc802f00ac01f8017024207fa00bc02b007e16a401c825d0802010424b8209092a17e40de827704da14041fa8017052a2f12020c039033e00aa01fc013000203dc001803f01e6062401c802b00ca067c13e80d306d633846b88ced185e334c2f88c48807f00e4034802a8073004c000802b01ee000c0d5800f06d634140698064801f000400980f7035616a401c8233001e2e8402e828f00c900e600080130b5203dc0d5825104ca148c0c481810806048c3838d1a8057000400980f7000606ac1ae8d0f19960ee42ce81c7007e00ac01c8ce504ca028c0c48c4103ba1dfc3c287871c1a1d8c127836b02de0dbc05d8491047604ac219873f0eea1de4402875707a2063408640398026000407b81ab00720dac68240398002004c0d580f704662fdc2258455199600fc0e383b9169a05bc18481dd184a1dfc248812b1e561cfa015c013000203dc0d5835d1a1e332c01f81c70772000c006826f1a2a096c0578189188220743bf836b02de34141b780d3092203c4102401b802603dc0008351000206ac1ae82cc801b004c74a8d14800f12cc003400b83f63c8a000c15d0002002c0dc823c8017004c0ae800101560d8c227800d004e087419a810306ce0124704848910fa37247ad800b013200cc1c2842d04c202e40ec400d82ba000411e400b8002094c04c802b0709001e04b800901c9000600381b90036000406680388003004c000802f001a001c0dc804100361544005868d013602c2020c013046a064c02582dc8037004c0068001005e001c07b81b90aae364478784b3046a064c02380b0801b004c000802f0016001c07b81b9001a02c410c801b0aae36041e384b28037004c020800703720004005802f001a02c42a48219015203dc00d859f019a0f1c6c4813107460304093806d020617240b080c68083001c0dc80398072004c00080070372017a00dc0130002001c0dc801b019a010402fc821028e086c1c04041800e06e401cc05f0415006e009800102f217fc2fe85fb0016001c017800d043206e405883c716ba1d34239400d8166148c7878c8703ca022c83c400b8026000400381b9001a01e401781a30036154400483c70015003601c800d0082033402fc24b07390106000802f034500e600680070372082a00dc55500122f0a006c0130002001c0dc8821005e051c0d1821b0aa200241c080cd041e002e84180b08003001c0dc8f13001a017c22c800b00e201e40d184b300f600e40f1835d00de00041b08251010e0a3c00d80df041100e60098007001601e425980710372017c105800d01ee08dc1f283ef070210c40ed400b8026017c00381b91e2602c41058459001a1bcc07b800b000a01fc01c80410f0a1e8c1a9834f078e130417280130372116407b818900c20c52020c0130372078c07b8041031201d466a8c4b020e081a03ac01303c611641e381dd098230fc030c1a509ae04ec77a820080832fc40ee8c0c8073004c14f81e3087603dc05180d500720d4c3dd8dfb0e56335461083c700c2014a01cc01303c609bc07b81c902f6090c0a08061096d002e00980070372017c105800d1e2602c428d80f7001610bc2188381007203bc076844d0172082406082128073004c36787510eaa2004741871503d218f4062400b8026001c0f1800d0de603dc00580ef014e023c1a987bb1bf6081c1ae8cca8017004c00381b91e2602c402f820b0016040c0e08189001a146c07b87530eaa1d6c6e4876b109a3f0c0a7814d0d5613e418e86e103b600e403183810c1601dc01a400b8026017c00381b91e2602c41058459001a03dc02080a301de1d54741876b03d2132410084870276020400540418026001c0dc805f0416003478980b10a92131c07b84010c5205a4408815f1bae1d5c1c08b110081017e009800d000e1bcc78981b90162011c2598557009603641f7803503c6017c07a85f5015e150c24a84a70925017e00981e302ce012c22984c1045608a4087836106f1011e00981270a9203dc03c83c700da041c002827303c60d3c4138cd4801b004c00381b91e2602c42a486f30aaa0024006804b024e036406683c7039e01b4083835303c61eec75c8cd6801b00340038555037211640f1835d00de079c17585750675003600480070aa215540dc8f13016201d410586cf008e017c03c800c808f004c00381b91e2602c410586cf0aaa146c2a480f700e200340668119070210c402386ab00fa076c081824909f20782023c0070372082c77a804680fb004c19d83910c16028c0dd400d80260704052800d02061aac18e830280eb004c00480070aaa06e478980b10de6012c06c80cd00f20f1c0e7835d0cae))) (q (q (ReplayFast.packedGroup 5 0x6a403a83e50966013c10f808d06ba182c2e883bd000e08e42608555006100460158009001605744c780111312011c03781a91102211c027808d010217442e4808480230024005815d131e1b3c037887f11022064423800500061274004800b02ba263c00780c10a3a013c371805100c5002e0ae8e15004e08741b38011080a003c45c800b112900460028335015e06e40198011085a0d7407e4011800a032405c8027043a0d9c0dc8e1502ea05747e3807711560052005c01d045d0026027800502ba002c0258f1313c616ec00487fd063a004c03d86ab02061752005c15d001e012c00589dc801301242dd87c1003d00160ae801b005e004406580790046005c00481e3000a09cc1ae8523022e0624022401786ba00a4011804f0022032c00b80690f5d00a60118523212606240bf81230661008e0c780090046437400b4023831e0024027801100d20d7463840178036005c025803e8037013c0ae80111c2a06e4013821d06ce04540c8840500c201fc01c40118046013c00881b9004e0d740148043024a13cc0be80fb075100460118071009e00b401a803700be004402e84c1010600ec157801b035a007a01dc035006e004402e804f005a0d748ce4037801e012c0208035004601c4027825680470d74011403582ba00be01b804b0069008e01781e30966155c004855b009e00b45d18d11199e008c2ce80a1184e062402b863703e200ec63d806b19ed000609f800080330064000401b8036054c000408b86920002043c1570001021636c8000802715b4009408184c6000203fc63f000101f631180008097012c009407b9eb6004a03bc1d1002501d60e1801280df423c000406d999a004a034c3c70025019e218801280c3006c45e405f8036238a02ec3250001014e18f8000809f06ac000404986d60002023c0ff0025010600d8b02807f006c58440398036246201bc01b132100d600d89ea80570db4000401f872a000200ec3210001005e00d8a388023006c51f400f819a000e0078003005e038a007c0130002004400182f3015e038c05183ef01ee06ac01a85d1002e039c104863d0a8210fc046884b06ba1d640778071010a03d40f1800f0039005e0098001000600d42e8801105e6062405180f7035602e4075875b109a0234031863d0c16031406f801706be089c12d40178002004c00180f70356174400880a3017203ac3ad884d011a18f4062843f007212cc1f7801700ca021200bc0130002168407b81ab038a08ac11480bd006e0a2c01540118002004c00183ef01ee06ac07180110802035c1048fbb050602b409b4011800612cc1f78017002200fc00184c0802f) (ReplayFast.packedGroup 4 0x2241324003800a003c006804f0002000c016800902020bdc182830b1e260a4c156800b052e004c02d81ef0f1a1e04008801504d6094200ac04f005a2262009c04f005a466a005c10102760a6c012846101a2416c005400f801a013c000802d00120a14156810103320bdc146828b00ca04bc2dc87650f1a1e040078899002307740fb8005009e1c1c16a806d0aaa3132007c005005a013c31b8d11060600f416a80e0801b000400484870201000e00281d503a6041412d870703150006027800103aa074c06183a88003001c081804f005a0024007805300020b5c63d810106160b4c156843b004201540f7878d0f020d0c6658c4d0aaa333a000c005009e00b41668103001e0c74004800106820404789811d0c8607ac0da80110026000c0c78b4f19ca027c0c4817f0a8e1c040064013800a013c2aa854f00662c8c1d48301047e0b1a008c00502020c7468d807d16a2339c153855105160a14146805903bd003e003800906ce013c0438071001717340804009809e00b41ae802b00e5001e0028009001605744c7888900221b3c037802b10fe220440c8847000e000c007849d0aaa030428e822f009e00cc03186e3010a023430586ab0276166c31e80df0329001e0028009001605744c7806f1102211c015801111122624023806703b6)) (q (ReplayFast.packedGroup 1 0xc0458f531229000e0028001004e04440dc804d066900061ae8003001e00340278001001200b40808005000e18dc182830b21c20c0c0a582d51746) (ReplayFast.packedGroup 0 0x28007000200640dc804f02ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28529 : (runProg 6 (evenMask 217) (s28529,get4 s28529 0) p28529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h63 h64 h78 h84 h87 h90 h112 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z971 84),Z5250,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1851,Z7005,Z1851,Z1851⟩,(R u113 Z2718 113)⟩,⟨⟨(R u84 Z177 84),Z3884,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1183 87),(R Z5504 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2018 u47 47),(R Z7345 u16 16),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2875⟩,⟨⟨Z455,(R (R Z4360 u22 22) u124 124),Z455,Z455⟩,⟨Z1383,(R Z5847 u124 124),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z7659 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3186⟩,⟨⟨(R u78 Z699 78),Z4925,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1606 87),(R Z6768 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),(R Z7822 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1030 84),(R Z5282 u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1882,Z7076,Z1882,Z1882⟩,Z2771⟩,⟨⟨Z244,Z4086,Z244,Z244⟩,⟨(R u8 Z1221 8),(R Z5690 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2052,(R Z7374 u16 16),Z2052,Z2052⟩,(R u113 Z2928 113)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4555,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1420,(R Z6242 u16 16),Z1420,Z1420⟩,⟨(R u43 Z2252 43),(R Z7681 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3305⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4963 u22 22) u124 124),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1661,Z6823,Z1661,Z1661⟩,⟨(R u113 Z2550 113),(R Z7850 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u93 93),(R Z5444 u22 22),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1931 109),Z7232,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2790⟩,⟨⟨(R u8 Z309 8),(R Z4194 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1290 90),Z5768,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u112 Z2089 112),(R (R Z7394 u16 16) u64 64),(R u112 Z2089 112),(R u112 Z2089 112)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u107 Z558 107),Z4600,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1471 29),Z6426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z7769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3335⟩,⟨⟨(R u112 (R u78 Z816 78) 112),Z5019,(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6867,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2603 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z5474 u22 22),Z1140,Z1140⟩,⟨Z1969,(R Z7323 u16 16),Z1969,Z1969⟩,Z2844⟩,⟨⟨(R u8 Z366 8),(R Z4244 u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1348 90),Z5803,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2201,Z7540,Z2201,Z2201⟩,Z3067⟩,⟨⟨Z614,Z4652,Z614,Z614⟩,⟨(R u90 Z1563 90),(R Z6686 u64 64),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2490 49),Z7792,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3413⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5043,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1781,(R Z6917 u16 16),Z1781,Z1781⟩,(R u84 Z2661 84),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),Z5256,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,Z7013,Z1859,Z1859⟩,(R u113 Z2726 113)⟩,⟨⟨Z194,Z4054,Z194,Z194⟩,⟨(R u87 Z1187 87),Z5668,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,(R Z7356 u16 16),Z2025,Z2025⟩,Z2881⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4478,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1390,(R Z5860 u124 124),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z7663,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3197⟩,⟨⟨(R u78 Z708 78),Z4930,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1626,(R Z6772 u16 16),Z1626,Z1626⟩,⟨(R u113 Z2519 113),(R Z7832 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1034 84),Z5288,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1887,(R Z7127 u64 64),Z1887,Z1887⟩,Z2776⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4093,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1231 87),(R Z5705 u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2059 8),(R Z7380 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2942⟩,⟨⟨(R u43 Z522 43),Z4562,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z6282 u16 16),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7687 u64 64),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3317⟩,⟨⟨Z758,Z4994,Z758,Z758⟩,⟨Z1666,(R Z6838 u64 64),Z1666,Z1666⟩,(R u113 Z2554 113),Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5448 u22 22),Z1127,Z1127⟩,⟨Z1949,Z7266,Z1949,Z1949⟩,(R u63 Z2804 63)⟩,⟨⟨(R u87 Z343 87),Z4213,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1336 90),Z5775,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7426,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u90 Z2992 90)⟩,⟨⟨Z573,(R Z4610 u124 124),Z573,Z573⟩,⟨(R (R u29 Z1489 29) u61 61),Z6442,(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u45 Z2334 45),Z7776,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5025,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1744,Z6871,Z1744,Z1744⟩,(R u113 Z2614 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,(R Z5479 u22 22),Z1144,Z1144⟩,⟨Z1979,(R Z7332 u16 16),Z1979,Z1979⟩,Z2852⟩,⟨⟨(R u8 Z376 8),(R Z4332 u22 22),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u90 Z1352 90),(R Z5814 u124 124),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2206 u110 110),Z7584,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3077 u64 64)⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u29 Z1573 29),Z6719,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2499 49),Z7799,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3433⟩,⟨⟨(R u90 Z926 90),Z5052,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1801 43),(R Z6926 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u84 Z2673 84),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1022 84),Z5271,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1867,(R Z7053 u16 16),Z1867,Z1867⟩,Z2748⟩,⟨⟨(R u65 Z221 65),(R Z4063 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),Z5676,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2038,(R Z7364 u16 16),Z2038,Z2038⟩,Z2888⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4498,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1403,Z6006,Z1403,Z1403⟩,⟨(R u107 Z2240 107),(R Z7672 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4935,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6785,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7839 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1038 84),(R Z5295 u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1892 45),(R Z7151 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2781⟩,⟨⟨(R u78 Z291 78),Z4098,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1238 84),Z5757,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u8 Z2068 8),(R Z7385 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2960⟩,⟨⟨(R u107 Z542 107),Z4574,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1442 90),Z6350,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2301 45),(R Z7729 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3322⟩,⟨⟨(R Z774 u111 111),(R Z4999 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1674,(R Z6855 u64 64),Z1674,Z1674⟩,(R u113 Z2558 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,(R Z5464 u22 22),Z1131,Z1131⟩,⟨Z1956,(R Z7299 u16 16),Z1956,Z1956⟩,Z2819⟩,⟨⟨(R Z348 u72 72),Z4218,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1340 90),(R Z5786 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7457,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z588 u16 16),Z4616,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1523 29),(R Z6490 u64 64),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u112 Z2479 112),Z7782,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5030,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z6880 u64 64),Z1755,Z1755⟩,Z2628,Z3633⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u87 Z1175 87),(R (R Z5485 u22 22) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1988,(R Z7336 u16 16),Z1988,Z1988⟩,(R Z2861 u64 64)⟩,⟨⟨Z406,(R Z4346 u22 22),Z406,Z406⟩,⟨(R u90 Z1356 90),Z5821,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2216 43),Z7637,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3153 u93 93) u127 127)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4709 u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 Z1579 63),(R Z6732 u16 16),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2507 113),Z7804,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3439⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5213 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1818 107),Z6940,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2688 49),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1026 84),Z5277,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1876,(R Z7060 u16 16),Z1876,Z1876⟩,(R Z2760 u22 22)⟩,⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),(R Z5684 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2047 u111 111),(R Z7370 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2893⟩,⟨⟨(R u78 Z498 78),Z4506,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R Z6166 u64 64),Z1410,Z1410⟩,⟨(R u43 Z2245 43),Z7676,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R Z4958 u22 22),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1655,Z6812,Z1655,Z1655⟩,⟨(R u49 Z2530 49),(R Z7845 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5301,Z1042,Z1042⟩,⟨(R u109 Z1918 109),(R Z7176 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2785⟩,⟨⟨Z300,(R Z4110 u124 124),Z300,Z300⟩,⟨Z1254,Z5762,Z1254,Z1254⟩,⟨(R u112 Z2080 112),(R Z7389 u16 16),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u107 Z551 107),Z4582,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1451 90),Z6410,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7740 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3326⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5014,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6859,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2588 49),Z3599⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R Z5469 u22 22),Z1135,Z1135⟩,⟨Z1964,(R Z7314 u16 16),Z1964,Z1964⟩,(R Z2834 u127 127)⟩,⟨⟨(R u8 Z359 8),Z4228,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1344 90),(R Z5793 u124 124),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2176,Z7506,Z2176,Z2176⟩,(R u107 Z3041 107)⟩,⟨⟨Z605,(R Z4638 u124 124),Z605,Z605⟩,⟨(R u90 Z1558 90),Z6606,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z7787,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,Z3397⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5036,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1775,Z6892,Z1775,Z1775⟩,Z2645,Z3641⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3880,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1179 87),(R Z5492 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1994 u110 110),(R Z7340 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2867⟩,⟨⟨(R u65 Z437 65),(R Z4356 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5832 u124 124),Z1361,Z1361⟩,⟨(R u43 Z2223 43),Z7654,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4716,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 (R u29 Z1588 29) 63),Z6758,(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u113 Z2511 113),(R Z7811 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z5218 u22 22),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1833,(R Z6981 u64 64),Z1833,Z1833⟩,(R u113 Z2708 113),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z979 87),Z5252,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z7009,Z1853,Z1853⟩,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z183 84),Z3885,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1184 87),(R (R Z5506 u22 22) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2020 u47 47),(R Z7351 u16 16),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2877⟩,⟨⟨Z459,(R Z4362 u22 22),Z459,Z459⟩,⟨Z1385,(R Z5850 u124 124),Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z7660,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3188⟩,⟨⟨(R u78 Z700 78),Z4927,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1615 87),(R Z6769 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2516 113),(R Z7826 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),Z5283,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1884,Z7109,Z1884,Z1884⟩,Z2773⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z5694,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u8 Z2053 8),(R Z7375 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u90 Z505 90),Z4556,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1423,(R Z6246 u16 16),Z1423,Z1423⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7682,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u112 Z3306 112)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4964 u22 22),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1662,(R Z6828 u64 64),Z1662,Z1662⟩,⟨(R u113 Z2551 113),(R Z7851 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,(R Z5445 u22 22),Z1122,Z1122⟩,⟨Z1939,(R Z7237 u64 64),Z1939,Z1939⟩,(R u63 Z2792 63)⟩,⟨⟨(R u87 Z340 87),(R Z4196 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1306 u93 93),Z5770,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u112 Z2092 112),(R Z7395 u16 16),(R u112 Z2092 112),(R u112 Z2092 112)⟩,Z2989⟩,⟨⟨Z559,Z4606,Z559,Z559⟩,⟨(R u29 Z1474 29),Z6430,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z7770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3337⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5021,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6868 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2604 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R Z5475 u22 22),Z1141,Z1141⟩,⟨Z1972,(R Z7324 u16 16),Z1972,Z1972⟩,Z2846⟩,⟨⟨(R u8 Z369 8),Z4246,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1349 90),(R Z5804 u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2202 u110 110),(R Z7551 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨Z615,(R Z4664 u124 124),Z615,Z615⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6698 u64 64),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u49 Z2491 49),(R Z7793 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5044 u124 124),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1782,(R Z6918 u16 16),Z1782,Z1782⟩,(R u84 Z2664 84),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),Z5268,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,(R Z7015 u64 64),Z1862,Z1862⟩,Z2734⟩,⟨⟨(R u1 Z195 1),Z4056,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5669 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,(R (R Z7361 u16 16) u64 64),Z2026,Z2026⟩,Z2883⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4480,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,(R Z5869 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z7664,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3199⟩,⟨⟨(R u78 Z709 78),Z4931,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1627,(R Z6773 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2521 113),Z7833,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1035 84),(R Z5289 u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1888,Z7139,Z1888,Z1888⟩,Z2778⟩,⟨⟨(R u78 Z281 78),Z4094,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5753,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2061,(R (R Z7382 u16 16) u64 64),Z2061,Z2061⟩,Z2946⟩,⟨⟨(R u43 Z525 43),Z4564,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z6289 u16 16) u64 64),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7701,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3318⟩,⟨⟨Z764,Z4995,Z764,Z764⟩,⟨Z1670,Z6842,Z1670,Z1670⟩,(R u113 Z2555 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5450 u22 22),Z1128,Z1128⟩,⟨Z1950,Z7272,Z1950,Z1950⟩,(R Z2810 u23 23)⟩,⟨⟨Z344,Z4214,Z344,Z344⟩,⟨(R u90 Z1337 90),(R Z5776 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7428,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2993 u124 124)⟩,⟨⟨Z579,(R Z4611 u124 124),Z579,Z579⟩,⟨(R (R u29 Z1490 29) u61 61),(R Z6446 u64 64),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u45 Z2335 45),Z7778,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5026 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1748,Z6872,Z1748,Z1748⟩,(R u113 Z2616 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,(R Z5481 u22 22),Z1145,Z1145⟩,⟨Z1981,(R Z7333 u16 16),Z1981,Z1981⟩,Z2853⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4334 u22 22),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1353 90),Z5817,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2212 43),Z7601,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4682 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u29 Z1575 29),Z6722,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2500 49),Z7800,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3434⟩,⟨⟨(R u90 Z927 90),(R Z5054 u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1802 43),(R Z6929 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2675 u124 124),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1023 84),Z5273,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1870,(R Z7056 u16 16),Z1870,Z1870⟩,(R Z2756 u22 22)⟩,⟨⟨(R u65 Z225 65),(R Z4064 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1192 87),(R Z5677 u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2043 u111 111),(R Z7366 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2889⟩,⟨⟨(R u78 Z492 78),Z4500,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,Z6050,Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),Z7673,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3210 u110 110)⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z4954 u22 22),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6787,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7841 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z5296,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1898 45),Z7158,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2782⟩,⟨⟨Z292,Z4100,Z292,Z292⟩,⟨(R u84 Z1240 84),(R Z5758 u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2076,(R Z7386 u16 16),Z2076,Z2076⟩,Z2963⟩,⟨⟨(R u107 Z545 107),Z4576,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1444 84),Z6378,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z7733,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3323⟩,⟨⟨(R Z775 u111 111),Z5000,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1675,Z6856,Z1675,Z1675⟩,Z2575,Z3591⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨Z1132,(R Z5465 u22 22),Z1132,Z1132⟩,⟨Z1960,(R Z7301 u16 16),Z1960,Z1960⟩,(R u87 Z2820 87)⟩,⟨⟨(R u8 Z354 8),Z4220,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1341 90),Z5789,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,Z7462,Z2155,Z2155⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z589,Z4626,Z589,Z589⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6569,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u112 Z2480 112),Z7783,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5032,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z6883 u64 64),Z1756,Z1756⟩,Z2633,Z3635⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3877,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1176 87),(R Z5486 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1990 u110 110),(R Z7337 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4348 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1358 90),Z5824,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2217 43),(R Z7642 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4710 u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 Z1582 63),Z6736,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2508 113),Z7805,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5214 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1819 107),Z6973,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2694 49),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1027 84),Z5278,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1877,(R Z7062 u16 16),Z1877,Z1877⟩,Z2764⟩,⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),Z5685,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2048 u111 111),(R Z7371 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u90 Z501 90),Z4508,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,Z6182,Z1411,Z1411⟩,⟨(R u43 Z2246 43),(R Z7677 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z724,(R Z4959 u22 22),Z724,Z724⟩,⟨Z1657,Z6814,Z1657,Z1657⟩,⟨(R u49 Z2531 49),Z7846,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5307 u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),(R Z7180 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2786⟩,⟨⟨(R u8 Z302 8),(R Z4112 u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1278 u26 26),Z5764,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2081,(R (R Z7391 u16 16) u64 64),Z2081,Z2081⟩,(R Z2972 u26 26)⟩,⟨⟨(R u107 Z554 107),Z4584,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6414,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2322 109),Z7742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩,⟨⟨(R u112 Z810 112),Z5015,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6860,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2590 49),Z3601⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R (R Z5470 u22 22) u124 124),Z1136,Z1136⟩,⟨Z1965,(R (R Z7319 u16 16) u64 64),Z1965,Z1965⟩,Z2840⟩,⟨⟨(R u8 Z360 8),Z4232,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1345 90),Z5794,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2177,(R Z7511 u64 64),Z2177,Z2177⟩,(R u107 Z3045 107)⟩,⟨⟨Z608,(R Z4640 u124 124),Z608,Z608⟩,⟨(R u78 Z1559 78),Z6630,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),Z7788,(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,Z3399⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5038,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1778,Z6895,Z1778,Z1778⟩,(R Z2650 u20 20),Z3649⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1180 87),(R Z5495 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1995 u110 110),(R Z7341 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2868⟩,⟨⟨(R u65 Z440 65),(R (R Z4357 u22 22) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5833,Z1362,Z1362⟩,⟨(R u43 Z2224 43),Z7655,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z4722 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1591 63),(R Z6764 u16 16),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2512 113),(R Z7814 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R Z5219 u22 22) u124 124),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1837,(R Z6991 u64 64),Z1837,Z1837⟩,(R u113 Z2712 113),Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),Z5254,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z7010,Z1856,Z1856⟩,(R u113 Z2720 113)⟩,⟨⟨(R u84 Z187 84),Z3886,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1185 87),Z5664,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2021 u47 47),(R Z7353 u16 16),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2879⟩,⟨⟨Z463,(R Z4364 u22 22),Z463,Z463⟩,⟨Z1387,(R Z5857 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z7661,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3189⟩,⟨⟨(R u78 Z702 78),Z4928,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z6770 u16 16),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2517 113),(R Z7829 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1032 84),Z5285,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1885,Z7112,Z1885,Z1885⟩,Z2774⟩,⟨⟨(R u8 Z251 8),Z4090,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5702 u124 124),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2055,(R Z7377 u16 16),Z2055,Z2055⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨Z1432,(R Z6257 u16 16),Z1432,Z1432⟩,⟨(R u107 Z2270 107),(R Z7684 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u112 Z3310 112)⟩,⟨⟨(R Z750 u47 47),Z4992,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1663,Z6833,Z1663,Z1663⟩,(R u113 Z2552 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z5446 u22 22),Z1124,Z1124⟩,⟨Z1943,Z7259,Z1943,Z1943⟩,(R u63 Z2795 63)⟩,⟨⟨Z341,Z4206,Z341,Z341⟩,⟨(R u90 Z1334 90),(R Z5771 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2098 u72 72),(R (R Z7396 u16 16) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u90 Z2990 90)⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨(R u29 Z1477 29),Z6434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2327 109),Z7772,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3339⟩,⟨⟨(R u112 Z822 112),Z5022,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1731,Z6869,Z1731,Z1731⟩,(R u113 Z2605 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,(R Z5477 u22 22),Z1142,Z1142⟩,⟨Z1973,(R Z7326 u16 16),Z1973,Z1973⟩,Z2847⟩,⟨⟨(R u8 Z372 8),Z4248,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1350 90),(R Z5811 u124 124),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2203 u110 110),Z7572,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3074 u64 64)⟩,⟨⟨Z616,Z4668,Z616,Z616⟩,⟨(R u78 Z1565 78),Z6713,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u49 Z2495 49),Z7797,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3418⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5045,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1784,(R Z6920 u16 16),Z1784,Z1784⟩,(R u84 Z2667 84),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1020 84),Z5269,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1863,Z7016,Z1863,Z1863⟩,Z2737⟩,⟨⟨(R u1 Z200 1),(R Z4061 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),Z5670,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R Z7362 u16 16),Z2032,Z2032⟩,Z2885⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4484,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1398,Z5978,Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R Z7666 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z711 78),Z4933,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1630,(R Z6776 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2523 49),Z7834,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u84 Z1036 84),Z5290,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1889,Z7141,Z1889,Z1889⟩,Z2779⟩,⟨⟨(R u78 Z282 78),Z4095,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5754,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u8 Z2062 8),(R Z7383 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2949⟩,⟨⟨(R u43 Z530 43),Z4566,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1440 90),Z6298,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2277 107),Z7708,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3320⟩,⟨⟨(R Z772 u111 111),Z4996,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1672,Z6850,Z1672,Z1672⟩,(R u113 Z2556 113),Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5451 u22 22) u124 124),Z1129,Z1129⟩,⟨Z1953,(R Z7295 u16 16),Z1953,Z1953⟩,Z2816⟩,⟨⟨(R u87 Z345 87),Z4215,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1338 90),Z5777,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7430,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R Z586 u16 16),(R Z4612 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u29 Z1492 29) u61 61),Z6469,(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R u45 Z2337 45),Z7780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5027,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R Z6873 u64 64),Z1749,Z1749⟩,(R u113 Z2617 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R Z5482 u22 22),Z1146,Z1146⟩,⟨Z1982,(R Z7334 u16 16),Z1982,Z1982⟩,Z2856⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4336 u22 22),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1354 90),Z5819,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2213 43),Z7606,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z633 45),(R Z4684 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 (R u29 Z1576 29) 63),Z6725,(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u49 Z2505 49),(R Z7802 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3436⟩,⟨⟨Z936,(R Z5210 u22 22),Z936,Z936⟩,⟨Z1807,(R (R Z6931 u16 16) u64 64),Z1807,Z1807⟩,Z2681,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1024 84),(R Z5274 u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1874,(R Z7057 u16 16),Z1874,Z1874⟩,(R Z2757 u22 22)⟩,⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1193 87),Z5681,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2044 u111 111),(R Z7368 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2891⟩,⟨⟨(R u78 Z496 78),(R Z4502 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1407,(R Z6098 u64 64),Z1407,Z1407⟩,⟨Z2242,Z7674,Z2242,Z2242⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z4956 u22 22),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6798,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7842 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1040 84),Z5299,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1899 45),(R Z7162 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2783⟩,⟨⟨(R u78 Z293 78),Z4106,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1242,Z5759,Z1242,Z1242⟩,⟨(R u112 Z2077 112),(R (R Z7387 u16 16) u64 64),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u107 Z547 107),(R Z4578 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,Z6402,Z1445,Z1445⟩,⟨(R u45 Z2308 45),Z7735,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3324⟩,⟨⟨(R u78 Z804 78),Z5012,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1677,Z6857,Z1677,Z1677⟩,(R u49 Z2576 49),Z3595⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨Z1133,(R Z5466 u22 22),Z1133,Z1133⟩,⟨Z1961,(R (R Z7306 u16 16) u64 64),Z1961,Z1961⟩,(R u87 Z2823 87)⟩,⟨⟨(R u8 Z356 8),Z4222,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1342 90),Z5790,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2174,Z7468,Z2174,Z2174⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R Z590 u16 16),Z4628,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1556 90),Z6577,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u112 Z2481 112),Z7784,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5033 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R Z6885 u16 16),Z1768,Z1768⟩,Z2639,Z3637⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3878,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1177 87),(R Z5488 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1991 u110 110),(R Z7338 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R Z2865 u64 64)⟩,⟨⟨Z429,(R Z4354 u22 22),Z429,Z429⟩,⟨(R u90 Z1359 90),(R Z5825 u124 124),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2218 43),Z7646,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3176⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4711 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1584 29),Z6742,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2509 113),Z7806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3462⟩,⟨⟨(R Z960 u20 20),(R Z5215 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1827 107),Z6974,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2700 49),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1028 84),Z5279,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1878,(R Z7065 u16 16),Z1878,Z1878⟩,Z2769⟩,⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1199 87),Z5687,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2049,(R Z7372 u16 16),Z2049,Z2049⟩,(R u113 Z2921 113)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4553,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1413,(R Z6234 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2250 43),Z7678,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4960 u22 22),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1658,Z6820,Z1658,Z1658⟩,⟨(R u49 Z2532 49),(R Z7847 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1071 87),Z5308,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1925 109),(R Z7182 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2787⟩,⟨⟨(R u8 Z305 8),Z4114,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1283 90),(R Z5765 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u112 Z2083 112),(R Z7392 u16 16),(R u112 Z2083 112),(R u112 Z2083 112)⟩,Z2978⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1467 29),Z6418,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2323 109),(R Z7753 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨(R u112 Z813 112),Z5017,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6862 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2591 49),Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1137,(R Z5471 u22 22),Z1137,Z1137⟩,⟨Z1966,(R Z7320 u16 16),Z1966,Z1966⟩,Z2841⟩,⟨⟨(R u8 Z363 8),Z4238,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1346 90),Z5798,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2178,Z7535,Z2178,Z2178⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z612,Z4642,Z612,Z612⟩,⟨(R u78 Z1561 78),(R Z6650 u64 64),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),Z7789,(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,Z3403⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5039 u124 124),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1779,(R Z6900 u64 64),Z1779,Z1779⟩,(R Z2651 u20 20),Z3652⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3882,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1181 87),(R (R Z5496 u22 22) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1996,(R (R Z7342 u16 16) u64 64),Z1996,Z1996⟩,Z2871⟩,⟨⟨(R u65 Z446 65),(R (R Z4358 u22 22) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1365,(R Z5835 u124 124),Z1365,Z1365⟩,⟨(R (R u43 Z2225 43) u47 47),Z7656,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z4724 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1603 87),(R Z6765 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2513 113),(R Z7817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5220 u22 22),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1849,Z7001,Z1849,Z1849⟩,(R u113 Z2713 113),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),(R Z5255 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1858,Z7011,Z1858,Z1858⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z189 u72 72),Z3934,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1186 87),Z5666,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2022 u47 47),(R Z7354 u16 16),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2880⟩,⟨⟨Z474,Z4476,Z474,Z474⟩,⟨Z1388,Z5858,Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z7662,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3195⟩,⟨⟨(R u78 Z705 78),Z4929,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1625,(R Z6771 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7831 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1033 84),Z5286,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1886,(R Z7117 u64 64),Z1886,Z1886⟩,Z2775⟩,⟨⟨(R u8 Z260 8),Z4092,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1229 87),Z5703,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2056 8),(R Z7378 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z519 43),Z4560,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z6266 u16 16),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2272 107),(R Z7686 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z756,Z4993,Z756,Z756⟩,⟨Z1664,Z6835,Z1664,Z1664⟩,(R u113 Z2553 113),Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R Z5447 u22 22),Z1125,Z1125⟩,⟨Z1946,Z7261,Z1946,Z1946⟩,(R u63 Z2801 63)⟩,⟨⟨(R u87 Z342 87),Z4208,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1335 90),Z5772,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7397 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2991 90)⟩,⟨⟨Z568,(R Z4609 u124 124),Z568,Z568⟩,⟨(R u29 Z1483 29),Z6438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7775 u64 64),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5023,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6870,Z1742,Z1742⟩,(R u113 Z2612 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,(R (R Z5478 u22 22) u124 124),Z1143,Z1143⟩,⟨Z1975,(R Z7330 u16 16),Z1975,Z1975⟩,Z2850⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4330 u22 22),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1351 90),Z5812,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2204 u110 110),(R Z7577 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨Z617,Z4678,Z617,Z617⟩,⟨Z1572,(R Z6715 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z7798,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3432⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5051 u124 124),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u43 Z1789 43),(R Z6922 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u84 Z2670 84),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1021 84),Z5270,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1866,(R Z7026 u64 64),Z1866,Z1866⟩,Z2746⟩,⟨⟨(R u1 Z206 1),(R Z4062 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),Z5674,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2035,(R Z7363 u16 16),Z2035,Z2035⟩,Z2886⟩,⟨⟨(R u78 Z486 78),Z4488,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1399,Z6005,Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z7667,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z714 78),(R Z4934 u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1636,(R (R Z6778 u16 16) u64 64),Z1636,Z1636⟩,⟨(R u49 Z2524 49),Z7837,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1037 84),Z5292,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1890,Z7146,Z1890,Z1890⟩,Z2780⟩,⟨⟨(R u78 Z290 78),Z4096,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1236 87),Z5755,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2065 8),(R Z7384 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2958⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6326,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2299 45),(R Z7722 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3321⟩,⟨⟨(R Z773 u111 111),Z4998,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1673,Z6852,Z1673,Z1673⟩,(R u113 Z2557 113),Z3583⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,(R Z5452 u22 22),Z1130,Z1130⟩,⟨Z1955,(R Z7298 u16 16),Z1955,Z1955⟩,(R u87 Z2817 87)⟩,⟨⟨(R u87 Z346 87),Z4216,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1339 90),(R Z5783 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7433 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R Z587 u16 16),Z4614,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,Z6470,Z1519,Z1519⟩,⟨(R u112 Z2478 112),(R Z7781 u64 64),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5029,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z6877 u64 64),Z1754,Z1754⟩,Z2626,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R Z5484 u22 22),Z1147,Z1147⟩,⟨Z1985,(R Z7335 u16 16),Z1985,Z1985⟩,Z2859⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4344 u22 22),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1355 90),(R Z5820 u124 124),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2214 43),Z7608,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4688,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1578,(R Z6730 u64 64),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z7803,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3437⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z5212 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1815 107),Z6938,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2682 49),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1025 84),Z5275,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1875,(R Z7059 u16 16),Z1875,Z1875⟩,(R Z2759 u22 22)⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1194 87),Z5683,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2046 u111 111),(R (R Z7369 u16 16) u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2892⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4504 u124 124),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1408,Z6118,Z1408,Z1408⟩,⟨(R u43 Z2244 43),Z7675,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4957 u22 22),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6800,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z7843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1041 84),(R Z5300 u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u45 Z1904 45),Z7164,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2784⟩,⟨⟨(R Z296 u72 72),Z4108,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1245 84),Z5761,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2078,(R Z7388 u16 16),Z2078,Z2078⟩,(R Z2970 u26 26)⟩,⟨⟨(R u107 Z548 107),(R Z4580 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6406,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2310 45),Z7737,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨(R u78 Z806 78),Z5013,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1678,Z6858,Z1678,Z1678⟩,(R u49 Z2579 49),Z3598⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3849,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,(R Z5467 u22 22),Z1134,Z1134⟩,⟨Z1962,(R Z7308 u16 16),Z1962,Z1962⟩,(R u87 Z2832 87)⟩,⟨⟨(R u8 Z357 8),Z4224,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1343 90),Z5792,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2175,(R Z7473 u64 64),Z2175,Z2175⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z591 u16 16),Z4636,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6605,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z7786 u64 64),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3395⟩,⟨⟨Z883,Z5034,Z883,Z883⟩,⟨Z1772,Z6889,Z1772,Z1772⟩,Z2640,Z3639⟩⟩,⟨⟨⟨Z156,Z3879,Z156,Z156⟩,⟨(R u87 Z1178 87),(R (R Z5491 u22 22) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1993 u110 110),(R Z7339 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4355 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5826,Z1360,Z1360⟩,⟨(R u43 Z2222 43),(R Z7651 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4712 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R Z6747 u64 64),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u113 Z2510 113),(R Z7807 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3463⟩,⟨⟨(R Z962 u23 23),(R Z5216 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),Z6976,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2705 u61 61),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1029 84),Z5281,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1879,(R (R Z7067 u16 16) u64 64),Z1879,Z1879⟩,Z2770⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,Z5689,Z1201,Z1201⟩,⟨Z2050,(R Z7373 u16 16),Z2050,Z2050⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z503 78),Z4554,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R Z6238 u16 16),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z7679,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u112 Z3304 112)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4962 u22 22),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1660,Z6821,Z1660,Z1660⟩,⟨(R u113 Z2549 113),(R Z7848 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1072 87),(R Z5310 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1930 109),Z7196,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u63 Z2789 63)⟩,⟨⟨(R u8 Z307 8),Z4116,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1284 90),Z5766,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u112 Z2086 112),(R Z7393 u16 16),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u107 Z557 107),Z4598,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1468 29),Z6422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z7758 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3333⟩,⟨⟨(R u78 Z815 78),(R Z5018 u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6863,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2602 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R Z5473 u22 22),Z1138,Z1138⟩,⟨Z1967,(R Z7321 u16 16),Z1967,Z1967⟩,Z2843⟩,⟨⟨(R u8 Z365 8),Z4240,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1347 90),(R Z5799 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2196,Z7539,Z2196,Z2196⟩,Z3061⟩,⟨⟨Z613,Z4644,Z613,Z613⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6662,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u112 (R Z2486 u111 111) 112),Z7791,(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,Z3412⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5040,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1780,Z6909,Z1780,Z1780⟩,(R Z2652 u20 20),Z3653⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,⟨(R u87 Z1182 87),(R (R Z5503 u22 22) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2017 u47 47),(R Z7344 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2874⟩,⟨⟨(R u65 Z449 65),(R (R Z4359 u22 22) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5840 u124 124),Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z7657,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3185⟩,⟨⟨(R u78 Z698 78),(R Z4922 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1604,(R Z6767 u16 16),Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z7818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨(R u84 Z970 84),Z5248,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,Z7003,Z1850,Z1850⟩,(R u113 Z2714 113),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28529 ok28529)
