import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s43085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 9003056040948131495986) (lf 90117)) (node (lf 10551960982613777367054) (lf 810727101253779472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864792845495992472) (lf 9297933724652820332584) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 6272631650169745866760) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 774702701744455704) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341879) (lf 7527172400960118521908) (lf 8523341879) (lf 8523341879)) (node (lf 128108474212521) (lf 738667310071709708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5301739535) (lf 878307490654584856) (lf 5301739535) (lf 5301739535)) (node (lf 792728653582860428) (lf 864777994168942620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535120453641) (lf 950340894362599432) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846315699) (lf 9003083042754686468110) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 878304193998700596) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213598867) (lf 954876376337989660) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448841) (lf 950356289807319082) (lf 5436448841) (lf 5436448841)) (node (lf 2072821) (lf 7010555472807673069606) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597579) (lf 3195187) (lf 1071964470836330564) (lf 1597579)) (node (lf 105563720712336) (lf 7822131135164449013776) (lf 105563720712336) (lf 105563720712336)) (node (lf 1126004372998078634) (lf 9298023796645367906344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 828755799051681800) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 7084261376612771282968) (lf 97318121808009) (lf 97318121808009)) (node (lf 175926223028272) (lf 9371810780636921724982) (lf 175926223028272) (lf 175926223028272)) (node (lf 16846282987) (lf 7010555458514021908492) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 98966985670684) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449436175) (lf 810742494416699420) (lf 7449436175) (lf 7449436175)) (node (lf 1044945627757707400) (lf 950357387305697292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104664461493) (lf 855785094202769428) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910023) (lf 1135009371618508858) (lf 1677910023) (lf 1677910023)) (node (lf 101716973740181) (lf 6715389548831227346974) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1098994319367241776) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072769) (lf 7010555475006696325162) (lf 2072769) (lf 2072769)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 6715425569931664982032) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362510365) (lf 7084387488397454164012) (lf 4362510365) (lf 4362510365)) (node (lf 16443580645) (lf 855785093397463048) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 3959791659) (lf 7084360455804573614104) (lf 3959791659) (lf 3959791659)) (node (lf 46734412161093) (lf 9371846811632964010042) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135035764260307116) (lf 8781695091172493295628) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 9731956877) (lf 112161125400604) (lf 9731956877) (lf 9731956877)) (node (lf 4362477585) (lf 954862082686615580) (lf 4362477585) (lf 4362477585)) (node (lf 12249052440094493458500) (lf 116008006844430) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17114783927) (lf 828755800930730020) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573011789929414664) (lf 954868685058244672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437260579116744491030) (lf 7084369466302363254814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 116011630723140) (lf 2023635) (lf 2023635)) (node (lf 3293449) (lf 8781695107665167712298) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 7379562399781945344016) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592315) (lf 9372080991117006307372) (lf 4362592315) (lf 4362592315)) (node (lf 15638257831) (lf 6124958620587021942796) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136398098436) (lf 79169333723152) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 9298023787849274884120) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 9371864829330008408128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712696983758) (lf 7010555459613533536270) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 12013707411) (lf 12013707411)) (node (lf 864788446778294416) (lf 1135009369000722460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644899552838074382) (lf 950356289404665892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523833403) (lf 1044936279626416164) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959660571) (lf 1144030866671910996) (lf 3959660571) (lf 3959660571)) (node (lf 100617327796375) (lf 9298059819944828796958) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007699) (lf 7010393326728413020168) (lf 1007699) (lf 1007699)) (node (lf 3375385) (lf 8560145030894435418160) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1044942878038360132) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 900799095143366672) (lf 12819095707) (lf 12819095707)) (node (lf 4228341811) (lf 9371756729744811786280) (lf 4228341811) (lf 4228341811)) (node (lf 1040479) (lf 7231862342004387381256) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940892388331913224) (lf 864774695634042904) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 140200686117051) (lf 9371873829932193398836) (lf 140200686117051) (lf 140200686117051)) (node (lf 1049465172316979368) (lf 747674509326467084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365063) (lf 1135014318682636312) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485355) (lf 954849988058529820) (lf 7449485355) (lf 7449485355)) (node (lf 57729796874249) (lf 116010825875464) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852679253) (lf 738671708118220820) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061900174174208146) (lf 1144030862041055260) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 950367284923760682) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 9002803832771928522790) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3326259) (lf 1099005860212703312) (lf 1089541)) (node (lf 417827) (lf 6715371526736136437776) (lf 417827) (lf 417827)) (node (lf 9224227823600260169882) (lf 9298077839840896450600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 8560054936911655288840) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 6346436649659320827928) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575601) (lf 9298086854736732602422) (lf 12953575601) (lf 12953575601)) (node (lf 15772246187) (lf 8781442889593360089100) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 102265520603164) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449600015) (lf 900814488306286620) (lf 7449600015) (lf 7449600015)) (node (lf 5302231115) (lf 1044951121422778380) (lf 5302231115) (lf 5302231115)) (node (lf 1135041812513980596) (lf 9002893894868871446548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893331) (lf 900825483422728227) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573461) (lf 7527046288075924013086) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 1071972721737187378) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 8781442906086034505770) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 7822230214356251344912) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389140509) (lf 7379562415175108132908) (lf 8389140509) (lf 8389140509)) (node (lf 1876165) (lf 1071957875511640072) (lf 1876165) (lf 1876165))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167038635) (lf 9371756720948718764056) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115941660810297348) (lf 9371873833230728282170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909415) (lf 6493992582353198022670) (lf 909415) (lf 909415))) (node (node (lf 11879456911) (lf 116559171977244) (lf 11879456911) (lf 11879456911)) (node (lf 3288702993) (lf 864791188308672540) (lf 3288702993) (lf 3288702993)) (node (lf 12249052438445024641036) (lf 950350790772703252) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 206716105818216) (lf 8781415881189735350308) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1261056275853246472) (lf 1135014321366990912) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503480342) (lf 9371765731446508404766) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 127550328922192) (lf 2023575) (lf 2023575)) (node (lf 3260685) (lf 7231925414389403238448) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999074) (lf 9298023783451228373008) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356211743) (lf 9297978767246163886132) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577781927) (lf 7010402336126691033100) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702989) (lf 9371846792941266337816) (lf 3288702989) (lf 3288702989)) (node (lf 6912811079) (lf 9298113881832055013440) (lf 6912811079) (lf 6912811079)) (node (lf 7047094321) (lf 8781442890692871716878) (lf 7047094321) (lf 7047094321))) (node (node (lf 7748434236364146507923) (lf 1144021518340046878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 927847081589604380) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 116009483239460) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980598971) (lf 8560145024297365651492) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671579283) (lf 6198790635077291409424) (lf 10671579283) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 9371864810638310735902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007643) (lf 6124958618387998687240) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 8560172052492199690288) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1071984267011932264) (lf 1335429)) (node (lf 855771350710796430) (lf 1134986279256293392) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911276715) (lf 7084387486198430908456) (lf 105015911276715) (lf 105015911276715)) (node (lf 942187) (lf 6272640657369000624136) (lf 942187) (lf 942187))) (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 954846689523630104) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833759) (lf 7084387493895012302902) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449960491) (lf 828755799320117260) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 92361661374492) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228259855) (lf 810740295393411100) (lf 4228259855) (lf 4228259855)) (node (lf 99135754527527676485877768) (lf 1044951121154342920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564565) (lf 6494019607249497178132) (lf 7852564565) (lf 7852564565))) (node (node (lf 954846693886673028) (lf 1144021519950659638) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557187605) (lf 6715371534432717832222) (lf 3557187605) (lf 3557187605)) (node (lf 1990867) (lf 1098994318964588586) (lf 1990867) (lf 1990867)) (node (lf 17114816703) (lf 1071957877524906022) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 9371702673355143708688) (lf 1466531) (lf 1466531)) (node (lf 8389140539) (lf 9297969755648862617644) (lf 8389140539) (lf 8389140539)) (node (lf 8929278100447367282850) (lf 7231916385199915925512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80396297311661228071944203) (lf 3252619) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581241) (lf 7379562422871689527354) (lf 1581241) (lf 1581241)) (node (lf 16980418765) (lf 101164465651724) (lf 16980418765) (lf 16980418765))) (node (node (lf 44533509398541) (lf 105564055535644) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328850567259275278) (lf 1135001672419213340) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 13758980235) (lf 950340894765252622) (lf 13758980235) (lf 13758980235)) (node (lf 1135041811574325428) (lf 9003056024455457079316) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546515) (lf 918839882200645667) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 9371720695450234617886) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 14161477712) (lf 680007) (lf 680007)) (node (lf 3285391) (lf 1044936280029069354) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 7084369458605781860368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8388976669) (lf 9298023798844391161900) (lf 8388976669) (lf 8388976669)) (node (lf 15369543845) (lf 8560145008904202862600) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944578930204834) (lf 9371765728147973521432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735119) (lf 6494001589552452780046) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456905) (lf 138546787147804) (lf 11879456905) (lf 11879456905)) (node (lf 4362477585) (lf 954863182198259740) (lf 4362477585) (lf 4362477585)) (node (lf 13758980237) (lf 116010825973780) (lf 13758980237) (lf 13758980237)) (node (lf 206715971502168) (lf 792723699739787300) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12416393367) (lf 1135017070347386952) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 9371783745845017919518) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 1071984262045827155) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 855785096081817648) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3375445) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 9298077826646756917264) (lf 1384489) (lf 1384489)) (node (lf 69823350956063) (lf 9297996781644673400884) (lf 69823350956063) (lf 69823350956063)) (node (lf 860263) (lf 6272559594774731063308) (lf 860263) (lf 860263))) (node (node (lf 774698310208405636) (lf 1135014318145765392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686315) (lf 9298113859841822457880) (lf 11879686315) (lf 11879686315)) (node (lf 15503794375) (lf 9298077857433082495048) (lf 15503794375) (lf 15503794375)) (node (lf 1657385142991847472) (lf 1044936278150021134) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 29139004497941) (lf 864785697394393132) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617462112403) (lf 927851479636181020) (lf 100617462112403) (lf 100617462112403)) (node (lf 130855776862350) (lf 950357389050527782) (lf 130855776862350) (lf 130855776862350)) (node (lf 16846315707) (lf 1044925280483409956) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 6862873421732043227152) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974313) (lf 9298113863140357341214) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 7010402333927667777544) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 1071953475720052784) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1071961172301447230) (lf 1335431)) (node (lf 12953264273) (lf 6641539514444890226704) (lf 12953264273) (lf 12953264273)) (node (lf 138001528610987) (lf 7379562412976084877352) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990885) (lf 747672310303211528) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3359083) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 6346391613663047041048) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019871287689374) (lf 7527136373262611120182) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1958123) (lf 8560054939110678544396) (lf 1958123) (lf 1958123))) (node (node (lf 927828394321764490) (lf 94568939094044) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2886000655) (lf 900812289282998300) (lf 2886000655) (lf 2886000655)) (node (lf 128106595147913) (lf 950349690724188172) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104664576213) (lf 8560081965106489327636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250813060) (lf 878307492936286266) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7852171301) (lf 7822176178857304195102) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678910) (lf 8781695105466144456742) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3959791645) (lf 7527091331768779194412) (lf 3959791645) (lf 3959791645)) (node (lf 7852564549) (lf 9002803816279254106120) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 7084324427007554584600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 138554170441932) (lf 8781505939988143390732) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10035389090457605750796) (lf 109962102112284) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 401453) (lf 864790088797028380) (lf 401453) (lf 401453)) (node (lf 8634004080183119200394) (lf 950356287928270862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800631) (lf 7010510435711887654948) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 927847087293972544) (lf 12282159239) (lf 12282159239)) (node (lf 1098977826827436180) (lf 7822230222052832739358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 581655) (lf 116011228069950) (lf 581655) (lf 581655)) (node (lf 3350935) (lf 882798990822244394) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 3691323431) (lf 7084387473004291375120) (lf 3691323431) (lf 3691323431)) (node (lf 11658900732827557789724) (lf 9371864818334892130348) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6912794663) (lf 1071931485487497224) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 9371846814931498893376) (lf 117111747289221) (lf 117111747289221)) (node (lf 139654017663206) (lf 765690007347609614) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422740499) (lf 878296495940796446) (lf 3422740499) (lf 3422740499)) (node (lf 105564995944616) (lf 900822184887795740) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929465414) (lf 1071972719723921428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389615723) (lf 828760198977306660) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 954876383787122766) (lf 12416393353) (lf 12416393353)) (node (lf 135802505339063) (lf 7822284265248361283614) (lf 135802505339063) (lf 135802505339063)) (node (lf 761931) (lf 6124949611188743929864) (lf 761931) (lf 761931)) (node (lf 3178773) (lf 1071957878195994672) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 9371900831738748370960) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228341791) (lf 7600923348458071916596) (lf 4228341791) (lf 4228341791)) (node (lf 860201) (lf 6493992581253686394892) (lf 860201) (lf 860201))) (node (node (lf 918828891648401540) (lf 107212584484888) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 774706000279355420) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503777927) (lf 9371900865823608832078) (lf 15503777927) (lf 15503777927)) (node (lf 16577896691) (lf 1071934784022380558) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 1135014320024813612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 133602810945683) (lf 927853678659469340) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523155985) (lf 116009617457190) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389615733) (lf 6494019617145101828134) (lf 8389615733) (lf 8389615733))) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 6715389554328785485864) (lf 106115288703145) (lf 106115288703145)) (node (lf 137453047988378) (lf 6493920521460625080328) (lf 137453047988378) (lf 137453047988378)) (node (lf 3440927) (lf 9003083061446384140336) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 104465953325118) (lf 90119)) (node (lf 86441664369572064459407374) (lf 819734300642738192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 9371720700947792756776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241755165) (lf 6493992579054663139336) (lf 6241755165) (lf 6241755165))) (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 810731499300290584) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 9371846808334429126708) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108541542600) (lf 8560027917512914272268) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080497671) (lf 900827138058944536) (lf 2080497671) (lf 2080497671)) (node (lf 3288686631) (lf 900806791724777500) (lf 3288686631) (lf 3288686631)) (node (lf 57729796874309) (lf 950349690455752712) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056519836713138) (lf 6493992585651732906004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 1135020364117164060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 950357389318963242) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089087) (lf 792724799251415078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3227955) (lf 1098986069003206724) (lf 1335443)) (node (lf 303139) (lf 9297870661063897497616) (lf 303139) (lf 303139)) (node (lf 1126004372998078618) (lf 9371810772940340330536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 7010528434717234380808) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 7822131139562495524888) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 9298059833138968330294) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943819) (lf 7231916387398939181068) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 98960543219740) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228177935) (lf 819749693805658140) (lf 4228177935) (lf 4228177935)) (node (lf 127556839325832) (lf 116010825908236) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104664330421) (lf 101165002522644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 6862963501421172195358) (lf 134702591025331) (lf 134702591025331)) (node (lf 134154714497220) (lf 116010826219570) (lf 134154714497220) (lf 134154714497220)) (node (lf 17047716032) (lf 7231916403891613597738) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 6862999522521609830416) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140533) (lf 7822257251347178405932) (lf 8389140533) (lf 8389140533)) (node (lf 15638241477) (lf 882806691161735176) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 7181000715) (lf 7379508360984463310872) (lf 7181000715) (lf 7181000715)) (node (lf 55530505183301) (lf 9298077849736501100602) (lf 55530505183301) (lf 55530505183301)) (node (lf 138553767592108) (lf 9003056020057410568204) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 97316511015053) (lf 112155286855708) (lf 97316511015053) (lf 97316511015053)) (node (lf 532529) (lf 1135006070465789980) (lf 532529) (lf 532529)) (node (lf 100344237589254090412032012) (lf 1071972719321268238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781943) (lf 7010528450110397169700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056275853262868) (lf 954868679756505152) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578662) (lf 7600878300367170224158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1044951125180874820) (lf 1728663) (lf 1728663)) (node (lf 3391755) (lf 9003056036550084984874) (lf 3391755) (lf 3391755)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 10134610055) (lf 10134610055)) (node (lf 127004935774343) (lf 7527136352371890192400) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356244511) (lf 6863008549512073887796) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577847527) (lf 6272532573176966791180) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 107212047613968) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251149) (lf 9371810764144247308312) (lf 3020251149) (lf 3020251149)) (node (lf 8412670172895966150788) (lf 7822347334334842257472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944145) (lf 7231916388498450808846) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403111059) (lf 954870333990141982) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 950357388916310052) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114833147) (lf 1071957877390688292) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080595987) (lf 1144052856904466556) (lf 2080595987) (lf 2080595987)) (node (lf 7010591510958326464662) (lf 9371846796239801221150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 630578719991365640) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 8781505959779352690736) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 127555697705040) (lf 1106053)) (node (lf 10671546511) (lf 918813493921284112) (lf 10671546511) (lf 10671546511)) (node (lf 4228341803) (lf 7084369471799921393704) (lf 4228341803) (lf 4228341803)) (node (lf 778271) (lf 738665111048454152) (lf 778271) (lf 778271))) (node (node (lf 110512261111943) (lf 3473755) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 900803493189877784) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 9298113875234985246772) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108541313192) (lf 8560036924712169029644) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113809185431687) (lf 1144003925751349272) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228259879) (lf 1134993975837704220) (lf 4228259879) (lf 4228259879)) (node (lf 99135754527527676485877828) (lf 950363984107126792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389566565) (lf 8560027921910960783380) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 878307492667850806) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273685835922) (lf 1144052852273938460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 116009885892650) (lf 696403) (lf 696403)) (node (lf 14093884494345342271550) (lf 855785095410728998) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 872488965) (lf 3359031) (lf 1099009158747635792) (lf 872488965)) (node (lf 1351843) (lf 7084306408210998558736) (lf 1351843) (lf 1351843)) (node (lf 4362559541) (lf 9372080988917983051816) (lf 4362559541) (lf 4362559541)) (node (lf 1925283) (lf 6567833598545164107784) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222793) (lf 6715371531134182948888) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581247) (lf 9298113876334496874550) (lf 1581247) (lf 1581247)) (node (lf 16980467917) (lf 9002803818478277361676) (lf 16980467917) (lf 16980467917))) (node (node (lf 44533509398543) (lf 102259078152220) (lf 44533509398543) (lf 44533509398543)) (node (lf 11142328842870677880846) (lf 918828887084204060) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 5302214667) (lf 1071933684510777356) (lf 5302214667) (lf 5302214667)) (node (lf 1135041812513849524) (lf 1044916484390387732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671562903) (lf 900825489529700416) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 7600833264370896437278) (lf 101716973625493) (lf 101716973625493)) (node (lf 729159) (lf 116011228921918) (lf 729159) (lf 729159)) (node (lf 3219847) (lf 9002803834970951778346) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9297969740255699828752) (lf 125906229502117) (lf 125906229502117)) (node (lf 3557138461) (lf 7527136367765052981292) (lf 3557138461) (lf 3557138461)) (node (lf 1876133) (lf 1098979473275912200) (lf 1876133) (lf 1876133))) (node (node (lf 24740957888523) (lf 3441021) (lf 24740957888523) (lf 24740957888523)) (node (lf 129204227498123) (lf 6863008534118911098904) (lf 129204227498123) (lf 129204227498123)) (node (lf 97926681115943859833552900) (lf 9298113878533520130106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523735119) (lf 738668409583337486) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940489) (lf 116561319460892) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 900819985864507420) (lf 35737416572945) (lf 35737416572945)) (node (lf 12249052440094493409292) (lf 950352989795991572) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 206716105818200) (lf 828759099465662500) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10268893333) (lf 1144019869408149568) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 7084387480700872769566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135254024700054) (lf 130849266360400) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293453) (lf 801737496064311344) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 13356032135) (lf 13356032135)) (node (lf 1035920284480454790) (lf 9371810759746200797200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823350956087) (lf 9371765743541136310324) (lf 69823350956087) (lf 69823350956087)) (node (lf 15503777959) (lf 639588118269378572) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 900827137522073616) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020201997) (lf 7822338305145354944536) (lf 3020201997) (lf 3020201997)) (node (lf 6912860231) (lf 9371900858127027437632) (lf 6912860231) (lf 6912860231)) (node (lf 202317522337872) (lf 9002803819577788989454) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 954868679756480540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855776895174) (lf 1044951123033391140) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114816755) (lf 9002866882067200196644) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 6346364587667236257808) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651826838) (lf 7822347315643144585246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 6272532570977943535624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 8781532981377116962864) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 882809985938522174) (lf 1597573)) (node (lf 1302681) (lf 1143993478645252112) (lf 1302681) (lf 1302681)) (node (lf 105015911276699) (lf 7822257249148155150376) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222823) (lf 1134990677302804504) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144299327646) (lf 9297996782744185028662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8255266859) (lf 7010528436916257636364) (lf 8255266859) (lf 8255266859))) (node (node (lf 711647915559436422) (lf 92369915805724) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600049) (lf 819747494782369820) (lf 7449600049) (lf 7449600049)) (node (lf 99135754527527676485861384) (lf 1071972718918615048) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852433461) (lf 8781415872393642328084) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813074) (lf 864793387331960867) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7852171315) (lf 6862945487022662680606) (lf 7852171315) (lf 7852171315)) (node (lf 1728659) (lf 950357389721616432) (lf 1728659) (lf 1728659)) (node (lf 17114783983) (lf 8560145025396877279270) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483134469) (lf 3244349) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 3959857197) (lf 9371756731943835041836) (lf 3959857197) (lf 3959857197)) (node (lf 1876069) (lf 792708306576998408) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 6789194545579406164104) (lf 6641602569237720039448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581233) (lf 7527136375461634375738) (lf 1581233) (lf 1581233)) (node (lf 16980418733) (lf 1098979473544347660) (lf 16980418733) (lf 16980418733))) (node (node (lf 44533509398537) (lf 105557613084700) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 950349690858405902) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 918839888039215168) (lf 12282159251) (lf 12282159251)) (node (lf 828761849185206420) (lf 6862999530218191224862) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 974931) (lf 127557510299752) (lf 974931) (lf 974931)) (node (lf 3293443) (lf 855777393057972266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 7822239221555506102288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11658630516849915559964) (lf 9371810775139363586092) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053936882281627786) (lf 7084387477402337886232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773485263) (lf 828753600431046670) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 792713258540826760) (lf 138551552344092) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766697) (lf 1135007169977434140) (lf 106114751766697) (lf 106114751766697)) (node (lf 13758931085) (lf 950363984912433172) (lf 13758931085) (lf 13758931085)) (node (lf 2056315) (lf 8560081973902582349860) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 1144024269602144328) (lf 10268876937) (lf 10268876937)) (node (lf 135802102669491) (lf 7379562407478526738462) (lf 135802102669491) (lf 135802102669491)) (node (lf 729161) (lf 1071984268823871592) (lf 729161) (lf 729161)) (node (lf 3457297) (lf 882806693846089776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209159) (lf 3391829) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786663461) (lf 9371864802941729341456) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341815) (lf 9371783757939645825076) (lf 4228341815) (lf 4228341815)) (node (lf 860261) (lf 6493920523659648335884) (lf 860261) (lf 860261))) (node (node (lf 918813498284261508) (lf 1144003925214478352) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512007) (lf 9298113888429124780108) (lf 13490512007) (lf 13490512007)) (node (lf 202317119488048) (lf 855761999895183374) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 46731190542357) (lf 864785690951942188) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945179827) (lf 954873077803057180) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071970524325265550) (lf 116010826121254) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846250171) (lf 1071946878650286116) (lf 16846250171) (lf 16846250171))) (node (node (lf 837756402512576650) (lf 7084234350616960499728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101717107974297) (lf 9371900839435329765406) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 639585919246123016) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 1098975073886928944) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1098982770468323390) (lf 1597575)) (node (lf 1253521) (lf 6715326490739862650896) (lf 1253521) (lf 1253521)) (node (lf 102816351084699) (lf 7527136365566029725736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 6641539518842936737816) (lf 128105521160359) (lf 128105521160359)) (node (lf 1144019871287656606) (lf 7600923349557583544374) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056427) (lf 8781415867995595816972) (lf 2056427) (lf 2056427))) (node (node (lf 927828394321764486) (lf 94562496643100) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436199) (lf 954855485616750620) (lf 7449436199) (lf 7449436199)) (node (lf 128106595131529) (lf 950350790235832332) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104664576181) (lf 9002803822876323872788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 7852171285) (lf 9297915704756752678942) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632900) (lf 116010288545840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089213) (lf 9003056034351061729318) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 7822194185559232315408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389091373) (lf 7600878308063751618604) (lf 8389091373) (lf 8389091373)) (node (lf 7852564517) (lf 828760197098258440) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 7822194189957278826520) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 9371810782835944980538) (lf 1630403) (lf 1630403)) (node (lf 138554170441900) (lf 882782498147827724) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10035389090457605750792) (lf 109955995164700) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477609) (lf 900818886352863260) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 116010825924622) (lf 1679437) (lf 1679437)) (node (lf 17114783987) (lf 8560036937906308562980) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 927847081589628992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296204436) (lf 9297969747952281223198) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974871) (lf 1044951124778221630) (lf 974871) (lf 974871)) (node (lf 3514795) (lf 8560172049193664806954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (node (lf 3691307015) (lf 7822257235954015617040) (lf 3691307015) (lf 3691307015)) (node (lf 11658900736126092673052) (lf 9371873825534146887724) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16040927463) (lf 1098953083654373384) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 7527136356769936703512) (lf 3288703019) (lf 3288703019)) (node (lf 8412670172896167502018) (lf 7600977398250670227520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407344877774) (lf 8560054940210190172174) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3422773267) (lf 864780749256523806) (lf 3422773267) (lf 3422773267)) (node (lf 97318323159184) (lf 918836583665713180) (lf 97318323159184) (lf 97318323159184)) (node (lf 100948774286038799349235726) (lf 1098994317488193556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389615675) (lf 801730898994544676) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 1135020368882270286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 9298023791147809767454) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 6272523563778688778248) (lf 1007709) (lf 1007709)) (node (lf 3227925) (lf 1098979475960266800) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 9372080975723843518480) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523341883) (lf 7822284277342989189172) (lf 8523341883) (lf 8523341883)) (node (lf 7047028777) (lf 828752500785184780) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171471) (lf 878288798956634136) (lf 1171471) (lf 1171471)) (node (lf 11879686309) (lf 810734797835190300) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 9372081013107238862932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846332147) (lf 1098956382189256718) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 1144008874291871788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 954875276826345500) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 1044951123167608870) (lf 5436465225) (lf 5436465225)) (node (lf 1711436586065756252) (lf 8560054953404329705510) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960965571011592206) (lf 711647907975233552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101716973658265) (lf 6862963506918730334248) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820749) (lf 828743704423596040) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 101167015788594) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155659) (lf 3260709) (lf 1071961177267748926) (lf 155659)) (node (lf 10671579287) (lf 837748699420655632) (lf 10671579287) (lf 10671579287)) (node (lf 864792845361676440) (lf 7084360464600666636328) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369885) (lf 828752500516749320) (lf 8389369885) (lf 8389369885))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128457) (lf 819738698689249304) (lf 57727649128457) (lf 57727649128457)) (node (lf 8523341855) (lf 9371864822732938641460) (lf 8523341855) (lf 8523341855)) (node (lf 128108541542568) (lf 8781388846397831544844) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5301854223) (lf 927848735823216664) (lf 5301854223) (lf 5301854223)) (node (lf 4228259883) (lf 918821190502694940) (lf 4228259883) (lf 4228259883)) (node (lf 44535120437257) (lf 950350789967396872) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 1144013272338382900) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273753084066) (lf 1144027563506122780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448785) (lf 116010826154026) (lf 5436448785) (lf 5436448785)) (node (lf 14093884496544902529118) (lf 8560081975002093977638) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3277107) (lf 9003056050843736145988) (lf 1597587)) (node (lf 319523) (lf 9371657637358869921808) (lf 319523) (lf 319523)) (node (lf 1126004372998013082) (lf 7600959370658021179432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 7231889363602151653384) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 9297870665461944008728) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575609) (lf 9298077847537477845046) (lf 12953575609) (lf 12953575609)) (node (lf 16040943787) (lf 792710505600253964) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 107214597963804) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449600039) (lf 837764092583575580) (lf 7449600039) (lf 7449600039)) (node (lf 127556839309448) (lf 950367282910494732) (lf 127556839309448) (lf 127556839309448)) (node (lf 134705544077493) (lf 1098979474081218580) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691241495) (lf 1144016570873266234) (lf 3691241495) (lf 3691241495)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112082825364) (lf 116010422763570) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 792726998274670634) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 7084360451406527102992) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362444829) (lf 9297996777246626889772) (lf 4362444829) (lf 4362444829)) (node (lf 15638241445) (lf 101164197216264) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 7527082313574408159256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734412128261) (lf 9371864826031473524794) (lf 46734412128261) (lf 46734412128261)) (node (lf 1957999) (lf 6493920524759159963662) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 113254932701212) (lf 9731956873) (lf 9731956873)) (node (lf 401425) (lf 1144013269854748700) (lf 401425) (lf 401425)) (node (lf 12248998395249496195084) (lf 1098994317085540366) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144050111280365750) (lf 765702101975515172) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 7822239229252087496734) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 127550328823888) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 9003083058147849257002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 7600923328666862616592) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956091) (lf 7084369478396991160372) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911047) (lf 6493893502061884063756) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 878304191582781456) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288703013) (lf 7822320290746845429784) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 9298086860234290741312) (lf 1630279) (lf 1630279)) (node (lf 7449944113) (lf 792711605111881742) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 900825483422728220) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 116010826104868) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 1098979475154960420) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080595979) (lf 684626310076760080) (lf 2080595979) (lf 2080595979)) (node (lf 9076653869361651925158) (lf 7822338308443889827870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 8559919828922833928200) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 9002866888664269963312) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 130854232637520) (lf 1138821)) (node (lf 12819095695) (lf 927820693310242832) (lf 12819095695) (lf 12819095695)) (node (lf 8254906427) (lf 9297978760649094119464) (lf 8254906427) (lf 8254906427)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 918817891967795224) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866551) (lf 9371900851529957670964) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108407095464) (lf 8781397853597086302220) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288653839) (lf 1144001175226662940) (lf 3288653839) (lf 3288653839)) (node (lf 99135164195684672269221896) (lf 950367282642059272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8389566549) (lf 8781388850795878055956) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 1135014320695902262) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 6346436652957855711262) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 1044951123436044330) (lf 1745107) (lf 1745107)) (node (lf 115457101795695841518534718) (lf 101166210482214) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 9003083092232709718120) (lf 1409359877)) (node (lf 1368227) (lf 7822176171160722800656) (lf 1368227) (lf 1368227)) (node (lf 4362559533) (lf 6862999537914772619308) (lf 4362559533) (lf 4362559533)) (node (lf 1990851) (lf 828759097586614280) (lf 1990851) (lf 1990851))) (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 128105521225897) (lf 7084306412609045069848) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953526449) (lf 9371900852629469298742) (lf 12953526449) (lf 12953526449)) (node (lf 16980467885) (lf 801717704855011340) (lf 16980467885) (lf 16980467885))) (node (node (lf 26939175837705) (lf 107214866432028) (lf 26939175837705) (lf 26939175837705)) (node (lf 11142328850567661961230) (lf 927836086473162780) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 13893214411) (lf 1071972719187050508) (lf 13893214411) (lf 13893214411)) (node (lf 1103514964915290292) (lf 1071938082557263892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 900825483422752832) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 974937) (lf 116011631575108) (lf 974937) (lf 974937)) (node (lf 3252619) (lf 855785095679164458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 9371756716550672252944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389042221) (lf 7600923344060025405484) (lf 8389042221) (lf 8389042221)) (node (lf 16443547845) (lf 7231979435594699227144) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 129205167022219) (lf 7084369463003828371480) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111747322053) (lf 9371900854828492554298) (lf 117111747322053) (lf 117111747322053)) (node (lf 1040495) (lf 8560027918612425900046) (lf 1040495) (lf 1040495))) (node (node (lf 97316510998665) (lf 138546786885660) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477609) (lf 918834384642424860) (lf 4362477609) (lf 4362477609)) (node (lf 13758980293) (lf 950356288330924052) (lf 13758980293) (lf 13758980293)) (node (lf 1693418338862825560) (lf 7010555471708161441828) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091763) (lf 7822257243650597011486) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 130856044576848) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 8560090987698906873904) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 7822320286348798918672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 7084387492795500675124) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266164902) (lf 8559928838321111941132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 927848735286345744) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 9371864807339775852568) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 9372081002112122585152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202317522337840) (lf 855785093800116238) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 15944596496403) (lf 864783498371137576) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 1135012667535654940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813011087502) (lf 1071972720797663268) (lf 113813011087502) (lf 113813011087502)) (node (lf 17114816747) (lf 882795692287361060) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550660251) (lf 6641512492847125954576) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 9298086841542593069086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 6493893499862860808200) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 9002893910262034235440) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8560172060188781084734) (lf 1138823)) (node (lf 1302673) (lf 6198817656675055681552) (lf 1302673) (lf 1302673)) (node (lf 138001528610995) (lf 9297996775047603634216) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892581) (lf 828753600028393480) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111941) (lf 3260771) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824393) (lf 1143997876691763224) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019871287689398) (lf 9371783759039157452854) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7181262891) (lf 7231889365801174908940) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 92363473354780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485327) (lf 837761893560287260) (lf 7449485327) (lf 7449485327)) (node (lf 128106595147973) (lf 1098994316682887176) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727329169461) (lf 828759098391920660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 864793393975787578) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412501) (lf 7084306415907579953182) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 116010826203184) (lf 1744981) (lf 1744981)) (node (lf 17114783935) (lf 1044926379995037734) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 6715389541134645952528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 3959857181) (lf 7084369473998944649260) (lf 3959857181) (lf 3959857181)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 6715389545532692463640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 565315) (lf 7600923351756606799930) (lf 565315) (lf 565315)) (node (lf 15369609389) (lf 855760900383555596) (lf 15369609389) (lf 15369609389))) (node (node (lf 10035244958226898321416) (lf 107215269134364) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362477613) (lf 819754091852234780) (lf 4362477613) (lf 4362477613)) (node (lf 13893197963) (lf 950350790370050062) (lf 13893197963) (lf 13893197963)) (node (lf 1040503) (lf 6494001601647080685604) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 918839882200670272) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 7084360459103108497438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 679959) (lf 130856045183086) (lf 679959) (lf 679959)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 9297978747454954586128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11658900736126495391788) (lf 7822320301741961707564) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 7047274535) (lf 9002893888271801679880) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 9297996766251510611992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773452495) (lf 8560036925811680657422) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 139651063988252) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 1144014369366392860) (lf 97318390276241) (lf 97318390276241)) (node (lf 112713499443340) (lf 116008409497620) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523849851) (lf 8781442902787499622436) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393365) (lf 954875284275494988) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 7527136360068471586846) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 1099005866588143720) (lf 5973286937) (lf 5973286937)) (node (lf 3490065) (lf 101166881570864) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133315338245) (lf 3424597) (lf 40133315338245) (lf 40133315338245)) (node (lf 22542605918217) (lf 7822347307946563190800) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 7379562419573154644020) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258185) (lf 666609716033650700) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828891648401546) (lf 1144021517400522768) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234469) (lf 9372080980121890029592) (lf 11611234469) (lf 11611234469)) (node (lf 15503843527) (lf 9371900864724097204300) (lf 15503843527) (lf 15503843527)) (node (lf 1990771) (lf 882783597659455502) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 878307491996762156) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816485367955) (lf 1135017065582231580) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 950363986120392742) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372081034555501134010) (lf 8781695104366632828964) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1946329101) (lf 7822104113566684741648) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719529) (lf 9372080983420424912926) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 8559928836122088685576) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 8781695110963702595632) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 9003083069142965534782) (lf 1204363)) (node (lf 1581209) (lf 6862900443329807499280) (lf 1581209) (lf 1581209)) (node (lf 138001260109995) (lf 7600923341861002149928) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 8781397851398063046664) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 6715326495137909162008) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 1925323) (lf 9002776796880513089548) (lf 1925323) (lf 1925323))) (node (node (lf 927828394254614662) (lf 107213926793244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210703) (lf 1134999473395925020) (lf 4228210703) (lf 4228210703)) (node (lf 127556839325892) (lf 950352989259120652) (lf 127556839325892) (lf 127556839325892)) (node (lf 134706483601589) (lf 801722102901522452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677910035) (lf 927848738104918074) (lf 1677910035) (lf 1677910035)) (node (lf 64324987297813) (lf 9371702681051725103134) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1044951123838697520) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114833089) (lf 9003083055948826001446) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 9297933711458680799248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389091357) (lf 9297978762848117375020) (lf 8389091357) (lf 8389091357)) (node (lf 6778560549) (lf 801715505831755784) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034107016) (lf 9297933715856727310360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 128658162942124) (lf 1044912086343876620) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10035389090457605734408) (lf 109964249595932) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288670225) (lf 918833285130780700) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 950363984509779982) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880247) (lf 8781397866791225835556) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 927848738507571264) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1071972722542493758) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3547567) (lf 1044928579018293290) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 9297996761853464100880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8781695088973470040072) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136398098442) (lf 878285499884830736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 7600923333064909127704) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139654017663182) (lf 8781415869095107444750) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 927843783054671900) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929465358) (lf 950350791846445092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523833459) (lf 9002812838871671652388) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269787) (lf 1144027568137027662) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 9371810767442782191646) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 6493884492663606050824) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 7231979457584931782704) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 711652306021744664) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 9298023803242437673012) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047028777) (lf 7010501415318493364236) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080514063) (lf 878304192119652376) (lf 2080514063) (lf 2080514063)) (node (lf 11879686285) (lf 819741997224149020) (lf 11879686285) (lf 11879686285)) (node (lf 1646665) (lf 14161477727) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 8781695092272004923406) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 1144021519279570988) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213631667) (lf 1135019264605519900) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1071972720931880998) (lf 44535523123217) (lf 44535523123217)) (node (lf 2072827) (lf 9002776811174164250662) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399830) (lf 756683904920027152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084382990303170461848) (lf 7084324435803647606824) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8389369941) (lf 666607517010395144) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 1098979476094484530) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548875) (lf 3309861) (lf 1098982775032021054) (lf 548875)) (node (lf 10671579279) (lf 864770297587531792) (lf 10671579279) (lf 10671579279)) (node (lf 1531963) (lf 7379508369780556333096) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 7010501413119470108680) (lf 778319) (lf 778319))) (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940892388331929608) (lf 837753097467166744) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115691405495) (lf 9298086853637220974644) (lf 106115691405495) (lf 106115691405495)) (node (lf 1049465172316979368) (lf 6494001588452941152268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431691) (lf 954870333587488792) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686607) (lf 927828389891653660) (lf 3288686607) (lf 3288686607)) (node (lf 57729259970569) (lf 950352988990685192) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566579) (lf 828752501322055700) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 1135023662652096540) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 950363986388828202) (lf 5436416017) (lf 5436416017)) (node (lf 14093884496544902398014) (lf 8781442903887011250214) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 1071984262045827152) (lf 7158066364012550996100)) (node (lf 352291) (lf 6346436645261274316816) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 9298059825442386935848) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 765686708812726280) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 9371657641756916432920) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575601) (lf 9371864823832450269238) (lf 12953575601) (lf 12953575601)) (node (lf 16846250155) (lf 8560081960708442816524) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854089) (lf 102258473984028) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449403407) (lf 864785690750451740) (lf 7449403407) (lf 7449403407)) (node (lf 1663051) (lf 116007872626700) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980628) (lf 855765298430066708) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691175943) (lf 1144021520219095098) (lf 3691175943) (lf 3691175943)) (node (lf 134702322573477) (lf 7379472335485979164702) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154714497172) (lf 1044951123972915250) (lf 134154714497172) (lf 134154714497172)) (node (lf 3187075) (lf 8560081977201117233194) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 7527082309176361648144) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389140525) (lf 9371783753541599313964) (lf 8389140525) (lf 8389140525)) (node (lf 2007269) (lf 1044936277747367944) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 9297969744653746339864) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681079912863791333380) (lf 9298086856935755857978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909419) (lf 666610815545278478) (lf 909419) (lf 909419))) (node (node (lf 97316511015049) (lf 113262784528412) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 837769590141796380) (lf 4362477613) (lf 4362477613)) (node (lf 12249052440094493458444) (lf 950349691261059092) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1693418338862825560) (lf 8560054952304818077732) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1261056275853262856) (lf 1135012670153392192) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512780695877238806) (lf 9297978755151535980574) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 127557509644368) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 828760199782613040) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 819747502366670982) (lf 7822284257551779889168) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592311) (lf 7822239241346715402292) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 828740406157099020) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 864780748316999696) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 9298059816646293913624) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 9371873836529263165504) (lf 5302198343) (lf 5302198343)) (node (lf 7449747505) (lf 8560081961807954444302) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013756563) (lf 1144003926154002462) (lf 12013756563) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 918839882200645660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717199) (lf 950363985986175012) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599019) (lf 855774094523088932) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959676955) (lf 5829855753602429288464) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651925142) (lf 9298077834343338311710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 8781280757807751200776) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 882802289357127728) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 134152767570000) (lf 1204357)) (node (lf 105014032031887) (lf 954842291477118992) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959840811) (lf 9371765736944066543656) (lf 3959840811) (lf 3959840811)) (node (lf 942181) (lf 8781388844198808289288) (lf 942181) (lf 942181))) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 927825091356753944) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866527) (lf 9372080995515052818484) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925227) (lf 6494019602851450667020) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 107212987154460) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485351) (lf 774711497837576220) (lf 7449485351) (lf 7449485351)) (node (lf 99135754527523827993837576) (lf 116007604191240) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8389566517) (lf 9002749779680795328532) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1144014369366392867) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187621) (lf 6641584558137745408030) (lf 3557187621) (lf 3557187621)) (node (lf 1728707) (lf 1071972721200316458) (lf 1728707) (lf 1728707)) (node (lf 17114816751) (lf 1044936279760633894) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 9297915697060171284496) (lf 1400995) (lf 1400995)) (node (lf 4362559517) (lf 7084360466799689891884) (lf 4362559517) (lf 4362559517)) (node (lf 1990819) (lf 7010555456314998652936) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289417) (lf 9297915701458217795608) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953526449) (lf 9372080996614564446262) (lf 12953526449) (lf 12953526449)) (node (lf 15772262573) (lf 855785093665898508) (lf 15772262573) (lf 15772262573))) (node (node (lf 44531361882121) (lf 105557411520540) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567661928462) (lf 954857684640038940) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 15772262603) (lf 1098994316951322636) (lf 15772262603) (lf 15772262603)) (node (lf 9298262528114529304756) (lf 1098959680724140052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282175639) (lf 900827140743299136) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025301) (lf 9297933719155262193694) (lf 134702591025301) (lf 134702591025301)) (node (lf 729111) (lf 12348710992) (lf 729111) (lf 729111)) (node (lf 3260675) (lf 101166478917674) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 6863008529720864587792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389042205) (lf 7822284272944942678060) (lf 8389042205) (lf 8389042205)) (node (lf 16443547813) (lf 855758701360300040) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 3359103) (lf 42334217674763) (lf 42334217674763)) (node (lf 837764100167843978) (lf 9297978751853001097240) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907840344261) (lf 9372080998813587701818) (lf 125907840344261) (lf 125907840344261)) (node (lf 909391) (lf 8781388847497343172622) (lf 909391) (lf 909391))) (node (node (lf 11879456909) (lf 138549404860444) (lf 11879456909) (lf 11879456909)) (node (lf 3288670225) (lf 927841584031383580) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 950357387842568212) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716105719896) (lf 7231916400593078714404) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10268893321) (lf 954873085252239432) (lf 10268893321) (lf 10268893321)) (node (lf 101717107957927) (lf 9297996769550045495326) (lf 101717107957927) (lf 101717107957927)) (node (lf 729173) (lf 134154579509328) (lf 729173) (lf 729173)) (node (lf 3408145) (lf 8781451916583824146480) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 9298059812248247402512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523358271) (lf 7822257255745224917044) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 8781289767206029213708) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 954870333050617872) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 9298086838244058185752) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893181639) (lf 7822338331533634011208) (lf 13893181639) (lf 13893181639)) (node (lf 202317522141232) (lf 101164599869454) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 15944596496389) (lf 864785690750451747) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816619602099) (lf 1144019866924613660) (lf 102816619602099) (lf 102816619602099)) (node (lf 130855776895118) (lf 950352991003951142) (lf 130855776895118) (lf 130855776895118)) (node (lf 17114816699) (lf 8560172045895129923620) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627475) (lf 6715299469142098378768) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719541) (lf 9371873817837565493278) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 828740405888663560) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1044931877553176624) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1044939574134571070) (lf 1204359)) (node (lf 1581215) (lf 6346391609265000529936) (lf 1581215) (lf 1581215)) (node (lf 105015911211163) (lf 9371783751342576058408) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925349) (lf 7010510420318724866056) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 6198817661073102192664) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751548574) (lf 7379562420672666271798) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13355992209000575352874) (lf 765688907835981836) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 927820697673220230) (lf 94560953065500) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210727) (lf 864783491727163420) (lf 4228210727) (lf 4228210727)) (node (lf 110514274869385) (lf 950340894631034892) (lf 110514274869385) (lf 110514274869385)) (node (lf 112434676543674628493180980) (lf 792714903646765076) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087049461892) (lf 864793387533336634) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557072917) (lf 7379454321087469649950) (lf 3557072917) (lf 3557072917)) (node (lf 64327672045637) (lf 950363986791481392) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114718399) (lf 1071947978161913894) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2483200005) (lf 3309885) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 6862963493724590800912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389091381) (lf 7379517379178834346028) (lf 8389091381) (lf 8389091381)) (node (lf 7047258149) (lf 8781442887394336833544) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 8560081976655523119240) (lf 6862963498122637312024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 581699) (lf 7822284280641524072506) (lf 581699) (lf 581699)) (node (lf 16980222125) (lf 8560145011103226118156) (lf 16980222125) (lf 16980222125))) (node (node (lf 10035389073414974177288) (lf 109955994902556) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 837768490630152220) (lf 3288702993) (lf 3288702993)) (node (lf 15772246155) (lf 950352989393338382) (lf 15772246155) (lf 15772246155)) (node (lf 974903) (lf 828753601907441700) (lf 974903) (lf 974903))) (node (node (lf 12282224791) (lf 918841539252813888) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319124) (lf 7379508364282998194206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 974919) (lf 134154580066420) (lf 974919) (lf 974919)) (node (lf 3326211) (lf 9002866885365735079978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 9371765723749927010320) (lf 1368103) (lf 1368103)) (node (lf 11658900736126495326236) (lf 9371846803936382615596) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 7449927719) (lf 1044909887320621064) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053944578863022218) (lf 9371783742546483036184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125908377247941) (lf 9298059838636526469184) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144045712696983758) (lf 6494019603950962294798) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 774708756708950046) (lf 3422724115) (lf 3422724115)) (node (lf 864788446778294416) (lf 864793387331960860) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1695823) (lf 1044951121959649300) (lf 1695823) (lf 1695823)) (node (lf 8389615731) (lf 9002803831672416895012) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094446217) (lf 1135019269370642508) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 7600923336363444011038) (lf 105015777091735) (lf 105015777091735)) (node (lf 729113) (lf 5239505895649074839560) (lf 729113) (lf 729113)) (node (lf 3522833) (lf 1044936280431722544) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112241189) (lf 9298113855443775946768) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705591) (lf 7527136372163099492404) (lf 69823216705591) (lf 69823216705591)) (node (lf 860233) (lf 6272631652368769122316) (lf 860233) (lf 860233))) (node (node (lf 918828891447050372) (lf 89620398440472) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234445) (lf 756691601501437980) (lf 11611234445) (lf 11611234445)) (node (lf 13893165191) (lf 9372081008709192351820) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 1044913185855504398) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213615283) (lf 1144024264971190300) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 950367284655325222) (lf 5436465229) (lf 5436465229)) (node (lf 2072701) (lf 9003056033251550101540) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 9297843639466133225488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107875993) (lf 6641602578033813061672) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056347) (lf 8781289765007005958152) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 9003056039848619868208) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 1044942872669454404) (lf 1335435)) (node (lf 1581201) (lf 7084261372214724771856) (lf 1581201) (lf 1581201)) (node (lf 855786745484361882) (lf 7822284270745919422504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 6862900447727854010392) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592305) (lf 9298023804341949300790) (lf 4362592305) (lf 4362592305)) (node (lf 1925291) (lf 828759097855049740) (lf 1925291) (lf 1925291))) (node (node (lf 1187857) (lf 98959536447516) (lf 1187857) (lf 1187857)) (node (lf 7449600043) (lf 1144006672784883740) (lf 7449600043) (lf 7449600043)) (node (lf 110514207752328) (lf 950356287794053132) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104664461525) (lf 9002812830075578630164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080579607) (lf 954870335869190202) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740197) (lf 6641602572536254922782) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1071972721602969648) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089153) (lf 828759099868315690) (lf 2089153) (lf 2089153)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 9371720687753653223440) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362510381) (lf 9371765739143089799212) (lf 4362510381) (lf 4362510381)) (node (lf 1908965) (lf 8560090965708674318344) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 9371720692151699734552) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9298059835337991585850) (lf 1613893) (lf 1613893)) (node (lf 138554170245292) (lf 1071933684510752780) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 79724190736521) (lf 112155286593564) (lf 79724190736521) (lf 79724190736521)) (node (lf 401449) (lf 927840484519739420) (lf 401449) (lf 401449)) (node (lf 44535388872717) (lf 950367283044712462) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 6494019616045590200356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261021641035644936) (lf 954868679756480547) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 1098994320306765886) (lf 1728711) (lf 1728711)) (node (lf 3211529) (lf 1071950177185169450) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 9371783738148436525072) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244535) (lf 9371900847131911159852) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257863) (lf 9003056017858387312648) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136196747268) (lf 89619861569552) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251173) (lf 7822284261949826400280) (lf 3020251173) (lf 3020251173)) (node (lf 8412634141899923931268) (lf 9298077853035035983936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654017630414) (lf 828759097989267470) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10403094675) (lf 927848736225869854) (lf 10403094675) (lf 10403094675)) (node (lf 105564995911824) (lf 954865381221548060) (lf 105564995911824) (lf 105564995911824)) (node (lf 100949364644900102929432590) (lf 950352990869733412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523833451) (lf 101166076264484) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612379) (lf 1135023667417153620) (lf 2080612379) (lf 2080612379)) (node (lf 105015642841255) (lf 7822320294045380313118) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 828739306377019400) (lf 680011) (lf 680011)) (node (lf 3293461) (lf 855780691592855600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 756688302966538264) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309023) (lf 9371810779537410097204) (lf 4228309023) (lf 4228309023)) (node (lf 128108608430249) (lf 7231862344203410636812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 864780748853870616) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611185293) (lf 837756396002066460) (lf 11611185293) (lf 11611185293)) (node (lf 40136939708425) (lf 950337595827666952) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880243) (lf 9003056021156922195982) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 837768497676632116) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 133602945163411) (lf 1144026463994478620) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465169) (lf 1098994318696153126) (lf 5436465169) (lf 5436465169)) (node (lf 16980599029) (lf 828759099599880230) (lf 16980599029) (lf 16980599029))) (node (node (lf 10551960982613777399822) (lf 774698303697944592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864792845495992488) (lf 7822194198753371848744) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1044932977064804402) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p43085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38cc68787a7077a41e4880830d061e014c20c8417091637cc72c80bd023a159c2fc47a780520a3470c881f0f4e44341ec90c51c6608ac186830f1be6396405e86a505a60bcc11f8de3222e43dc6fe511790621f640ab81f5006244560bc8453037a1274200510d85b24314719822b05d20b6c6f18e27016e434287fc5950b32394c87cc4b90aa6138a456c4b50c72166426543f58a9a17e2014c64b21fe396c722822b00521bdc71e839f07e900a6886804b1bfa43fc72d804f1ca616640238de303ea00a40068e4507b222b4124839f1c7a08a40ab817d0fb21e9c40f836d081e43e471348ad84560fd61fa824e8fd7230440f47bd8f7a1faa3dac71702fa1ed44565105a20a207a889c1d5080944460ea83fca21f019c2e5510d87ea430a885c4b909c50fd617a83f4a21301ac2e551078cb61a1a882c8c11061440e032826aa2034314719822b061e0c3472c8df3017a1b7a87fc3f505ea193c115824f075a391287cc22b080e0b3a1face27218a38cc848830707ea01946f943f59c4e4314719822b21220c2413586671cb10f66115838d07ea101c1ec90ff0c96094c00790f91cb6431c17a8e3d081e389a87cc38d07b243e287fc3d9071a43f6115864b049d42e62b485ca87b30f641fa8407071a4314719822b21fa05846fe839b1cb6391437e828d21720e1287ec3f5080e0e348628e3304560e0c722828d217143b6460880a87eb0e341fa90c50456192c127825305ea003c0258dfd07360e4472d8e3d0dfa43b41c350fb8456013c3288252a1f34314719822b07260e6c7228e3d1bfa012c129861920620f3c85cc3cd2172393a86fc65b0d09225e30987b9112d0fd61fa83d99c7a0e3486f8e4f1c8a0e441c98dfd1cb60f6487bc4a521ed0f6686f8e4f071a43147198d0f072239146fe828d054e0fdc1eb83d900963864187830d1cb237cc0cc85a10b961494870c4bb00ce15a433284faa1bf43148708e3287eb0fd486f8e44a1ef075420050f58f2e1b62879c6b921e31a6c34e85f8a1df1a6436c50ed9c4e38cc848830507be393a1fac3f51bfa0584025838d045643bc8768382a1df431471984111c9e43868708e44a1db39141fb818ea1d718c401382650c62009c3a190e983720faa870c28d21730c2c70c43f5871a431471990e11c4e42e41798de303ea0e6c7228e5b051a38641fa90e7882243961858e4e87eb1bf48628e3304560e141e683f51c9e127c5ab50b9a1720e341158255001a003c87283890c4e0b52872c22b071a095487380471bc639148628e330822393c0fa839b093e396c87283f5164d439e0238de3218a0ba471950e58456193c37e8255001e0e1a871c6fd0e51438672282bf21bf43141469090a1bb0c1472750c585f6431472250cf851608ac86e82510c2a185c86750dd80160034135861f05a5436e3308684a1b3389c868c69f05a520964128e4ea16f055c1b34825862e42dc71347b18f62209285bc325064642da449d0d11125435e25c804f0ca2137a86ac4b9009e194427047df88221b7a3dac7b50fbd20564608814a1a71a7c35e50d182920d72867c26b002a0b4a866c4f30a451f2e44687caa19700c40fa84b9015e089c2078157058a20543d387c50fb2037c0be853b0b2a138a864c7c7109722c442550c78dfa0e22862c29f045642fc72990c5001a00a4023804b1bc637f4325824f071a0e7c1d68e3d1cb608a40ab86f70b3207d40be87d90f4e207c1b68407081e0b3c71350c5853e430e11590c18c96094285fc22b009e194412850bd9162200a85dc6a901860b5285cc64f0736396a449c3191be51eb63d688930c2542de6f98e59216b02f4361c6a505a51afe35f86170d8542ce3e690b191a21fd2857c65b0d0542b63218682823716f43fc88b910fd046608c8015023542ae1d183cd080142a670583971bf93c2e1cc839b1e15395625a803b0996131c72a85030b3237f272ace5b0a063952711d0a91c22387c1858e22a15342a470b83051c2542a618b83031c5d429e06185f8a14b1bf43208726a147428c8528e23060e37c2852c311060a37aa851ce2f1bda0c7470f50a1817e17e284fc0bd0d3e0b5a370c6990dc1427639a874f2137128484cc8b7117220fa84bc58d0b4e169438284bf0ea2144c84ac8bb2127229442d50919c3238cc1818e268d1b1a3430a868aa11f16342e5508d84f609cc706508b844a088c1138f328a2b14542e550898d4a1b6a843c6a705a5421683a86d6a107109c840c7730ee218c283fd047042241f60f58026a0f713c4279826ea0f3195412e50778972168432684e2a0eb1a8c35085f8a0e714cc2fc86a10ae541c64648872a0df07ac062506d8bfe1674835c1f710eb21d4834c8b90fe1419e294854290df08ac11682b88f771eec4375065843a2c02831c79720ad4186277905520ae148c299905f8cb61b6282ec3fb0316076a82dc4ef20b314b42b6505789de15c282ac4ef0ad91b7e35282d68dbb1b7c30f86dca0a7071c828c7f511a21f82827c7410931413630581e70ec207fc825c78720931ff444788d888431aa42fc441f884217dc20f5047836207a410850458c821a0a821c6ab0d6218c2820c3510b0a40fe06a8138a07b182c0ef9036a0771ab4359863086cb0d941e250398bae1d2a81bc469206b06940fe5033816a02e42fc503182c20e1a817c2230471) (q (ReplayFast.packedGroup 6 0x22c4401817b1cae1f6c1c683a309c51f6e3ef82ad02aa08c489083868d1707d46fe83a122210e0e1188d0f07061a7c85382d28caf43b440043839c4e001c3ef842509460e0c4498e1889c7396c31d823c8707128c149835882f700a47058637044608f411c881f02f5055600e838302a90e160bf80f687070b6411880291c160b7c86c417f8aa217e20aac0291c1605846fe8037000e0e041ba816702aa0094007801d080e1f7c1118d0f215205fc1c18e5b0c8e1ca43bb876908b220cc45888030fb608f40be863d0b2a43721c1c0291c1600dc111863b047a200c40288b1113620cc3ee911485df13c4291417f83ea195c6f1417b84ee386202cc3171c320a4c13340078fbe12bc0148e0b000e08c402c83850dfa396c1c181611bfa0e740bf82230c7600dc11e880511361f740aa868b080207d40de8de309c605ea02cc3cf1c320f3472780070462016472d9079218d01661e68e4f07a60f440bf80070fbe00a47058399218a016472b82ef166e118459c42ef855a00a4705839918de31b4617840b1c4e0bbc6f181f5222637f2637c2ad0052382c1cc87051a1e10bc34684050a2a075472985a91bfa166463740598052382c1e78e19079a393c1de817f000e1f7c1188277222e01641c49079803a41e2862c4af0fbd41e618b83251c4e1b7c72c480b8a9e17e202cc6270052382c11188011182202c8628e5704ee41e402c83171be6440471350c58c421864156868491570c5c713468b82fe001c11880291c16088c1c283830dfa05540b08e5b1bfa18ec01b839d047a201444d87dd02f206f4200417f8052382c118817f0fbd001e3ef82310052382c003817f85d60b7c4558de2800f1f7c118817f000e1a2c1c583cd079e393c70c83171157389c17780b7059d1a2e00e800f0caf053c17e80f089c716647298649001e43fa003c17f0052382c11183a31cb618ec1c683a11bfa00dc11e8807111a213c402889b0fba200c45887c70462343c6f181f5000e1a2c70c865704ee395c455838b001e00940aa816502fa16542cc8e5309c6190c27085150deb197431844e38c2e1bd429d84e2915700a470583a31cb618ec1d08dfd006e343c1e883d30d1a13f428a911e8d1708c41e7838b002e099a32bcde3000e0e846fe81f502fe00a470582230746396c31d838d006e08f440188b10f8e2004460880b0fbe08c445590c5221a194c32a86571cae396484482d70a6a02f42b684ef0d15443611880291c16088c16b801d017a0e2c6f983bd00b20972862cde31c4e02bc06d811f1c4e0c5c72784a306bd22ae34f8e2706361a6472c46f581be02bc34f8e26800f0e846fe81f502fe00a470582230746396c31d838d006e08f4402889b0fba200c45887c71002230444887df04620ab414983f11cae38641c58655001e00940aa817d0b2a166472986f50c2e1a3c271853b01be001c38486128deb1664729859503ea00a470582230c7600dc11e880311621f1c86280df0a761924271417f8052382c11183a31cb618ec1c683a11bfa00dc11e880311621f1c3ef86190c4e05fc3bb86b90d7614ec17882fd224905fe11887df071a0e846fe83a31cb6186431386f502fe0a4c70c80291c16088c31d8037047a200c45883f906e6201444d88ab10661f1c38b910d1bc607d422c90c501be14ec35e82f11c4e102c727849506361e5c72c50c5815202bc862510d8b3244320bfc7df071a0e846fe83a31cb60dcc0148e0b044618ec01b823d100622c4402889b115644842578403037a0de438086f50c5a189c30c87dd0f8e08c4687817f0e2e16542cc8e53225a44a46f1512d809213842919033225713cc013512983ea05e4002912781b6047c1af417f8052382c01b87770e1a05fc35d81f505fa378a892cde31c4e07d4891c0af01bd448631086190d09447e7299091896a166426447df9c661f7c84883cf0462447c13786671cb20c2471384110626393a88fc0651be60c1c71384110622393a848c7df079e4244719511d8462187c313826f002e0e2a88cc2312231446e0fa90f6a12308c48489119802a0074137862107154246118909104de005c032838b1be6189c18390c4a123187c33382d71cb20c2471347df9c6608c470c830d21220c3c1858df31cb2393c05e87dea22f088c31d8399046d4436729804921fd440605e82d6a1ef02ac09180daa1bb394c1fa84e2a18b0b5c713507780d609b2457c04d20ed207e1c6822d0052382c854838f073238f472d83cf0dfa40c23dcc7b9115d00a60148e27218a38cc40f90dca1cf1a6435d481f903e00a471390c51c660c2472c86670d3243d2872c1f103de009a410c06504dd207e01490c521211e9631386d887b31e940044029805239121dfc1ef0845014e32d90f4805308ac029840707b21a9416b8029051a386405e83be8f531ea400447ab8dfa396a029c3d900a638f4014828d1c321eac1df480d8c961aea3d5c029051a38648628e33045602f487386de80a700a41468e1907b2014c1df43d9a18a38cc014828d1c320c3c72c43bfa18a38cc1868df280a700a41468e1900a60efc72783bd07b11e9e458883287b312943cb820d0935014e0298029051a386411283d904560da485b86f71bfa396c02583b10c9e0bd412a405380520a3470c90c51c6643940148271051a38641538e5710421eac4068225218a) (ReplayFast.packedGroup 6 0x1e6c600844917f925ae3b7848d03da42d48e347fd8e6a1ff410e8217161e2aa45c6819f03be25ac5fd8bf98ec22fde23e904a92d71ff45878217171a077c10e8aa9033e1cd45fc906918021d548b78bf706de25ac825c609209545be0b8870f07c941a63d087fc87cb175c1f247e58c0603543f2906903ed1ff65fe87fd17f610bc58747fd961e2ff48e78bf70ffa463a5ffc5d70c0a162c0b9870d0b3e289e8d0874a8ffb2fe41b787350c121da45ff842303da2e342388a2717f20dbc3b4842303da2e340ee87fc97ff1cd43048bf908ba122c5c681df0ffa289e55485d717fd1ff639a86090436289c07e81ff0ffa223c46c916e97ff067c8da88d117fe1f840e151cf88822ff28e6c8d1119e470a8d6c58b02e646b28e5d1c9076e1c743928630a39306340c28026a38f06dc8e2c1ed042125ae22e841f17f225ac2428b8d036e07b42118211017a421a8e1c47b0f0d470633b8510a37f171c2e283e6a37b03540fb51bb919e219c36580ff0f0a17942ae51b98a5a17e28dbc74b0736070a8dac7f5119e07f42f48786a36717f446643e5838643743a543e387c617241f248cd8eaa162c2e7870d119946c62ff8173033e44b28bad1750e8d412e82581fca35f162c8d6c70d0b3d2ffe0b5817302e22ffc5fb91ab8b1a1c8c2d351a983fa469e88a84a0a34b46941b78041076546961b783b707661c8412851a386a204ea89fc48d227d23362cf887990f2223c466877aa34341c445a519f8b1613042cd519d91a220aa8cdc8b50e9546668a088b290fb234443e85bca32f1cec39f8630a32b17a489d51938e0a1d2a422c8471089462e1a084a0a2c3235c436c8a510d92fe65fc8b0f22c2085c5c681df231546460b9870d2259461e03d81c6a2c32fe45fe8b0f0e6e45845c681a5207a11a43fa87f911a222e441d88b30fc220b41e28363094211045fb91910436461a8c8cbf90e6e2aa420185d7038640e40b58705076d45865fc8bfd161e084c2019161231f1124600516184262aa42eb8215144e2ff439b879b18060d84304846b06a2128484e8fd510761b8c4689160a31b05cc0e1518b8f4230048b2879f18054596305848322c9462623f903486cb1cdc1b2518786a2289a85ad0b5084946160c585a6a307174c33b874ea30318242429138a2ff0dbc1db517d86de0fa28bdc5910bf145e63308686a2ef40cc01351758b6e14428b9c755227545c6322824ea2cb1d548b29034a2df1b343c5516d8d9a1bc23ffc8470ffd45ae3fc83c522d322e4416516791721f928b2d0492275458e1c988d110560f12889d113119d4586467878aa2bf1db43b58630a2bb16443b58702a2b71dbc2478798a2b316342d35157899a168a8aac52d0aa9454e31f86baa2a316342d14e5b8d32396a8a7d11f0fc5453682881c2814f13cc2e540a5814a002c053514b8c1603f41005149868612828a3c36f083d45161b78422a25b17442c5912ca287162c2e8819f02ea070c3f087e311a223243fa887303fa17742cf512fa25e21ca8a0c8d1119d44fe1b783e6a27b04840fb513b8c121ce42418786a2731b343c4513789de148a89ac8c9118d44ce289913190e6232442b512f9192234a896c59f038644a643988c90fc5449e43988c90fed449644787fca23f23243f7511780de04ea88ac7f52227234441d5111835e1d041f3453783e214dc2fc4239807608e2886c4cd0b4944062eb81c6a1ff14d482a50f58cd619a42e550ed8d4a1b6283bc22d0cd641da1c1c22d07fe0f742e5866b0705437645e90d9911e1fa2863c7eb1001431632685a10e6142a631f8684a0f319043424e5b8c7e1af272ac14301e1208633088209ca705fc1804007800e39126fec6670db103e606085f881eb03d400680f89007114c3d3c7a7100531be34f82d0915718fc449c661052e1a12271c23109c5213e3268728906b198414b9102904b02fc2b287df82261eae03185ca8d17226c41a44e382c20ea486344a389520d7a20dc3df223910561068492870701ac135431d817a0b4a18bc1f508b1001e00383cf1c320f3472787df062e0bc445543178462001c1e78e19079a20920bdc68d0cbe147a054c04500b307540c74007800e1f7c11880a902f6106c2098e2700b2393a0aac23107461bf41c34059863a0c5c02c8df300ca3862054c155000e101c3ef82310052382c111869b0ede1c0420e8769082a0e1c7138e4f071a0e841d182df1bfa396c01b863b047a200c40388b1111a1f1c419884f063e39641c182fd1bc602a40fa8453062e016424e868b0db2098c70c43838052382c72d863b0d761afc324863f0a76394c72a8e5682f705543ef82310052382c687817b0a760fd40bf8e531bc618f401d80a909c6128c27180291c1600ec31e84b502aa088c3d58383047a165440384cb103f223442744e380520bac70544a38052382c11180df0f8e22c440187ab047902a605480af1c4e0bc4868438383ea37f41d081d5032505ee0aa8007080e1f7c0148e0b04460e0c16c82f105fa10947138de3094600cc05784e3058a1a3c3488e59103e395c0bd880311621f1c419868b05260d5470c83191be6224c3d5845903ea37f410681d504411eae11880291c160e341cc87ab070d224e3bb86b90c2a43d2345c0291c1600cc3ef868b224d207e3ef82ad0fb718fc86f44e38052382c0198223102e))) (q (ReplayFast.packedGroup 6 0x13340e9924b8a4a147c320865f0d092e863fe834f0cf22e84624523b84262e940ef87fd0cf20d5c628923b0b9e113c6178b0f186a47cc45988d10fea2ea2924cb0f1869491e0ef8ba8a48b1cdc3a54b8d833e2e32920c58d0bae19f4920874f0b7222ec45e88a5111e216c3f4850f037e12fc0b585a4a487121482552418bae01fc33e923f838e48f686e874ea4770d5c3d152398e6a1d542e7870d0e8e48de45a922f9192231c3bd521d8c16067c0fe5171845645c24abc67924310d5e3cd921d06ae1ff49178956a46b444c2504957885e255a919c16b22b1255e6238ab7069a19e44ab522fa43a10bc91752318b5e4862917d21d06ae1ff4623834d0cf248bc2208c2ca45f480c62185cf213a11c41098ba28ecf1d9c3b28630a45b09647bf522b91722162914c5d5038d1fce42387f2a44f48340e3522588ce1282467c74f116622c64688609119e1e1a411c8b11045488e3b0847b2273182489c52218ec2182423b87390f0d487e2c985caa0fb07a483e521d86ae31043fe921d1572175c33c91ed239b18243b087350e9e4734459521d86ae31040f087fd04262e9430586790f36314c3b0847d0e6a1e1c46788d11166412c2d7874ea43716dc3a751f38e6e1d3a8e1c0c70a8d25663b0860923851fbe07580268b3b162c2ce435792b20d5c3f781df0ffa1e6c8f98abf0bae19e41a6846d243147ce238834d235216bc8f9521182e217fc8ddc713225946d60b9912c92b30d5c3f781df0ffa1e6c8da834d04360d8451f91bb242216bc8d4845d08d2256461f51a98c1646a2908c7fd069a19e40ef921908ba11a461f91bb12b31ff433c834d12f6110461983f306de36548df89590e42484290cc60b094220ec41f88d111721fd445b81fd241b16ec3a751bb8ffa19e434691bb18ad46d61ab87ef0c161ff4238834d241a16bc2d691b511a242d2906d20d0ff9485e44e86f0a41b11c41a691f2905b1fe445c882d180146ee03e8fd703b238d28c4c13b10b222e43e847ef86ae1ff43f78ab90cf2175c8c487e9111e22f43cd874f0e6a314a8d2c4e70a21425e43387cc8fdf47b41ab87ef0ba6312410d8a390b9e313c2d685af03be1ff41b0834f212e086c51c9157189603d4860c0d50b0a3a9284bc7fd043628e41a783610b1a19e430587050e3e1d2445988d10fea40d40fd8c3501fe48442778c4c8fdf47b43fe83570cf225c40ef8735241a30d40d787ef185e0fcc1b789590e0a1c8c3a38c4f116a162c2ff88c910e6167c0b591a503b525661da83b7009643023f7c7350ffa0d5c33c81df23761d3c45a88c90fde21cc4ac8c4f212e16342d3816b22ae086c6258a39237b180c8de52158de6484e45b920f917222828ddc7fd06ae077c9068c350e6a19e430587050e9a22cc45a88d1119221cc4ac8c4f0b1a1c7c907821b14720d841a7921109de31342bf91baa42306bc2e587430d0a3f5c0ec8522a41f1ff4624868d043628e41b08587069e3fba84bc7fd18921a3410d8a3906c2161c1a7807d1fae075484b49598bfe2562906c7350cf240d4905c7f511a222cc3a752098982142a903d05b189948168b483c88f67002444687b2961f123458752038e462aa2900c41f23ff07c4361c22f0d8547f631f8630a3f7067c0e151f9833e05c40e151f583e247be29885f8a3ab01e40e350358c16120c81a518d8b1605ac2cf5189833e46325d5c7330e6e172c0d78c349753182c8c449598b1605dc389859e87ff424c3f3435786ae2e943fe879b17620d3433c83ff1532255e2eb846f21390ffe1ab87fd174a0d343cd8bb112b2255c10d8a1706c20ffc0d791d508822e7c1f98d951faa15fc2c28bab175213bc8f2c5cb0e7a1d0c82151d58ffa19e45d38ba18d1a161c7f743ff8ffa19e45d2834d0e6a2e8423584a1213a20fc2e985cf11722e9c5d688b70e921c14554915707fe2ea42c28fd49c3b1d3c36591d511751f5e42387d69c1f459c3e84c039cba383c13b8e1c90cf2344433482b8cb61b5a1abc21303da20ac3b491e50ffa085460191f7080a0cec1ab91f51b2a3f442fc879b1faa11bc8f751f78ed245128fac33b13d6175c3cd8a3f08de47ce33c909ca3df15fc2c28c5b0a5a3162601c4030ffa0cec1ab8fd10f3611bc601482b8ffa4794109876908ba123c2458403042a083419d83571dbe0cec6ca84a11faa20ec468882b23de04940948e9f1c5a40cc8f8c03d01e147be4f58a35147e478e39a81a323d14346304873523c5072611790d0837f07242d781bea3cb1ff48f291ed8f36314a8f5c215147147a62408c00a3cb47941098ab90bae07b43b4842323ce22f444787e9231a068c61a821506de28e4617807902e207228f3c735231d47961098ab90bae1174247848b18a630d439a81a304b20f2441588d10fc246328f1c6cd0de21e2c8f0d1411139477e8ce883aa3bb16bc2d683c8a3b7162c2e781770e2617fc2cf51578b1a455a8ecc0d50af204e28ebc58d2219475637888a3914a228a8e9cf791da20c847c34b0f86de2c3a8e8c2751c59473e26985a2a31f19e43a7518d838605ac0b88173185e46ac627496b8e8225ac8ad51859c5e3e0413a8f4ca16b20ec25050698ba24632601c467187d300612c83c897fb0cec2504bfb91ae2076452881c971b1d6c39a8bf6961f0fcc8884aa98b1a46123fec7fd18061e7c58787fd1806) (q (ReplayFast.packedGroup 6 0x31443cd8c530e6a498c627915724da4a6e38283e4a4c708545d29263164d216e8358c4f22ae1334382924310b541ae302817320d646b294cc5b30af6312410a8ba5164e077c55c819f0d9e04140fd87f7224a41c446c92990f36314c39a84850f154a6662888a5235a313a94bc0fb021a2e9494ac19f03be07ea949d0b103f54a4643288768b4717ec26085a30b394a3e2ac86eb0f771eec453528d89ce47020d8c1b1004d4a2e39a92898eaa1e1a27fd0710f8613fc2ce5287891a1e8a942c37102d14a0e32684dea50346842cd527f8d8a49f6296856a8e631b3c2af472b8e621864395519b8ba21c342fe859f225a41c42dd919aa4f71d8423a904aa4f3179c2ad52778c6e40ba93ac1b102d149ce898850ca4e3199c137526fa0ea1b6a936c16b02e245643918c2e971b180c0b9906909822e32935c00700520ed22d9c5b3164e2ae410a8ba503be1e6c629873523da49a690e9267a24a2364932c6cd0f15498e55c819f24aa41a2907c7f70ff241c43e1859d09ca483a92ac1df0fc242c40fe91ed890a47b2906d16710fe175c9069068a48719bc33b85251891486e2eb8173235a47a689481c08b672ae48f485d7042a2e940cf81c721b222f43f3909311a216cc04c8c490cee486c28850e984be43a2846d08d0e8d47a603785b2a2871cd43aa92428b672ae410a8ba5033e2c9c0ef8c510c0a175c2d9816b03861f843f187e72162447c45181fb03fa07dc07d80c702a60ccc865c3290ddd16ce55c8215174a067c59381df18a2432c62785d70b4a456425f87052286312433b8751116622ec8589093114607ec28580fb09ca139c62685b30ae1450e6288b271572432c62791d70d7d432e30281730e1a44b40cf8215174942de027865104a942362db850aa0db14a42ac506586de0f8a826c04d09bd31be36684810f152e36894859c8f7f1d548c047a98f521efa468c1c5164d2326277851c918700fc02185a4918306e445cc0610b9522de0d98026914b13348ab85550c8e14bc35d489b8722432a44cc60724a922562c5906c9123079c5c6488f8e7247a2446c60b2285222e23e904c847318f411c4889845e31ba443c2792119221611490b6908f084c83241ff8c1607fa1b5c22906d50da6114836886db08a41b6436784520d9a162c2270589131e25a84c6899312d426444cb896a132a11bc223046d08f6111823c8ab7181c2ad459f8b16167a2cdc58b0b351e1e30487868407182c10141fb8c1607ea100c60b04011e2630487888f0b18243c2478d8c121e322b0c6070ac1157e303855e8ab3181c2ac455d8c0e157211dc223047508d611182349027211c40947b7911e1eda3eac88f0fa92176447885c8f53230c3d44865914a21923e9c8a50fa5204645288108f8722e43e1487f917222da429c8c910a502c646480b090c32324430469791a21a5a428c8d110fd206e468881a907320e442847c1911a1f023eec89b0fb9220e460888289db230427643d991820f6234bc8990d2d184e44a86129107224430945eb911617aa440c8890bd521fe44285ea90a7221c2f545bd910216f23e1c87f0b791ede44185bc89db214c27640b18f8602c2004c7b700111ebe3d7800897ef1cd432ac76103ce2fda12ec655044b089412e5261834a07f630581fca4bf00741c4478b8c121e2a81cc737207140de3059036915b00e44564821845a208218ec22f0639440e1169102a13f08bc84f507b845a41ea92ec6672111421e11790868dbf08bc36f425584560952129c22b04a5136e25c84da89c312e427047038b221c0a0b4c59302d1093e115824e84a308ac128424d84560932136c22d04d909be116826e859f08bc167426b845a09aa134c22d04d1099e11682668b4b16342d245a98b1a16a229cc4bd0a71137625c84dc89bf12e426f44fb897613ea16bc22f05ad0b4611782d085ab08bc16a42d3845e0b4a705c0291c1538f60038e3c871308c41c4438b84620e2a1c3c231070d40c61189030a38f122c8e3515d8e76457241ac22d106942ee11790baa19f0bb4867525b8086027292cc33f2459495e27885caa4ab07ec2f3855aa4a746643a55251807a0272927c6410e4e1884342524d83460f228e7c58d0e3e473a8ddc1752375143e33e850ea48313bc2e5520f897e147a8f5c48b036e0f9a886c5991b41231e337851c90b30d3c378485790ae1f8c0e085b9033e14445d2858723d51fd60ef91648fd3483c42c45b38d8a1baa2d1d1310a1507165d08ab90bae1ff41ab8c510cf207142d18c4f0b1a169c5d28215147201e435f910d22ae05ac38281bf21ba1d422d3c5a3189e16342eb86050c16077c0cf885b0e0a169c8ab816b1896070c3f087e911a2223c3fa8885117a07ec3a780fb0ef216cc2f585270a524154626485b8b46313c2c685d70c0a1d4445a88bd1192223c43088c70fd2070c0b5910d0b4a312c25f877b0bca07d42a445a38bae1c348d691a10ea107163fe867906ae31445d08ab9189201fc0e28c4f0a1f163403f85d7248216ec2db81c70fce1fa4452888f10b622f42878751097e1c142d14873914a16dc42d8510838b175c0b991ad249a21cc2dd88c90fc60712926c5d70e1a46b43a6d1a10e9946b62eb86052359489e2eb807f0cfa489a5d0c35718a22e8491dc43d18812e861ab821b14720d8491d8c4f0b1a2e8435f910d22ae) (ReplayFast.packedGroup 6 0x1d1c25f9242a69f140459381c507f64d362278c2ea6971ffc45f53498df61ca29a3c50b265b139499653458ede1e629a1c5c50a454d062789042a67f13bc2b5533d8cf21d4299dc5e50a8d4ce643f922b21194bc69788540a66f193427053358216009a999c64909c14cc6032826ea65f19f48f9532d8b72139c0fd8c4d01f64162995c5010e6a1cdc9248c52a6530df438153278b8e076a944c73925114a5e915887f252d4c9607e873189ce1cc2991c651221542961d990a507754c862dc855aa63f147c0a984d101ca009a98ec47503ce498298dc6cb0abe15742dc93198bce07ea98bc6990d794c5602f82b4a62712fc3829150a6234c343f1530fa23e07da986c0d525bd4c2e1a286eea5cf067c0ef92e6a613068c8345307897e150a982c86d11ae1e2a981c65b0db544ce26085fb22661672980ca270b3d4bfe02484dea5fb18240d187390f6e23643c252fb8ab245843c252f991860af244cc19f01fe07048b38898a5ef139c07f92f5113147a68f4859ea5eb48ac28852f38a8e4bc62f2877aa5df06dc3a0849107cd4aa60b585a48a1b175438285a9097e4aa428652ed84c21d0c33652eb8086027a974c74109221e62973c0fd03f5464e8c99158a5c721c443d91410fe61e142f481f6a5c3079c93d52cf8eaa215e39a8856a533027c8f2c017031d463643687fa814f018c0534ec78ece17e255cc705231923463aa878490af1b2c3c245018a022ae451c91e5189201ec33b858724c62c9c4688857189603d406a92e11d79215e94c8ab90a0228e48f28c4900f6175c33b92c1186a161c93182210f36314c39a88571186027c030805b238e41646208c4d0ec2139c36585110f0a450442a48579572140451c91e5189201ec2eb8677258230d42c39263164e234462785ff02e6215c83891db0b3e30bc38283f124da027c00a801700b603c40c88ec71cea3cac09182af1e2d49b601f80410775479694c850104421e6c6298735164e28e455c897112ea479462580f501aa161469392cf24da473c9718c35036e4b94847873d0e8618c43b392e7189a1b2c36e8ebea5cf14cc2fc82070ad94b7e301911f10c24b7a972cd270c06314c27284ef09e2313429486cb0ab23afc43486d7223e41d40ee81f6a5c7180c2eb81a307ca070c38287e322a2447c43084bf25bf07dc2f38542a59f140451c8c4b0b0a2c9c06a80f518a61cd430488d11572313c0b992cf1cea30d496f9263012a06641f88eb0a5c30abc1a28ea4a5bf140451c8c4b0b0a035455c8c4f02e639d4468806f25be147c291804d0d02442a96fc5011472161406a88d109ca13bc62685290d963ac42ac83f110d230bc83891daa3cb4a6428082210f3628e4468897112ea4a748f2857f189a14b4277905b040e043c08892df012a134428f52df81e2009c2aa85930efa0fd296cc04501e147965938ab9189e05cc96c91e5185e476c89481bea3cb23442808b27189e4b649318c531572182439a92cf186a06dc4b8897507e24b7c6d891e4a5bf234404a8b271572313c0b98c530b7e13bc2788c4d0d963c8c80681910dae07a483a52d998a62ae43048735259e30d40b985d711a201bc96c92dd985e4b6e8ed8713144d4b66629873512e225d41f892d709de313436586dd20194b5e2ff851f0a4612fc267866f0cfe16743b39071116a1d1c38292d5a0864b4e39e83730e054b462f28784a59f05cc2ff858b0bae068c83487e10fc6436443e9071117a13942ce91f3118f12fc46352cd8bd21e1a965c4d50a3d4b263f090b1228246568ca9034a40f03ec07f9206a58f1c4c0ba83e4a58b0dbc8e38423083e1dcc18e52c38eaa4afe39a8784a57703f4242820120921e1a89dd23b01f644ea94ccc510a0228e455c8b270d7e4aec624807b0baa161c9318677257e313c2c687a325324b0695090dd23e54afe33b85d502e646b48388856a57b00fc04f52bb964e31442808ab90f464ae4627858d114a475c8ab804501e20074819818f0eda1c9435d52b982e6466a95bc01d031d4a6661a874111824a6295ac7bd11b54ace01e8554a563190482292af8c421c9a289c513226344c42cd528583664a12956c0bd0d8522663fc886b11314aae95090dd207144ee305913b0e7248ec46a80ff0f8631342729058a477120c91d913aa55316e40e352a78ec244e2952c6d10f1548ce38292328acf41d42b38538a54714c42aa52a18346071a94fc4e70ab54a66461809ea52f1c348bac67722e94a4e1a2813aa4c728e41ae9255868a38ca2d9c6470d75169e29785f88a032c9c55c8215174a067c2eb850124c6313c9369255038514062d98501189616046248577189a234404c91370cde08545d28b271572169c62848b7837222da91dc8d9224a080242dd29310e114062d9885b2532312410a8ba5164e077c55c9263189e49b43cd8c530e6a12142ea819f0c1607f482587f90bc2459c3e185010381216e55c885b189a14b4593897112ea314494b814101ca03ac82c856f0b7e13dc01387a30f1e48ec2fc529798a214b4593897112ea155432486bb0d361a642b5856f0b7e13dc08392970bf21fdc83891ad189e1364013923b83de48ea94cc85b189a14b4468809909de44dc2b586810cfe1a6436c879b0d75216e2d9857b1892216c94c529d8f02455a42dc8d1013208545d28b2703be2ae40cf80c710b6)))) (q (q (ReplayFast.packedGroup 6 0x4d8600682d2a6b70bdc0e45357859218c29a0c5cf0e1a17f498052e183460f92934d1992441486e9ad851ca27b06949704bf98e6a067c0ef8bf8833301e40df41938332003c0c950cf8e1a1d2a5d6c66104dd2aee0cf8a9983be450a466c1c5119a1e8454c4ab78e6a2ace242926895332aec10b8bad033e087c51d8c5d0f3e4cac62f48cd838a1e840e29341153217fc8678abd0f3e2afc466844f02d62acc55e84ab227a10f455b513d87de0dbc9ab841f076e0ecc0609362a19f07149a08217043e05cc90d90cf23662eba867c173153217fc10f81df033e233439a897712f228f49638bf90fe630c4622870507de0dbc24383e3083e0ed41db804b219e064400b859302be06cc87a84232102091c32287fd013a19e41a780791c691fce0cf81df0ba205cc2ff91e90b3e21c443d90b10fe644f40fd521b838a486c3cf8bb0a43707143cf8c6110b628fa835cc41224a2364241873924c92a663d0821720d62ad454c81df157a45943cf8abea0d705cc10b821f26d641ac8cd8baea0d7067c42d8c3d26c24c2242dc19f03be41ac8d6921b0242216a9b5d19b14794da606a80c9098e20e40045367808e03c28b6c34522d94d960458026a6c7193c393862705a547fe1b7876f23da1d0420f91ff0f31203634f880ca6c31f8485892e0a6bf46342af535d80be49429adc04322154d6625e85f8a6af121c1f7836f08460edc1d9877126ab193c3935353820a07ea9a8c07d02754d3e25f8554a29712148a55341838a1e849a0534da0921e2a9a3c6cf0ab94d060e28a81042e2be410f89ff16624cb43cf8b32a65b067c995c755264b1cd495d53218eaa1ce495d53198e1a4aaa97ac34501fa04ea972c07b0cee4b02970c47f22954b7635480c305a54b5e0f3929188f207fa93fc82f22d244948cac8d5232949ee0f691f6a4c7011c12a52498e6a1d2a921c08b012a009a91cc67f0d0218c2907c64724171a6431852078d02133c28e51ed86de44ee3b78422a06b01e499e88bd21b2071a629c0ff2632157209bc0ff026d314607f81fa989f079c23c921c989b08f4404c8391011312e36a86d30c61312632484de9883077c81a4c3583be07f2617c50b175742543a34ba589f6172a593c1a525c128e6462877a92eb17ec83392910b35144e3a6859a8a031edc45e44e9a64207ea0e2c501038a13a49018c2f164e086c51c8513189603d406a8585174a2eac2d28e7521ae25d25d2c501043628e42c28b2701aa480c6178ba5175707547584ba5a39e169473a84d504aa25d61cb8e808a2713a40e2851312e31e048a84513838a140410d8a3909d24a7462485871756074c93181cb0312060c33b85d30f36314c39a858d04262e944b88975097e135c61a888b18821da42898c4d0a5a17e40f8802709ee1aac847856b0cc61b62289c501043628e42c384e70a2621542854c35989219dc2c3897112ea03ec07f8121189a416427b84f5004e1a0c3b390331d792eae0e28501043613a494e8c490cee174c51c85870f36314c39a8b2704262e940ef85a522b212fc3828747267222ec3fc9093268d144e2808213174a086c51c8867264913a662781c50a022c9c1098ba503be086c51c879b0b9e13a462580f501aa1614289816b03a6225425f84c118924b9428f497389823aea289c501043603d451c8b27189603540e28357189e39d40bb8c2f07f63ac2274c1c50f0207143cd8c530e6a313c2e78b2725ba140427481d302d607143cd8c530e6a173c5938213174a077c10d8a390a26312433b91ed241625be07e81fe8a2707143cd8c530e6a173c2808b270bfe162c1ab8213174a077c305821b147225c44ba9207111631043b48513186a069490790348a27173c96b92d3268113a62808b27043628e42898c490b0e19dc2748c2f02ee1c4c79744e98a2631240e2879b18a61cd42e7858b0a022c9c1ab8213174a077c1c683fb175601bc6288c35206a1fe443f8747038a173c2c5879b18a61cd42808213174a182c0d28b2703be40d43fc87c309d2086c51c913b0ebe49ec3bb897312de1c24388845522ff1eb44194c518a022c9c0e2835707f6084c5d281df23da31443b0917f1881314682587870b724bd446a4bab8a022c9c1098ba503be182c0ed9327033606bc61a903509061fe489287c311b2139c3c5927f1899144e0e2879b18a61cd42e78501164e0d5c1098ba5043628e44b88975240e222c62092dd01360fec99383b70d561ac429183770cfe18c20e2c7a3038a31442808b270a262eac2d24ba18c824114452c6210e51144e4ba89710a02086c0e286bf164e2e844528c490ba619dc51c858724721c141098ba501fa314425f93390a264d32452c58d0136475c26688a50312147c29280f109e21a048af9032a47331442808b2722b22eae0c5934c8a2714045938213174a077c3fc81fb087a06949248c40838b140462781c502d6074c2808b2718a218141098ba5089e30bc21e8c41265623346298b0f186a069492141c58a022c9c6288213174a077c62785cf089e30bc386858b038a1814305821b14722eac037809b1892161c33b92972472144c3fc8c53098210f46258c4126562c3c3a38c3511660694996887c97573144627934f0a02076c993819b0b862eac921cc510e1a173c2808b270c0a084c5d281df043628e407e81fb0fee1fe4838887f0b36) (q (ReplayFast.packedGroup 6 0x188c30d851d0a3e02643424c039bfe300c13e82831e7952f625c862d0c3616948a8818b0e5150563ba85f89f331c34a5e4f3b8db215aa72ec6d90ae5386e15082509bff39747cc82751ee9221e6ff94cf110e3cec13f8e1aa8275054a0954d988fa1e1ca6bc5bb03f9535607e8e64882f105c2fc54d38b1e12eca65c741299553463b485f8a99f37fc71a8f5304ea3e12a66c2a32941532e0d785caa99306dc1f554c785e21af2a62c23f06a60af2a61c3e304be098487290810845530611f83b48fd315ec8d287e90de552fe08385350ad952f62fe88790b3d52ee2c286eea973168427054b78b9e167a8a6c475229952d63ff88db254949a62eb926923e50f1e2eb8737034647cc459919d078d52ce1dd864729630ecc37e8726a1f3012432490f8a95f307c3868c20a95b297c23a8a56a957002c006811ca9530e94211535b816e4d6a863d0c706d9529e02f809ca94b1284889878aa947004407b50c3808e430aa50c645008e0942a4fc149023152763308268a9371bdc1b654998936108aa40c0332901525e33083d504d11a263208688a92b079c90e54938c8a0aa4a48c04104a151ee14e947aa91f0dbc24d548ba9164072a46c08129171f0440354898c3e1af2a43c1f50b322cbaa42c6612151446e018911aa90700cc0559481a8be08f2a3fc66104d95166a2c8bdca8fb11f4648547b8cc251e602f826ca47f067c91f54778cce09a2a3ac7cb106d51ce0328266a8e3121465d546f8cc25172a36c05f04d551ae02f8266a8d3017c330826aa8cf519c5ce847f181d519e24284811721519685e901c964f1ce4593546387e20f9aa30c47108d611945df545fa726036aa2ec26b003618c2132c26507d1516e24184771795516623a8cbaa8af11e423d8bdca8ab199c135422580ae0892a29c11f0231514602d811ca89f047c079544d8d5e18c2a25c4ab0931512605e86dea88f12ac24d54458e6a222aa21cc21087a3042a20c05b022950fe3339102a03b00cc11a4fb7817a019408e43c387863f947d5831f1ff10f0e1e1901d06123eda1e1c30506263f121e0c3c30b760f02a1ec281050638b2a1dc1cd271d50e61da85a1076550de03580650ad950d634f82f1063950ce019902ea8631b443c453eb807a04fc9f5542f8d321ae2a16c10f20dd50ae28d86430086138209bc579026d21d62cf8875237950a60af80bb004d509e18a83271f05509603293d8a847174c33b9338a843010c321851b09bd507e34f864b05ea1af2a0ec6771279466639a9198a8373d8472382751f1d4fe627e86829c27004400f80f0980f19dc6034dff9c260a0413d82851bfd384e9fc828304ee384a9fcd3f91c055066a0c82db05ca3d1aa0ccf5305be3e9aa0bd4171d4e0b94741541785d60ba47a9541585c60b7c74054139d2e0bac7a25411877605841c5540f828615b2a06c00d003a0642a05c00b002e0642a04c2070176044aa03c2470e420ed2a02c1d30139500e00c801b232d3d367d082df1e99500613b827b1e994ffe06a813c849f193c12752d9a0664b629fec6a505a14fee0438026a7f309f479a53f7803a065a9fad033276e03c29f9c66726614fc628e82b10a3d4fbe088810f004d4fb602493eb816603ca9f4c70522ad4f9e116822b056d4f9602585a8a7c7012c02785a4a7c3188c31486daa7bf1874008862f031e1ca48ac53dd8cb61a0c9edc6170db54f66137873f0cce1e629e8c87f22ce4f422efd15723ae1c140b592e08ab3177c2ac53d78fba05f24bfc231045e107c4bf530fa61e1fda9eac5d703854b962eb92e4a7a3175c9e89038a7a717942ac53d1a466070a9e5d3c90dfa40c49e552e18e6e4b829e7c6fd279b191c394534da2a24d348ac53cb8e5219342d253c9a2b24f1e8a88161269b01340c7514d8e6e175c98e81e70ff2453443f919382d6464a620c483269a31029e2c75523331d2c8cc8784a7871d9c9a453c1a1ea09ba9dfd047277e084483f85f509ee15b29dfc5c7036a15b49dec535004d4eee34e8538a773187c34153b7808a01242d2536f8bae4dba9dac08d0106009a9bdc04726f54cee059811681af1dec06b933aa76713dc085856ca6d3193429048099012131a93ac1e924e903460689368a76300f407953af8a52157296dc5cf25b54eb60ef85d702e211fc8a6436586ca4d7c98e53ab8ed2108a9d4c0fd068a04e28b1d1630fc14e9e3808386836306d40d853a582e617440ef914c95cb173c2e98ae4a747068c0cf8afca7431cdc39a8b548a0314043a74a278e1a289a9cfc0990a454e7633b8c828e9b173c3a6859ea36b17fc0d191b4a737077c90e53998bae01ec95053978e6a2ffa513ca270b350d960d28364a6bf44944175261a6be080a1b2c47506c945360d2914d24c122662738898a6831cdc9a053958eda1e629c9d0bd0f8d4e4684f83009cef39dc17282df05d63a3a73bce771cf20b8c79f4e7785b60ba473b538f82ba06ea9c6ceab05c63eaa9c5c04b2713193c12a53878cee43429c2c0990a494e0e0cf914d24394e06026910aa6ff46643a7489980f622629bec65f0cba172a3d3c23708b71e9c22d537b8c960bfc12a53798e6a1cdc52b53778346070a9baccab17e2120c67d53738e2617ec9805371898216729b7c67723e54db61a28fe4a6d71c3c929c75524a61e1a9b1c5d710fe459c3a785bb0385) (ReplayFast.packedGroup 6 0x168c83885b7116a460ab0ec3f121d1586e9db9282a43713bc90d9136ac33192431f851cac2f22dcae39240a62719dc63a475190fe48ac3a893130a15585641f84a0ac2719bc89b52cd8bae1cd423892ccac2319bc15c560fa16604e2439c8730fcd58362d88852ac17214c3fb56098a4e03ec82a50dd8bae01ec33b81c721ba16b2b03c63f0d0556b61f8823f06aa56b2b02c16b27a957deafb8026a91f109ca478424ac0706e4ad756018e3e4562affc09902a557f61a0952aaa3b42c48a0951c83871cdc2eb883b107e467443f9167078a40e41ca81c2abf719dc2c086f0abf315dc08293aeabef22dc12f8083021613dc03642038aee0414101918d275d57d6277939eabe716c483647298c3a18bc39448a58c2a2292af8c3971ec957be87a826cab131854ac455ed8c4618b43a2950ea82b18b431484bd282957ae30e86250d0557a630d86230d05579e9be868290430acc41082bcabcb188c13555e38e1a323272ec623097618a425e8e5cabc318743128684abbf1874312822d04561a0c15a53018b9e4c02aeec0b32bad576e0d783eaabb30bc435f55d780b6044a991c04f26455756707813aaba7185c30f8684aba30eacae7c04b04a549fe93f848307894b363a588b321624504966921ca47f01e491f55cd868a3f42ae5c04b2ac95046a0883b4ab93185c30c8774ab8f1d0c39e903aab831cd4ae09138ab8b187431586bcab874c5404582bcab8319e49bf55a38cee568aadfc19f257556f6133826900d243d2941d15925061692addc26b00d20f9aadccbf7191d56de45b85caab6b22ccad9d14118dd56c606182d6ab5f13cc84755ad8106097c15955ab845608bc18045d9857a48e4ad2454b84620dec87545458a8a17642a555a98a6617e2ad3c3911f8d569615e82b30cc24112ad1c34521a1568603c86792581567e07e83451dc1301e33c8c06ab3b228c3f3559b824607eaaccc16107420e1aacbc161084546be2e791aeab2b1d6c7cc55938c921a7435c55918c96094aac7c03b0c7a132440f88070472113411d558d8d3e1ae2ac5c63f0d06562630f86b8ab0f1a7c16b55858df61dd2ac1c19f07c9560630b86270e5155feab393ccaafb1bec3ba8617269152b6a56847d0906293aabdc05b013955e617f86beaaef185c3138726aaeb1b449e25105a20a114aab9c3df071555c615a953f057955beab38658aadb067c628556b85fa1afaab4c6fd2a89559e30c86270d7155963258254aac71cdc0d283e4a66b041c99a5561858e1092aafc64f04a54dae39a936aaabb42c489e46598c8e1c9a309c3c507920db432c8612a32b1fe48ca555b8e6e21fc8b49039078a1c141b183b6aab31fe48b394e6aaaf1cd432a555589de423a98ad3150579554e651807b14a95546386870f18cd553ea62823f262b4c5404f554d88fa4a9a9ebd3d70f5d552ea6294b1056a022c30a826eaa9313bca5f554789de53faaa2c64f0e51550ea1793950d7155063b790a7084954fe02f826e81af44d4430860101ad54f69a4872906fa108aa9dc22b076554e63378524aa6f175c0e3874f00de19bc15d55358bd207fa32ac19f0ca9518623484631929117ea30845f17a154ce2379235251554c636793af0f761bbaa92d3730b765492a97c3430e6a1b3423794a4a75f1b3c9d7552d80160034089552b81fa11b48d38200a13b11c445885af213948c60f384632462549aa8fd2150e9d477e25091df078946de0cf8735236e42c48a0951eaa5344040938200aa4f079c23191a8aa4b17ec8dd55238e8613d484751b78bae22cc3f091b691631cd423884a1235220ec2f488b0aa4348e49b2c4ef0a3a148c0219364aa3f11c4a8ed1390bd24872a8dc465246a5392a8cd0b1228207fc2f49138aa2f175c3a7523f8bae48faa8ac7370e6a3282a89d5130e1e1c3463d551398fa1c4c674551187e208fc159550f8976163c2e5550d81c603a401352818b9e4a02a85d0a90c7e5222a84c3752a0939ce75585991ce5541e74f853f1fa954160d48168aa0706b4036550189e601b222fc46308bd53fe291851f29fb190c88554fb9a76172aa7cc58b0bf6214a4a4c9491296009a898d3af0f761bc270ec7351c391d262e9860109821c34898850a8c271ec430945ad8e9216b43a854f78b0219dc89954f58e6a1b2ca79c78b22c24eba940d2810ea13e662e78f98a9e30eec1d986fd07154bee39a87610d964beaa77c6770b0214a4273928ea9db18042608a26a6e7175c0ba9372a9d717ec9b8445f88be11945e454e9897e4542a2ec22d28b951be116946ea78b1cd49e254e78bae4752955c5d725554cf62eb933ca583175c960523b834a48ea899c5cd2265168e2e685a2a98f1a7ca6354c587f25312a2dc46b28b552e632090dea80b00fca024c6f8e7231ba8f6c48d23d94a862eb91f289db175c95044b7896e13b2326c64d297150ee02e943aa85b14d4a164ae58bae2b92167c0bd059d49ee245927a8473088c11c47018dfe189c31086db0e021e629c5c3b1271553963b084652271538e1bb915ca32318148c854e18d964f4c3c453bd8ae215bc27b93bca9870dbc12382452985158e2b186daa9bf17e42b3c0bf0acd44fe3a0913ea9bb06bc04d905ca96352c41dd54db83da5342949c07b2525533e311861b0d093cf607f8efa9e7712f431484bb0c463cea6ffc4b90976))) (q (q (ReplayFast.packedGroup 6 0x15e407f860301aa077c0fd87f710c2151abb4c4110dbd5d9e17a95649e0f3c941cc8f06aecb1a7c18e576382e64e0a9aad355076d56ee1f186210e7a56eabb0c1b907cd314e43390b118a556c600c801f022551862588400a75f15dc9d7445fa8c2117a2b3c5f50acd54160f79504a6531cf499455938a9a564aa75c5cd29d5447635495b0a2330f7c2089119223a0b5aa61c22b298521d62ff8874a7eb16349fa53df80464f7a81ac5d720694a5e2e6929691370b8c44d53198b9e4c6299cc5d326712e362e88b8ca3d317448f456b1ad621552bafc3a70dfa1cbaa6cc1e7228242c43b094d8aebb199c876575b817a59faa9ac485230203f4a9a5189a3121442a6bd0b122821e243c585e929ad5d66327872eaeaf5644180454b86fa152abaace6b025a3b92ba9c5930b220e1aba8c76f26b21554324917aa9c31e2c2db94e0ae8f0414ba3574f8d8a5c52ba6c01b004212ec089856ca4f3219c85880ff040207fc2dc9278ae97067c10057498cc61d12b19c0fd2c655d1e2368200ae8b08fc1d95743a14a0af2ba0c3f105795cfe23484a0ae7b14c406252d5a5aa1c6c318872125a94d662c79358aa4f067ca93573ba3ae32fab9cc1d305754d569aa83b2ae6f199436d57358cee1baaa82c37b2a0954ee118953aae6702240ed57318a5a15bab97c19f27a95546aa88cab0e2631a2426c7dd10995cb62c9859107155cae26c85a4a63703fc98d5729868a03f424286cd06595c9e8eb91572e4b05ac94d572389660af2b90d05b0d055c7e2e2806c98a703fc629517580f645d2629cc530b72157ab8ec0fd25255c6e1a486f2ae3301f471a57178e1a1d1a948c1e725215c56296933eae2714b436a917aae2301bcb26517b8c6242048bd44e98a5203fc274529181fa4a428d0c71323b646842d6570f8a620472b86c7132cb95c2e2e181ad22ed5c2627a85caa60b1b2c982906cae0f4df43425705809a147ab81cc79086a32d2b80c43903895bfe33c91f298031cdc60056fd82e6167a908c19f24215bee23c8c90a47b175c33c923d20d15be69e89194adef40cc07b54f98a7a53e2b7ac52d27655bceaf5886eade3192488556e78e6e5b9ab77c1612ddb012c0cb464d809a1932b75c25f00d92236389888ca4031d0490056e996a213045a656e7a07a4d2e9a59182919f1cd4467550983025422b72d03d2dc742c441d96c2adc306942348200adbf0624b3d56dd846208b41f656db87f60ae2a30c47128c15b661a6867921395b5e1f893f2adab077c0b89382ada71c6499456d184920c02b67c25f2a015b3607d905aad972d140ba8b88ad9308c4117841ead8f077cb3656c5908a5b0e2369148a12b142c84a9182ad8312140ff56bf8c861a12b5ec6792d771cdc8f988b3233a30060d2847f18015ae6324864722a15ade3879244905b069423f882d17515ad62bd84e7020a5a12b59c045032159e62469678a40312348f6836f24024d12b58c6490d7514062eb87370a0121462938850ad5f475c1d79156a60f14a498356ad97523262b55c61f0d755aa646a96a790fe1d1ab52d1970b9544be945912f235d49863679260ad4713642aa5053833e414c0fd56a1899a15523d5c0670f555a7e38e92d2ad3b228c37645a38b02168ab4dc05b004d433e2e790cead331c34b2e52f18c024bc2a76c5d329d94cbe2e9932ead2f173c3869244ad2b067c0d28ace912b03542608894ad2729dc53784c114e154260f79508a6674ccc2aa56918e0a19bc2d647b988d206948d4471790521ee438b568f833e59b2b07d60f03fd5a3631b823c96370d3458d568b858e109a307c36d0c1e08f2b44c7830f455a1e3c19664ad0b1b3c3dd56838c7a08f289fc3f1227d5a068198538acff0194089567da76e03cab3dc4d511864edc9f18050acf30dbc8f6841f045e43928d7c5fd235d59de2669675a256021428f5673899a14928f7c8b721ca47ba26bc4d722a159c63239348acdf11045b047bb8de21eec2af566d88da0d0c8d4566b82ea466a427c5a5109e4562b34d52b1669599e45295810db5438687085caaccb12743d147518cee174c43f87510b6e460ab2ec5812cb9598e1a584a0acc354bc53c47d78de61f5c454547d890651f2b2fc6790cee3062b2dc4c12cb521ee3eb887aacbb17ec26086772119596e2e785fb0b3558e6b1c85f8a4af1d0c92b551981fa1214a8c536981360fec11f932729620eec8529368acb3230c0ed56578e8212349a25231869a19e49185655835e1d041f9908f0a2e076ab29d01f2ca3192426d508d8ba64232b26c1af2c99593e27287c2ac9b0fdc0ed564b8e421c6c318564989de586490d56478e6a182c0f3847d0ec2222c89c80fb11a6415429388528a27173c28952098b024822b22c1e708c6469c0ff51c3a3860c02b21d04922715906238834101fa1284a8c883aa11b166c43b9071212622d4846563f83ba46a2b1ec87f2c7719e42d6509ba1361d2ab1cc76f2a8258de21296358d5214e2b19c341027154ae1a081a52a5558c6238928aac5f0dbca605533868254cab16c4bf00de58aa88bd057226e03ec88b43d187a2172ab15c4ef0a3d58a60cf95fcac4f08fc201512b897644aab12c77b0bca15229b8c36f26e1588e2c1813cabc71c3caf152f390c244d497956218cde486ab0fc585068a54c29b8c3f1076d168e2fd867726e2) (ReplayFast.packedGroup 6 0x5ac0b891ab19095f4e0d193d0a9af11c4a6b57d19cb2141c81052d18ffe236c3fd886d01fe1b2c9685181acee41248c0553591a61fdca9a53e5809e4f929d2c46927495f3e0d885ca8f9b161c97a80fd0f9a1f44858922b0a220802be6d5190f9a4bd22afc4e70afa157abe5c7610f115f268b491dca4a7173c386873524a54b4e3b292d2af8f05cc2ce504b833e077c238904aadfb17fcb7e57c58eaa56fa09bc0d509d21f3409b57c3831a59eabe0c01501e54b9e85892e6ae8717fc0b981f6ae6f502c95e529f8afa4a7a286c50d02d606fa048c09103b559de07e96c0ac6725bc85996328fdb13a43f6496f88da25ba458c19f116158568b39614a4ff5c2c2fa91d72d4249fc0af977301ca59dc8e457118b8a147ab85c5f509a203ac2aa56ab8a5a416c2778555027e147ab42c79b226e1b72b40c6452e0d573e32795ceacc308c411683e2a12f07b43b7848f0849156e29490970ab537ce6f98ef69deb1cd43c54df39be6141c77a4fb99f72141c71356438d9a5f04b6155f18c7e1ae2ab0c4852302412461a554b9cee0c040e254c38e264c02a4fd0bb0d3e03e416a48598cf2216270ec57f1c3950060ef87b8a59302d4079523f846208bc21451f7976e13045dc51eb8b220e228f3c1012d0945c605f81169eb31c3c3898bf09e0f11b42338461177d3136a008f8094f35a042fc4a778f2a172a53ac6152d5529b6abb85b294cf172c83a9736835706bc0d5849294b706a4b85413581aa46f409a816b2e21294e2c386771fdd292633c923e947700ec62684c6945b3c1c1cd95f094430e647ac4a0f87263d924fac2a322e123be01390e52ac1233e2bf8c52908715a408c47b7841a527a32bc1d10b95089601782250cae40ba1c1c3832b791b1e433914120da16dc3c24331acc2299c10e83308cd302440c382452e850cc6334833114a627d40d1966114ce1e7c53c821727aa4b245104669acc2299c3d089f5141e05c4524816b066229dc363866908a228ea363d66114ce1e7c53c87550662294c2eb8481119d19a6b308a670cde19e433b8a2d14da12c411f83532a950cc61988a490cd229dc2278a0e8cd359843d08a6686635984533821d0d8e5984533848706de0fbc47789f506620edc1da816b298628b43db8a21238e06dc33447b78bae598453391fb0f7a1e7c45f91e714f10cc6b308a670662185431087a10e4d0cc64fa86c72cc2299c24387b70e661d0453c833124f647dc51081dd15650cc6382966114ce29dc198821714410cc62eb86c72cc2299c24383ef20ca095c1b78331083d1ede38289f50bae1b1cb308a67090e0fbc832825706de107c8f58a210f3e1e8453b833194f21cd415f90ed090a1efc36688d511ae21fc40e8747066219dc07d810514da415c53a46c794b61b1c53c87612cc2299c10b821d144227d423e964329291b1eb30879f14cd1a5e39a97708b631fdc3fd885310da16c42b04613833e175c30584690e6e5cfc3dc8443213620ec42185e30bce17a40f1870b0e0e42c48ce87b70c2608041e486c706321a5abe0d4d71075169e2d38630af7f0d0c9c35661af7e29dc3cd9660af7f11245075701a27e5c02bdec06b04d55eee4229148af7316442e557b78d9a535abdac7971b2d5ece4619282af63039c0778026ae035db43a0943f07d9431eb64876f0e82109487490e4a0ef10bcb804f5d8c1a1844863823c9e3f1e5c36e4f0f8cc2440a35ec2d90d7909b61ed826c8c1f205c85e88230c1d0e0e1ed83829e0b0b641ac48ad835e495a41cc64521b509b683b826d0f5f01a42e544cb895e0d7a1cec1df1059088e17a9492819f033c1cb8399071e3c7a067c0cf07220e6c7ae40cf9e0a0e4c78740cd802a003404e40cb885e11246224009873a16641118639096a033411e80cb00121ebc41c87dd115a03640be40cb8196033c265817c819b166425a8801100a201c1ec87dd103e05f406688ac86d71bdc1b553eda7da4fac28f57af836e5db42fb8210af5b0414bd5c1a50401461e2ea9186af5344ac01380890a3d5e9e0268554a677016c99d57a5836e1d0497483eb0daa440a334c3ef06de41941f38669220513a643390b103be13a293fc097099a475cb6f851f030644ac07292a2909b1ce493f44cb909a132a0bcc15702f140c61d49030af47005c00e8116a60b15dc98254f58aee53d2bd0c15f03e55e7eac490a8af031b2cbc0579d83be5e6e39b882caf331cd439b8c6aaf2f0104bcac64504a55e4e2c9858d032d573e1d895ceaf230154015812101015e3e15581d901395e3605e82d6af1747248ac578980b6027cbc3c00d022d3e5e18583131f2d5e1624781ed2c731dbcb1c45118b5e16e4288542583da1dbc8ad92ad08494f669ec9425036a08427fec21d11990b362438ffd06de107c1f183b3076a098412f91c90e4a1c7416686309ffb121ca614f659ffa0e3c7b25783961e0882bc0c86722824b42bbfc70d25995df62b5856f09ee044abbdc03103ea036abbcc3ad2abd5dde1409432aeeb3d2c7b0827b1e6d2e9687a8ba4a3b31a9c168455d8a5215e4080855d212f425c8ec577382be063abb8c46f24c94a4e2c39292aedf026c89b514988ce4522bb6c7410f314b462af855d0b6e4b42a52c37b079e009c12082b6a2c31b44237834129491e3610081ff0b7216ec2f385e90ac245843c6576b8a52)) (q (ReplayFast.packedGroup 6 0x23b43148623137a13f42bd95e90db61b3c81349dd8b4a4e2c8a849bd937a27744744a21937a23a433b89dd9bfe26ba4edc4912f5d26f64de89350f3610f44e449d98d9e3be24dec8ed139a1b2c3b092bf11a618a431186d7023e181c0098021126a07844de89b701e614a406a86031a56214a4dec4b9002612f401087a30aaa1adc078499d921201ec4e8495f94423d924a3c761286124163b7935891db5b344de88ed2e2e276a476c8ed0f362772476c8ed120a53943f0899d12be5cbc4ec8946933b5e1c4ed97bf133a5b3459889bca9cb5e1c4ed96cd137a4504bcb895f2f7e53944ce57bf8ed24d62bcbd0b111da2414b6689bd033e11c461a8946af0f5b344de97178892251a89cc75508de44e2598c42f128d23b64a3971713ba1cd4109895f03be086c47696cd166226f2b8bd6cd137a251c224879b13b54d660f69358ad9b5c5cb6653e1a7c2595abafc6db2cad5c5e4a3821d120a085c3cf895f15762772b66c7a113b559de154979693b312e40b581730b4a2762a8ec5ef0b95543e3678ce6a9af067cbfa53d18c8e18c28fcc64f2ebd42661529778a07f03ec81f4c5f8b9a19dcb8b4c3b80165e1a432c8650a8530e63808386975b23546374ab5ab6a5bfa4bcc2b3175a0af2363c6cb0d8d0d5e1ab897901962ad410b81c504261e6ca978abf301e068c8b393d120d2317a55ac0cb0f421e6cc0181c486af0d5c06591f9038a54bc3cd8c3e92f3032c3d0909906ae032c55a89792a5607124bcc1c516460d440ef879b187e25e4c028c3b18721b34a6b8ef5113a236437691250cee07fcb668c3698732c8c61c94e18b0a543a9e9c6c501f65cc255ad3d306ae538451a821b1569538684c81c527a65b94540821b13fd4f4e0659099038a1e6cc049802a5a758540e351f98f42032a85ac35108d6538485a509981961e840e2952f0f362ec2539c73706a2460c84c973e92f311a42388c3e86af032c4bc879b06ae1e8410d8b33038a28fc10997d717610d5e3d081c5157e47e451f834116660d5c1ae93d318ae4b4cb148bb1068216142bf8a7318b6416c1068441186649ec1f897db188d4b4e59987a1038a0d5c55f91f9147e0d041ae92d2a7a7161c969cfd507e2110461951f98f4207145999809042a2ec28c9c5230a4a134489548c19182230c04e509389ce15ec36593d3257d318603d86770b0e460c45d88bd212643642884c5d82e217fca614c458e364b4a618d0492ced2ebe0ef8b31acee1ffc46d9770957b161c4bb4979aa5e25e40654a3d8bae464c8fd49798f4207124bbc46f2f7d032e51e8abd0196318439a8977038a25e46228655042e2eba4bcc977038a032c6308217175e121451e8abd12f230c44bb81c5042e2ebc0658c610bae54743f091f9166125e64bb81c5042e28f410f8978987b05acb974977819654bc63040cb98ba30f44bb8b31301660445d7896b0195604651e8abd30162cc4c04c19f2d8d5676ace8858afcf01e433c8286aab31014a1f83ea98bb55645d78a3d157a068c1de8c5d043e071459897e7207a4f443fc4c5daab22ebc51e8abd034631746188979188a2fdcc048c6098bb1cdcaac8baf147a2af40d192c718ba604cb7c8c60aab3085c0e28b312ab2603e41f9148aab328f455e81a322ce41a49e88c5ca3ff1cf41be83e6947b086c598821d04265a246308baf147a0714a958c3d01961104bc18c30891312248ff4979b0220714c098c61147a2af45d7819f12f225dcc0796f9187a0fbc16695590ff95be60cf96f8b027602cc08cabd175e067cafe8a3cb01f2ebcb2088ccb00b15fcc02580d81aa58caa70d14110ce1b2c2bf94e0b01306f40fc980930171e7c0e25809893a088209bc579026d60162389804ac1b4becb0688d2b00f1c1455458058d964b4407f878cb00754bc59958018d9a4b0abffc7ff11b631babfec1df156d5dae0cf976aa4e717fc2ea92732f8d5fee2f187c28fdb077c3f691bcaff311b4bb157e7afce2cc29c4d3e327115fde38287f2afeb175497bc07b25ed4ffe116822b056944261068118974b44245d2487b82e601eca75887b27fd543e0ef80fd2a1d10862108428a0631bf481857f39c5a38541398e04a53300fc94c4219843227fa8a7d14f20d1543e1a280d52c1d06ee00d80250376543abf8cf8f05023dfa914c07f24515fbe1408f38afdb0f54a3b576383be1744bb151d5834647529afc1a3111e4d7c8a557eb804200940f99358a26701fc0b99132aab355648a557e983be4e0abf3cabd187a2ebc9d28c5cabab01ecaea91868ab704042ad50918da21572107c20f01765df408c403980724242bf2c01501e145e614b917886b30ab41ac549b82ae526a72ac0b31ca9386e0208e1aafbf010c62457dd8f02331616c86be994f0b6407a4be989fa027a3dac5990072055c37b83950f692bb65bf8a73994e2fa46628aed043629ccbebc1df2dc75b8c4b74cc5994e2fa40ef85d72faa5f646628cf6afab11b49c14ca796fe329cbea97de994f329c10a8a72afab1104bee8c84998b05ccbea4ca796fe329c2178cc4994f084c5768b7f06825f6467b84a1107e459cbeb81a3194e49ec2208c84afc701ec2c38677094220fc91591670a2314448c341c38346070abf0c8b50b595f7e2338ca6afbb11242178cf724f63312bedc4611fa15f663bb9664afaf41a49ea97d599ea) (ReplayFast.packedGroup 6 0x54c24c5c577226126062e78a26909b069442649758202587a4aec18b2ca925560f8954092975d3409b493d8e7a5b4a49ac08b2d9d2496238947c920f0ad40ec82b6920b077c481c585301924065648173168920263b89328847318f44048238849b012c1d5824c91f701242a98523189123c67b0827d1e6d23b613c97f291d723ac70a8f7f050a3e3a475c8eb04f209ec72348eb9c5a09f47eb48e591d62394bba48ebafe23cda472c27304ee3f5a471ce871d520c9c73248dd89fa13ea25ccbdb0e1a2f6209bc8fb127a238c09b81df11ba23944e4890909725fe44ef44b99212175c25c85a502d65f52472c8fb11c604dc46e84b911d6240447885a522a205ac38288e52ac6262a472c8ed11f6238c09b88e50c52188c9a987ff11b61efcbaf89cc91e324044e2870d236123ae22488e291bb23b447d893d11c604dc0fc862d0042186c00d94bd0e4e086c08a88dd13922714474870d01fe15fc77d48dd8436237422488f091bb11242c784bb300a0d444f194012996263244cc36f29820b4a36bc23f214904de10f862d127a186c09b8727297a23ec47181f911da18a40108623003604543cf86d7113203fc2bf89d8913323c446e8abb11e915d60cf9560826f12e48a8893d026e37fc2ba879f043a45822bac8ed11f6238c09b85750e1a006c0fc80211bfe045431486230f3e087436b889911ea1fcc48648998e1a22649cb88dc913303fc3658f008aeb37fc25c915103be0cc42bf879f043a278448392d12ad904de47d893d11c623b410e84b922a204dc481895d139e1fcc10f88ea826f12e48a881370aea2b9433b857b11322754483819f11fa4bdc19848fd8c52186cb8b48998e1a24240b98899043e23c247cc677205115d6af48677130104de25c915115ca23e409b8575002612e48a88025032213044ba8f2901aa087c0b988dc91f314ec09b870d043e267209bc907043e04da471c925043a24f4492895311f623b4314862311f2175c0cf879f12aa1b5c3aa885711fa235c46c8dff10da4494471857f120922662be8898924b24d449e88fb12a624944aa87352c62252c46a492591f6239449e88ed27c224924c0c57b20512496492873708d2252c3fc97ac9297254c43f9167219e252ca5e8a3d11f124f63cd88ed11f61e844cd86290c461b5c49e86cb12aa07e40098025130257a44e9857b0cee267c10d94e5121a06444f081731e55267e47d81f911da008400d8115286223d249ec1f9133e24f44c089d2933f1cd423892a511b24494082878c93371e8447d81f911da18a4311879b139a1b5c365893d135e26066ff9415044124f627e857b0cee57a48134905a636238a47ed5e90c0e50744aa893d0d961cd427397db1ba21f0a472c8e50f4223ec47e81f90c5218b43ba97ea91fb1e7c472c8fb03f226f447684b91332239410d88fd125a5fac3a98905134e1e6c6ff95e91346266c22792b90af619dc4c0899f1322402a482c735209523964de88fb11da23944cc892d300a27444d348fbafea26f448288fd125a49cca72899f02e6004c012819111da23ec4eb89a70c52188c36b86cb042a3cb42bf88e4a4e724144de97f513ae269c49688fd134649cc9cb899ea4e726f448288ed2fea275c4d388fd0bae12e48a887052ae9275e496879f133227463cd84491345241647d802100362414c0191c6933b2424478895313be275c4e8899d0af2139c2609272a2c3004c012819111da2424478895313be15fc0b997bea16b1c349e2490591da23ecbfa89052bd926462d283af22a124160cd81ed29a20854c0889051322242422488f8932312e485a9161259e26442d291510e6e5c928b0c7350892458447150b591e242d44f15811842e07b4a6884b9120227244c589350e6e46444e285a52e4a4542af6c8fb0042006caf6848f238a600e10a8116afeb084c47d57db90d6235484951b382d646cabd7c737034621f2b66d15107621692967c9e113c6255495c890c92bb5b344e7490f86de0fbc9aa48fb921e25a447d952f12b9243e487879b12c9243e47d895d0892243a47dd7af11f6258c487860511da1e7c4b484b922a21c143aa92cf245e234a47dc90f0f4225943cf8969272e087447d57af8f422592b8bd717299d534625e858f29a107fe0ef81feaf2f07d409c50b5a16a2632bc3c79f136d5b0608296c0a99f12e425e8554a6a7067c0ef9352a82b12e425d851d0a3e026ca6749bd937a101c00980250042006cbc3821d2f2e2524a72879f0b1e00940109414af2f26f4bc3843d2f2e1e844ef5797af2e26f410e84070b1e009401094e5282b505410b81f2af2f1e7c4de5787af0e1c343ad85cf137a23b421e879f12aa1b2c8cc5787802616540129787032226f447697972f5e24240b997db1bfe57a44e886770af63caabedc8ed11e215fc3cf97bf91da18a431186d713c61b2c79657af8f4226f2bcbc7a112a55e1e10e89bcae2f03b435d413792960cc44e7807b026d5b3638689d09ecb3ea41728f489e8b3e941728f44937b3d946ff89bd085e238c1a8843112a6546c3cd8954a86303fc77b4f65937a50c47b2450183461402a72c4b9002600942d291510e46063aa18c4310f3610bc4a94f65937a18a431186d72bd223b47b2842f12a93d963658f650af619dc8134f65885e24f2695c07d1cad2cc638689c494431d8442b49bd9442))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb440387c1141e020469b80571ade0a6c78742939a0e00bc1ac8d85095e0d8413882ad05261cb46c68d6f100e015c3e08d8b0a12426417e8d1c86c30d841af472d86b20b6481782350c7618dc1c68d910e5a3632256c65b19010d860a78d1d06b2341c16c8d850bda16fc6c5821b042a052469b856d06c212b46c685230a1230940828b96895b1a3420284fd071a522cbc843619a0e16fc25643598b7e0d6413883611a0e12b614182751b1a35bc34686612d7e147a1b0c35904e212b4616815106c10d665db84ad185a0d74898811f1b0a30b425683591b1a3bd431d87fd205e0aac14988071a0e35bc3e0805714720202898cc2d029e0bac68e510b8c86147a256cc2d095a361277acd910b1a39563c08a6c8e5b16442c6872c9b830d5c2188449164930b66168d8099e30fc41374c2d85ca361425881c5093e361c6168cf11b1d30b661686e51b1930b61728d85185a35bc25881c5093e361c6788cf7861e363a678c7970f461ddc1ab4879861a21e2616c2e51b0a17c42f7829b0ffa09fc683947b07aa0f3c6c384251b06127c1c78409038a0fbc6164c818b22163c31f920a976f163401d80331b1243e468e4abd8d321b6a537c04d0321291ea05826a947314246c54a0f80aa049c04049738dd2362a43cc4151a6d128e2c68593007e128a412c7810cb113762f6858d266613723dbc7970f4502ce01e858f0b2602ccb4d459f8f2e15b436e44a78b1a164c251c1d3032112662c685932d6504d61068149094e209424d83bd026a06ae16c835c826b083425388250932101c09a84a7104a05241ae81ab0d6e1e8a0d5c20d094e209424d814904420d7c1fb81ab0f6e128ca96928303a621bc1ae81af2a4612648b087a3127a40ea09ac20d094e20940a487b7035608842cf81350f4517ee12583b4826b126424d88090946458453b952d0666117407d87770ed20d5c1af83f72362007c05e80bb017e1acc35b82fb2076523c2fc919f2216199c0cb86c5057228b403781351656291c63b8abd190104d65db813514022d142c297cc826b077c0ff87f70ff61ffc88f87d311b604d477a8a4c8b3f1e0410681490f6e06ac25382210946209424d845d0b3e54b499b8705066603ec1ae835f236202cc05d8973141e17ec1988b87161218043aa8a388bf717ec43c8a1116162dd4a9a9071227521e62fd875510f244ec5818a091473546451c48798eaa21e2507c53b14262ddc5c485850982370432390f292e7283c537844912e633ea537cbdd29c229aa507c6030a76283c8988a6f22760cc4a708bd894df21c443b90b1114607fc50f86cd2975283e507844912e729bc0ff8a2317c203542c2897294df180c29d87f70ff641c43e9904114de5a4c2e6859a941f0cc422494e117e1167e10681492a5a1edc0d584a70442128c38288250936283c1ae835f236202cc05f933319e2167c679844919b933c6678844919ed20960a4820d0f6e1e54412917c99e33264659848d19c1167e2cf8bd519be298c5bfc1df14e31d548c0459f8bfe11245f38a7119e2161ca9a81df0b9a41c4b1981f50b3d2cae5768ce0941f1edc10681492a5a129c0d5822109462cac38284a70292283c1af4b2b9caa2cac2969332941f129c0a4820d044206ac3db8a0f022646c4033849b169a1e5c93e4a0f841a05243db81ab094e0884251952d016602ec05f9333141e2dfc5828b7b14162df4a9a87550bfa48ba8d8c3f714ee54b4aeb967f2c9a0ae411f819689475dbc25148258bda20928cfc56b041e15928bec1490f2e083c507c7b70f2215943cb8149041a283c2b551758c2a185c36c516180360084089513b8b9a467a898ccd116ca2f4ca708a608acb16fc2b285f8a22717b42b550eb90fe459c91347898942444c3c44a77802e00740894a0f8bda14d453b811292bf283c4af4a7780c6019c53b4bb78b1a47dc50c8bb70b063702396c6410e5906ae253814906be0ab4157835d0f6e083411081ab03b6170c0319409022602fc31f90eb226106ae0d584a7029208341ae952d0f6e458405e80bb017e18fc87591310bde44eca479792a2c3129c0a4820d0442072c0d5835f055a20d48ba91610b8244ec8be849aa2c308340a4811300ce129c2e58113003600648b0835ca2eb044c033801b0032005c1ae952d032e423c8b0c7950f46571c24d513b8bda16fc8b087b68357129c0a4820d04421edc2498499035644ec2df85ed22c31e5c2b5513b8e8249049be9606a26344c4357894b0ad65df42fc879109ea007c8bd8498a26317e487987690ec61262875c69900a5430e30682c4a09f13f46244419a09e124a20bc419082d4266015812f01011bd639e86f4a09705840c84e739ce63a8a79dc1ed22753ca6238964291d31c34b2d445b86860d14474426d88b608f201bc5c904d9002601b80089d0f123ca1249818bfa260211cc03b047139762eb93768f6b18e43da4dff8ba25f1a6e8c1512f1d28f61739776901b0bd44064395872a526a513c69922a5278e09f95dc93c31744b7e40398c7200e24efc29b292d252e25e894a927b1dc449e4935837224d24ebce5d026d275679d81368acf17b42b349d38082426217cc2f92999274617f90c28187030cb1a49cf8da65c4a4e6c5d322e926f60d1955a935f0d4caa7499facc243aa068c4b501a1168e2e785a2933b002cae1499b8aee) (q (ReplayFast.packedGroup 6 0x7d417488cd080e28e25dbc28d2fd928e60188d7f1ae234d41ca90f7141f1f2c41348cd85ea4ff23dac219073e0974015838d0be217bc21194490f6a0ba45078d751a9235c469a849f006207d42048a3921ed1ed6352822f0b22163c333863104964ff210cc7b51b56354412e802b0b1a0ba40fa849f176e4ab40e28d3b024608644664bb7845e1a942c8858f049618c4333830b1ae51ed612e802b05ea1a9411785910b1e4ab49fe8d3b08220c341db8d730c9e1ed25cbc30d1a61283e185830d1a7925ce6a9911b1a7920de0fa8452905f0ad447287fc8d0f1a6432387810d750f06b46823d0c7637521acc0330062351a16ec58d0b7e1a1a12ec35904ba0b741e04687ade2594402185228783355411884ad0dd2355a16ec3590462097416e80af057e0e3425683c11b8e0c146dc8687073e36c2343c0310666031c6b4968d100e1f2cbbd83510956552a1e0c35904ba07d4057803102620b7406d87c7217a0c143748231095a0e346dd83c11ad608d413989731af50f061cf8db286b3097434382dd057e0ccc06385910b1e353c0fa8da50d320f04180824b04560d621e0c919095a1ba46d343598c62199c1818d70867736dc2cc8dac84bb09741848a0e84bb1a1c19d835904ba07d424f825705ba0afc19980c7061236f46da83df073e0c0459183c1060e20bc6a19125041a5b8457c460d8c7608f219dc68706b20c1419d8407172d0cee0fa803105ba02bc15f838d0be217bc229833b106620c441b842706de0c2418390bd102a1f2c6a182c52ef651cc306812d047a344c1478d6c972f16442c983091b5255cc6de4687881e17c42f782bf06c6109c19d8d51081e17c42f782bf06c6109c343833b85ba02bc15f8333018e0e340fa8b25060208fc58a833d06765dec51cd47508a5282e1068a0a8d0f0c246ac868706063522343c7d90d0d283e1818d7c9417051411049738cce09c413f97ed28da3422470c5910b1e483a442c28f28d921e613d8d6a8fb3199cb6b91028c1f3d7430782c48f6b199c3184687860e34c220ac11f00a90e2627e868686d736d418d8d7286b30c246ac4293861236d212ec3091b510936263817989fa1a3202ac4b306bd00ae1498d5f0056093402a802b0526357c2f885ef0b1a352c12e8179088e10c46c2839f075a109c6c882ff21f2310c2cc8d8882f309740bc8d4b00aa00ac1498d5f0be217bc2c68359047e071421d90f91b1236141cf83ad084e36442cc8cb686b30a4c6af89d100a909760bc8d4b00aa00ac1498d5f0be217bc2c682ff13a243e46c48d85073e0eb415282a71b06109c6c88d071b1a1cb43da85990a0e41dc65e424fa20a221202ac05502f312c46c24055849e360468e82e900560a4c6af80550016092402082450ffa0714683828504f2127c6c68d6f1b0a361c1ea947e80ab16342c9817903220152114c1452af501566c28d1d1a9607d42f8802b049e36041498d5f0bde16341cf83ad1b06109c6c8825d1b120154a1589731b1901562c682931abe352c2f88d1d03ea00ac1cf8d830bde109c1d68d9104ba3624991853b0dee055c1148031049e3604174838d1a0e04b407087c70f8a208c1b6836b08120ef46c38415049e360468e8d07025a34dc02a80ab07b2054c470425d8b321ed45af843116d505e61278d811a3a0ba4015838d0526357c2f885ef037a09746a5803103ea36141cf83ad07e6360c2138d9102ae05e437b87d90fba1fac3e4836d21ee102469b84151b0d097601582931abe09361d58d848057164c2c885ef0be200ac2138387084a0f346c2402b86b2164c1498d5f0b1a5bb468e85910b260e246c1802b1b0e10246a581f507222cda015c5910b260e246c1824f1b020a4c6af824d077a0d6468e82e91b0a0f546b7802b0082012c6838d4b04f207d41c88b2104822c42015cd1d049e36041498d5f2b22203c1528d8d1a0e04b4015825c849b09341ac8d1c901f0a9cbca472d8b7e148a1acc29326f6357a126c2931abe093468380412b220a946c2424d818e16442c983891b06093c1498d5f0e5a35bc1ac8d85051a203c02597570499203e1498d5f1b0a0a341278d8105d2031c6a581f516422c44bab8285001651fc6c643598526357c1ac828d1b091cb66c284b1049e21e46c0425d849e360413c80570526357c2c6825d101e1f0404084fd0a0e43546c4424f8526357c17d824e86b30a4c6af83910726352cae78d90849f0a4c6af83590e5a093c1d68d848e5b0a4c5058d5e86b30a4c6af8d9106b21cb4505c29f1b091cb61498d5f049a36121acc2931abe17c42f7858d1a96361414f90bf1b1216641ac8d8d294227d468e839f1b06109c0fa87b516be10ec59743599a960a4c6af8d85053e42fc6c4859906b2341c2df866f0a0e148439689d11a391cb62c68c550bda031c396855519dd1cb606c8b7286b30a4c6af83590c96386a1acc29305f6357a149c2931b0a0d641558151099512be02196f086b30d646c689731b010d6625783591a9512be251829286b3362c1498d8505620d646c087db0dce363a1acc35905b20a4c2c6942b1b1200ec31e8397047a201c40f84af0bda0bf468e855503ea14fc5058587098d12be257823306b20a4c0a88300895f052c149436189fa0292149c2931a0e36046c586e91b1a0d8427e96070cc2196c67b8d6e86c33614099802f04fe) (ReplayFast.packedGroup 6 0x3c1c68e847308fe2f2a68ed6fb17813456a6f821081230fec0484d13a392475a688d151209a4562686d37722ce603a685c48f1e75341e05e81169a0b192c17d8e1b05f6435485f82a30a45340e31b8283205d34063678a8e99ff1854a444cf786f21c0a678c64505461a12677c291287d32f639291589903442c3464c5580164792621c26107d530b60bb817115bd2edeb5c86b88b3f003495b4313976e167c21e8312984b43d41f643138b3e2edc189876f0f3e113c6364bb786262edc3cf8b38976f1e7c2cf83130ede10dc5ab4b9782ea2daa51cc1750e263c922cfc59f0ec60c4c3cf8b6c862f0c5c1f649738c8619048a848e182e25fa47ac8f248b3f167c18987630ede1e7c41bc435197116ceb50915701da16ca412c47929c1167e3b183130f3e31f21c1cc71085e2d0a189c3130ec60e0c5a1876f085e31c21c1c76f050a0c4e221831286b301949e0433b88da11845e7431dad621afa18bc3f707050c4e3b7876305cf10acb374285889210c459b425d8b2647aa127c3f303b509362e085c328c50866127821904ba00ac11785910b1e16fc2e0869f050a09341739119119a19b49e883ba85cf16442c68825077109361c6824d049e0d64173831d046a201c3e588050d16086412e802b0bde17043cc831312e6354c84f8407062e5f6441b4313871a0934127835905ce0c7411a88050d16086412e802b06220c4c6ac8d4303ea127c2cf430b8b22163419d428584320974015824f11c21e041dd83b9119a0a143308a39061635f43738d78947336f41878d74919b16442c988cc91c318fc2f785910b2617043da83bb0772200c3cc88cd88220f341c5480389621e8a3dac5910b1a1c9a18bc3171aa5167e22983c1880e427a18ec24f0b3d0b9e173824f04ba00ac16c82191ada5d941e0424f85d2093c126825d00560bd43fe424f847e091c127821904ba00ac2c8858d0b7e170443c866d25da5d94146831d06771e04393431d8be2086412e802b0bde17042e183b722321e6410882e91aa236ac0fa88e0849f0974015880d0f02097401588790cc20bd434f824d045e16442c7858d05d21ff4153923921aa093c6a4831d172d093e2c681f506762cba126c21904ba00ac2c685bf0b8209c4127824d04f20ba43da887905ea19b4a498d0103ea39544018d148f6b0934139859f843235b43738d68849b0ba4126824f1a9209c412e802b0b1a0bd485f8d77101a1e04a438d7e849b093c138858d1aba0b9c140827f1af63414a158d77049a14fc6bc424d871a35746a480310c7a08f4403881f04990f0618a8d32850b08bc2c8858f0781093e3da859f071a0ba4466866103ea0a14138946b077a28e46b283cf07aa358c1278d6694730ef41408db3079e0f546d38dbb049f102424f824e850b0a14140827f1a210a1668182851ad523363da827104320974015946d04d228e446683d522320eca51cca39062635b251cc27f0626344a470cb231666120c57c48cd9ace09fc68547b584ba00ac3da8879845e16442c7869f0c9618c23dac59f04e20974015858d0cc21ed41428db3075a375417481f505ea42fc59785991b851ed62cf827104ba00ac3da8d0905d207d41d68d1505ea200e2c690bf165e166468647b58c2a09c412e802b00820bd4128459f84320974015822f0b1e164c6ac859f100619846ab82851a02010402f8027017a1ed2401c25d0056167c10c8d5904e2221468082851aae3c3c3dac3151a61167e11785910b1e351c1408d570cc20f0634f91fc8433097401583c1043234c42f685bf061a35242b6925c84330f046a884b1078235443ec8d49061608641e0825d005651246a9841107721e5c3c087a287830974015822f04320f049569449119a12b420382d906b207d42cf830b04320974015822f255a5124256835905b2101c466859f10f20e343da877708b220cc85e901d1ace10443c083b88f6b1ed424e88028f6b1ed430a821904ba00ac11792ad289212b41ac82d9080e23342cf8879071a16442c68453106642f480e8d6708221c9c1dc487984e621e2401c7b504320d6412e802b255a0b64a248407045e12b4466859f071a28e4139823511c2200a51cc7b71acd238611a88e10a765622470c8070f960d0407047b584ba00ac1178219095a02f447083b92ed236e43748dba8b3f0e342cf8d5d046a2014345845308b2127424f87770f69233633387d911c20eea3dac7b71ae9167e138943f11990f0610c82e903ea167c3da8271078234cc69a827f0cce51b467f43c184320d6412e802b21ee1f1c85e8271045e12b41e088e10cce23366ae82811af50f061c683b907760f046ae83cf28ed1ed62cf82e904320d6412e802b0d4a08bc1c685910b1e233487b87c70f9242f4345901d1aca357433387b50c62101c32384530772127c88c8d66919b1a94117838d0b22163c69d8d331a6a08d433387b5100a18c4203868b0c8e114c1dc849f223234f22cfc21906b20ba4466838d04e608d440387cb147217b42df859e94730ba41858972919b0c3469947b58cce1b7c00a8cf104d5086610c825d00561ed44668a39172d233617483ad045e1a94199858f0b1a164c2df81f51472233417a8b2f05a60c342cc80151a7e4c8c86a90bf068a0a9498f89fe919b0c346a247b584321ed45db825d00560eb41cf8d49119a28e617a92ac919b))) (q (ReplayFast.packedGroup 6 0x7e4110424d99d633a4126933719d22bacb2b86c50e82123456f8d5f06de4e3467186d50da611448a388e1038a4ecc9d38c1f04d619e419f83ed0dda171c44e92d10ad94e9e16383f12ade22629c6d5f924e746349a9424d99d6595c3628adf0bae27144e0933703be357c1b7938d049a307c33c927319c64d4cb4e87faa4e7307cb2b8741091a1dbc4e289c10a5a4ecc36a826b07da170c2e391b920b2439407d970b24e6414a126c36f2cae12343b7913f07e209342e381b307c6098455e94bf20b246e4afb93b502925c2c122960705794e361b7848d138a0cfc19c8c1f038a56b41f8823f01da59e41d988e12f4d4e261959389196e1124665538986564aba9bbc67929ce16eca8b528d8bae01ec946537587e20f9c1f58007053a0a547f75361938a27042c3857f19aa338c277971524821644b0c8c4aa66f08545ec531f823e08826afc44f18f526f639e83e68657087410b832b15d626f410f83310b0a2c2498f83451abd4bb63aa84850bae5702968c0fb21624a52967c00b2f8126f610b87a113792a8e24294e0937b4b3c5788aa3043e0cc45bf89bca59f0cac575821f066203549678bf10b0a42ca967c21f06620cac575879f259e2fcc3668755068a52ec44e9141257d4b3e198923b8b0a0354859c0fd21664ea28b2c47f29c133e646988d710a621b4af94c678c4a18ac36d49bd8f3e2bca470c5f30bea108a401d16d23c24b0a195c7a1043e0cc41958803259e2e1c5a884b10f3e12ac2598b890eaa120c91d900302563f42401c21d1006064c195821725a20874a30872b042e1e7c4de8af126ea322c2eb88e0937b077c99b9165089e319a401c32b0f3e087c1988217137a2fcc5e28803095612cc9bb49bd86561e7c10b821d137a33ec57893751956200c9b049bd83be087c198821d16fe2bcc65685d708fe44f49c187f9096205ac4de432b843e0cc410e879f06562a445c492cf265a2e1a195d2ed0f3e085c10e832b25a2077c67c8cfb156e2bc267cc1df0f3e087c1988a71266d0cae3cf8217043a0cac67d8af12ffa2fc21f7c1df15650cae2439147057e0fbc832825706de46fc3cf821f0662085c10e8cf927121b341a292c311ae207419580fb020241645f55389843a085c10f83310f3e0fbc2439065228e0dbc8df8b7f19f30afc12b8af317e603f41a292950ff6207419586c50d9e49f467c52ed8f424bb45af8ccb042e2f3410f833116fe1e7c6664c31986249929bbc4812b994d8669a9194a5a34b445dc5337889e3232994c57b2e694c7e3cf8b88a5db0874976531b8cee139c8f3c34523cd4bb63cf92eca5f334d43fc52f78b0e568a976c7a125da2e2421e8cfaa5db085c9768a91087a2bc2976d55725da10f45f852edaaae2c22968cb09089e2fc2967c21716114aee2f98554a56f24d483f52af887a10bc67452a588c211ec675527380fe3352398c1050e61497e220844f19d1489e64e906b19d5486e0329408a41f03bcb68520b86de1dbcb8051f787e241923f7c0e50fdd47ae0d187372a6d33d61e283631a1533cebdd88be99bb119c1e24be58b8647125bdc4852f6d2bae5758be516f6085c66e91f7089233ca575d1eb19ba33d410e8aea99eb067c8f58cdd23ee33cc3cf8cf50eaa55845bd51fd833e4c928fbc79b19ea1e84a978cdca3d754bc67a879b19e611245bd51e5ac520cc28a5c5af224a452a8efc58701fa5c74859d0b3252946c613b8e14a2fb45f41804d439a86391a8bed6b92b1945c60618416a29f435cb66513ba7c64be2510ca210a525832898d57f2d72344288dc6cf29dd4466a30872b1471442e03385bf0bf215948b85105841a3ba202cc0230022016287bd0f7125226842248994a1ef43dc4a7842f138d43de218843d12613ec61428fb0a13339dc18087fc870708c411580ce85cf110c1734285850a0e0a616cac708922a0a5cbcc2d172e2a227d8cc6d18fa10f459c40f7a76614b407b4ef19de23f5c1838fb09e073c0c1cd8f569ebb16349db96f69e8b3d1416f8f5ca0ef1be43a2505f85be3e8a07bc00b002a03da80ec2df1c3d3ed616f82e5072e3c427bcc769084d3d8675182e31f453d767a282db1ea13d6625d84bd0ad604da79fc2a729413cee1ba83be9e731da48ec4f35897e54e2787d36104a13c1e2eb96d49deb3bd47cf82e51e813bd616f82db1e953a7679982db1e69395617282df1ef1381e00e934c9b87004401181912a7536d60ef819f229e5d0a6d4c01f294536969c682e905b63a726c8d5a71e29363e79f831b1e6936362c685f884f3381c13c8f389b1718bc39e802706fe1c0a6c4c6cd1f69361e00b800b032d36162c084c10a89360e85b938922a136060b381f29aff1a6482f4385801e059c1c24d7d803a003c0784d7b801a4fda6bcc03f031d0b5692f82d49aef170c2e083e6824f0ccc09981272ea935d630a92ae9ae319143424d6fa092452a6a5d0652cae0dbc3338d4a9adb1b748ba921a9ad71b3c2ae4d678cee309a6b2c755034a4aea3d2c6210f49357ea8c86cd1abb22743774d57883e4e9c2124d4b84d209ac3a097609a9306b4b994d4586ee1c0a6a1cfd704fe3d8269fd07113c11f960b987e520d134f62ed919883ef16642f381f69a770d0469bc46723bd34d68b389bd02d63972699c6770b0e1bc2698c19320960ed2168c2d325ba0b440f885f89a3b) (q (ReplayFast.packedGroup 6 0x1492903c56d026d479687886ba810f06bc1b783f32a1208fc0488265291e451c872808704be0acc1f481350b8a540a43dc58310f522661f88898a2df0fc4b174d7786de451c1f18d77059243d4a2e426585920b1c31880270e8609922fdc7210bf544a60c382490765445e64683eaa12317c41084f8b84b23e2a842c46714ad35ae19391d29aab09646ca95bd1efd343623684671791310639c8c4099f732341f44cf9a4ae40ea67ad6b3008a00740794ccd811a25e2665c42f088231ca656c52d286e09ac27a866724f92ae611f94c115720eca655c7f5142932362e590f52f79322eb0a930898a3295c81e8a24986308b411582b2985b06e445b90e52d1522562e6889497e71ad4a264bf1888a11241ab471b8e36538a048c18701212fae0db84910e822ee41d083ec979b12445e647318af61cc25efc6490a492f360db920b238d2f162ff9069225237fa5dcc74109225322579caf322b52e6632d93db21bd2bce24785c9238910a624781ed08512bc67778f8d06323eba4e0c621138128862178449179d0cbe6258118827704042bf832f02761bc412b806f2c21271624e84411f61270e217844914b9270631386da937f17440b98d0c92c710bc2248ad492c311042248bba8d2f1104616455f8a5215dc30186cd0c120784911876119f10326080855e816302c406489bf0d2e271406480b1137e086c19886971382084c4b18961178a1cdc2339149107620fc8ce887f112e460c5cc8bdf2ede19bc34085ad0e9e1c142d78d3b06c6457491c8c4b0a664cfa4e0c0c9016226fc10d83310d2e084c1a88bc517d627048a4469783be086c1988351280225bc22487ff1956236c34b879b195926fe05880c9137e270c4e2c2132a5e2fca4e1c213085e11045e68b0f1771270642088a302d926fe0ef821b2dc60cc244bc25923ba5bfa084c10900d90326058832b019233ac39a821b0662084c5ec882783be1c5e2428c3081931e6c058832b0192084c5ec40c981620cac67481df04360cc40648a7119d5032619580b104360cc40ef8717193a491c8b287f90ff62bac43f91691146300460f81a508fe1cdc10d8331068a27144e080c9078a33541b1816d19c642ccbb7969122b91c5e19580b123ca2c3c92f8c7a8193069439b86770b0e460c45988bb2162228c62881fb0de24f4c67140b18162032444b8827019202c43bb842f0e6e175c0d191490686119c41d883f0386426c8ce887f22ce0f14a8b93d5072a1bdc3398716904f03240588827112f1e6ca978af290530c0416485d8904f032405888271052225c3cd952f1959225e3cd927b2a5e11046464829819202c43cd952f26c1209e06480b12a5e1e6c2178ccc8cab0d8c66e452b840e17e2064c32b0a56327456f80b1104e0cc49728cd501922bac3cd8ceb0caa338cb24866f2b6a4a8232ac34521210326195852b193a2b7c0588655196e209c19895a1183e4b9466a8769138a27043cd822103da0324671971520b646e408785931afe4d92064c32b01622b7c2958c9d104e0cc43cd8ceb0afe31bc1a2810101922362413c79b244e4cda32ac32b0caa2b7a3d9c3451ad5195632a833125ca33543cd8ceb244249a446a88d70cde459c45184ed00de44dc0b78ce28cab4cdcaab879b19d514ae1958adf016214ac3cd8ceb0e6a19541988c6119aa1ecc57580d50b0a209c67184ef0442471c93d93ed032631ec5cb8e74904f0cac2c28adf0f3633ac2ab86cb2ed62f6493d819318f62e5c36e8f2c8f670cac4e289c10f66338c296905b09de0884087811124f6536c0c98c7b0b262e5c0138d5109a24fc420247b386620cac3cd8ceb15be155c2bf86cb1916335411081b724f607b40c98c7b172e3cb46aa925721091956195879b19d61cd456f821507de2f62295c0b1065632dc0f08adf0f3633ac39a865517b209345758603042a0cc42c282c319c6488c952834511ae4bdc86887d319aa19bc6b6911685871d843048a20849b1ddc21c86b706ad05be1a2816c816302c40b7844915e105be058824d02de32ac161842f19961cdc0d1952f2292119c67d883b233a33d2161c1a32d8e2fc20b7c449016105b6367857f0ddd02c619587a30656093464e873715be068c67489c51382481c058821506623184ad0916f19aa307c63d816d15d625d467184511a16425c0e2837706ea0b24163952082db1cdc10a833118c23354ad08c1f03da27144e0816d19c65c5427793a682db0d14367857f0202032445386ee819343643ea97971cb902c6195824d240e101c64e873715be068c2eb8ce9138626fc5ec81df08fe491c41693830fee1fe40b7816d10fe459c8b4918320724a8427683c9078a335438587070cde19c4037825b072a44dc413882919c61f043d98897020a020429580c9058602c2946cc810d09481e19591e48ab3181c39b86770af6460c27388b30a02219c2ac51e5a55e32da859d71509de481c625424d86565a241264c8b8b0e5f6c915928c849b0cac9c4824d21661e8c22491e517e207b48f6844119154f1688585caa3cb479457853a7a40e273a859d0b304994d86c048bf2a5a35c2c87250b3842a1124578980917e109369c4832b15be33ac126833125a22bac06a858524be31ec1b78d0b21662f62968c3310e820cac9688bd9036e07b48f6936103261cac63d9513172e3cba968c32b1abf) (ReplayFast.packedGroup 6 0x47bc2178ae9198147be2178a5ea197030c3bb91ef26222b0c06191ab031a1c8c8a893e71892432c3cd84630bae05aca72858d281231141b78cf91216259aa04d80917914c469d38462a55f1adc8f750cb81862b0c391879b08c6454425f91ab02d6502493d8aed042a0d0c9d38a5701aa161496f883d0f9e227c8c590cb20812ba603d8583262206fa485c46d2fd1118ea9780c30f36525c56180c323560634231872322a23124957879b154e242ca7287770b1a11141ab96e529122b42231c0c315864abc3cd8aa703be242c39194e50eee455c57485d30cee5b9c568948708c61adc1ab83472431521e62291ab031a1634a43904303e243943a184f92b6d4abe061879b255e525e2178ad6a55f030c561879b0e46454425f91ab02d649eca048ad115da085495789f8a91331141b78cf8a81307b4a434ac3aa5e50240618ac30f361104a444ac388822b0c06194e52812525c562952f1995525ea9780c30f361da40f691cf0b1a26145f893a718d606dc245893d24ae4d669ab8424958754bc9ac84411586030c3cd9488a6b34f9c56184412a5e030c3cd8c8519064e749ac883f0fa222841a184a12bf60ca410a929314992b163cd80c29587110456193e7158a1604061879b12ee2b22a45c86d20d95226c048bbca813030c3cd84412a5e2b22a01c79b13f14f9e06193bd8d6e2fc23f6c5790fd9089613a8224a3cf15fc8f342e79eb24ef2142c2e7050900de2e1803689d315e427444298ede10a2681c02f1a0535163b88d448617191c18547b58c821ed29f0c3a72ad137fe2ff8dfe947b18dc51e4b6b86562daa618d3e72949184e21886128bb330c42ec466987f619a2863c48d218d0b361f882cc939b161c4e649af87f226ba9e9c4912f494f162eb97ae841f17d4107523386a25f8a0bac175298515f62be94d69acf19e46b34cc3a256148a612c6fd109d2fae819967c9347175c43f9167249248cc0cc496184c20f8a19dc1ed0b1a0dbc0db848b2d920cec2adc7712d3d118e56b8463154d10862c693c9269a202426b81ef03660cee21087431849093e0f8853122f504f60d7824e818712743d180c30426086c224813d067625841a8818b0ab6077ca0089a323ae240c65249a38316169425f8aa90e0a328c33b858726721fe44b7455b86a2062c2d284bf15521c145e3873713462f848eb8be70c06161406a84672292426c41e88410b5621843e9855b0a864104b048bec93471cdc1a887050ba62596233909a92c3288cb728a548677086c19d835112c25004a4549618426258219dc441149504f622480c30426086c2c6849d299604f44b2818b07e61694993895d00de270c510842f197e19dc19d87cc92cb1274061813d1389158e819855482db19bcbf0413d8ede084c10d94bd0b1a5e0cb2b848d0e82532c0d786652dba4f4c1be884f031207541f5806b21ca17e483a8562818712743d180c312c610bc22480c3027a4e9c649413d81864f14224849d023e08840b68cc3138a16141a88741092206dc84784e50ab6331caaa84f7197e259406a85851342268c1a89041027a03ec03d907f2f8632fa0b6c351023e27140b6918b08ba2fac64992e50bbe32fa5f5d46328fa26844d1858d0e8206dc84793e1182a32342878beb2e754f860db874107e22ee4874826120fe457ca04910a82db163441f88412fa64d644518c930cee1d040db8cbf248205b466353c581864f1410a89c2a78b030c2248963018610bcc048bcea6b321fc9b192330b59030e24e80c30f4525963a887d0818712744b2811f044207b42c6876f091e17e49ac923f278a030c299853528064f84005818d2f1632f438e91971896456a9f0c58d0bf214d429993bf036204448e493e0a8071634a4440c383da1dbc24780c2a78b0884a0193c492cb12743d1849d12ca0884a4b8bcd293611249d389f6a937112452a5403891e07b43b7858d280646e48235497893a25949e25489a912523e0f6876f238e537cb2b53c584424f14a44d3cb1a154f163b781ed0b1a471c3a081b72789259610a896508924e9cb728aa4a74f5f4cc074965842a52244b293a6a84b5ae4a1753a788922f1cb4a96c6a3df11141ab4965842a1634a12819b2d8e16348f79425036606e424696c908922a944b28bf12cf254340c6967b274e2f842878b9aa3df1234b6488fd23dd5226a4498090d2d522e2208c68a91308544b0516b834a45ac81e44d38e4a134c8a840c38b1a17e40618424a46b48d4bb854878ed21634391947f87ea4542a01c58d03da1dbc2fc852f0a62123c91f935928c606c401391c500ce423ca01947d8e4a135aa3dc3a522b149d61ba9274a8eb25cc3415463831a5caaa2ec7ef02a551360c19504a86346e427b90e4a3df1dbca0e848d0b1a50940dc94311a96264426c91eea863595c24683f120ca098455e542586de12343a0913f191a0fb2a0ec58d0a5a46e49d981ef0fde5a8c8724cf98ed230b467c40c98da20322a0accbd0c614fde3a19708a7e35cac87253e18b1a442c65e96a4a7a706bc18bc31707cd4f460dc825f07d1108684084210c614e9e1aa823f22f94e2699a9056a7070624b955361a46a31ba460c58d11814c362c2930ca08f5e8c823533789ea4162957c0d50b0a4b7c41e9148a54b019c2b48d068b4f42042d352698d9e332292fc58d244f5ae4879520b809e)))) (q (q (ReplayFast.packedGroup 6 0x30c05885cf0ed203440ef81f9093a0d0c236976313f20fcc4ab8a31280e021c5f8442f83321e6c21781fd018602c42e780d103f24de46288a570ff211a48b593a5280221fc1b189f917e20d349228a310e0a0feca60442f83fa290406841fdafae0346a9780d0834315ec33b890a81a3034410d81a10f3606620d0c1fd154e06842178bd08343030c05881a10e0a11045de80d1033211145f18bf10d6e2bb42248bc906de45bc5ce83430cf2483441f88a117fa1bcc376845d0aee1b14470933f17dd112639b930903461ef45e2923d117e12fc5ce8697254111160b981990eee168c9578aec83fb0854068c1990f3607f4068842f04262f420fecbf101a247bc06880c30162332c1a1819903fa2bb421789a515ae269c5e8887b1df6330464a8c45036e1114b24903b0cb6495c2f6933e888b3324934855c83fb1adc0cc41a18bfe31aa068c34303321104068879b0342084c5de8bf1188a0fcc1b7879b0426259c4b481af0ed212742fd808706be2e7433c8d952e0e3f5a0d0cbf10332034424e81a108ba07f493d822083fb06643cd876908822ef452681ed084a1adc17882f721822bb20d0c19901a21e6c23185ff0ed2110406181a124f62a9c512817312061284382883f22de21fc8b39377173906860c98bbd120207b48e3848b036e3c846a9842322160f4c2e540d197e203440cc81a104261e6c68641a1833203444c381990f3606820fbc7372135068606884630342084c5e441a1833217fc2e787372136128441e86b7223e218457680d50b0a151c0fb854481a32fc406881990f3642140cc87690d6e1e6c57686b308ba119c5e481ed084a531c17b90c0833b1e6c56440d181a20664231940319164102068c46317e217fc25080d1107a179c43081990f361adc57680d50b0a151a068c1990bfe128441e883f223e41c48b381fd02e6240cba18dff20d206fc388819d034201ec3cd80d11916263a0fec83f10fe20f4430911f0332173c0fe92450f361adc57680d5237a16142cc854483fb1e6c5684199ad0e07f410d819883fb118c0fe844508da5d8c4b14445833207f410a8a20833307f40cc89c283fb07f410d8199089207f4439898d03be118c2ff85cf0882292c587846d14aa1cdc81e916b105a1fdc1b18a2f20e20fec2228ab906ad263610d8a7a90e707f422481990426086c51141fd90e6077c2248463088207f44c697f90b9e2b1c2368343235248640cd8679227e2aba4c6d7f915e907f60ef844908c611b4b4a81fd0ff242c48b3883b131a4524567498d8b9e05cc8fd4873acca11240cc84630bfe110443996570d8a263410a8aa5177605cc1a189030e0a2fc48b78b9b0cf226fe90688a10dd926365258bcd144521ce224819908c621cc4c689bf042a2f1a4dfc9bf08c5263610a8aa490e727dc1a18efb14a91a5e337938483330d040cc413b8d9e04ea0ccc19903be11b48d3896e865b161c94b43258a624cca0ccc4632cca11241968a210682084c2ff80c30d2e06dc3a08491085e2fc44e2896302e6240c382887303320fc411f83e707760dc40c8804d007e58ac65f86770b0e01ec9ba419982e610bc60a8679033248343f3883f114220445fe97e7064a1bb2439ccc70afe1b3c0808873182a0fc45dc8eef1b624034130820724dd21ceace81988d2f10bc4b18efb19250cb61a08441065a2eec08f85cf0d2e2c3c5e3873708ce128441f887f0e9e19bcb7f918317362f841fd976f02322fb42bf81011ddd1a5e562832d868607b43b7848f247e084c08f844101860cb45e681b70e82471c4b58ac70326442c0b985cb1a9a0bc484b432d83da1dbc247923f0426047c2e780c3093a4f645f890971a160b241638baf065a5544567898d06ee0dd40b9869715de32a4a908ca32aa619dc2c38c6110e606fa577c98d0d9e15746528ae71212328a573c57f2635242691c924323251a5e567811f08060d7c6068f1500f2502ca5494052fe50cb61b18bf1058e0afc2e787370d2e0dd4196881b834634ea196c7371212119c8a48d3b107620fc0cd881b10fe47143a796ff230603ec3378aaf15ce0cb49b286cf15dd1a5e34b8efb88ce322a5d7c5ff175e2b3c635c17312052ebe2e789658e6e2592574cefb1df235d4abb86da958b127498f4903a25a16ec98044638162030e06184632406240c2208ac5043610bc5214ac595d21cd45d78ac495d310bc06184411206118c901879b18e5261e109879b1449242e36586f1113a219c8a09092920754bc061879b08c6480c481844104362932481c46301861e6c901890b03be11044c389031909261e0618463240631ac3cd8441130e26140d7893d0b1a2ba464493f720852ba60618463240611043cd929d19064e7448583512d69242e061879b12162ba2635cac51e5231aa865c5f5267d31ae2318ac50436030c9018c6b14831104b728a40a0831e6c52b4c6b958a0d44a0080c308c6480c220879b18d52b16562952f1216030c574c463240611045de4ac3a60e1692485c21308c754bc21780c308c6432c5748ac30f36175c8d5816b12162f42574c21501862b0c3cd93e715da432c231872322a212fc8d5818d02d6539457491ef01aa161421792df134a20f445a87e30f9e462c9ea8e5d26ee410422e819b192a305c07d92b695d3030c561879b27ce2bb486584630e46454425f91ab02d6) (q (ReplayFast.packedGroup 6 0x45aa9cc58d237130e68238c38aa6f149c2aa53e9a7d202c2a98c5bf23712b2657a844f159154660438ad3087a2b82a21c0872885543e0438cb1087a335aa82c08719be10f46595503810e324421e8c9ea9e70ee4b1383b6a58b122c96254e5810e4c2464c54d7810e114421c8cb8a58b07b496249bd86e626f29dfd2bd12f149a68af94c28d8f15dc3635209816a49a22e6c5cd2411481e90393bea443052c91054d383725baa07bc0f7243123b619988ec96130cac58440e1851e0382a39d2031b0532fe2a98cbe905356ac4144265845e0992127c01f049d50c625d9430870b00741c2519fa33e15ba74ec49d1abd362e3168d8a9cab395474e48ed84ae23b2133c2490776011418041b5a8e6099c0da91c4924b04144924bdd961a021c5ee54d1810e2d8a676cced010e2e2a214c231045e10a44ca4d4b891a352aa66c3390dd9204e40988bea9934cbc33e807d1176204414354c38d325db2915c58700f621fc91591670a1a2732481c73725b521de0de85951205219633b85812ca5061e1f981af030e024c0ed45e790ee179c4324b19a9862c6403e8a8aa98706f403c8b18a5af1d543b08b60a20f16540438173220d463603d96228237182c0d2873702364c7262bc1e716ad2e0e5c1808719c930de5ed808716152496398918d25ad117e22f89248197315c61b87f501954ace97592b2a96b018482c54a98b76460aa53c8c32945529646191d72947027ca4dc05d00c2423a69ec5d70e6a05d43898d3ca92f021c2218b4097b310e452c41c18ba205cc0e049b38436280227dd37d0a3213ea4a0c9b3010e2502584cbd9010e2c2257fc08715fd522652c80871409521e50f808713f52c0e5e98087160528265308087141151765a28a95032628e28e0c5d32381516e2c2858719a1516644e86ec9927324c5e39557195d50ce9a78dfe8afb19dc2be541583be2f2a9dcc61727715026366950ea80b17c43d54925924a516465053bd86621c4c5224aef8b1a2bba492c9252779500e0cc8cd688935524224540185660984a3a53e795ce2da22acc6cf0ab14ef6a2d8bc0a22b5b0c88a974aa49b1cdc9265307893a4c1a9d2d6c3222a5d1a9ceca7d164e2a1a9c9c087068e0d444ff538589ea49f293cc57f24f14de645086f28a2319dc03d85870a214d760988e2ca6b3120c9b54dd7825604c46eb533b825e399298dc0d31b694c46b9f91152dc14c1e0438d5f14f94c0e0588b6aa047141c81153018e1a144a96fd2df1cde04bc77c52ff805e0a0c284948d1a054b7e09481211d7d4ade95b8e970252398a95bc121025e3b62957c2f5217d4a7631f93170cb65c8455e4dfd8d3237f21eec3db07b93c3e34f82f50c963c3a94bc185235504fe09f933aa4d335f40f952438ece1c0c81d42538082094a903c4bb097a481a91fc69f11121da41684839852220e291ec6f92a8948860ec935ca433002cbf242d385b20b4a90bc5c92e3d47be0a593b0a39b133485651a7816e0bcc9b348b980ba22e2078c2d901e145ae87d87232645441e5cb8ac08d431a8436c46a38cb61b7436c91750d46415488347dfaf9e1f7a891c52d286d1a963529302a233073c2e5510f8cb643b286ec39f0e05434e6218b6ca127191486f5085836208425d7cbaf0579038602094a681bb22dc1f4400181ba0004070503d822a40f488750418e1a0caa81ec06302293bee27e84de9aa7047c0894ccd85c23332686c69905e2222416887690ede45d435d44cb855a132a67ccccd272650ca666c0332245332e017945f1a0533260328d0687bb0f742e54cc780060202660c64b05f6386a65fc64925fd2f7e35c95f117bd2c664fe8a7f00f62c62654c10116d111ce6548b5708e62d22628cc5108c211bc5b14ca988c2119c5a34ca5868a0d0c5034c6b8d9a31aa353c6a72f19328e4f98ad900fa2ab2645cc8b01fa04145324c8b943e04045eb4c6b8d9e2e1207cc69f223a03e416b4c5196ae11ec5b74c438e1a2daa612c6cd15292ff60f3960a97e3186431386ba97df021c301860519bd2fb665b870d19712fae0438a1f01aa2f525f1c18f2ee6565a5f0c7a103552ebe01e9314975b0fbc5da4aefad72479255cc2d915712bb624294b52d812b162c38c74957339dcb5c90d294834f849e44a21984a45624e2c58d17d5270e0fc931e934f2b9c66b49a5959a086c528498f8cf247324c6c987145601fc530498780f601e460c496998c216ec86e42c38aee0b0a4b3c20720a9258e0de822092af42049ac488f91aa45a4447490b80160904666490588f64bda481c193223123d60ae934c90e721cc91048f3afa62eb2439d7d311a91db63688579020253ca34bc087043a07122d1c0d5183515763a18c428a8f1cdc0d18cdc88c70dbc62297c319f1112645b9554888b1c143868aa90161110629693b328b910be1b78ab8864b233c2bf921684b70754b9c41fd92e61a120d3c76d29a6062ca0a419d801a0c920ccc5870ea1030e12d80c281a31c14b1d40c3834e0f22043c0c301a202c4bfc952f17e206643cd819d010e086ca4b419d81a211b41a181990f36067406180d1010e086c05885cf03be50044ab8ad115621e048b7419d8332021c10d84410339021ea9781990f3607f404391ee83fb06643cd80d103fa241457641fda77a0662043c199085e07f4220879b149a31141b788f511e6) (ReplayFast.packedGroup 6 0x68c97281df08fe45944168c2718525c9c19545758646085c486879f131e15d46078b908aeb0c8c10b890d0f3e263c2ba84b128ce279c5ce844f26fd279e0d18c3525f230224c7ccab1451243610b8575064627f458993a315ee1e7c9908b1e8aeb0c8c10e8217155629fc54b879f0fea2ac2191c90d0aea085c19189e7179e175c3cf898f17e90c8e1918575121a279c3cf8217087a29545e849e78646279cb2d890d8aea279c10b821d121a2a9456a92910ffe236caa6879f15e924362ba89e7042e0874191890d0f0610f4b21490d8aea0874191879f087a2b5a39cc79f159115d62ba89e7121a01e43cf8217043a0c8c2588739067a1b3433c91dd09660334aeb8fd90d463f5a39cc07920a62fd22bac9f9121a15d4243879f13ce085c10e84b12b76275c4f786cd0e7127e64f3890d0aea1e7c10b8323090e12c4b2d8d3d2bd9252e1b7959d1aee0cacbfb83b4921b15d43cf89e7042e0874191890d12962a944f8c1df0e6a1c5a4a5c57513ce0c8c25884872b7608743cf890d042e252c4f78a9a921f0dbc8a39065237e5d6cbae8570921b121c2588ac9121a0dbcace90652b76243c6bb940b2ae60ed24f3c2170646279c4f88a23087a28724f8c32313ce1e7c10e89f1033e27e452e8bf714f527e610e89f1157610f452f49f193ee10f44f849e7864615d44f384870f3e085c25889f9144a288c22793971432291eace832a93f30c8c2ba89e703be1e7c4fc8ab714f527e6191857513ce067c243879f042e087425895bb13ae4dac4f7cd7706de567483283b5148e4d524f3c79f042e08744f389f713f2121c25889ed06de5674add935506561214ab4488f95ea2b545938aa48aeb0c8c25884b30f3e087410b888f0aea0cf403c8217043a35545e485d70cf229247168e1d1fae2f0c05280cd2bae1a8c82b45758aea5e744f7488f911e5994567488f911e2a9c54e8b7f15a127ee9768bb8934712ac7e8488b940a59445094739a586582c4d188d486471ce43cf84b11aca12ac10e821713f6222c03c833f042e08748f1832291172a5453e8bfb01fa1cd415f888b228e2a1a6b2c4ab09621e7c6b2833f042e08748a5807923aa478ea96822923bb12cc71651d5843a085c8a58d65064701e419f821d09663f4476f8e2d1faa049474f925100be0c8c7bf4d65842e08744fd47398f3e085c10e873916a64c945424739ac46475439c8d6523c64d7c58551d5952a2c34b19847f227a1fe48b3916923ba4752976d657287e471a60bc43d182d07060cf81c10ff12a6e5bf8a9a948f35d45234d3dab3a34f20e0d167038127ee4fd8a1114264bb44f24c0f96fe303a9bfd2890fea235469a8b8e995728bc6558a30979301e48298bc894ab1b3439a937e8aeb295452b87550aea286ab32cab515e92a9e39b8aa7156b09646378481156a5f2446a4aa7873a2a9a9bfc5d70cf24dfc961532596aa1d5450193a3264a2bf2b2dc07920a54d462c39350982f2dfc60b48038d9a200ab2ac76f21ca10929d8d0ff27614a2e39a870d2d524a2ab29c5ef0ece1994be743838e520e0ab28c9e52aae27ea565c249001a594254fcacb153d5946a3195c2948710f42278a42ac872b5c5bf8a9eac6b20443f3482daec62b3c39b882cac6709645aa447d88fa11dc57e562f96c2494c5b14a498e6a29228ccca8716c62cdc2eb92d70d9a1c3c8cc56279f423f8c1908ee0ac47284450991e313c93f367f084091f99532612c94c8ac3f17d417f8554ac2b15b42b784f521d958460268c48ac1b0eac8ac5051a3f6414494a560b865642d495c96cb233542d62e790b495932b2454a560988ba5d2a69ed2b9065532163668d3c9907320cb4c8c849813077c2278a7118114cb658f89fd15ee4cb458e49e994fe27a45588a9716fe2aba829c1df20a54b9e97387e0a0a703f42eb9052a6d7113c54c8a4c95372a6c2278aa493db27b422789f6a2972a0c4f28a9314fa2a543df848511b2452c9b549ef944a286c8f18a22911f27e44fb888f13dd2fee5498bfb152955160f89544abf354742f88422aa8b0074aa24c89991229345738c82911f223c4f355f7890a286a8b9c7350eaa1c3491b90ce911f06944479172a3c7478c240916911aa4a2aaf9c4851e0d57b62278bbc97c700fc5f155e980420054006801d11dd579633c833f1fed5776300877a97f729f43df8bfb2e51359653e8d6515254d6654a8a8526b22a4a8b1c1a31cba458c1f255cd959241ac56743bfa7920efc9a655c3acfa45f24ebd16113ad4b26964925eab835b24121824127c248f49a48c2d07cd56ee1be95baab6f01a4ad745d9a7c21bf42ec4d438cf2350aad3c8b70ab923beb6488ee838f067c0e355a386020b2435c54e38e3a538aacec36f07c6567400d95e4ab3b451c16482c706de156c6bb83b3076a06340c28725133d35de8a382c72d92092412588b71aed49a69ad855498e7185c30f926898c731cc3fa8c6295972b5c3fa8acaab2f1cdc62f5351869e4d42abad51d0f3120b6567882d155d55ce6ba826aa7f70c1c7d94091a0ba02449fd4d4987520e8c6a4507daa7213dc83e556982d644baab1c903193d556e118822b0769554621c8a5c8e8b554483b87450dfe0ed2aa9c2310c3a08ac3178727076955463108d752821553e39d884eaa9712c4b9151eba3d6095c9265545858e355aaa0cc550b3e))) (q (q (ReplayFast.packedGroup 6 0x1c562c683bb23ae569498a809f0372579a2bec217095606ec3cf89d7043a4f7c38a858d02360c8c1a984b11202167c62a97a1022624341218241031e22dc0b0855d07c646fc1f3828f05221cf4291863120e6252c2be8437233124364c089ef2532500415e490186460d4c25881bb0f3e275c10e93df0e2a163408d884f22b21cf43d286fd0df60f8c8df83e7120209041478291116e148c819928324fa2034486894b9486113c21e8c8916fe2eca486c1190afa222c6c88127214524068ac898113de5294ad247158376046c19183530962121cb64821d0c32167c62a84210bb3260412182412b4e28a2210d6c9084256042d0967114ba2f8c2ec4619ad92213c8ac86190e7a5704a9e90e927e226020ddc217096206ecaa9879f064608fc38a811b06a6275c10e84ab04cf099c6ba95772b0a52ccab7830b17e6503407c89bd241e22da133c23f06a612c41dd940d1a62561c13341bb86460d4c258879f043a085c25581ba8e2b046c19184b10f3e121c10b96c90e2a0dbc832916f228e275cba2826104be0b1c42dd56f0c8e29740268a288e2b0c8c1a9811b0962087424382170f3e06ee395832b0e2a113c0dd9397177a216c5264715832651743aa8715147228048fe8afa8e2b2a0c4f28a7d0e2a12149b6457d94022bec5418b3b0afa2cfa0ddc9ed1591046e10b89011296046c4168705064608fc10e835315962604a3e874502d61e7c0dd4891847e0d4c25889af2bce50ecad241bb837610f454f92e1192a2efc5bf8a4e837706ec9d093a307c920b61918353159612c411f821d22a250444168621215a26ba3a2c58d047e12c41d994f123ae0594af389ae83772a149ce8a948237085c480832b0f3e087408d92b9087a2a7a08dc11b120208740b5879f065617f40dd87050e8a4e8c8964745952a267489741bb9202252c10e811b28164e3c0b584b1064608fc19583b513d25044b9694c50c32579caca894b120224345a3411b9202252c10e84b1064608fc3cf874503760cac2fe835307660eeca7894b12e5a1c14abb85d9002e003c0b381652b92172c037809f0bf213942778527023610f454f817323d2067c0d18bbe823717f42c5888b1122046cb17875b13f22c1c586857f25f527e63058bfd2929046e2c58a7d150e2a142e7811a912326749558b5515fa22445a3499d94fa2a1c23a8a849303260400695c29297240419183530962087410b879f13f226744a58b4493f310dc227919893df16348eb91570b3e5604abe97a105ae394a4cec43d18c62eca480c21d120225ce191823f06a612c44b9899d159626bca3a865d0cc2528c159499d864608fc1a984b113de53144ce92bd296527be11f86d728164efa4b9c323047e0d4c4b98acb1302455c8eb84cd095640c452e4981a59245f24b9c323047e0d4c2588973298a0254ab886151aea34c4a584973847e12c41a9879f0dae502c4bc867f0a32025469881910f6a41dc0ae85ca920312ac48084b106460d4c4c0821d12e62954258832306a608744c0890112e61e7c10b89d72bbe0cac86a8a19089e27bc641939713d927be12095452c3e2974ba989ef002e0bd46ab49ef804e027c0b28a1492e755c415e899d262a2ebc30a862125d628bcad149019302085c10e84b106461e7c3378ba1146211744b982430d06197432f89f906562864227890092e728c44c08ba10cde085c10e84b10f3e25cc22e832b032628b4480c9ef120128c64c08ba1042e087419189731462090c52386830c425d4c1c381652bcd29764709269083d28c61918353096228c4ac549738b1a4d348ac89732bce005c9c74a31ac0e188432e865f0cc20acca158a2f013e005c02e83872bf24df2517c00f007a0e1c4708554920317f448095e32f321d324a5cb351506252c59a848315f52606255832306a612c44c08a2f227608749e5858d27fe1e7c10b89d7083e295c87284230ee2213c9c793c105ea0ad24c0c4ab064628c41208243065612c41a98a2f27fe1e7c10b89d7043a28642278a57149213c44c04a5781164332518c21d03261cac195832309620d4c51782b5145a41ec3cf89818a3a12fcbcc8980945f12ac10e8a31145e29569e58a4785ea107a4f6ca9b13d928be19184b106a61e7c10b89d70956551451795c318aa475a518c323148e0aa4120822b043a0cac340867f0cde12c43cf821713ae286422784ab14612926aa28a28946355145188a29a102439451480269433064c3958a190b9e28e49ac8a7c948f12c4191879f043a0cac0c9872b145a19bc523808b1461291e25883530f3e085c4eb84ab145d28c6279851f097e17f4bcc9300945f1a0433f96c9210225e404a88ef21ca28a6211838112ad2866395945d14022bec54193a12f8928569e082ba93f34d348ac815d211d27be572928a93d30c8c11f84b107760ed493692bd105a412a4f3c4812bed263e52b847f1449252e94488d510fe459c8b491ea921b0c8c11f84b1077605ac9a0832b105b0c8c11f84b12822455cab34575877605841da4323864615d458e821d042e2abc5cd879f2ffa30aa2bac3230aea20b43cf8217043a275c4f4890d1296305c21e8b92929712c4243894b173a113c9cb8a47171d252e25884872b76252c604490d94625ff450a482d842e0c8c10e8a7f0f3e4cb22bac3230aea30345178b1d0e6e087410b8aaf1736) (ReplayFast.packedGroup 6 0x77c0cf8077228628fa03bc0c9043e0d5c4ff844f146612242438a3480e7244c0648357010e27fc10d8a8108e2021c489835701962ccc2188b25033e246c48b838d08d22ca4166972f2202480403b807316465f4c3fc903703ca078c9eb446988d21c1404385d7033e247406489ff12325f0c1a1846d274a4e9c84d8b2d16461ccc2244469a2b205acb9782cda2ce20fc3f0919d2162021c1ab80cb166610c45929201164611a4b9f96e101eb0c3492640cbac624b3446a870522ce30f48ac40c9819203d457c8697019503d610980cb81960d5c3bb86be81970b340e2808701ea1ff45408b2901920d5c3bb85df1646200c0658491131d200ea9983568ffb4c7c166c0f501920d5c3bb8217174e2be425586bf06ae113c5cf843d099a455c8eb8ba30752297207ac0f50f3e071433b858706a206649bc40f586ae19dc2c380f510062afa07ac0c906ae48ac46a980101972ec410b81c5010e2cca064c0c9038a1e7c06481c5043a03d40ef80cb019207141ab88b112fa25ec55f819f089e30cc07e81fb0ff2459c21e94e7188e0b343fe48b181ea077c538835681eb03240e2835716661d5439a821d2b7e2a02065c0c9038a087445883571242077c0658a71187d032e49088b106ae1fd455f97d30ff24a5407d88b106ae1fd40ef956d18b6228406481c5023e1ddc97280cb20b6415c2588c5901ea1b1450a94ba924322c45918a812df22cca458c0c93015121e23f84868193047c04380c91b822ccc2adc55b2a562c8a2adc35703f21274043978308e3110c59040c9810e0d5c0648431164903261ab963111aa459c46c9125116211c446d88452cc61ff446b886d088607e4490819b034a021c08f858d12324c1c48e8b21164654240c594dd20ba156c0488cbd2f662ca406481f10b4e548c5964921a6560d5a458c471033e54a44584913865607140438b2e8227442c05d8067022522b60438b78862f1d040d7858d062d20be4c1808712410d764b6808712250b561179356831306242c688ac8313062425982d48313062430a882f04360d7416a49f9889610cc21f8b56905f1e0435b84df22a11dfe5ca808715ed0b563a186210c3e06240d792030b1a27e4a398a1921ea0fac1f4925726fa172c41784f90efe104416a477f8c4a188c2c68e77197e45442d2877f030645da50cc1af0b1a43d44fc83f70b1a06bc92b937d0f0251cc30a858d22b245440eb904d110e154c91f9098942b2854091812b1d61285677781311ccd27e63c086b7035e16348ac915124ae58420c4c18913df1e048ac49ed8c3e4fdc29c49e996de121458049e785b639c42cc8e9493af0ba41718f110b323e8a4d7cfe91e3216647fb49a385c63e824cec0bd25ba421c2fc498f95de5ae42fb94c30d7526061d3947a92e71914857494b83125962487c781076911f60f882c71ef111d623e8b5508ea2c32486d071223e5d0ca7c8dfe9203077c987939a8d8f15dc36386cb113a1baa448c5810cf644ca447cb7b10e107060e0939a90ef3d649c4411b843e046a43ac76b2d3d216e026851f2b4920b607e8101160d1d1671d838f1c0903ce00f801101e656aa39cc9e7131d046e3d0811a8e2f1b3423d8fe28e2b41e46b883ba8bb343ec9f1955f22a115f60d791ff06de451ca8485fb22520992243c1a5186a5d8c3fc97d30655120eaae88b28843173c389817710e90d4e2eb918e865f0e4c7e34323affe44f2133d5b122c20cba0dcc62918e5046e241821d0646046c10b84210f3e12ac0dc89d704cd06e6255811b0646108411f835313022b2c0dc42678962598411f835304cd120e25883230236085c210879f090e0dbc8b791472cc241944eb9745058e098412f890110b5046e10b8483043a0c8c210823f02360d4c3cf87150afa1634416898115961c943a285d9112115f608d871519260cac2be8323084208fc2589309236a1ef438288bf07764a84a05866f13d2531238ac88f159d17662ef8c928afb046c2ec8b61042e2c2c10e8a930f3e15f22ecc11b14221084191835309621e7c10b8b8b1616120c243914720ca5d6c242959e890708744b984218842046c10e821709062b1c6388bbb033e1e7cadc4483842e120c210811b0bb210d45e745d98906108408d85d90f3e10d4bfe8cce8bb3120c10e8421023610d456a457daaae2e2a241c11b08422d84258832306a6284410b8b0b08f20d144d144218bb2085c3cf811b0842323c52589f1177510862be832306a6120c25885d90236108230cc1710bae4142210c735043a121c10b879f13ae18645528a2302e231741a2832b1faa3c542c2842117cd186639a81df0e2e2acc4fb457d843a176410b879f023629ec39c8bf502e2067c97393d48907176410b879f0236087430c8715158e31a45dd84832ec615f238ac11b0f3e085c2ec821d0c321c545528bc702e23974ad987e08e2b57ccae64619995e323c57a93ad17e9176608d84b106460d4c10b8b0b16861e7c5c58a1112a6253c38a8735090e0874549819f258e31841958b750c325c9c2cf8c550bb11c5608d8b5316861e7c5c58b0b043a2a4c43b857dadf20caa0ddc3451fa9046e191857d047e0d4c08d81bb1596260425581b9a8fa08fc2c683530962087438a890d262a51d4af382610372027ca88490da2ae13341d483e3237e147c14e851c92035984166890f026d)) (q (ReplayFast.packedGroup 6 0xb646d440f785b203da599d20f00e52cc616c8f3e965f0b6467f4b2d85b24b624eec2d913b92ca616c936685a30b641684b2785b235f21c2c2d907092c9616c949e96470b648a9468785b21a1a18ec2d906391b5e36b807296430b64bb24a2785b2289a586c2d9262d2c2e16c8e1a960b0b6485b496b85b225aa244c2d909112be68e1807293eb0b644fa4a6d85b229b257ac2d924c52bbe16c8e8695cb0b648ec4999933201ca56bd75700e52b5616c92dc95a30b64900496d92da01ca567d5ad00e52b2e9b4807295930b64ab24abf85b2572a444c2d911112ae616c95c492a7254c039492d925a01ca55bc2d92a152ac6a608072955f0b64a494aab85b25282553c2d927f92a9616c92ac8d870b643614a9f85b243f2167c2d9059d2a7616c938a95370b6485f4a9785b242ea34bc69700e51abe35780728d5b1ab403942ff85fe01ca17dc2fb00e50906120807284930924039425585b20952179c2f300e50bf617e807285ef0bdc03940ef81de01ca17ac2f500e50bb6176807285e30bc403942c9859201ca165c2cb00e5039e0738072847f08fc039425185b209421adc2d906b51b0616c86c08d6b1ad403946b38d6601ca121c24300e5092e125807286030c0403946bb85b21aea1aac35500e5038e071807281d303a403942c7858e01ca35bc6b700e52a06431854494f706dc92b4a5f957245f40394a5ba0e250ca076c0ed00e5295601582db05be3582527c36f0769279e4f382e905b6376a526ca4905d20b8c7cf4a499d3e0b6c74849e79bba0b8c70f49d79b4a275c4f38e728477171c2e28cfa805f00bc11d42d5847e0fc41d9423ba91a08ea009c01305a915f6009857c9453004c5144a4780262922521c0132ca528fe009907c9473004cbd84a3780264fba048c013012123be00988ee8893004c2244a358026490a3efc0130fbd037600980dc9467004cbe74a31802642124abc01312ad1106009844088c7004c23145a78026169a127c013049d24260098908945f004ca0e433b80260cea132c01304c9288e0098bf29433004c6164829802620a250bc01325a127fe00990b28fdf004c3f749eb8026344a37ac0130de9275600993b4939f004c99a49c9802649fa4dbc0132c9506c600981b09343004c52d499f8026431a4ccc0131861263e00997a8930b004cbc549838026273a4bfc01325a925f6009917a92f7004cb3c496d8026585a2a5c0130a95254e00995c69293004c9b2492d80265432494c0132a4122de00988b69243004c763491d802650a248dc01321c9246600993c2922f004c91c49138026312a3b3c0130ecd23f600991c89163004c8e5482f8026465a401c01322bd1ff6009899e8f3b004c840478d802641fa394c01321051afe00990428d2f004c81d4631802618c2013c013004d18be3aa87350e1a48dc62f462da6b638a2314c0132ca9188e3cb91748c373f6c1cc8f4a8c2b171c28f45a9889a10fc5b6458f97aa021c582455b8026170c03190e52142009a295d0f507d112f66cc910d1a9912ee9e685a8894b3d241758e9a890f35a42fc445b9f4e0ba474c4383807e5c12116c087125101663a0822d046212440db83ec804b116c012822b046220bc1c180590f02033a1c1c059004a0e0c417445b804a20bc22d823104561ca44af445b804a20bc115823108b510ce117822b2b5639dc0394025823601cc0128487045e08c4252841f089a10cc4d044a5890e0094317822b046212949e6895e890f121c012822b0462129422d4487845e08c420f8025023601cc243844b1251121e012811b086601ca22dc78112bd009608d8073004a25fc22d879d130a18ac11786250db20b0423d8d8888b7046c09bc62b0c3a1aea012c11b00e608bc11584a9094a3bd2010c61527b5006e1758f46802727543cd80130c52186c35c4013802652f400d8137097a163c25d927d20b223f43d182210f1e14aa00dc11b0049004e311801b010e1274316861b0ab61c9c09b862909761ae422d88fd299e49f424382f705fa1e5c84b8013194a3f94230892c8037156c010801b1391188e2ad80258c52186c35d40218042410459880218042009422d801b136d116e09b86290976188c36c927c804b18b430d855b0e4e04dc31484bb004a23f424394cf24fa1e7c35d935b0f2e116c17e90971fca3eac2058998804b5e1c010c61b0ab614ec31486b880371e7c4ea40138ab6004c01280210036254c38689488ab71e6c4ea4487826e18b425d861b24fa099c82c44718a063942234cfa11f020c64770445b88b6046c19c807286af1e0439541c5810e11b457d40cb819611b4a3840cb97a211bc5e540c9907e4892039c0c9010e11c42ca80728193032c1ab81c5019211b457c40c9842a0322065c0cb06af087c06440cb8192085457c8357038a01cc10d844315022c84bbf8431033e2ccc59283432cda032c0ee91ed164503264ff8469019211c67fe81c488d30d5c2348af908e22ccc9c9843108862c945908bcd164601cc2e7870d12c911c61ab807308de494a234c9ff08d25904599446993fe0d5c218855b16490b361858dce81970d5c2eb80730e1a07da03bd0490f1901ce48980c900e6085410b81c5010e27fa039c913019201cc50b8af9043e021c0e24073922603241ab8073038a087c10e89eb13fe01dc21e8a3680ef032410f835713fe) (ReplayFast.packedGroup 6 0x3b6e2b6856f09ea1b6274ec56d2e6219948774e919d9e0b7c76e4e7b9dba3b6c3718ed89ca31144aa84a3fae6228fc93e4dbfa2ea2c3251fca3f022533e62c9815f07e931ee45c809c968b170c2df85931ca103c607880b520662d0e3be8b90967b192c02582508037006c1718b3c96833d041758e90967f1e846624b3d85be3a0a59dc2db1d4d2cd674882df1cf52bee53a96069507071459c49b3865631ea00dc01b1d31248e08f80f0923f0b947a145e383920034bb344cb916e487c013449d823e329a1ecc69f0d79071604385e3168612741ec8a0109962bec07e81c50f12247c3a0848d2cae3a740d789230b0e15fc59d8b3f2aaa49045a0872b0e1a36fa491cdb91de6210c2e5491f810e0f6450084cb2cd22bea2f1c79b0f11127604383d91402132c57d80fd06821274b22845887b31e2404383d90f362d0a1ecc087023e132c57d891f12460d0c1ec8b350c2626ca1ecc0870686132c0e287770bc6047c3c4831315f6247c4918025093a086c4d9819f2a4e175c2238b372d864e948d492d3091a20ec41f8b3f03ba078c0f290b122ce108cba5972f06fa040c0b5802d1226213c1ec863316821cac400870d200e08f47f28405053e3daa2f1c5e301f6021c26581c5023e2bec88a89b28bc7021c1a184cb038a047c3c48afb0c1626cc0cf9527166e5b0c9d291a92cae20ec59f85e3166a4f1427285708f13021c7be44cb810e084c54184cb166a00943c48215140216142c3857f2b4254bc59e8b3b167e2c445a284ef20b65c544ff820b0b221e4c2e54789810e084c265849d166a5184a978b450f363ec4233848f2005132e0438f7d042a0c4c9748789238e425c9528741010e28041a88cf9036e12743cd8213211e2d0c54195590b962d04395870d1b4236dc4b484cb0556148c59d47898f121e6c1424789893a11640438b4508ca1e227bed52f168933e622e84910916021c5a280870f13085450083410d9a127422c87610f11305e30b8c1685c30b8467c457d87e615f24f6c5ed13d9242e1aa890a93d336944f4496bab2239da3dbc05912d512262449782895312a43db4c838252320a5fec08717f916a622585a89ebb17f48b94919804a24627acc03b2d053d2614c92209b87370c01244898912046a73bce7706013cfeaad80249e7354ec0124f1984621bf4318413b868a04ea231c58d08c5219627e8864885f0fc42174a358d6628d20d3c875034d255eb6489569e2b16fca1843858b260e123c3c1050f0d3c469be82ee8e4b1c944c24ee199a601ec56e4b7199a6021c5b84ec7aa62416272dcced1cb62dba701d01d1c053a7e0c883b89d0f02c45af4e7380524d746ef4b19823e26340438b189ce30dd41bd84009877047c61d4e67810e11442258c7c9a2714b46894e5b810e113c63f4c2f8ba630ba3c5cb75010e335a03bc4850da201dc3c547878e6a1e1c36880769ca719bc2894e5180da009a5ddc3a5157d2b1e8198b28949711445dd8ac72636292a70eca2d12be4f1c0c94e1b889e3082709cb1d08862c5a704d5530049328e28185091c4a0b7c704498d931a328a6eecb65089e335a50aca151d3e3b7c0928fd49b532b54361977c824f30c401481271b51375e0439497170d37060cf85d72ff648726d4cc831bd926ce4d98a829b4b1274236846f17b930f62e39327129630f2510c1d522b20e8c5104c739bde04ac7164c31986231ca6c4c40506de100a6c1ce0505ca38b26bec71d155135de0b383b68c230abc0a3835e86cf20543f5836706d2001430882c49aeb246c21341279aae049c0144d6995aa17e26b2cd9d0bf1355e0938dd695a32b446aac36f00e527e64fc8459087210b459c4d3d9642054a689ccff2566027a67fc05b2969333e6dd85ca995f09ecbf74cab9efa0c3c7e240a389fa028a64ac33114c213045314c93836e122c1f64c8f90061e62644cfab1ff20c6c7c44c83825604946ee4c31825230c2639d75502664cea638ca5908f629aa065c0cb08c2515a634d45f205d318e32f8a2298bb0d144f94c5b9fb23e7c18d8f7e98b3448c1374c4b8b7e16443368a22988f1d041f645b18c0e16c261fc92d02a52d560438b54968f021c5a34c3d8306009a54ac087152930cea8c8a8888b32cdc0438c6c88ab116404384549863049cbaa81211d4930b632586ba821306c4084802698570d0c5b44c0da9ae3032614c64b17f5309ea04808718d5305e30f852f1241303e3368630981b2ff45ab843b16d9302611580270fde013c2aa4bfd888e10b45b046c1ad721b0216ad10b0e86423a039c2d500e50b6616c8f3897f70b64873413785b204da23ec47d00e5267616c899c9217242c0394013802601ca2bec57d00e503ce0798072945328a40394a47948e01ca5fad61f00e52fce9c88072947328e40394bf1abd201ca477c8ef00e52f9eace80728237046c0394bd5a9e601ca5e8c2d9258929d616c8a74979f0b6494e4bc985b247c251aca3500e52f1e16c8e1297870b6490c4bbf85b248fa5dec2d929212ece16c920897630b6472d4baf85b22fc25d3c2d928e52e8e16c8f5c97430b649fa4b9f85b2360a4abc95700e5118e2318072973b44a4039442f885e01ca5cdd74500e5099613280729447288c0394b93a2de01ca50cca1900e52e4616c91e48bf717ec03941c985b20722414c82900e52e3e16c96f69717)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c17d4039853e163401890d50be217bc1d5839f075a0bec787802b084e00e483980870b1a0b8c21c8d251a2e16641958cb6807317c42c6803121aa17bc15f84270b1a0b8c6928d171a5e34842cc840f16bd00c60ca803900be00c454d82a5054e1cb2018c0390b1a43e4113823f00be0eb41cf82230b1a00e4991853b1092056c6a68d1f1b2600c495781f5005602bc20780df141e0e520adc227044600e411f858d264608ac2c88219255e288c01583091a5a196c0ad42278072013c02f85bf21f6203c11442238072013c02f858d0b260eac0cb405f8072013c11184a70072017c87d81950b1a43e483d8d948447017c01c92af00561634991822b1536164451185bf06d2148a0cac2270071017e2df805f05460a84291405f851e088c02f87770072013c2c693230ca208ac2c8859304ba08fc357872f122e0aec04d819520a6544c6d08dd50dd2373a147c4b30236097601c805f0eee203425142238b7e0a44147852282b30d0c1a28a6880bf017c0ac84b50f6a00e42c686b72645056602f87810b7e148c02f80390ca208ac2c885c102b22a6c585828f09461a7c31886870cd9056601c858d21f2017c01c86510b22163439783b10be2089c8fc85ef05ea00ac21381590432056e1498d2882b3353468f8d9303ea056202fc039009e163499186510be217bc12e83f900be203c15383ab073e2a6c35b82f5044e00ac213836705e6364c111815a85e7163401c932304ba017c1538a9b009e203c1d5839f0d6e0d9c0768039009e0a9c32883f905e50d9e01c8a9b05ea00ac113858d009e4c8c328822b0b22288c256866106ce086468d830f1a590d9e6c98d4d1a3e367c348889a80bf00e412e85bf00be2a6c114c2a50a45017e12e872d03b2163401c9323054a013c32883f90452416c11585f10b2617042e190f905ea5cf4013805f010a312c1108f1f04210a4e10c86e91a4d09ee25981aa84bb0a4c13d858d007216fc682825d160a128c1b7888884bb00e42c69323052609ec11585910b86046c35b8a2306ce08fc2ae928704b90d9e2c6803926460bd435b811b0b7e0d9c29190f91a0a0a4c0278651045617c43d184c92e7a05141798d9489931abc2c885930b82009c3fe805f0f2e312a1b3c58d00724c8c1158591095a12d417a8a2306ce00aa25ac5bf0b1a00e46828a9b094619fc43c44a38b1a00ac87c8f4286d74e7c11042938b1a00e413d9753074a16fc1498d051b290a4e2c6821921f2348a13dc27b05260dac6d986e91b610dae17a802b0b1a00e4991822b0b22288c1b4c4ad06cf19841b542f3868629a419e8c208447021c111429380722c141db8a9b04f60ccc027858d0b2616fc87c8f43005621e433f85230136064213dc0391b2a089e2c685bf1a09088e2078cb882b717c42f782f30056109c0acc40f16c100e613d8b1b0446410c01c83a507620eac1c684fd045616442c487770d2e0bd417f86530056089c6ca8dad1b6e33f46d18d23096a18e437b840f006a115441988311046212c3d6836706da132434a869302b2056c2cb873711020c14181920484f7088c13d82f5005509ee821803907560e9413d83bd1636088c12583b1071a2b7c1158369094612b414943699b42364c37b840f05fe0da468f87b1015e2064162868f0d7109ee609827b0055304e11182f484f708ac56f904300720eac1d883a5044608fc58d827b0b7e5274290958928f109ee82485ef0be20afc213858d1b2a36dc6d98da31ae6103c13d8c130e1a3052824c4ad06d52c6e11182fa95570a4455544a38b7e1472111c0390b7e088c2518520844716fc557851e80734124111904300720eb46608d948447410c01c83ad2092088c0158b1b045602cc2df85c10b860c1ca7d4b1ba08600e410c83ad1a45088e82480390c9e2b7c2df85c110f20bd41118bbd051e2c34336403980722b7c17f8ca70456164c2df851f0a3a2abc042892c909334bc10c8da0807316fc28f904309fa330483c8039097a41dc10c8d2e807333042c68b6b00722d7c216823f05ea00ac2078b1b20f900e62f88cc10c9601042f780390432348c152839f04a20bd42134039880e36846a68d99007221243f5839520fb364c1cf8d94a0f708646915079a086330483990770b1a02c283bc4bd0432345c2cc8d24a0a7414c0e250739ab607d469750539b6e0e6c6a843878be217bc2c88593084a109c2458386a0a302c458dcb1b16d541262df851ea08716fc28f85bf2cee14727e2c02b1e870b8c16d8d1e95bf17b42df85550a3e147455782fe95230cac56f808715212d060e28ac0966b2cd41718b409a330b7c68c4e7d9f8a3d0c1758e7c88b70b8c22d4fc585c639f27b0c2e91ec1268e7e289a29d2b3d8416d8e94a083410474d4b3b96763a62820c2db1d513a4e7e28ea09cfb3a4c16f8e7ca0770cdca6a50379a3e0b9468c502f85d2407437182eb1ea940761758f509cff0b9473f43f9823609541fc8250a00f39dc08d93e5009e012c7fec9d706553a160b3815f076d35de48d80bb123a35dc0f944a5894a0b8c16f8e849fcb4d6c77a4e0d9c1a0b7c7144b3f967e046a7e3c02b05b6366a7e2c2e905b63a4a7d1c18b0b493e8637486e31efa3d927c0d0f117221af43be817e9efb0b7c7aa4ef5823612cc2588ef49ed701344e74e9d8a5a3a727a0d05b1b7e415a76ec62b0db1) (q (ReplayFast.packedGroup 6 0x246663e8c9f0e6e2db4189857915c20efc0b881a3253515e6109821b14d230dc64f8b6d05e644f42b194030ff10c5e2c681af091a5134a65831717e213dc510894b004d13a62bc84e89137399c2d48a82912b31e42bf8a44911f2b4c23d8ae2910322dc62348798182429a439c8b707d9179e06a8603112a53ac26085e690cb58d41444855846200440118e9e8eeb1a6c3ba484d88ba5db468e484b81f20c02424c63b0c7a4092418c349068e0b0a411d6370bf120662fe92808feb2d9c2bb8b688f632b742bb8ada8f0f2e0c2bd878a8e5f4074752469594a215fc64d46938afe161c66945cd940e17342278a688b9b1e6c161c7a305861a5419842c3940e0b0c52882270e5e287a161c2c314d6089c50f8a070b9a1a4c522888f23b5173653587350b2a281c53086770f0e31142e6469387e61e8c3c08a6b0d260b0c39a9203140e089c50f81df0e5e29440c396f10fea2994277962b0f62586428e809b21bd1fd65768a6a8f6306bc2779057267e58acb0c851d017e27b404d86848e5f41ac5354693844e287c50382c314d61adc355877d0d26294462086c50d965c54532469391ce06bc4bf92570062293c5ec45cd940e089c50f833114d6298433b872f14b22fdca6c85b910aa1734349472f8586281c53587350f0e0fcc1b7872f0e4217eca038a4f167a0eda397ca6b058606bc50387350f0e0fcc1b7872f0e8614ac1f486610cce1b346e9472f8d061cba3c3c3310bfe29149de81770e991cbe53088e70d7e298c64a88648d2b0b0c50388e70f46480c522844b086a296434a872d831224f434b46958f46281c1619203148a29ac39a8227143e29446209195109a1b2c43f839314ca460c2d6963b141219bcbb78a2a8d1312143c342c3844e056c50f8a6b0e6a0fbc50342278426089c52c82c30d29089e1618a6b044e0cc4344872d14a2084c93d815b190a2912396c2c314d6182411383310b16281c109815b03464c245e287e10f7a12fc9e288bf09ca4a849b7866f0a3a2822344c2c314d6281c113833114d2084c9cb815a8587089c19887f5140d089e161822714d50b0e34487830e5a29445038a45089e29a463782c311aa1c1443f90390f62056a344ca07036e1a2452c81ed238e122c4248a450896113c53482c30e321da416ac6b305aa255a344ca070e5e20644184227940e1a24528879b14d2113c5228bcd044d1a26411848f1a1607b43b783bd0b1a1a2442591b91871212e344858d11ce51f4a31884914d6208ca71876f03da123c2d391b912aa1cfc0d88a6722b521263c1872d90321e8a344c72d0d1229aa411c79b0d0d1a560ad8a6b140e1cbc20387a310320cc434a88d3104520c65038407044d208e63892a690331c8c16147fd818e54da344ca070d120cc43fac79b042629a495c815a8d131e6c534868929121fb60f6925e8f632944503821320d6287a161ca0705861cbca4487690e5a2944109848b077d1cb663788d52fa6084c0ad42c3940e1cb48e791590316056c1619489067623cc52842c3a2b2062c0ad818522ae298c30188e722a201342c6878303c20b0c4398a6514a228dc6228a7b20ae36fc34b472d8e5a281a397c43514891cb68ac9151009a1634624854d0d6e536c5ec46958ec20784304890d0d2709345314691988a1a5a344c4070eee1a1e1138a068b2f1e0452f45899506162463c8597043629142bf856318ee13a41098bb48ac75b7c2c6802523ae13348ab818303a6072c292898f1e22190429889190ac513a630180d50fda13a40b5885f1585165e10d8a4518ea16245738c788b131624541821b148a084c5da879b13e231fa2c4c21b148a084c5da858d18fa16249c1859718ea161c34381d3039e33fc2d2869118ca4fdc8e69313150611440128a831e5607d47d88ebd289a28e2343c21b148a16242cb8c750b0e4e0c1098bb50b1a1a1c8ac869118ca06bc9fb964d0d12301433d8d2a8d2331f4541858d004a1fd421e8c7f08b20c4caa78f15237241642e581ef0ab51a1e10d8589270600942c681cb0f460c4c7d88f150b961e4c51f4597a3ae13340e9962a8b1344c42b0c58d2d7243cca1790ca89c73d8474a44c98082482a13ec27d1e6512d64db8d44895b377c1718e20894f52c43954437886e3dec13a8e28886f0a0c13b8e1087f3047c13d43b181365b6a1cac4511acd0da673282db1cc50d9e1b38d4f072e358a1b3c391071e351a113c087044d0bce0438c37193e337c8b28a6885273d2c8e88f7e851f40dc17482eb1ac1097643685608453253c04389c6844f522421e8a6884472814218843b0236281a10cc437089e2d5a0cad3c90dfa138c427415b82b6046c0ca89f708a227920cac9e5010e1e844f9415b93e6021c4f240df8e46344202fc7f9175100e62c6805f065600e417d80df018a36ca06fc039198234242c6803121aa36b402f850719aa021c5b940c585463c1202fc4b300be0bec0a781aa80bf031417d858d006243542f685552fba017ca0f802a80bf0b8c692805f1a2d0316062814f04f60bea062c22b05f62cf41458cc10096037c0ad80c5029209ea062c5f10bda03120adc28b05460bec2df85c110f22a9c33640df8b820bec55f83a5167a0a2c151804b0c9600c42f885ef0bda16342df842710f219b49998b0c818b03145a2405f8b3234ba01cc039053e274201cc29f0072) (ReplayFast.packedGroup 6 0x1aac35b839503561b6473b8a55016a189433184f5266e54b43ef43958efa0e524d1c52f12110e1e4d183870d6e086c22589f90f0238724fcc9a304361adc1c389f91cee295407587810efa05fcbb98339158927e635b8ef51346086c1c3879b029e10043c0877d14ca08540c989e9019e0f3473e49a3870e3bd43cd86b70f021df44d189f910622b167da8f0293f302dc73b48958d260b0a3c4c02b05c634621c3cef50f361adc44a878918fe27e43b48ac5029e0e1c2fa852d084a31e478f86cb09490e1e10d8b15176a0e1ca6d4b158e6a2a0c1f78b40958b1adc77a88950f362a0c4fc878918fe1cd410d8b411cee29542a894db1759225635b8ef50f36268c73b8a550aa61df48198f450f122f2416188952c562b124d1c6b71dea06aa2ccc1290b3108c611889a28cdb30440438b148343325c64d81a1194113e63cd86dc80d313e42e580690cd92d7e1cb8f5e948702c42ff874c934345d436c8663148507360ae819113420734b79446b88d64d825a8c51b0d192cfe01c864b177e26ba353c76f0d4d1dd645b83e68cd3123c51842d785ae20bc8ad40cd80b6033408b4611806649da25ec4b30c21128e3208f18872b49f40899730841f06ac1ca8b3b0f362bbc043876f08a2399c5348bdb161e034c64f84a308fe40ec73b8fc50bc644243258bfb041e46e417944a3810e2f6c53480d3066e11fc81d8ea1221202f46d4439583561dbc577879b26b62e8465380b109462f1c5e18a550aa605fc05a891b17920e543348e66872b29d48548525072a5062251cbc717861dd48d38b29008e35d4819839f27c2128c25e4b3b84262bbe3b7822103da425c6b4848f0b86170457791c48e5f068c1a18d3685cb1cbc17282e91d012cde7a8838f1f9502de52a8b2c816b02dc05a8a5502fd2c962c88a55045e1a7c31848c58b82231248fcf4d05b6247a58dc1ab14a92c2e0c8935495f73ec4142821895eb021cb81449b8e52107c0f6849a95cb12cc7824adf833e46ea563ce4b1fb604b475948eda76e2682468ce5f11a23dda184c309191109fe13f88ed1e6d23c6a0d88f123623812478c28311e12b0e1fa96f0957f0d5415e4253854a094a553c03318d120de489925c8433086441b8b6c818b031417d461d8c3a18ac35c4a9f826a3be226bd4db044109563d0811b04aa2e7c26b8a0f941e046a525cf0d05be3c4a12ac4d7023612cc3d0872b04aa283e77a89af8d3e1aea12ac11b04aa2bd4406900689af192c3238b3f0c7e192426b86b1135d280656a9268935f087c08d80250966107425584b1042e08744af8ef50656064c4f98a0f0aaa2c9c5e4954b2326301c52589af0692280254ec1c50b11299653296b90b1a29aca098b91026e33145fd89c9094a2bec00dc6e3003529aeb5c879b0f0245648a8804d14d639dc0a48a971e82137c2a686ab1db52a5e36e8c27094929ae2a98ba294cb2e84531c1ab1ced29867ea82db1f5d09ce13f82731c2d271e4e38f6888e311c472790130a0e405a238c4711c9a142480a44718a0a11c252ccfe10a063f7251fc2a51779288638c871f0c61283e4708a9686d30da41718ed6940b3e941718ea488b7116c59d49a3877200921d3c0470c9603c21cfc3a52ddd059e1d38167083a0e7c0238231016a009c08d821f17850e9e1cf811b083a2cfc1d38bbb22b2154c32584b306564d6c7c084bd80560b6c25e45999dd63b8c2cc8ec4911715341fa8d8d00624cca1cfc7a1073d12ee728888a873f107425d839f101a046c2598a4c8bc7268c74944bb883a046c1d38ac927ca2afc58284b31ffa178c08d43a7953a1bf41d387812eb22c1425d49f78f020e8c9e7441d8966046c7f28e7713ee107457249f79fca12cc73b869f02360a3c16849f3816e4a8a4f6c0411591279616b86df2729271e7c982731fc1234613a8f9a918b16fc2c88c0e90af1e4c870477580722b1a317c79f167e087c5b1811b0f4218bc2c6885716b2475c8ab8a9d1dea2ebc3ba8b2490af1cd4502811b0692174c0d086770b0e2d74b8d88572d4e228242bc21d0e0a281454387a116c21c3c59b8b3f22ae2d64689858700f612c4935462f86562d8c39a8b6125ae17f4386862f0ef62d64462914110ae2344ba78b5c936f19dc2e99094934f269c0f09414934f315c580494f84ea3922184ccab06120c0c7ce436596922d5c1b28b008b4712442d145a9905e1e622d1c1b7188d15e60588b5089d309645a443e58b4628aa18bc3171e3a0e5c7ad431787220e3c784417798fa2db418b8ce90e56544c0bb857917060f94534857f1e5e064c6bd8d87042630dc08a8f3c87cb2db463e831719d2086c10a8ae1242230da18bcb6d062e2e0c1f2821b042629a461b84e919be158c4d343e596da31f421a8cb9062e0c4c570817107ca327c24696572cce0efa1f2c7370346458c1f2845d0e0a0efa2bcc7a3062f31f45b6883718fa2db418b8ce92ac631f45b6831719d2476c83888b52a261cac1898229091a1d04bb688090da658ec61085a917e215e43c584ef1252164c0d985ca8af319dc8d04317862615e448c8c37091a5db43628c7d16da08a42d4831715c20efc0b885d70e0a088478391fb0c3228bc3f387bd0622337c45188bf2bf658ec2d6878b184219bcafa49198b1a07b4a9c948e8b5316a463e4579923231f45b6845d091e30dc783857915c1))) (q (ReplayFast.packedGroup 6 0x19a42fc86a90362215c16b43858172085450487770f46021c0de858d10fe459cbe99377169609540db874109222e941f58c4707e20c4c9e490e300424ba21a3c0b916e1098e05c841c847716fc11d425581720d1c131825486bb05cc2f3425581720954043835d07c60e140de80a51456261c1af925487c702e460c85871455098e05c84750ed2095404383e3172a07b41f284ef04c6416c106810f084a072435b42638172098c12a80870d9a0d74515834506be1e0c60d858521823fc49f689c50d4635b223ac0b904aa021c1f2826306ba28ac1c281bd0cda0d7c1a2847b08721adc60d85852182434496792512c250f9605c8255010e0d745158c1d0afe098c365878301720d7c1a286dd1fe10f8e05c835d070a06f46af43858172098c12a8087155a0d7451587350426209c5ca435d81720954043835d042a2e521aec0b904c60954043873504360fbc5564347ad12098e05c8255010e308c1ae8c1b068e3064b2f868d0b02098c1c283e32886086cb5c942f2cae100c80543e381720954043879b18450e1605c8c19070a306a131c0b904aa021c1a38c1906ba306c6118263070b307cb4c838484c702e41ae8255010e0f9461183e30f3602e412a8087068e30641ae8c1b184211d41318c0488eb16047d18445097e508c54043e3817209540438a2b06ba0f9461183470d1a597c58c80a51bca27143b1876f28850d1e05c8255010e0d1c6028c23089e0e121a3c0b904aa021c6118347070b1e6c610434781720954043835d1836308c1c283471f46086c4ae8a2b1816084c8b28b94868f1ddc1a380b904aa021c61183852f861ddc1f187412c0625ea1f1c0b904aa021c556835d18165f4c3fc92470fda2e521c2c0b904aa021c60f8475017209540438c1f0eee308ca57835d1836180c1098b95087a124c608435d817209540438c23070a1e6c610860507c60d7405894af08ee084c5ca8347092702e430585cf0b16021c5878c0b0e6e069492387f70ff241c443f87c30b361d1c27288c688ef02e40438c2108eb4ae4556435d81720954043879b18420f8c1ae858d23ae13348ab843d03160ea49258c111a161dbc8fa8221010a27aa1f1c0b9010e113c6024385817209540438c2301720e141f1835e870b02e412a80872cbe1a3460c838514560f8e05c8255010e086c556879b184230641ae94430ede08545ca83e3183a49cc39843e3945e4ae405843858b0e0d147f7425584aa1e6c58f80b92a5e2c5a12ac347070e095457b84410709095605c8b17163a0f8c12a8b0f08862c4212ac0b9162e0f8c10d89fd2a5609521f1c0b903f20f8c11044418172084c20ecd0b1b1227ea1f1c0b9162e0d0c1c28b1d042a1dfc236821b088629fc0e2819f2c7e47b21c3c0b90f450e1605c87a3163a0d1c05c8255070a2bdc39b8b170426342c53f83630346085469d89fc870b02e458b8911122a0d0ca95861313fa086c53f4347817219b4a218b1708622c7214cc0b90532100a195c0b90afe2da2131c0b904c6021c70d42638172384a12dc0b91bba110c3c5425581722c4c0438c0a846302e444d4181835206040ed421fa31620ec41f90b110fe52a4100421d9fc238bc2838fdc80db02e4115822f00d9085e29f81f50b39073605c849282cf04d42b6411b95aa109a05cc21f0f4202e4258841d04aa283c32383b4817302e44e8811b01722a6c4ee832b0f4207340b38a9b167a29b44eb416782360d6c05cc4ab0171057e1718fa881e30b8c7d640d3845630a436e87a5266e1afa05cc11b01a6011c0af87a104aa087410b824716522ecc05c80f102362c9c25885f9174216440b38b0a81e3046c02385ef01e1057e06991a70461034e3cf87a1101a096c12a8247043a1e8410b84b10966046c7e285e302ce2e4453a815f01a629220afc3e3110a486c09384ba81a7046c0af80d3295a289450d84771439096e0e6823182ce107a0e6c7a1101905fe12d81cb21e9057e23a862e81ef01b41c384b102ce243a05ac4f1146501b61ca80b50aa601b43be87810d620e1c35b821b0f36454442a814f0282052c52a8f4528323e847c0815f08821b7205ac3950d561adc73b879b152e14b40a48eda80db1e041ca83870d6e02d4036865b0fb6581c1568abd179e15d479f83bb0a5a13bca078f6b22a901b605a8781072a0e1c35b806d2c0e42a41568f3f01ee2cd2036c6b7016a01b478240f791561ac407580e5029a050c1c28b451f0101b632f86250c4202d4455877d0f020e543558387055a245c1578575077603dc2a9806d0fdd03de32f927d0d6e1e6c54b406d8016050c0369151039902d63be8781072a0e1c35b8e7714aa02d4075817f0462057c3f780f7070a1a34b0389d504c6196c32f865d0566395408483fb03e60d1c5358190868f39dc1dc8413268a05041a394091eca0c647484347868e36947a643858f0203ac118877d02be1fbc2a9967482bf057c1c283b88463008caf095eb04623cfcb5783fb03210e5635b8a630f361adc3be80b710621e042a8855322a20e5458d817f2066536c5e481ab1e8a380c1038499010e02c42cc8226893308246288f4c872b2cb41098498816f1e6c3be8781070e1adc1ca84f9035639dc52a80b7016a2c9c0bf83b903563d1473b811903e62f241b7841310623d3470187391b4a04a4a048e9089f313e41cac79b0efa) (q (ReplayFast.packedGroup 6 0x47020ccc21500e2342c1b182130332021c1f282431406056c39b81a326de22cc8ce8cdc848708540cc824307cb2f341acc4430389090e10a81990426021c24780710682090c9a287332306318445f8a85065b21149124243842a06641a080710ba6021c10986c5048619dc69988a71142217443f851123e62a12121c3410fce228c69941998172090c8ad86c5044e084c038819905ae2a220ccc0b90486084c196807118ba456c3628677044e161c37888a110fe0664981844f2b2e2b045e68acc83330664038432d817201c4121915b0d8a089c16bc07b0b0e19dc1a286f1114e228486c885d10fe0cb44e6850d2605090e05c8741044e084c1218255131a100c052833d06be38b2121c0b9091e17248e2873f0e821ccc2e082270426342c84b81ed0ede01c42fc852707ca10048dc82431932160c33b8345286a3fba121c0b90ede07b46858213044e170439987410e7e123c2e491c50bf2149c1f2873b212e267400982430d520d64b6482f105ad100605c80712f121a4c0038ae71dc10f9605c80710ba603ec3379475260617f438687470a2622cc45e84c110ce436494f83e523725e243498ee1000d0f9605c8b6729ca2b6a16bc0b9017a01c4ab882b708020e8403797891a260b5c981931929da2b6a1f1ce770c961ae21c2c33f04a9089639b872e80e30e140388225010e2ddc1f28493017201c40438a092a562d2c0fc822516ee10c42218b5909122a0a1c2c0b900e208940438b7707ca2824581849516b21e6c3b782131a162dd45458363070a0f8c5b9891916961cdc40d449580e208940438b77092610c403843e5844a01c40438b7707ca124e3cd8b7487cb02e410a8b0300e2021c1f2821b15150f9605c8071010e110c5418343044a2ddc49b893b2a4e067c3098b592cda2d2c0ee91ec868f02e4b4442d58172125212dc5d10bfa10ba126cd6f22710896a97807082cf16fc2f68db902ce366a0bad1b90b7e36e46cd813520b101c605c8071141205d410d8ad882eb02e40388a0902ea02e40cf8b65049a33441128cd700e228244d5938d068e096c66a843d153232c466c844f18ea538c1f2939b0ff25f4c64b836f23da1234b2b88e103e20b521f2c0b929c616340388a091356117423f8955192e0dbcb2b88e105ab244c9d9872484b702e45b2819f044a464466b424d81722d941128cd70c0a01c4504824d16060b5466a817304b6113c25f8c7507ca155493480c701da240421d845d08fe32c48a38c9687cb077c30285270a5a0d1c08293530d9e16c43fb87791a7d0b5605c824d1606067c5b2822519ae10f46588a9919b20b54a31844f18e90b5605c824d16062d941128cd7089e31d40388a090b1a26ac3b791f5145e0d1c9a987f92fa6325c3a0836f116e12345d28c4684b702e41268b03033e2f145b2424d817201c410a8a08846b280435b4225817201c45048b650f36336439a83ef02eb08545e9407181722d9416a8cd50bfe124c66c825b17a601c463a873502ea084c56c40718172124c66c8071068e1a4c1a286d102025e046ae4071817201c416a8cd50926336412d8bd316ca1e8c112927b192e084c63783e515b1089605c8b65049a32c2038c0b916ca0b5466a825b17a6084c56c817319a20354a2d83450aae047c0388f171cea06ac17e40718172334416a8cd516ca096c5e9821315b205cc06a849319b21b342ff873525c637fc26289e10e221c242e8945b068a0e342c5811f135a26a4a058cf5257a3a9475f8de306be06ac03c8071047e3a0487782350ca6199c4008e89096e220c112875f25f90b5605c82d509261e8a16ac0b916ca12c456c825b17a612640db849319b226ac39a82d524f631146588959087211ec46a88d710fe1f4c40e88a306a6306411f83f10d2e04eca91834685ab02e412d8bd3093206dc08f8b6518ea112c21a8cb10ed207b48e3848b127a0b52258c0b904b6084c5e944998172096c5e982130172124c64b8ad9017223cc66c44938172124c3cd8cd6892702e412d8bd316ca084c56c849325723352249c0b916ca096c5e9821315b2113c63a811f135616342498cb1179a07b41078d0b212e1dbc2478c9727b20b2416385f92b425f4c2938c1910d60b5c0c688fd0cd203ec08884f885af26048ac8cbd07463c6416b882f0cb6529c15c4493817210f45b2425b817212cc2588cd504b6124c66c84bb19ae16345b281df135610f424c8cb119a22c3ca84876f28c647d464b80272f3606b40488c1884b702e425d825b18e913e61a38693268d12ee05c84930f363362259c0b9138512c605c80fd16ca12c456c85d1252a05cc3fc916723f512c605c849319b21e6c05c849319b22d942ca81df023e335c2278c75087a32c4587820f192e5e6c9238c190fee0fec11f9071235e12ae0b594b2893302e45b291652a1e2c3c64b44938e6a02e44138b6488ef14a457c43e5a56a4c2203bc10500ed0e1605c8087068e0e1458183e504262a2a23ac777070d0f960438b7307c62ddc36590b487c7021c1f28b4b07c6107605c8bcd2cd62a0a1f2c70d0b9e021c39b81a3248a10c44598b59233a19546854385870a02e40438a8b04262c0a1c2c0b90eee2c0c1c28387010e1634bc283e388622d621c2c0b9010e24e42c68777042a1e8c5048385107e462c22e843108862d640e281ed212e25543b7947d28c6) (ReplayFast.packedGroup 6 0x11ca522c0b9194928ae05c8c50897302e425c49a581722692512c0b921ed287e05c8afa943b02e45cb4a1b8172347220cc0b90831282e05c8a0a941f02e45954a0981725262503c0b92a25280605c951493fb02e485549bb817226ea4dcc0b9137124c605c893091cf02e4473495b8172256a1fec0b907f9088605c822091ff02e447f49fb817232824fcc0b9193d262605c898893d702e467049dd8172336a4ebc0b918ed273605c8c98936b02e44da49b1817226c24e5c0b914a1270e05c8a1e936f02e453449ad817228aa4d5c0b916d126a605c8ce2934302e463c499d8172339a4cbc0b915b9265605c8bd6932702e464d498f817233aa4c6c0b91939261e05c8ce492c702e4674495d8172337a4acc0b915b524ee05c8ae0927302e4566493781722b8a499c0b916ad24be05c8996923302e44c9491581723242488c0b91965243e05c8ad291e702e44ca48e581722d22463c0b916cd226e05c8a06910b02e4544486b81722db242bc0b916dd215605c8932908702e4497440581721012418c0b914891fb605c8c648fd302e456047df8172272a3e8c0b916011e8e05c8bc08f4302e45e5479f81722ed23c5c0b91541100e05c8402892f02e424b4787817231fa3bfc0b919751d8e05c8cb88b0719f412a435d8b060d7215bc887056e095239cc3771ae9138e4f3850709c51cc634f82d31642003400e82e68e4b238421193b312351c462a98432812306b404847098b1a00c486a4097812e01c2368c23f07e20eea365c8eb04a91aa629280708d4702e45ae808719691a4e489933e8d131d040db9240805301c42c380288cdb400c09a8eee8cab026c03844c1898201c212ec6890bd209722f2ca9f1fe1097608286892d822bb42f287fb0b6e0972329c4ef0c5e1d04224462f811e4b2a2f3c76f145d17463b787950f263cec43b40cd836e196c332866714f6148c1f58d411b360aac066459baa5a210c3c787df017646e21cad05b2e2a081c2cd4029817214b408f80711a2601ec6878e5900521e8c26b8395289258522d8c4ef20aa415c87f85ed0a661b64331865b146635b42cec3832cf5166e05c905b021e14b43d1859b09a21554b158bc901dd166e087852d146e164c2fc8c1713411666277905b0daa1b4c3c9878f0aea02ec8dc96190b22244a2bac7df131e164426786308a2307b4245914489f314b4241d33f00e11006472825486bf10fc0e2425b817201c45c1878709ce26da0d5c0b9080202e4038825b140e174c0cc8b0103562d249728a8906be120c39b86770ba6565c3a3980716d50d7e05c8b4916022ce424196b6835702e40cc825b08762a2403884f903562d9cb4c835f16d514360d3831286bf02e450385870cee32943798751114106ae05c8071140e161c33b8199160224c407e8ca5022714b426281af03320d7c1fb81130aba581a089c0b9035e371c7f78ef729964fdc0d581130d6a200a1afc0b90d1a0d7c7f744f981724f9c503443b8172258a12dc0b900e2086c544825b16ce160421d8b570f362db4b4c8b6b09762d24a129656897701c433b85d30e6e4dbca8f88bd0666436472e816b0b4a586c86b8a5e887702e420080b900e2096c5b381991602086c54487772d322dac287914d04aa2d2425d80b90b1a2d9c300875b0eee101c4988c4f08761fdc1aa91350ef62bec382914f159e2614071884a897717dc92f425b817224c425d8b6904b61dbc3b1876b16ae2db421d86b51446244c9c2425b81720664580821b151201c412d8b57189e1fe48758255080202e45ab8c4f0fee44d43bb843b0eb603b41aa84f90b1a212c11f8afa89f32dac62185fd0ef5096e05c807103322c0425d8b6904b619dc498879b145e434c2d6425b817213e45a4821b1512067c33b8931116622d445d88bd216241c445190d9189e48a45ab82550f36595c5178b6d0d8a2daca66825b2cd62ce227cc0b904362a2423f936f116642c46278ba92e962d5c0ee80fb0ede3b1a25dc0b903322c0425bc07107ff1cc43678867113a4ca20ccc0b900e2125425b819916d22b9c1ff41998172125425b8213151206640388215044e161c03d84bb16ce14b468984b3098b1e5c3c8919e897702e424a84b700e2089c2c38ca504262a243cd8b6d0cee5a643798b6b2456228225bc0b90f36125425884b704262b8225bc0b90f3612542588071096e06dc64f936f117a43649cc83fe896f12c410a80b9037a1e6c24a80710cee05dc0cc822700f6161c9728c9f09221d0425980a502b24dd2259ce4f081238f2258c43d0331126632f865b24f912560cc8431010e1e6c0cc807104262a4c24a8215142112562309232892708fc15e42438cee01c20ccc79b0926090c043819900e2084c10a8a93142212545a991c7068603ec63085870b76575224ac08704262a4c685836327321f848ce85468927066412180870f362d82121c0b904860ffe10a8226848706640388243042612541ff8492892b02e45e6879b02ed124e05c879b15c110063cd8b6c87ff1e6c05c867700f64b0464f424381721e6c65c4199817201c410a81992912090c5ab821315a601ec22785870cee4b946368c91036e12443a0834505ae1b144ed80fb26ea4a4c12a90eb0fa1090e05c8199042a5224121807087cb19dc1a885d300f61fa2121c08704262a1c03d858718c216ec2db918707fe)))) (q (q (ReplayFast.packedGroup 6 0x2d8423081e706862a7c2508215092a20fc0ad887f22ce4ddc12a8b2d07e20a12596c4911b56400c344857f15412236435952f15f50dfe54f81e7952621ac1bf81e716c10dfe435834308da2a4c0cf8f2915f612343b791a90942077441f91ed0846459c541837d27aa22340b5884f1bad079e0f3968e81bb1cf40208017003a0dfc06e82a513a6094cae88d8b0bee4a1204fc05b0082027c0188b39165a2cd405d820728812ce61058220966b088402d8041013e1e6c018809d0c9620345c89097047e287a596d2410f265c52426c84d01952cae17482eb1e9d2ca6065944b123d271e4e38caf18991ce6318879d0e7128a6b648a28964f16142bf8b7895fb3e7c76f83211fb10af615e8d4304a929f632f865b0ae11e8e57e80870f4510060438a7c85270ad4200427f84fe0a4a58fc375076511c623886a8890f349c175848695df2a7c22887d08a571d0c2954acd9fce141c7f74a6d829e09ea535ca6b0cfe200c3b3838694d70bbc3b3838705de200a522d12b021128c64e7856e942731ac0438a80935b17bc4d64a118b7e164448b85228a4314840384a0da6b603da19bc33702b5280e33c825493971eac08e49c3923a23f44dbc0bf1b191b0634d87670d8126b62fb8b428fe30eb4b0647e58c8e0cc220cc1cd08320372349d09f1ced0f6631f83d88a87298c12a8429010e08840cc84fd02b6237c0f088e7087a28945668ac501aa16140d187e512c65f4c3f88863237a05ac8ac85a5197a1c7425f90670a86261c293869291cf021c21e893a91bf021c4888763121e245406a858508a24ae411f80b12fa6218c2a284bf2b1e26447af4429810e08840cc840715de1dbc685848f212e07b4214837506ee2fc416489291212245c52b88231a0e2f9244dc79b114221fc33c889b12764cf4906870522ae258a44dc8a110fe0344981870d2c750346068915690634cf495c93e88f73052482b41ab83561ee436286cf2e2a26aa3dcc05504aa1e6c10a886b029205443e8905b0cf226ac08287b922ae2b8477f8b991e011ee612a86790e0a492c25f84cd10322daa306c3990c191a1e1908e6c865f0cbc7ed45cd8a0e01c2147ce77051e2efa297c58d28fd1076201823f28c10f2e015840b1b710ec629180708663563473b42cfa26e01c2165c08b00e10b0e2c98a32844f13bc0384223859e2794165978c82b7088c19889b71136056c227883082b7088c11382210662056c11182c3161e1a1a198c2230f360b0a0adc22305861e6c11189cb0762056c11387371386226c0ef89b717fe017c19843b18446272c11389c31136077c1e583b12f3626b21e5c22305861e6c34343b18446173441883fb13960b0c44d82271386083c92387f720e20ec45588b9b0e0a05ac0c583310bfe52da1d8c22305860ec43cd89b68763088c16185cd1062226c107823f1396089c4e1847f0e6e069492387f922d20d8c1e58257078a0ddc43f95090ede239c22287470b9e174c19880710b1a2aa41d889170a6e5b7c6a48026878b19bc33b83b100e1088e1118a6d010e0f14509873508ca14ba1e2c22314da021c218879b1421089633786772ede01c2111c087163e021c1118a6b078a089450143c5810e1e6c2448359142108962368087148a1dbc39b9149034a20ec41f93a50f7242c48ce887f141a0774bd583c5230603ec1b1807120c6108a111c0870446342c10983310f360d8c0ad8a11083a0894501470197260952297c2c3010e284c52292348447021c297870104462842297c52f0e031e6c593452f810e14bc0f688df0b1a284422181c5164e1dbc24a848f12aa5e14be18f3b146e28c2297c1ed010e237c2c68b270ede1254109848f1a1617e4a9c91f522ae13348eb90470e0214bc1d48be31212492a593c087163f54bc5094b1d8b02120a2a5c2c9058e152a583c6b7070d26564ca8087160d2c6e0c5813c81eb11fc39b85d7033e40e484d88b32162467407a8200962b451cb2b94e3162a20dc8fb825480bf5f4c02f4b19a48e2c5ebe987f8962b538cb2b836f228e20dc28788812f8601c2546c7412cae12348f6836f228e17d40f88a172e1621cca1b925c92b32a34043895896272e14043899c96230ac4201435d89de4fb49d8424b90ae24dc1ae8a0e849308ac1258249123625f205cc0b91675068605c81a095df02e4577449b8172126a44ac0b91129032e05c80ca816f02e405b420f8172083a57ac0b915e9086605c8218818b02e406244d78172135a1b2c0b906c92a7605c8a9c934f02e44d34177817205da274c0b909d12a5e05c8a96909b02e442642f381720bca1b5c0b906d51fd605c87f4911f02e444747b181721ec2585c0b91681056605c81588b9b02e42e6468781721a1a113c0b9044d0b0e05c82c28d2b02e434a458981721622114c0b904512c0e05c8ca8960302e47384a8381722a0a57dc0b919d92bde05c8d8895db02e472d458f8172163a571c0b918552b8605c90d288b302e422c4add817230ca56dc0b918192b6605c945693d302e44f44ad381722f52214c0b908512b3605c9504958b02e4a814ac181725462556c0b917b92a8605c8b82953f02e461b4a8b81725ab2544c0b9220d117e05c845e950302e4a044a7f8172516a536c0b9291129ae05c9486928302e44a04a6981722fb2532c0b917d5298e05c8bee94a302e464544738172) (q (ReplayFast.packedGroup 6 0x34c01c91b8850b006c038857b162619dc1998215132a1b345bd945880d317c40348cc104b72efc07b40698d56096c03480d3839203da034c14f0d56096c2fa85f10d6201b400d855521aa2c1454d829f05163a146048149242e1e6c06989810e0601a4318425b8bea17c400d807103e202ec81980c120de155407b857b15360a7c3cd80cb1db6512c7d682c10d45006e00d827b15ca026412d80f705460a7c292855306f617dc14282150f365a140f8884d289603c4757437b81ee0a8c29285530ca213244d6888a850b006c12d80f704f62b9404c82a30a4a2c1414f806d0f023a148c9425b803609ec572809900da2efc34f8a108453245c33f85911241006e00d8be0830f15fc2c28b27010e277200dc14f02a21e6c0c3877d0452006c1ec8a96803714943248b0d298e006c252422995722cbc0a8814f042a00e43258cf1283e2c3435e85230a4a132487884f31536246c14f944b109a3eb41718eb70dc63ae20c3c7b9176244da0bbcebb1bc63af429285cc82b31ecc0ad40d982e617fc9cd89010fee031c52d40c39756469202fc3870186021c0ac815b00be01c40cc8a9f01b2257410d893b033e05dc5c6896282ef030c043815902b6017c10d893b00e203640bb82290a1e09540c389f9198a085e8a78acf06aa297c49681852c35061e061808702b2056c02f8199153e086c58c893a81b3036425f805f03322a7c061808702b2056c10d893b033e061c5e28962830f05640ad805f0332030c0438217043624ec54f80710cee05dc114850f04aa061c039c3f110ea518ca3e858d2dea14b4489927d14625cc42e384f5003a0dc40c281490282579c45880730d3e116a10bc0d9097e017c0cc8a9f0186021c0ac815b043624ec0cf822913f21cdc5e280b104b645342f3876281b3017c0cc8a9f0186021c0ac815b043624ec0cf807101b227e49b788bd21b24c249ea92a9016103663a080c3010e05640ad821b1276017c0cc8a9f00e205dc11480d912c6085c2aa80c71b69085e02f8199153e01c4296818787fe2a8206cc50f132216948a88255030a0ea49e887ef254623f202fc15902b6030c04381770452017c10d80d9030e02c42c6947d1392518c43a90f10c6216cc92b8531116d061e0618087045205640ad805f02ee086c06c8a8d0ec6085454f893b1b6a031c2ff858b03be182c0cf8bc52ec641a420684bf0fc221442aa40d98186021c49d828513f1017e0ac815b042a030c0ac815b153e021c10d893b01b236d405881df030e017c4fc4187818605640ad8a9f010e086c49d80d912ba36d405882290ca6061a06cc0c3010e257454f893b01b2085c3b1818701862a7c043893b02b2056c11481c10162194c8a689f88383077c90e87f720e20704b168dfe842f030c54f80871276077c06c921d0ff221fc0cf85d712ba05640ad81770452080c55084ef042e27e469a92a108060bce337836a842f13bc3b781df243a1fdc838808712ba298c246836f0ca61c944b1838302e6085c79340d98186021c49d895d01b22a7c0ac815b02ee08a422e847f13f211e49c6876315421dbc8a3836f05921c940478bde830f4e3455041598186021c0c389f906f62a7c08f92470ff6228c179807102b2161c33b86f285e70dec54f80c3010e061c4fc81df2f36095408f822907962a8427782f324fa41644ff87930b22166a1e5c0c3010e061c4fc837b153e491c3fd88a302dd061e1bd8a9f030e15fc1bfc6cf18a622740b7418786fe0dec54f80c3010e047c0bb8229154208842778087023e061c58794cb0ec6164c2f68825267e16644ae437f86f62a7c061808701fa047c0bb822900e205648ef85870cee24ec5878763104a24944ae811315410dee061808706f627e40bb8bcd0ec606dc248819906fe25741e589db20b6084455081eb0afe040436f8ef308163b621e5c1990186021c1bf895d06f627e41148177179a1d8c0db87410922047c1118207085a2a842bf86cf0796299c80c840b1f7d10b63a08bcd0922088c3449715021e04442c9859100561b4c484802705820154599437f8186021c0bb837b13f22f343b18741092206642c287b315421a242f683cb044641521bdc213077a066408f80c3010e05dc49d82852b42150a142c1a30186021c2ef89630b164c245e287e10f7a12fc45f92a10cde232428e8aa109ca181c9e2421f8c0e522c2de41e78436056a061c3870186079c1098a9e83cf030c10d821f16c221ac23681e716a6030c0d7822902b64a443fd87d3103a228c14283f3246210b412a823f02762a84112837b16fa14b426289bd0aba288a1bdc86b06821614379421f90d611b40f38b530e82030c0d78b0f15060dec0ad834101fa57f425085af0b7620ec84d821f24f21c4c0388aa12aaa2e1a1bdc21b0185079e061886b0436084c0ad952b153d030e435834303ce2d4c39b8a930bae030c435846703461cbc8a481c321360d8c41f8a830e0a0cd68b3960515a5030e0f38b5310d60cd406481e716a62a4c435833506fe1cdc1bd8467034625444a6887f22ce45a427693d50a8e4934061802d02ae0d8c12c8d0b153e088408f91832cda02040f287a886ff21ac2358afa86f72ff443541e786fe079c43582290f6e0e1c24591c7042a1dbc24a8d0b212e11045f8837d06f60b2448b8a571252045a3dbc7b7070d079e435888d1526) (ReplayFast.packedGroup 6 0x46e2038723071a006c3bb8f5f201e3ac422a8033106642f4306406d938a056c3918f3f2356163437f908f117231ec9c788fd03d621e4a1685f91cee02fc14a818715e10116bef8517008612bc0189421097e1e04036802500360114a30406d80de01b408d815b22b205ac9e4895f15062c2c0e281bf13ae4c343f1411b8b1a026404280f72bde04260a8829280db009400d804592a6423c70388b68063010c00d86510e124c8c86b851705f60bfc17a804501c200c456b8253011601b4847878101ef23d48ac406d8b92056c00d82fb05fe285417a822b00d3056c3be8221041a0b0468a834518b500c60ad82ff05f600c2022c01b05ea0bfc17d90d72646010ca10809912d61fc412a8679028a3bc2018c7f1047e55ec50a401b803600c4444401b803601b473b864b00d228fc02283371f3e0b8c52440cf940a0ba416d8e968063042403480f713da192c02082510ed2006c0368433008a033c018809b011647d426b891b004e0dd408d40cf808a0cdc067801b00da090c13d845a821301a407b89ed0c96010412880cf003601b4219941f165e3f1422d80f10116090a07bc01b00da0a3a067c01b00da033c034406da6b601a4022801b021203dc2a98551074e00ae5578031005601c416d85f10bde36646cd85031ac901a60368045194e01b40348a0c80db01b4034c1f3008a056c00d83490452279c3be823500d2049c502825d041a15fc09784250bc61a8c2058e8e80d308d40f9801b04521df40348fc5008a056c8dc825d840e049a11ac229003607cc034804502b61e6c1a482350a5a28142aa82210b0e2a6c038976f1afe5c5211ac15b0232049a114c04502b607cc00d8b21024d01a60f9801b283e3f1432586bd21e21a74586804502b6049c05d820704422e9c03493232e224cfc81e41f3808a056c00d81f3074e00c47e3858700e101a6168806883e701148d34109808a329a067caaf051d011606780450036042473b8a9b046a2abc7e2863f0d1a1a1430a8f108213011400d81f3051d033e067810903e708d45578045003634f20a1c04f12362b0a084c235019e006c02282a7149903c648d90f10e71033e022806d80360a3a022c2350c7e01b49bd822b13a22cc40a18aab008e0114038814b0282006c4b9868305ce197c59780e50fde0424a69935b0f36033c2bd8a60819f511c4ca8b13090a0ce4234406d941a2cbc11a9607008b08d4022867f13a2283455b4045829608d431f804500da03942a985510d5603acb8880cf13a24dec5988aab01e208a40a18a4503e5033e5068045803608d431f80cf0efa0112067c031164901160a082351762415c00d9033171e4eec02380452cf617e43c083d91e8a085410d879b16522adc16e891f288e104c9b880cf06be26843c3879f1502097216ec9e91b4a02c43d88a8102e6292a11ac23502960c9c65f855321f2012432488fb05ba13c45c586c1171d0ea67dc85030a1238921bdcfbd1f7614147144327846a052c00d825b05b61494038832706f60ea4282935b1f790ea69ad8fba86f7052c16d862c864f052c16d852500e20c9c281850926b63892193c14b26b63ee212dc52500e2096c1938acd1c650c9e28185091c61096e292825b00e10b665958e7f1d4508d600d828f046a00c4325801b08660854264877d0f022b24128809914ae14949a1815305de0b6444586bf017633dc50b81f285b32b2432593230d7a1fc46bb90f0846b01c433b823485a301c486b941f09c50b0610282c0846b006c22d8235009e13745df42358036116c11a941e85173b043738ebc850b3e1477383271fe9096e7f7825b1c6909ee6ce8bbe84b714147f4414d922e0bba0a1c5930f023a147c040f193a24dec33f84b5122d03067a294190a06417c7a740698c96507c35e93b908b5006e060814d01ee0314034814d04f6050c06080f719821aac358806d0036132429282510aa60a7c1bd85f7042a0bbc52b968512fe1ce442681cd01e23ad2034c0c1029a03dc13d814f00d20a8c346406980e2006c33b8068828703040a680f71982006c4fa937b160a050c060814d01ee27d42648ac8829b05341428ac913ea13240a6828515722cbc3258767160a33044fa803904b6030400d8143828601c2142c14d050a09145724285829a192c35e803921e22ae4597876704b63304060801b04a20a2c151829f050a0b44b7891ab252e1e6c5dd93430a46330c2e3853703d60fa406584971f660b8c75a42d1829a192c12882a319821492160c20704121e32142c2510546030400d807109be050a12dc047171d0536060814d00361e6c12d8ca72825096e0a78a968393170c848419d9402021c9d040c184f6053c59f801b0392030416c8ad5090e2efa0a6c27b029a0b640a48ad52c2a15b42b786d30b7e0b420a6c27b029e2b9400d814d0546504a0a6cae50036504c1509137048601a20a1c06902ee0b8c7dc40699d7a0b8c7de401b84f601a40a18ab9165e006c03885810af6034c3cd90ed0e61050e0a68069003601c40a1863f0c9205446518e0d0a0a3dbc16f8fba829b01a400d80710c96050e35e869d161a16042bd80d3029215ba069c8ad13b901a600d806901a61a3415180f7177e072411a800d09b9034e358801b00d245e403680e5029a050c07582f9168a096a034c6b1135a1e04034801b0f3614bc0a7819d050a))) (q (q (ReplayFast.packedGroup 6 0x1a8a0b1c70d00be044600d86b681b3006c0438aee805304440148163042a1e8a014c0d900361adc0ad8029010e04444fd86cd1312273455180d50b0a1e8c3d9899309de16c410593ed1d7e349c3d29749248100a601481118f360362014c0290f4604440b1c11f010e27ec0ef89a514022aca088c0290f46021c4fd848500e24bdc0ad402981b2021c3cd89fb0d9a08540ad83450222084c0ad8071010e24e40148d33139a229c06a87d5231904461a281a081b3036410a80d9010e044410989388223056c0438111139a16140b1805f068a03644c481bd089e1fb42288ac503e60e1c3b7848f1a16425c79d8bf106ee0b244948af700aa3f520f9c15b00be021c0f980d88223058c02f815b010e03641098939022207ce03884b105ae1b344fd4111810e017c22787ed0a5a262482d9715087a0e1c103820d02221b4c36a878f122a5d4479d820f1471058e02f815b010e03644c986950d9e2b9c4ba8071139a084c1c3844f0fda10f448a842904aa226c42c40d980be036412887a303be021c4c481f31272067c90e844f15321fdc3fc87ed13f641c443f91ad131a163421e89150ede538c11081631062475c8fa89c904aa0614878890882c7017c3d18087033e2a644fd8251089e1fb40ef921d0fee41c48d6898d087a245406c97c313122734101899309de09742e8908f02c6497a0f9c05f01b209443d18087131206f40f989a5043608a45bf94e1132627ec4e681ff84865c54006801d0b31036603887a3010e03641ff899281b301c40ff82510f460364043805f00e227342c0811f03be2694b4c921d131a094e3a887f881b309443d181df00be021c4c4821b0a5a24e406c921d131a1ffc46d87bf087a27ec2f3891483ff09443d1805f02b603f41a2858703fe1fec45181f30de509463d181df00be021c22e8485143627ec3b781f304a601c413d815b041e2b9c1a2858717e2264c14789cd01aa0942147c15b0b0e0d1407e85d30a5a5df43628d33113a229c858885d0faa07ec9d485b9018e4d3c285427b80e2017c3b780871312047c4d283ff13260a3c517827a851f1dbc043805f089e1fb479d807113122734b4c80b108a2538c287914f04aa0d5452f80e902820b9cb5c891284a7017c04387a3090a27ec0f98a1b0ede11744c48253037a113c3f68f3b051e088416889930d9e4d4c3fb87f90ff641c443f88a3235a20c4a6680b104aa2fc407694e313465a82168d05b2d5613444e7428f88ba021c3d1848513f6286c3b7805f04a6113c3f68f3b131227349c689932476056c12e827ba572263212ed4e32f86134c489887684a7017c04387a3090a27ec0f98a1b0ede11744c48939134a086c1a2820f17e208a44c98243139a03542c282518fae4ea2121c4ef20b65c543c9952d14ee1b4c36a857484530d14367832483e71e8c043866f0cee19e4038825503e6264c11481bd0436269434a837e846b233c6ae4229810e19bc33b80710cf209540f989930f4624e49c69353139a1fdc8388221235a0264b3980b083e75dbc277836a80ef1cd403b4109821237840928df0821304a40978e6881ef3bcc75a81211c9d01a6034801b02121074991804f0fe243ec40790d70e1208ac07b915903e613c453d836a83e71c640e2c01b0d2d03de991804f0ca201a43f8810921ae1c24115801b115e167c62a80f724ae1d9c0c1cd8b0d2d02fe78b83911f9501a699190d70456006c0e2806922d61c6433f869680d307140c18109009e194486b93230e1208ac018801b22b207cc87d867f05221d9c35682ff05ea1a5c09382290b921bd441786ff00d25dcc6c640698ace02fc62a8068817f3e347d7831b201901a600d86ad017e14e42fa8f790ace01a4086841908be3f4437390048453435c99181090e1203dc28a41f3a646013c8ac81c503061c24018801b0efa0bfc093801b047e08acb408063138507163c090d700624d0c0e241eb85761b2a0e2d32322b2435c0848031003608ac1778a35074a4f22093c127037f054c0ad418380360bea0bfca1320190426991810913dd046e39f85ca8213042419993230306480c02786510bb2435c384822b0062006c10d815b05fe046c0bf876714ae330c093891d136d046e00d80310456435c99192030bb222bc0ea82ff0d5a042410d815b153a0ccc0e587090a2a245c37f8ac71ce60e4c099812d1d5904260ea81cb264622bc90185d921ae1c24115801b02120a8c33f86970a2a1bfc1978a9c8213075499190d72406176400d976f0436056c0c3808b85f63f52018c781006101b65af8f22806300c425781d322b101161e983d0806300c4a10804300361ab435984af2fbe145c02291ab00da0e84084811b037e100c04582ab11fa11f40e2908f271e07ac2c6801b0d5a082c87f877d14f221e473b41c5905e08842e4801b03d60b5410893eb17e506fe00c80f30556496a08dc1090132100a084d1ab0742163400d8c4507e20f7412a8109010a046c4a9869711fa423c53d847d07ae06fc4e3879b019506fe0428dd0823702146e8822f02960c02084c01b1182027400c895280db12bcbef80450e46145c021801b0062508479f943900da254c84781b707c20424110406d80361c8c79f9297235616343be806d010a24b447e887902a239da036c77d0e463cfc94b815b138a01b41c5811b0f3608840c38a370b61) (ReplayFast.packedGroup 6 0x5a5a168c22504a907fe043895b03fe021c25c815b132a046452886cf0afe2ba2133c15b068a00a40a680b112061cdc05a80870cee532412a82d104ce286c23f80b9041e1e7c3cd83fb047e12e42558a4285a3056c573814d016200a405a944704f60b4492387f910fe565c12c42d1932a163c29684c484f75a6412c4267a5ee161c33b84fd0162173c39b8267155a1e6c02f827b2d32163a13dc16320364ac480b42678b0e0d142ff858b0c16077c0d280fd248e1f34b0787f70ff207d427f41f3a0d624da0a6c1f3029a01c405a8029010e099c13d92470f162ab4ada936e84f71fe43ff887f11b64dbc637893684cf053403880290e6e07cc05a879b04ce4d2c923426780e2021c3c58559132a099c972815a84cf021c4ad805f00e210f43d0876f145e163c2c084ba83e7053403880b50052021c39b86770ba607cc8a88fa30e0a16243a3887f036a1e6c09c41f383e6079a12cc79b00bd07ce0a681f3097e01c405a8029010e29fc12c826700bd096633b825d26721fe443188cb25e2491c2c741f3829a01c405a80290436056c2c381f304b2099e3cd87510271096610d84bf02b601c402f825922b21c142c383450e6e19dc5739423185e1fe445084e51a661b1493e924713290966043818b05a107ce0438fa30b1204440dac44f00bd05360a684cd036a3e8c2b141b5829a04440a691d722ae40c405a802900be10f41109157010e177c1c3878b11fe243c0ef89c90ede5e6c228844f084e09541aa80ed0fd20bd404c96af29c620a20a6c58d036a017c12c8267043611440a694611216559c4279773244d054e043844f13ad05360da826704b2017c04c845106aa18740f981530f2a086c05a81cd08ba298c2c68029010e134cbe194e3047e053452f861f0592031c0a0906321e603c40ee84f32b5e147c0cd84bf04f6163c5458b1712b109ee043827b2fa61fe443192470a9214a44ca427b85de1e2a133c259016a054c22e80290e6e06d402f815b04ce0694a7092470ff221fcbe9895904ba03f4a7081df010e16b43a582250b56061c93089dc84bb021c222870f0b11096605a80290e6e06d42c682552b7a096433c825d073a099a12ec21b08065e7c7c7415383e606d4531805f0b1a02d4014808702a6286c23f858f04ce086c12e878b04aa100cade82d72fa60cfc12c86790292228476983290dd9099e2c7815b12ea15844ca425dad921dbc043821b01321e2c22897d3089e0d54431879f09a6538c79d825d047e05344ca82c90aee11da0a9c1f3036a163405a802904f6099c0a982dd06020264014858d03e602d413d8267036a054c16e830100be11441aa861d05cd0c0612a95bd1f150b9e0da805f08a207cc13d80b504ce054c16e858d00520b5c11f82e7056625e43c995b685cf02d40f9827b04ce054c0c297c310ee06d402f8451010e0b7410d84d3005208fc5358abf05661e6433782572e2250e41b183c70f62400a16ec18504365f0c269805f08061fc41d083af0132457422883550c3a297c535814d0282038c496869919861e6414d921682a702d40f9827b04ce086c04397c309a606d402f858d00524564382871d05ba0b9c201809908a20d5430e815314d6038c21e814d0d32415c3cc93bb0b924d0c2fc866f053616b4a8088b3123642c492387a0829b053431842e7836a017c0f9827b016a099c10d915905ba134c173814f1dda3f4418a942f20090bbe101899685cf3abc0fa8f2085bb16340148141029211442cb841d047e0b5e12a95bd24b1099e2698221031635f416b95b10232099c99f85f30a6616a216bc2210b1a0b5c277905712261e4c32b8f3885af056c0438a51030e3bca13dc1b500be02d4014808704f6491c16ac44f0f3d09ee04387f92fa609ec168c44f0b1109ee0438251889e1fa20f9c387036b02d401491cf0f36511c05c8087027221fc8b497d3112e09540da92470ffe236c637893713d6086c8b2815a836b021c4ad858f0f16086c04d815b14ca29ac2c289c51d6904e63fc88d5248e31bc55640b9890211fc55640b58052085405a805f0172056c09c879b0426056c043893709024bdc0da807082734b94be9807111aa177c637879b010e04e40b5817123561e1a05cc0b500be085401481f3017231bc46a91670433021c98493028173056c3cd81a3017213f400d80870fbe263c0b981390a760e54ad0890315021b744ce8bc504aa08e43c3857f047e3dca09cc0870fbe0d144f580d50f66161458985b101f604e47078e5c83e702d402f808703e6084c3cd893683e700a410a815b0172084c0dacc6f11ae228c3e9878302b60d1404388ff02de265c1ca89590b62161481f40b980e202e424092f6817301c40cc92e5010e084c49b40b588ea08540ad80b5037a1ddc014819909fa113c95c95a1016209542ef843d0172237c22c40b99a1610a49e540b58eee085404381b508ea0664058858d042623fc0f984d32f86086448781ed0172123c3b794e312ae2fc439f80b484331ddc47341f3810e4f2c3f48d0b043106d63bb81b503320e1a0dac777070e084c0da80291206021c4cb88ff161607cc21e890e83e708540ad8345005207b405c848f1a16425c3b793d917e23cec1bb82c9125209542018055245906d601489030eee08540ad83450afe084c5858ac1091e10a40da825500aa09647c141a1887a)) (q (ReplayFast.packedGroup 6 0x44dcb1595470cde12fc0348011009a01242d8820d17e6015441a82ad0da20fac38287330a2502960db874100b2066427791372c561a24a8e86430b22244c97440238052046410980b1042a008c06f83f100aa02941ae8433029a017c1c3870d0d120c2c83940df81be04640148023250a084c10a81b71e7205341c38741033212445dc84ef04220384a8e810f214a25249e9414d81be04640148023250a01bc10980b1042a056c043879b24f6054c038814d049605cc44792f682a700c400d821509de0d742d8851d146e12f40208bf2804700a408c8213042a06dca06940b2e6e00fc04e84ef0322412c1f880230b264bbc51993f70e7a07141c340df8426037a0a6c087016253dc488890513d5037e2f88029036e4fdc0a681e901be0644008815303320464014838700361a4206fc1530332046401481b72a46063406f8209040e481c76e973081bf0e1c00d86b301bd05360a681538bea259a0a6c199070e0664038821502b60d140f68119010e006c8d580b10d6e04ee12592f708f6223c43d8910823300a40db80250426046410a815b02760d140a681530b1a548c0ac91590b4a58043828a21097e1d9c29985f903da259c06c80710d9a161ca1188a11a65056601481b70232054ca91858d029a084c012815909de55548e7859d0e7a18c43b397732b51056601481b70232054ca918213029a006c012815922a21ab451040d9810e03620accc550b3e006c012864d009a1df40c141538426046410a815b005204ec0db80b103262a240a9805502b208540ad8025010e35440b78071072a490479187330b0a4b6c4eb416f8b0e3c8a0acc2ad055644dc03885870cee3caa0a9c213023208540ad8029068a05340588a89032600946a6815300e2161c78b4153803606dc4a99240829b00a41098119070e04ee0db80870e821e6c0cc95550162281c0c9872b0d122a246ad4119842a024457a81ed0052122c8e3815b0122021c08c89a10426265c0b88025036e113c225805f0f361da49d58a130dba2fc41be811718aa3cb46ac818724ae288a08cc08701222684109899702e200a40cc8b130d9a1b7444a8af5238e550479640d98f0e10d43bf409181b20e1c0488119042a04ea08cc0910232446c03841198122046409dc97502b504660488603023214a43678577275e266c4348867067e218444e82550a821bac04c8f34823300a43a080d900be024429d8557010e041421e87a12cae1234010954281b31e6c08c80d904aa02442ab8087142615dc19f86790de2262c4508a51020a21fc556873506a604e610d878a8233036412a80910aae284c19f86791316040405b40d98f36036404881590122021c10d8215126e4e3455640d98aae1b7404885770d9e006c29d80870abe056410a83551fe2373403b87a101b253d480c830722e23efa06cc311060a3e5c77c8fb71f7d029e2738677251d024604880a7070d03467c8894f1ec502460888090819b15ec81340a78f36017c2ab8029010e1b3c05381af0426086c0ad8a5102320d142bf8ee5087a113c02a82350f4244fc3cf40a78aae02443cd86cf01a200a43a080a703320854248815b068a15fc08080cd00b24ba46e6876b14f6288a066c0cd15790346228805e814f1e6c02f8087014e034421e87a081a3021c053895b01221e6c02f802901a208842278a8d0f3d0346014848d0ede2fc42ab96570042021c053878b12b602443cd805f00e24f7433b857b15ce056c0768ebd089e07d43cf8f2b06de3cec58a8a6f14b9029e0488557020a02e425b879b00be00a40438221014e4a5447f890f151a0942053c22101da1e6c02f8029010e1fdc3fc907110fe029c09c82551062034447f80d9016104e61aa95fe814f08840148741029210cc06c80b10b1a5a84053970e81b3021c0b191af13c22a24546890e81731e6c05ac43d00bd0246048805f0f36021c4f580b500ee163a05ac08713d6155c36e809100be1b3c0148735016a49ec488847b128e235446b887f0fa6207445180b90426256205cc02900360d4c12a83f1047e04ec05bc21502b502d600d8029010e275c21a89110ed20854245821303da471c5f88959022e208c0b88c551ab102463bb83870122026c0ad82150b1e086c4ac91ad224e4d4a04dc70d0052021c04d858f089e1fcc21e89d712b22c3c488409b8052021c21e8153179a2442048c557010e02c42c6847501225e1421e89108123155c05884750122056c57380710b1a250401480870232163c114843d0cf2244412a848d126a58e448d97c302a502464a08029010e086c4ac8153087a2444b2b91ed091a00840f88b14802f005c0484029810e00a405a814d01621cdc2c585cf013602dc02f92b90e1a02e43c5860b034a491cb5e87f904aa21fc3e195970e8e139417980708173086c04d40b78436021c3cd813922ce08640f9878a813702d4110814d005202d4133807102b602c448185cf0b161cdc05c860b034a11fcb5e94e104aa491c191809b0ff21fec43f87c31146139405b90cf00bd02de043879b0036056c3c38a0f047e05bc05b8523133a443cb8a40b982b602c448180870f3e07fc05c8aad18de2ad446b82550fa62074451809b07f6036411f82d70276265427790612a5a1adca7f42d780be46cc56541ff810e056c05885ff0f36017c25c81ff0b1e29942c292f3116a) (ReplayFast.packedGroup 6 0x354011808715b2078405a9203022602c42e2858b0bfe49f408c8aad13d6086ca70815a823318243b0922311a6214c293856a816b01cc21a80d50046021c3c3879f0b1202d2089c029035e044c039840700460354a2596dd27ee10f402f84390d21044e08780d500e6101c011944b010e2b642df85ed1b7a15ac540410f80e6101c01180d52896021c56c86dd0136043c6bf8dba821f035436e87a500e610f402f8029035e4fdc36c862b038903563cd80b980be10f4039409b8cf20b42039c0730f3601cc00d8029010e026c08780d502261f7c3bf836f02321adc10d89eb017224dc4c7813900e20704b24845d228e2384887933e8273597444887050e010466011815b0442006c01480870afa1174a70813a8227026c39a813900e6026c2428029021e1cd493288d9224a235c45188d320e20fbc366801b010e1adc10d890f12b223fc61a80b90c0616bc058842f04aa0cfc06fc6790dd90356048809b010e2c4c39a80d507de037a087c09b03be01cc043810f0f0e1dfc089898f0232056c00d8087084204ee35b89ea823317fc0438adf043624da089c091010e26743b48787004a006c01481130d6e086c4f58937033e05c430c8f0727aa0ca4188845d0fce0efc45187052bf6560c038873309de18bc2244113805224f40438787004a056c07e8619126e06240e2410f804a026c0398029090a043c39a811307de499446c9125023204e6413815a8233021c10d890f186a24f40cd95230389044e04d84850122021c4d08f0701e6265a087c0b5013503ce10d80d4816b02d406ac9f102b502d604380b116f61cd410d887107de476c3f4409b80e6008c04387a1155a026c3cf80b50e6a03540118091132a021c4ad802900361acc35b80f30f023442079c58d003613bcaa4862f12d902d604380230f3e256c00d8029016a1e2c39a872d01ab4b6c584409b8046026c110802900360dbc622802301222654043895b035e0fcca848b9d0bf609947bc85f127ee071204dc023010e04e40118029010e256c00d86b701722ab439a86cd013502e600d91ab0e46454435984632099026e011801b0122265435b858f0c0600a4584817301362e4c12a8a03067e26fa04dc7050e4259743a6962100e101ce0118087013602e406a80730f420e1c079802880e7026c06a80b900be00a4043821b070e03cc48788f300e60fc40874073810e00a404d80b901aa0e1c02f80f311e6086c4878073021f095495c80b10ca6143c038407380be026c06a8387005202e410d808701e6243c0cf88f3021e117461a87f720e246b4058865300e219dc0398451042d043e014874100be5874087837106e6044c0068535297e28c42df86d30f1e244c43c9033048e39dc18e835482272794013824508a224b41aa8e76821f46fc1f38961297e06cc45b89d5048a114455f83b507660e0c82240f38e820dbc8f6848d2cae17d40f781f12d92451c36986d50d864ecc013824901e60fc456889d511320d548df885a81e751541f685c70ada05240a2928d056d035605c809b0122021c35180d501bf086c4cb40d58122021c4dc805f005203544ce91ed091a595c0f88021162a4ae44d440d58046024455d89948173017c048808701be03cc06a809b00be00a408780b9089e044c1898025145e194c89841139616017c04392b91365043e02f8087089e2bb455d8b0a81e7086c04d40d58046021c0da879e8137008c04d82208173113c22c409b81aa287c06a80b900be03cc02f815b16fe0d1407e81df005206bc0128023010e2bb43a0848d0626083cb2b8bf10d8a043c08980712aaa4904058872b140e026c2c28dce8227077c2e986771a66227445090b110fe07ec2dd8c5f0e8e0974058410f848601c433b828e81e7008c04382d481ab008c04380d50f420884079802881ab00a407080d501e72c3c1c340d581c2056c07e80b900be1814014808711e60d145bf877f01e6244406a858527521f3c979825d14d103ce3a083f3035e056c29684c507d626f465689ff044a01c42c3811281c3008c11040b980be024404386a3089e2684014815b004602444ca81df091202e206fc44f134102e65388b12816b10ec011c0910052021c08c8023137202d43518215238e084c2458bd106de451c288927b0ee2265c68380bd19920b2402f800b20ca21cc1f887432572095431889a90a1e134c03840b58122021c01180b50172267205ac091010e008c109899703c202d44ee81190c1211ec3b086cd2f96234c88f843d00be24344d491ab02d608548de815a816b02440118087016a26a408c80290426265c0708b1301be234c8388dff097e03cc351848b06de2972079d0711bfe12fc88f86090bfe162c0f087612e861ff442940e18046046404880290f362f340d0805e81bf2c4c91186a324f60e1a05ac09100460464014947d06761a8c05a947d06761a8c10a815b0f361c8c589915708f64bdc0384023823200a401180df00361adc391915123560634622801b036e548c10a803118921a5c89b8f3f2bc20ab407940df8052008c2c6838700b31a240cc40238052046410982150046037c3a08059033212445e680a520b65c543448223013e1b542c880b30f12288a06fc02300ab04441c340238052046410980b10bfe08540ad8087004602941a2838724f6015409d807080ab49ec00d8215036e))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e1d38447089a26821d3c01b130e10fc64343a1880e2fca1cec64b04960bd21cac78f0f260974a0284248707171c038437f8cb60e221b8c2af08290dae24c838886c305e49fc821905e50d7e324807086bb154c73b435b858a115434787770d710d560cc88b907610d4e01182e08683008c22943378046231a196c02315050796b2b802c83c722e405141d78d3e08c20d3c16103ae0e846bc4181804627a20b9c41f005905c6011847282cf108c204802c82b3089c0fa411980e200c41d8410f86a2058c33c93788207366c68f81251a7103fe489856a81c31d0426540d58a5a0c12016c337005a54bc08c402d82ce165407f80e10bae035408780b702b2067c011893308da0d0cb61966d25a61e6c41d883f03c6079402f90b122ce110cba5972f020600b49eb416f9fae1b9c805416781fe02dc0708e8702b21e6c02f85fd0e1a008c499819f2d8659b441e85e9245d03fe01180e1037a03fc110416390fe459c9bb40ff84b224cc1a080e101fe3a1c2c680c902de06dc3a0849100b2058c84783eb222e43a42ae86a309ca23742bf897502021b3c3dd8fd502e619bc14a81e90d510326be980c882c7163407080590d460f944ba8173088607a44c8845881ff24cc3bb834101c259ac2fe870d088e11640b380ff07e2058a0b3c93301c2175c0b7847303ed058e3bb85fd0e1a0384b358459233605ac2ca80ff047e52ca07fc0e112d2095420a90350cf216e48f392810d4612fc113805900e21ed46d040e182e2079c07f817302c60cdc0b880e102de026c07f817306aa079c1a886f3065a22a2070c17106a6046404d80ff02e61e6c02f835503ce03840c082130d8a008c1a281590dd624cc07e889d114e11b422190b10faa059c22c82012346532c2dc806f044e1d2458d8e8681c31d040b881af06aa03842f783132a3a1394113874927ee069c743418182e206bc1a98119013603fc0b9879b00be0d540f3976d25d211740ac802301fa0d1449986f302ce110c44f88a729961164838885d0faa139411388e923824d44743806f20ba09520b1c9750d4503fe0b881e70426056407f816302de29cc19b416382e20d4c08c879b00be084c0ac80ff06b61a8c29681e70b0e19dc0708023068a24cc221846d08b21f340b383f300de532c0c08223163613dc51c8e870aaa17f40b184bf21190d6e0b88ae703cd03fe0b881e7042605641a9811906b61a8c07f857f06ba0d7c011846d12650d7e10994531de50d760b881e702b21a8c07f857f0f2e514c4ec435b82e2084c0ac879b00be079c113809b24fa1e5c3c98023068a24cca95844308da05bc22c81af29960fcc6678d972bb60a5c20a435582e216140f34353866e0d4c0ac821302e10d4e0b881e7300a0d44351833f8136427219dc2f309250cde0118932865f06642e54329844e01c2193c18d00e10c961138570863b07a42d24315876253f40fa4305844e15b208fc11f17d1028608f80a0813b047c04e4115823e045208bc11f022d0c0608f83608443047c110415b823e0d6a047c08f02b5026604c815a810b02140ad4097812e056a076c0ed02b503ae075815a829f053c0ad41418282056a0a4c14902b505460a8815a811b02340ad42f386aa056a041c08302b5042e085815a821b04340ad40e381c6056a074c0e902b50396072815a8297052c0ad4107820e056a0a2c14502b5051e0a3815a85df180497942e78822152a04fc145013d0b766f986a885af07b433442d5871a3872168c01b14690a3e3b9853684cf006c5774265845e20da12ed6c90c51094600d8ab08497006c4d742498c6e2122122c01b1851090e00d8c2c846b006c5fd423180362c8a116c01b0d7508a600d82308447006c56d421b8036331209bc01b026d086600d8a74842f006c513421580361ab2107c01b0d65028627e80a083ff13f426d41fb89fa1382038c51d00e107d628f807083e7135403841e9899a01c20f0c4d100e1023e047807083bf145c0384099813201c204ac09500e1070633f80708373133c03841b58d0201c20d9c51900e1068628d8070810b02140384089811201c2049c09300e106662798070831b13c40384189804a18c2043c9cd010e2d320c2c939010e2a120c1c4010f1505ce488808716b505c64878087150d05be5a3891482b32bfc3d04153932e021c547414d9326021c5a7413b952a24da09ccb5513f50466a68877e822726c4043893e821f2464043892681e723fc04388f681c308b447940d9936a021c4a140d5925e021c49540b99376021c4a240b58c163702058c2712b79024600d8b9080e718ac0dc4029902e42f47ac402380460244043807301aa02d405c8029132a2c4c5fc8996805300a405a80e08053006c35b8023016a035403981e10052021c06c80f312b62ab43c5858f0c121d84911873511a62354486887f01620d4c39191ab04aa45440c6818506aa2b3c01889cf187d03ce00d86b7004602d4039808701aa2b6407989eb126e313c3fb9071021e02c46ff81c10981043e2eb91ab02d65fa2079c60b00361adc01180b501aa01cc203944b010e2b640f087610d9a488cab0944529b2555c46985b501f622744ac860310a6591c29380712c2a16049fd95fa81b301cc21a80b501aa101c011808701b22c2c5fc879e816b03540118091016a26540798b12816b043c039843d00be) (q (ReplayFast.packedGroup 6 0x377c05780db0d1e1a6472482bf1c2a0b6c72382e910022054162831f080e106c72042e985c2184216dc8ab04810afe34c831b1c91014e15f864700a63c64724866106050906716834501b508267228e471c86140c354413186f61aa206dc0db1c42082412082f5057a090471681311c921b9c722424181b638841788209848208246ef424181b63884175839d1c09082606d935b1c41036e15f80db095a0b6c16f8e2d1c0a07ae17c82451c8a391c3718e4881b70ba406d813103d6036c1748131057a192c34c82091c9608ac333863104820c1c6fd839b065a0cec1b99476860f0e941cf832d0e1e017c088806922a109061048e4b05d2036c0988e3b0726103c196802d06762024a3b4209857e036c1748131057a08ac684864f04120cec12082bb0cce1a640c48f190df21bec71d840f005a35d403587ae84130ba406d81311c5a0954475943f060e37ba06dc2f305d21a6417e82fb1bbe3814057803301b61f1c85e860d1c96191ca5c8e4724ee5a34478866704110ba67248e450dc6391c174863f11260c0e18d8e1485d31b9c71640538cb6014c25183a90261094616f88070f96111417e8dde80a7388471d840f005a014c20f42099c0a0e341cc874503121bf47254131826238b4722821708ee3814104853b01da154c1a785870472390a104ce450c7e0822098c63f1c5a377c1748e4502620944000853b041350bc3c0820884a338b46ef82e91c8a04c40df869900a6390424f863f0cb61f1c3e490bd0d1609447028bf30066101c30683411c963c643a242519c5a0ba467782f51c45082632d8f3f0c7e1a643188e2d0412377c174843b037e392c128942f0bee0ed467782f51c2a0c0c71043b59c5a377c1748d091c0a212c1cc8d7f0e360cb2104ce45075210ec32d8e4b1e7e18fc34c821705ee11dc31880ed01c63884702825107320cb41dd83b506ee00b4bd0840b0412390221dce2d0262377c21d8477842e0bfa21dce2d0262377c7258e051b0618ec1cc863f05ee0d3c1a885870b0a08e421d8e430eee0d74a1743a99c9639146848d0d042e388417e82fb1bbe381405780330c760e643068023100e16143e5844484a3342483a865b1c8a392c79f82510c7e43cc10b86310eca537c63981bf05fe0bdc7028e2107320cb41bb802d0816014c72042519c9638ec1c98d090cb618fc87990a904a20cb21bdc3a906f511ce21f802d1fc6284c113927d0e2e283a235c01f022d008e011948088d3008ca4141ab804606aa231c0232dd10cae011832a88bf008c553436580460d9222cc02309d1115e01187f488a7008c581445180462b8a227c02315c11136011882c8897008c66544498046310a222c023199911060118c24887f008c515443d80463402136c02304d910ee01187a68873008c4234435804624c20bec02302f910b6011845681b7008c06d400180460002214c0231355108e0118b808843008c472441d80462e2220cc023110910460118856881b008c42a44018046210a1ffc0230fa108b6324822c87df12cc07b840b256d0fb67e584091fbd0fae71e838f1c15018e0318d5287cf0d1412d42c38586009a1f2c1e900e10f769be93f887a744742f687ab023a342c0d883d286cf008c541979306cd0f660c681c10a410f4e2fa85ed0822299c9a243a79e163cc41cb8f768127123c3ca848d271e172a044c09301110da60d994ca865f171c0e783b086335a041d8431591461bca170c27108290a8600d82e5101a033a13bc52d0d6a155402181fa826f089c18a412f8be61e3c2b7412b83d24542044c089004d04a60d6832e81e304941708345024a04ac09480f11c6e4d6c1908e1e8257161c1928345024a16140958ee926b618fc76b831b23a620e486d8ec904e20b7c11c83191dc504ae092812b0dce1b8c1708ee68257049477e86e905c23ba2078c1250b0e0c942c2857f025604bc15082e11fea4d6c18c8feb01e227447aa8fa1047209dc7c38f4915f903c67f58d9f007a09c41658369026e08641d38fa10c9603c4111436985fe08e47aa43198aa6061a150c5870b0a04ac0d0935b05c23fac7d482a105fe3d5411c827128d20c647c342a1955e3df2097c12b024a1b8c9ad812f05c20a8414e8d6a85c30fe417e42a1a6b60a82097d35b082a04bc150c3211f4d04be9ad94691ad504962c38585025e0f4c150812b024a0b843718369082a3a9c31f90db11c50da613883691d4e06840da82a91d4639dc1ee8e7886d30fe414a82f1055e3a2c18c8e9885c304940958ea9082a0fe414a8e8d06320bc474d42a1804604bc1e9858506d239bc0988ee9082a0fe41508271055e3b3c77e863705c20bc473d43698dc61b9c2c3812f07a616141ec84151dce18fc86d8ed107ca092c1b443e59cca0684771803507ca3b241ce831b1dad0f9631e84c7142a207c0ec8807080a0e3411e43d984e20f6477381a1055206d47718e771d920f76125823887b30fe414a82f1055e39ec18d8ed4825f04bc0948c3125be10541fc86e31cda0bc414b92b7063639821e9c3d90dc60f740928c831bca10541fc82f1052e0f4c18c8dd887bb1b8c6ab8ded1bea10541fc82f1052e0f4c18d8de887b3379c0928df687a7376c0928dea87a300b471e8d0f081e17e488e8e26821310c421e8b0313b226aa07bc10901ed0f2e33288dc878f07ec1dfc18d0761) (ReplayFast.packedGroup 6 0x5184096818906fa06520c4c73d0c42049c115818926920e1c0c788810f32041c55e418f891a287a0c4d15d070d04b602e90fb05e604cc1528127017e5184384804f00d2194409680b7109e062462a818f02ba167c9fb811c82671c24027805d00d202fc32890fb05e604b402f832d0e1e02dc0998443032e10641ff884f031205ac0c7816102ba14acac187370841065e310805f065a1c3c1158a1f088610640cb8421255601bc09393310575065e39e8115070d04ce384804f00ba01a405f865121f60bcc096805f065a1c3c05b822b0cde0a44b3b85ad024e22cc07d90b1026618840cb9159247a438c9a487ab143e06a450c83e88353017c1968a1f0886291c20c960907fd065e3109773031e16840b0915d143e20243ce8a088267213c0c4818f02ba4df2096c627109e5dcc8784115933e0b1c173848d0ee902fe02e806900be0cb438780bf0cee079c2c38651009e07ec0348709022a43149f088a527f23cac1c88ffe822b079c2c391592052072c1ee40bf80ba01a405f8651009e43ec384822b03d219541098387062604b4357882f0252045448d8a1e822b079c0278709045646e42fc880b0a62009c08a81a9024e0a7c0ed412d8626013c67c8196817f4c8c09680bf03aa456205fc7090ca2013c77d805d21f604b4034923d115e4f8414f832d03ce195c1138345030e02fa096d32300ba43ec328804f1df61954034805f065a08ac11d82a3070e1c3c18981e702ae08f445793e103b636444768133025a3ac211ed00f02663f6a11dc05d21f6194402780691df61954384822b143e0ec40cc891b21e5028612f82611236004c39483df12ad01a6088806880bb0174050823f082a079a02ec05d26460284034823f0e1226043f881e704aa08ec19e823d035e33ec120c741070d08f612a95bd08b23dfa11dc255069619e4bcf8fd6846710c421c825508424c74b1e87f88407126c01640ff891e00b2061cd0b0059028602e932300d208fc11980a104aa08844c0805f070e030c6858419086200b2050c22b0e121944027823f00ba4c8c0348efb014208f4016805f130202dc218802d066e10641ff89a7033e4534aab8421082221d43a0823b19f611e445b8203085214d407f423d847e08f45f3848d070d08f611f80b71302095411e845d070a19e412084a1107620fc8ce887f2c761c14569816b26c6060c6008184848310641ff84210bae5aea11ec23f070e08ac3b789551e76009c0cc8085076207f4849865d2689028602e9323009e08fcbbc86510479017611f804f0ca212fc02e802d01420904104c25503df19e408881eb00bd028608880a0818701e41a786790bae07bc2dd80c283df01e41a7867910ca539a050c0a103d20174016823f097e095402f867903d710c40d6c05f2606113c40c40a1847e05e4328804f03f6028402e802d047e07ac39181ad04a907ae328804f03f6028402e802d047e45641d282550cf607ac1a7830100fa38fc71a840f05da38a20f5c1ef047e013c050805d005a03b4088805f05f6095409380a303d633fc2bd820883df08fc02782550cf6028412881ef070a05247eb41ef8cf60d3c20a9718835b143c02f84310831030e14488130e9d02860d6806f0ca2013c02e802d047e079c12a81ef03f602842c3867b24062aa4a4d8cff00be1c1439985d301860826218842883df06b438481df03420cbc0ec911903a607bc08d8b0683df08ac0f783b70dfe288a0f7c22b0df2288a0d6c04f00ba08fc0f381ef04120b141df83b10332171411f8255035a09ac16b41ad847e08ac0d68a2285af0bec47542c584aa194402782c4841305e4104813d0e1207a4b409121035207441c5811126a9082638481cb2d0107be11f825503ce1944027805d005a07bc09e8209058b07ec03e824102ad08260f4811100be10c4981843908424c743fc887f2d2d07be3a9805d005a05ac0c5811100be10c47cc9302835b5de486e405d847e06b420a805c835b07bc3848209058a08fc02e8255069e5424115804f004e0b840d6870905ae066418c42e181122d4416fc58705b719ec7f742c583e20fd20f7c2c503de0174104823f009e1c2411582d723ea08840f681b1237217e42a78127022e019c18c42d784aa0d3c03e867b02f238d2162c05d047e10520f7c05d047e105411f805d0602013c04e805b01aa00541158255069e088416b8a130dba03c47f8405d83de0172128c05b01450906bbc823daba2456202ec0ed05f601740df41ef8412013c3288709045608f40f7891b0ab6044403386af0b960186417838680bb1c24104805507ea013c328822b1236021402e80610d5e07ec417908e847b1c241fa82098ed21dbc1c341eb810a19ec805415b891a00b20abc24102ae0bec01440db900a1a2c23084548053036c0ab824105e2388470280291c960e6431d82fd1bbe00cc11e82510b0a39120abc24102ae38141758a6d1bbd055e1ce84ad03d60902029c64121c500a612080db00520bec0ad82a3073a12b424e8553041100a61208e050052388417882eb26b6377a014ce050c8e1e0412082df05fa377c01980af00a638ec3a2840f0c1e055c6fd82bf088a14ec35c88af0d1e390c01482c4857f1f1c3e290bd102a430c11e40539c0a191c3c082bf00a63814723863704820b7c17e8ddf01b61ae429d82e106a50afe12082df05fa))) (q (ReplayFast.packedGroup 6 0x3445fa82f50849034673b80d1056e0af492e9123079e49c206ec76f17e210cc35a86af105e4d140278e7701a20adc15e925d0cce448c13292710fb228a440484d906ad034632d93f8818b10cc35a86af0222101c5f9804f257616a4027840700be287c218823f07fe0e141bf847904390146041843301261ad4357808d0222017c01c80511cee013c5fa92bb084a16a401682e508620ffc23c8a1f047e0e1452c8fde80a3024c35a811100be00e40a28051001a0b1c4f9802d03f6163443c812f08620ffc492842880a3020c01c808d01261ad421986af105e0e740a281e713ca1dbc9a280d1157a031492e866505260374075804300a20c640228a5c81d7020c219803903f60c6452e82e91602009a06ec58d211e526c46188b72876246c1fa85a481a300e4041852d266e0aec13b855509b228a2049c08d0106044402f8039044608a422382670126178c8a3847f0841024e34f839d046208b416c408d82221e5c3c880390cee020c046852d24fa15542df84f50c92042c9fc8e7708b6013a046c05f0072020c04682a10af6111c214408d83ce1e5401c86770106023473b804f06321554298809301a201040f140d185520a940b740938106272c0df408d8d6a079c3ca8791010610cc01c853b073a034418c855513e603e4b2b8051011a0f4c0df408dacae01443ca8677086651440f182e904e2009c046829916225184142828b071a1144151857b1ee102363ca8307011a50ec04993c109f60ad2046c5a5163e1caa028c2ed00a20234a35817908060a4a068c03901061534085858d03f6010ca5581be8073020c01c80d10866044435786b501d6037402781e906ba07842a681e7023a0e1c2d4810b0b260c2c0c88303119a0ee41b3411d82220e1c01c808301a20374027835d03d212fc353876f04fa0824016410b882e03e206ec0dd01060c6495d80eb09f200e406886b50d5e0444219853b03ce155405b80610a620ba408e81bf04fa023c0d98385004e172c45b815d02ca169408581cd1aea0e7492784030605042e3cc88e108e503760418319257603ac01c80d10d6a1abc088843305c21aa41c18085012e02641c2832728da18c403885c50aaa02dc2fa8531004e042c0168a1f01ba0de4160410b87021c0c0998169073a0a4c1d7840481bb10cc0e680dd109503ae04180eb063215542fa852d24de031419340eb83ce00e406884bf009e07a41ae81e101d62af436e80c524ba0efc14980850132100c12a840503de25ec01640eb810600e4068854d03c2013c35a86af08660354113810b028a2fcc1d8891b0cb625f2068c15101a103961e683fc81a300e4179808301a20c6435481f52152171c9be40d181ca13e40688a1300720bcc12a823d03ce02dc17d8333097e07a40f081ef005a595c0d8840309420c0c41f87052c7903460f380e500720bec1798255020e03acaf095d32242050c25f81b903de51bc01680d10806595c02a414398c607d2083c3b1077e300c0cc826a81db0b2401640eb83d207d432f90a881cb052406a80c5077e2af2062c65b157900e604180e515ca026400d805f088e10d411180eb0d321a6c34f84f9047a129406280390d5207a40a18199076103ae118822d0d51039600d805f01060ce407280eb09f2111c11e8ea91fea0b8c817839d1f5103ae0418219157a091434c80d51cee041c16940e58672006c02f863f042e092c27c8447047a057c820408381da006c02f8083029e039419c8141088e0354214823d016e099c08282171dd10396072814f010603b400d805f0282111c19c82172e6208f47f840e581da006c02f80eb0282088c22384350af610a42969731266e15b478a80918f1e1a82041c14f0aa603b49ad833904b603b400d805f063e088c1148447086a0ce406089d101ca03b40758083048e009c48d859301210c7e18f80990aa61aa218fc0ed15ca0e142a9814b04b50c662f6855482f705ec6b84307832e0b5401f832d0606526c4c243039a62065a17cc1510d510bb6a55803f037d0b9632d82a907110b6617282d90a06505a174c8b90f5606fa173c2c700590b8604782d783c21aa2162cd9b1b3a1b8c6cf42c19f9a0fb43718fcf08123f8a0b7c16f20210aee27b810b0ad90a8e00094650f8d0a7e45c811e852317e44be879128950a2601683f707f60cb4215836484fb02640df4261905e323a080c95902a604ec080846f29e909464ac897502a508f63678428847742c40cd8200845754bc09c41b188da119c3d140638362018a102d0f91ced076e21b8e0104fa3d1a0d4c1c90b9608142fc4197945a0eec19641278e0a049a0cac6cd0821063e05e812d80b6045a093c67728464de2024cefb00920cc2033cae702a5017619b89750851013e02780bf00ce01740348a4104420e1c6858a1e809f0174034872b009e017487d8069017e019c09382212646064c328804f03f601a402f832d21f61c241158387062604b415283b103320b041fa412d8e1e3c942218a1c824f017c19682a32cee203c39581570e1e08f2033c05d00d2017c19684bf025a019c33784430359019e02e90fb0ca2013c09681fb013206240349323070e0c4c07682f3024e1cac05b870904560ec40338a2307ea050c8ae80bb1b0106260e083be825b0bfc096413392361ca2096c05d21f60bcc328804f017e01a4099828d054a) (q (ReplayFast.packedGroup 6 0x89c370878f00a5019600580708057011c01c83490016154c12d803d0aa2090c015869b00a740cc49140478222017c01c82a10b0e011c1228e77154a035403a40478072161c067400b8016044401c804700a60e1c2018741044206dc24890a90fb6197caba405380ca014c01c804704aa0d3c088800b0cde05e40ea831d035a113c25f963b03ea22ec113832b062901960ec800a80a7084c01c8047082a0444023800b007207540bc831d249e017c0ec81d104aa0d3c221832d07e601943868da10162014a032cb092a5615e2029cf891c72368413a96811ead011e088805f001619bc01c804707f60fdc196870f0b5a22cc8588443087244f421040478072088400582b1055a00e402380530b0e0d14088805f007238cc218807b0831014e00582b102220a9c156827100be19bc01c834500a612fc0f481ea80a7088c088805f007207d4144822708620caa023c00b05620ab4088812f00a607040da8387043a08bc02381ef0d49014e08883870072161c09781330186001c03d841906a2366c8dc8066801701cc00580530446044401c80650b0e0cac27c80d5044e08c40fa804f06ba105403c824a80cb01cc0058065087219bc01c834525220c543fd407982220e1c0da80650016014c11184f9044e1e4c0fa81e91c121b5c48981cb2f710196029803900ca0954039841900f2055a039c00b022210c402f406582220e1c005805f007209942188065038206d4401822100e60cac06a84f9044e082c3c997b9122501ce0e0800b00a6022407680a52eda01cc36d40ed82e2400a044c039068a1e5c27c823d08a61792032c11100be002c21882d9070e00e41a280530cde161c03d8e33052e0222029c039068a044403282af007203b42c3812b1b360aa4029832d03a6073c852937d239a3e8a095c11100be002c218803900ca0a74037866f070e02261108bb9011103b6032829d00de044402f800b0cde00e432a838704422ee4218808988324b042104065807209541a7800b00ca022418080ed0256044402f8431089e3f6a076c03904aa0d3c088805f001652e427c843106563f52044c11100be002c04487050f6a05e41c38369046502260058f3f02f206840d980892232197485440898b260c64044822301cd01961b88038808f04bc0b285c10e760a62005c0ed0cb600e402385870016035455e400b81da0444032818b070e050c01c812f1aa6002c07680650f2e0cba0c5c111070e04cc3cb811c81db011c03280390b0e13e408880f128a608741c34065831600e40238587022208bc07682e705ea019427c80f1022e04b4a29800b0332084c0fa864303d2018418187b5146501960c582f5008e196c0c590890a5a03b436c81bb05ce08bc032812f03c5019601c858701aa354c032805b05e20acc85441bb85ee062e02380390b0e085c067c4f90222017c03ac4470655011e01c8075069204a46cd818b1e8a033c0238243051e248a0c5c1d700e904a61fc803880eb01d417e812880a70e340888f5f07320e3c80780531ff501d603a8129837600e203ac66f06661bcc450887f00ea044402f870f0b5901d601c833b05e21abc31f832d160e04cc45581290cb601d41b88e271cb20c6c70c4129822200e49fc822102523ce40c58e0882530184318859101f2042c5ce8129035501d617d80390a76197c32d927d082a1134a2981c11cd63b647658075088a0afe05782be86770bc410e8b06851314ec7a882391fcd04562038288805b045401640a1814200b219cc40707a10cbe1ca802c851f0a3c01640cb880e032a18fc4070d25098e131802c861714440164307880e212a176c82300590bae527802c85d32c0401642e59aaa00b2171cc9300590b866ba802c85b3101c56e4223880e088a169d2750059097612e802c8027004c01642c9945200b2163cbf100590b06477802c82e3101c0b842bb880e10fa15ac95700590a8e217802c8533169c016428ba91e00b2127c24f00590a16470802c84d72bcc0164267979a00b2132c4071449092e2038a1e848f352c0164235880e5e32118c407289108b6404802c843b425c0164209933e00b20f8c999005907be4c1802c83db282401641e3aea200b20f0c93d00590736b64802c8357246c0164191a4f600b20b7cb0f005905a68e3802c82cb456c016415f8f3a00b20aec7690059050e0f8802c82671dbc016412f83da00b208ec4250059042e213802c81f30ddc01640eb86fa00b206ec36f005903461ba802c819b122c0164019803211aa062c4a7032d024e00c80611171004600c8011023d020e33a835280a3104c016403980720144041863f06c1020e04980510072020c066823d085203142bd82f304322af475f82e305d63efc1ce8f72819b044402f809300a20ccc01c80cd0af6079c05b8153132a1754236819f088e0bcc12a807f25a50336088805f00a200e404180cd088e0bca066c11100be14ec572825505f60bc433d8f711f7a3af40198445015e110c21882be818b095433d81ab047a10a436e80cc8127024c02880390c7e0dac179821702925cc2049c52d0222017c15d80510106079c2aa864902a2052474e9731046a013c17982f104aa51540d5879711e210c42018405011b451c016405182220e1c05b8083007202340498051037e0344062802c81a310cc35a86af105e1dbc9a280dd14ba) (ReplayFast.packedGroup 6 0x663a0802c802346141398278801b0e840df400b84fe00a2003c0530056002c0888039001a001c1a28415058a10cc35a86af0022161c09284f928a60cac02f8431041601842e58355031a093c08b4011801a00e40038415068a04447f880112e623b9402f823d1426019c22640118072001c20a8345001a004427c802104a90046088802b00a600e400384150d5e10cc35a8345001a3fc4030945300be08f4509843102c9001e1388019000e003493e84f50b7e13e4b98852d00a600ac10985550d6a1abc039804f003e02ec05e824f23720a4403188030195001e00c801104e200e4003821328a5001e01c800d01e20d14029802b001614ec1098007089a013c7358ee51dee3b2c178863706a639ea00cc011001a01941388041007a13e4023800b076216fc2e386a903720efc02980390a9a17e400c8791041a284c07892df1cb1011e088805f001a00e4097820701e2042200cc02b0d5e019401c85f7042200641308054807b0034032802b0072161c01e973124fa1ad43578207041a16fc27a91b9008e12cc11a807b00c6118420c4047839a057a01ec6770072161c006800b204e395c03d843c802300f4006801119fe011a008c03d008201b4155811100ea17141c3873b0e7e00ac0058111007201e4511865900220f9203cc02b1e7e288a03ac03d008201b414a82ab00aa0444032805f001a05945dc8171086200e419584530cd901b601c83450222017c00680530056002c21982c51cee1ad4357806100ca22e4023818f01e23b947f884531426019e218826a808f014c01580390a5a13e413b855509b2047a020c039068a044402f800d00a600ac02782fb05ea2fd411f92bb06320cb41258443023a01948dc823d08a6441201ec039068a00ac32a858703b2022c006865503b2074c79c81cf0072161c1a2802b001601b40cb832d07661bf4511803d058a43d4483403d84e21954109829503a607640cb80390b0e01b419683b30dfa3ce4088800d00a600ac005853b0d6a1abc51182f1118a018488c84f528a6113477b8ecb1db2020c735402180160b7c01c400d807a00340108039008e161c003802b009e2af4333804100160ada023c0670042002c35481e9008d019e010800b05ae00e41a280390b0e00840068053008230c4719404180560bc401c85870042003401e86dd00a63c7c03383ef043a1132003c0530056002c01c92bb0aaa0b740bb85f50246048419c825b000e0bc40854021807a00844e0800b022200e403a8041008600fc55e85a50cca0d14393807114a6065c155841480eb00f436e800b007201d42c68793117201e40f48327157901e61e5807880eb00f40108c670dba014c015800b007201d418c86af157a20bc332807100f3446414f4075801a00f40108c670dba07ec55e81df0cc63c7c3c7807500f2024402980390b26009c1658345082a040a03cc03d13821b7401081110e4e0034029802b00720b1c04885f12e7a0bc41a297b51b4211e423084b880eb07240d485311465003601e86dd0042270402981110072514c1098c3b00ea04b402d811f0a6215540f48727001901d601c803d1876514c1a2820d04161b7403a8047157a1634332811a80eb00ac005825b08e20bc403a4047807a00840238abc80eb002c10e840b0261011e00583c6801b014c01c9453042604b40c7805b013e003473b8dd1060500f6029802b0a5a1554027804700ea01e41d08135007901e6029852d0aaa00ac0218cff097e00e406a858704ee047c0e98345024e456201ec07500a614b42aa802b008e010c67f804f0d5e00e42b483a1078210546e8827100f21b6415d86250cc6018c044803d285a019203cc56900a614b42aa80390f1e1e4c03c8d530112084c10395391b8501e601586b5003e02ec489859107e901d6029804719fe14b42aa8043005601e42b4804f0016024c3cb8a0b026a37f403a409380a614b42aa802b0d6a010c67f86af022200e40e6806101120b9c163942d0bde024688c806481130b0c6a9407980561abc35a93371d3a093c3cb82c8808f044402386d5070d018e029800b007214ec2c390171d6a3ecc0418f66808f00ac02986af0db2018c1788333022200e4048807900ca029410e8171008e12a407b4047801600e42b48207008e05d203cc02b00a61abc36c806305e200e420a852d0aaa013c0058111042608943cb8079022a0ae44378c59144644441f089bd049501e601586af0d6a002c0e6817314463c6407580f918b20cb415c81d5074d018e01580530a5a155402786b5001610cc51188030b2246e4183812f056e0af40328c5922460fdca2a4053801600e4029834500c6154c12d406380720d14029800b14a600ac17f807900a600ac07380ef0016044401c8699011204fc2b480710e2206e403080628113014c03c86990016035478f86dd0db61e3c3c986670cca0c9c03a854f03520192031c063016642e203cc07900a6002c2a9802b00720d1412d82c502221abc17f86b501de024c08f809d09f209c409f80f1051101e6029800b0aa600e41a2825b0426278cb9880f1089a3b9203ac29303b20ada039c0392e6213dc6a94067801600e42c386771ded0196110803880a700ac17e40478b0e0ec201ec00b0caa0ec2015c129008e4d6c02380390692002c2a9825b007a086401580c114aa3d14a0c8fa100ca)))) (q (q (ReplayFast.packedGroup 6 0xfc31b839d01760bc400480ab08d2117c1c682710cfa025c202861a801300d405d82f10d3e00e47f386371dca00cc05d82f7073a0bc411780bd1fe60e6430680231002000c00287eb001100fe3c080ec8013016c0048f17007e009c0b08fcb0dee0c7c1b640358dd200d405d82f10d3e0e7417b809100723a8c7a7802b0c6e025423481451dc502561cc838f1fda3f4c4fb8fc8812302ec17b839d0d3e0bc437486e30cde096c3248055005606fc01d8ea91eaa38dc225800325fd00ee1ce80bb05e208bc15b82bd2eba199c9f987930f020f3c16840358a0618d437486e301760bc417b80351d5202ec17b86e9073a0bc431a8503006a39e401d84bf0cde02543bb80910f023a8475583991eb2036c1364035805614fc01a84c72192000204ac66f097e140c0458329157902463cb8071031a089c3704039806200763248054802b331c22f4007802a00a42c2800706a20084250884111461bbc379809b1425005600a8258802f005c1cb83990f023c6a00bc7811e05005623a80070862084c221832d02de06c4016801d047e0fec01487770b0a0d4401c8737231620ec41f8841011642c443f88a32306433c37986550cde026c1e2886f089a09bcbd58015002e2c2201cc0070862084c221832d02de06c401486010b0a00741a887a301fa25d40a6809b0de6227444f88a7216244d43ea896f04024bd42f4819b00de1dec82e870d0af100a604a8091018200e40148007088654ac196816f010d025604880c1007200ac014801d000e00b4052875508860cb4191953523020934be6808720e217740cd85af00de0a8c82e80528123084c0034029886200e2012d0330215007612a867906a200ac08f9663062a2102003c09100be009400e80290cde19dc08d800681230074012813b008e0d4422094bb23c244e2021c6492b26019c2414025803a03cc014866f005600b433b867904aa088409080ff0266030c1638117044e0ec4165809501c20b040c282e908ce400a00ec0290cde19dc00e811b004a1ddc01c83510f3600ac021951b0576462c41d809109ca03c2048cb1310ce284c83640438f3608840c881190455009600e877700721e6c1969525004a54bc20e4025803a1e6c01486770b1a00949e4871f0e32010ca30804513fa089c0c6802b005a284c36e901904420aec09782b48087163419680290cde00ac2158042804b1634196801d0f3600a433b866f005610ac012804381e208842e385c5044e04bc533817e804b0cb4014867904aa19dc337802b06a251840f0802501e22cdc11085c5051a0b8a012c0290cf2095433b866f055600941df81c4803b017c1ac805f005219e412a802b06a2010c1f88fd5012210c400e82208087017c218805f06a2010c064835104421cdca97810f0e1a107406183630e5d043e2eb89648087017c014867904aa19dc337802d010e088408785791eba466c09c816b026603fc1698975029a089c03883b100860b2c160410f844204bc0584029805600b41a880290246049402f85d706b2043c379951f04aa228439b887f26c616b40b587050e1a0b948ac8578824b00ac01481230f361ddc01c815d024a1ccc2db8735033a58a48f38aad162604bc1858169036e0cb42b2908f2a4a1072092c5d706a2547a091c1230f3604ec015835108de4342091c02b06a2017c379889d2282048c89c813a82470d44015805f0de622a442280290266110c1968221061645240c24029805a0d4409282550252048c218805f0f360aec250883f10fe4d8ca8b85ad02d600a40ce4123824e048a094c42b0659049e232835121a104961a8951b04e2047cb31883f02c6048e09d81218862096208fc11f0242101420182210246017c2188263070d048e3cd82bb0321048608f812100be084c0ec81d5088606c409e832c82431e6c010411f86a210547ea402d803600b208dc22701e104668a4883b107e45048b3811b02d6397408c411ba29220ec8a084670e6e0ef400d8351023206f42eb909b1036070c382836315a60cb208cc79b18de084c09d4101aa5e0292003c0070201045e003825080bb001c02e4049800e012208ac007176d044e0038efa8223001c24e410b800e513a084c00706b5036600380d88207001c08940f7800e07fa078c007023100c6003803081df001c09b4087800e021a076c0070fc903ae003833081cf001c1f140d5800e118a069c0070c39033e00382ec819b001c22b40cb800e47ba060c0070b1d02ee003821a8167001c14540b1800e497a052c007141d027e0039322813b001caf84093800e5e7a048c0072bb1022e00395888113001caa14083800e559a03dc0072afd01e6003956e80eb001cabc4073800e55aa036c00727d5019e003942e80cb001c9c04063800e159a030c007115d015600386b880a7001c5754047800e2562020c00701a500f600383368073001ca978259141d00ae2c2802b000e006c19b802d888e017a015c0070b0a0cdc1a8802b04422564016879b00be175c221832d0072021c39b81a32292119c0fb872f107e1c141b183348073001c19b843104cd00b60038585066e54bc507402b800e161419b8351030e084c2c7802b141e001c19f83368057001c2c283370f36017ca9584430862021c0b7832c80531c14368401d819a0232007c007003a003ca2740218426060200fc007209d) (q (ReplayFast.packedGroup 6 0x9401388610a8a2be425f85270a5210a4113857300da1482013c03d0b0a227c9854025807a16140128861113e5cd2012c03d0b0a36142a294e92605005673b80010176017c00780e9002a007c00b401580be00f43008009002a120c113959300e1005601e80bb085203342948af910be21848ce8867113e4ebc83686ef062216e42db8385061a0fc41e4842080130004045805f0cde027431f86990d3a024c9fc870f09060cb41f883fb0012033411e842108321bac90992a08013027434c801500ea01cc05d800900be022c31f869f0d3a4fe4000870f0e16024c13882b10536120c383868f004e00bc1a18e37004a3e1a017c3431ea9009e8458027046e0d0c6c7402790021b3c36480b91105009602b802e80130054063866f0002017c0078009000e16141a286f3113e21842a284bf002f45442244015813a1a7c04982a7055a39da000c0150002095400b863f054e0ab40754017801e005c00485852052005c003800104aa0094155805d0cee0b3a012c0170012161400783451fe5005e0008255002a02ec00782f3002e000c0738e770d320a3418440178002095405d82f3002a020c0078ff7002e0cb412580250c960a340338f9b061e40b2012ce771eee0e9c173838f2002069cacc82b704be07c200bc017007a000412a80bb05e6005402f800f047e0fc407584210c92454439b930329da007604c86a8802f000412a80bb05e60054007801701760bcc02f80031cee08fc1ac4001802a02ec02f800f003a002401e834d004a00cc17d82f10cf23ddc7618027000100ce05d8eab1fee10c4221800100061f143e480e71f5620543458617015e0422013c7c7217a00cc21884432d1a0afc7e1402584e2024a00ec271012609c41c2800f00be09c405d8025004e0cb41c384032c7619e445a8ff7226a0bc400e815b0119009e1c68404804b009413880bb001e0034b1d867911763fdc45182fb0de623442c08096804b09c4045800f006e19e46ea838704d21d046464015804a002400a4025811600942c08039001e23e2012c02501760bdc039808b001e009c55e8067044e0d7a014c0070886026419683b1056e5d040cc826e804f0c241e183d52a7e09bc03583b0804b05b403980d301760bdc063913510c2017c0078025003a03a407180150c020bbc014877b0b0212fc3a980270d52027434c830913be0f0a013c099010a025c01381ab05c2047406880e4802b01cc045800f002a19dc01a80398c7e4fe201ac03d002f0d0c7fb4015801e02ec074801500be00f4221807500e6005c31f83432bca3d5c11c8fec802f00f403a80bb05ee01cc007806706860f0c1848f571fda277c1248a3a802b00f4039801f00861924020806706861b3c7fc400f8e0a003c337864100be16b445a8861226a00540698017054e03b406380bb00f601e404582f7075e0e8c1f883fb003a080c10e85a5097e00a401e80c1010e03d402340298c025892012c0090b0a0bba00bc093001d0056382800f0cde017c2d688b5226a0e1c00e8705001e0ab4006864121be07940f38402801f01ec00b800f002a0eb41f880bb05e6038c03c808b1322032c47d82b700d609ba00bc00f002a01ec1d680ed01760bca007c0150e0a003c1c380170e5608a4125802501da274c02783e6804b00242c28007066601740128225242a16b2012c58d28c202cc1104017800e1034200805f001216143008705071a0eb41f883fb01da108420c83330e6e175c81c951f116a19c4339913501ae1dec00e87570eb245fc1a0400f802e0ebc00780a8802f031c00a870500be0024003800f0222161417788b50b5a19dc00b874b24921cdc208842107e21cac189858d0b4a07cc01240178bae173c20c93030caa0fecb268a9d0b4a055405f8316802b0054382800d03cd005600a825500be100c20283ad0e0a19e42d688bb114622d489a8387002e221c199801d03ca1b14376401d8eb610c4aee803c802f095433c8403080a0e8c12083db07aa32342f785f11b4e059c6dd4015802a07641208402801b095419e800c802b07642018405074601bc382805f04aa19e42d688b5117622f489a881121b20e1c00a86010ef61d6c323815b0111005633c803d008e0d342eb828704ae168c0e380c0801b095400486790b5a161490a4009805200f2002c0ab08bd000e001800d050218dc37280bb05ee1a7c17880350cde005c0df801d147a00cc40387c1000a005435480091cb10016001800d0dca02ec17b82f1037e007451e88050d160e7434f80350cde0014be8803f046200ec02a862308e2127c1a083eb0732408a002c003001a1b9405d82f705e206fc00e8a3d100a1f7431b828108be0014019869f006a19bc324801f01ee0154026859500763cb41cb817c803b02ec17b869f006a19bc75f800902ed003600680178cee02641c28002801b003400186e501760bdc1ce869f05e200d43378e0b037e3dcc283803b003a3db2006c0030dca02ec17b839d0d3e0bc401a866f037e3dcc354800980760072001c0bb073a0bc401a8f5101760bdc00182f1006a3a92001c0bb05ee0e7434f82f1006a19bc019800904b638cc01c86491a060a0c0018055100a201c3bb868b0f820204006811308aa013400b40398c6e19bc225845f0046221ca1e8397071e0e646fc8e2b1c7205841e78154801302ec17b839d05e2) (ReplayFast.packedGroup 6 0x95485888792522082200fc79b00021d043c8850d0cd6576a00ec015001a06bc00c801708221d04847801b84f64c0a00cc015002e104400687410036017c0108019035e079ca65908f0b0a007200cc0150042005c208801b00be00343a080190b0a08840db908f0b96007622482cc8033005c208801b00be00040068435003e00a4012809903120b3c0ac81b5100600743188019013e0194062401980025a7c0f9822904960062012c01b00be007c014809300860092014c0010052095433c8093201500a604c804302b1008600d805f044e007a006c021001a108410980b725ca1062010c0170822096400a800d0eee000400f8227016e16141a28fd50086105403882af03e9007e3bb801e801b006c00f80150842003400d805f07fe008400084e50c16089c2c0867703ce10646d7850080430054300873709ca0ffc0d2860b005e10a411385d30cee4b94b4c8419260600a4010402f8aae0172006c00d0036007e000808b019a08f455e900c801b0ffc00d8421003e00340f384192fa61fe45d481dd0161003600a801f07fe006c02f860108421cdc0d28585001a174c33b92e5083200a43a388b3116a22ec858913505de228c3bd86f30bd2566a006c05f04420034014c7050e1e2aa4196400d801a195402181f4803f005400d805f0c02108439b9303089e5a6401482210136144c25f801f03e900a639b802900de025c95584188053056416784bf1ca500863a388b3116a21f489a85e10ef5007e32a800c8037005c3cd8410802f006c3c18017083200841a280150b0a005c20c873521a21db404d84288037005c0f38418802f00543c1801f002e2a042148529005213942df906d10da235c017801b0bae1cd497d92bf260a05742f0845d043e0b1c0cf80cf025e0ffa017d2c300bd00a600a8017085214a43c18a81003e103420083870eee006c05380f10cde00a42ed875f0eba1d8410a87810dd64a3c415902b113e13ac430842d0a8220cc31c87ac8053005433786c6802f00bc00f8783032a372c00b80b703020ffc0cf86090bae1cd4932802911aa593c2b84017805e1e0c0ca801f1b9a06f411083870e6a005c44e91410f0a31bc91192650ea61084097845d006617e41428565008a4032019c47b090205a4210402f8d8a007c3c18735068e00bc46a88d711b2228c8928017016e0ffc0c0819f016a5d2c01484e50ada14cc36c865b023619dc9c3830d0cce3e5200bc015068a45b4afd8016805f005439a86c50f061e14637922324ca1d4c2108181061605a4097832d00c636349b99302803f00543c185850b02033405b822707fe067c1a3811b0e6a007c29980290ae200ae53e86d880530ffc3c180fb0302499c100401f802a35fc58e401d802a14cc0338b1c802f19bc08d4015807a040412c803d08620054060810301b200f41a18017010e00743098046803b00f400381e6802f00f4080815b007a0054060846d0686001c3bb8001088e110c7e8832d05e6091a00ac03d001f001c05b4009800e026422382f307b200a2000c01501760bec0048035065a08fc12a804f05fe000402f800f0e1a19e48a8930320a2001c0178fee802b00543628017003e0e1432480550d3e0074004800100be003c015820500923d4c7f7804307320334509832d08622aa40f284028057007c00b864900aa1a7c05d8015003a0024000808b00e610540198399005500ce7a3832102923b32015c41504aa1b1431d80231d321a1c0a391031bca09d4745402388d2008c0578e7b028e440c0ed401f802e192400a8009001e00ac00f80f7009a456200bc01d002e017c000870f065a0fec1f8870d001e45442248579152233cc950401784aa0004004800f22a2017c00b870d00a616042bb8071044e108a00bc001001e4544227834d002e007400480010176017c0078fef05e201cc01b401780be001c000800f002d007600a80090002017c00786790cee09540158039003a0952015c08b0176017c021823d000e0bcc01440158002017c38780330c92019c00a807301760bc4004800100be1c2c020802b05e6095433c8fc11eea00ec76040418176192403390271ee63efc75f86790cee02bc021845f000e0172019c00100be003c01c800100be003c0198016806f00dc7b8824900810096012803c8067005405d82f305e20024000805f001e015c21880330d520214047805b04ba0e1a02dc6a9012e100c0ad838680af000402f80570e1e0cb202bc01500e602ec1788001071a015c03390211ee63efc75f86390075015e1c680bb05e6095403982f1001218cc020867d05f101067de8ebd1ee200ee0578022802b002400080bb00be003c00a82f701d618cc324870f0072000c01d802f06863fba017c02f0b021aa404c8255069a3a9c29f8fe8807700f401286011d7a1bac7b88dc5203e37240118779114614f405685ea8073001c00b403788860e6401e8e831ee214fc7b74015802a00d602f870f0001005673b8009065a005401a80370686096a01bc007029500d601a832d002a192403383431fe100d673b80bb065a005400380e301d20024000808b00be003c01a8649003e019c01480cb020e095201ac02700671604017d1510e1a014a013c00702961aa2012c5810652033200ac01500ce1924000800f002e017a00ac05f007a180473b80c7001202ec00780150b0a))) (q (q (ReplayFast.packedGroup 5 0x3400b805f00061df401f879b003207e40f3811b1cee10cc07d83c1028a35fc6d28483001217d40028255070a42a4a4296d926224df4008800b07ae04e2002c1c1038a08b40f6882101f25182001c00100be005c00c801f04e2006c00a8581041e39dc00180bb037e00c400e8f711d7a3bdc01f82490009007653e93f88037000400a800d0032160402f8017041e39dc00181f901f6006c6cd8fef0de61e6c9fc889d1b4a08ec9be40178002005c034805e802f000400a800d003a0064016805f0b4a079c00b801f047e0cb4b868a91236e1e6c20e401f84aa05e400a800d0b020d3416d401d801a0074016801903ce19dc00f8021047e0eac0bd83851fad0086000805f12e2064a00fc0150cee160400f82a9054a402a00fc04b2b9e028c8a8940a803b006400bc1590652051404c86450027437c19240098b7e444a000c00d000e00343bb8017068600240008fd48013005400680170686003c22387770aee000404580830042009400f8995157a11b4221832d001219240758013028243e4b1380b100a250e2004c00d0012007200fc0150eee022c2c0804302b20ca404c90a88013005401284bf0b02008c00a800d00421ddc04185810002005c06984470012026415981b5003e07d40748199014225e2011c015001a12fc3bb8001002e0d0ca838093004d008600a800d0eee000400b834300ea541c0068447009e00763bb8001002e0d0c7e94017801a001c0a7800d0042111c00c82f3002e007412a8015001a05e42c083430eee19f43798431114221fc00084432c764cbc19687052012091c8a880d4803b0034223801905e600843bb809305f1005e006844700320bcc0108343001e007412a8023155a005c589815102b1008e006834322721b3446b88a301bd0076006844700320bcc3bb802301160072011c015001a0064223858105e6160c12a80210eee407c75e808b05e20bec261844321de008c7b84021801a001c0068025088e013c3bb82f303ce054412a800100420184221832d0766037404582690e2a23c2012c4310019008600687770002111c0278197009a0c0c2c682d5065a095417595bd11e21ddc049401f800203ac31f82bc803b18fc1c4401b86860032007c00f00190066003800c802f0054082899a801b005400b8411001a00642c0801d0832006c3cd81e500be5a64981858d223610a402c83ff04a6313a00dc01500321b1400d94ef0851006e00b84110da6005400b84110032006c3cd8114803b079c00a80190cee174c00681af0b02005c20884350872007427285bf0f36017c00096992606252c00f805d09ee0d1407e91890de601bc03e889d187a) (ReplayFast.packedGroup 3 0x2ab2001c001002a00340018019005a017c1798255000a160433e80090022460c39a879b03ce054409d807f1cad004600696c5117d002600680050032000c01682f302f10016000800d044e0064001802d05e6017c0788227000600640a881491902004a001c00d000200640018005005a017c074801f0236052c0a080ef14fa07f2002c015001a00142c08003003219dc0a0800906863b947f78fd51fe20a6ca1340098012002e0008258801300540068019000600142c081410cee45d41a1801d1fdd001600080030032026402f879b0312050487783248007000402f820f0032000c08d8005064a09f486f40058002)) (q (ReplayFast.packedGroup 2 0x67c00340018006002c0008b128013000c005800f1559001e0048007001e060a004c01903cd001e00580190002079c09d807702a500169d2800c800754bc0064001801a001c05b800d002a00042c08003001625dc5564001800200141828533064a017c08d879b00550016000800d0006043402f879b2a5e) (ReplayFast.packedGroup 0 0x400480050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43085 : (runProg 6 (evenMask 217) (s43085,get4 s43085 0) p43085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h112 h118 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s43085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7725,(R u1 Z4 1)⟩,⟨(R Z749 u16 16),(R Z4755 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1462 u124 124),Z5325,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),Z6780,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z1002,(R Z4906 u78 78),Z1002,Z1002⟩,⟨(R u23 Z1590 23),Z5617,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2670,(R Z6940 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u23 Z310 23),Z4084,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1142 u94 94),(R Z5063 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1844,Z5962,Z1844,Z1844⟩,⟨(R u113 Z2937 113),Z7170,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z488,Z4428,Z488,Z488⟩,⟨Z1299,(R Z5172 u78 78),Z1299,Z1299⟩,⟨(R u56 Z2061 56),Z6402,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u128 (R u118 Z3195 118) 128),Z7504,(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7820 u104 104),(R u65 Z30 65)⟩,⟨(R u80 (R Z824 u78 78) 80),Z4778,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R Z1514 u94 94),Z5380,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2512 113),(R Z6808 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨Z1027,Z4927,Z1027,Z1027⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5671,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2718 113),Z6974,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,(R Z4138 u78 78),Z354,Z354⟩,⟨(R u23 Z1164 23),(R Z5089 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1887 u108 108),Z6058,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2990,(R Z7249 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z521 43),Z4546,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1336,Z5210,Z1336,Z1336⟩,⟨Z2201,Z6486,Z2201,Z2201⟩,⟨(R u128 (R u112 Z3306 112) 128),Z7570,(R u128 (R u112 Z3306 112) 128),(R u128 (R u112 Z3306 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z4826,Z921,Z921⟩,⟨(R u30 Z1531 30),Z5454,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u113 Z2550 113),(R Z6840 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1044 23),Z4981,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1742,Z5724,Z1742,Z1742⟩,⟨(R u118 Z2785 118),Z7028,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4158 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u23 Z1209 23),(R Z5121 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z1964 u54 54),(R Z6146 u104 104),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u107 Z3044 107),(R Z7413 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4566,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1381 u28 28),Z5248,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6630 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3357,Z7624,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z971,Z4859,Z971,Z971⟩,⟨(R u23 Z1574 23),Z5508,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2605 113),Z6887,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z273,(R Z3979 u78 78),Z273,Z273⟩,⟨Z1101,Z5019,Z1101,Z1101⟩,⟨Z1781,Z5767,Z1781,Z1781⟩,⟨(R Z2839 u87 87),Z7110,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4230,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1253 u120 120),(R Z5146 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R u45 Z3121 45),(R Z7448 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z628 45),Z4692,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1400,Z5283,Z1400,Z1400⟩,⟨(R u45 Z2307 45),Z6723,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3432,Z7662,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7749 u28 28),(R u1 Z18 1)⟩,⟨(R u80 Z753 80),(R Z4759 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u30 Z1467 30),Z5351,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6786,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R Z1015 u28 28),(R Z4911 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1602,Z5637,Z1602,Z1602⟩,⟨(R Z2678 u124 124),(R Z6953 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,⟨(R u23 Z1152 23),(R Z5067 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1856,(R Z5990 u28 28),Z1856,Z1856⟩,⟨(R u60 Z2949 60),(R Z7196 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z500,Z4474,Z500,Z500⟩,⟨Z1305,(R Z5182 u78 78),Z1305,Z1305⟩,⟨Z2102,Z6422,Z2102,Z2102⟩,⟨(R Z3235 u64 64),Z7510,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3561,(R Z7835 u104 104),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4787,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1518,Z5395,Z1518,Z1518⟩,⟨(R u113 Z2516 113),Z6813,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3832,Z194,Z194⟩,⟨Z1031,Z4937,Z1031,Z1031⟩,⟨(R u128 Z1660 128),Z5691,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2726 113),Z6979,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,(R Z4146 u78 78),Z360,Z360⟩,⟨(R u23 Z1168 23),(R Z5093 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 Z1892 45),Z6082,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2994 u124 124),Z7276,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4553,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1343,Z5214,Z1343,Z1343⟩,⟨(R Z2205 u108 108),Z6522,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3319,Z7575,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z4832,Z926,Z926⟩,⟨(R u30 Z1535 30),Z5464,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6845 u28 28),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1077,Z4990,Z1077,Z1077⟩,⟨Z1755,Z5737,Z1755,Z1755⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7070,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4166 u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u56 Z1217 56),(R Z5128 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1968 u54 54),Z6178,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7420,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4584,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5257,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6655 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3376,Z7636,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u87 87),Z4866,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1578,Z5596,Z1578,Z1578⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨(R u30 Z1109 30),Z5028,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u43 Z1792 43),Z5777,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2859 56),Z7115,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z455,Z4252,Z455,Z455⟩,⟨Z1276,(R Z5150 u78 78),Z1276,Z1276⟩,⟨Z2041,(R Z6326 u104 104),Z2041,Z2041⟩,⟨(R u109 Z3141 109),Z7463,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4735,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1410,Z5291,Z1410,Z1410⟩,⟨(R u45 Z2311 45),Z6734,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,Z7668,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R Z7760 u28 28),(R u65 Z22 65)⟩,⟨(R Z776 u111 111),(R Z4766 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1503,Z5363,Z1503,Z1503⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z181,Z3765,Z181,Z181⟩,⟨Z1019,(R Z4915 u78 78),Z1019,Z1019⟩,⟨Z1617,Z5653,Z1617,Z1617⟩,⟨(R u49 Z2694 49),(R Z6961 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,(R Z4125 u78 78),Z344,Z344⟩,⟨(R u23 Z1156 23),(R Z5075 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1862,Z6010,Z1862,Z1862⟩,⟨(R u60 Z2960 60),Z7215,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4512,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1313 30),Z5196,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6442,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z3241 128),(R Z7528 u28 28),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4798,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1523 30),Z5441,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2521 113),Z6822,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z218,Z3854,Z218,Z218⟩,⟨Z1035,Z4951,Z1035,Z1035⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5708,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u118 Z2777 118),(R (R Z6995 u28 28) u104 104),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z369,(R Z4150 u78 78),Z369,Z369⟩,⟨(R u23 Z1174 23),(R Z5100 u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u109 Z1925 109),Z6102,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2998 u124 124),Z7285,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4557,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,Z5221,Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R (R Z6546 u28 28) u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3324,(R Z7592 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z932,Z4839,Z932,Z932⟩,⟨(R u30 Z1539 30),Z5471,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨(R Z1090 u87 87),Z5001,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1770,Z5753,Z1770,Z1770⟩,⟨(R u23 Z2807 23),Z7083,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4183 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u56 Z1221 56),(R Z5132 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u118 Z1979 118),(R Z6194 u28 28),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7428 u104 104),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z597 80),Z4616,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨(R u43 Z2246 43),Z6677,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3394,(R Z7644 u28 28),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3707,Z146,Z146⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨Z1582,Z5606,Z1582,Z1582⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6904,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4044,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1125 118),Z5045,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u107 Z1818 107),Z5794,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7132 u28 28),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z471,Z4330,Z471,Z471⟩,⟨Z1283,(R Z5158 u78 78),Z1283,Z1283⟩,⟨(R (R Z2047 u104 104) u111 111),Z6358,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u109 Z3150 109),(R Z7474 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4740,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1441,Z5301,Z1441,Z1441⟩,⟨(R u109 Z2324 109),Z6740,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R Z7675 u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R Z7805 u104 104),(R u65 Z26 65)⟩,⟨(R u80 Z820 80),Z4771,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1507,Z5373,Z1507,Z1507⟩,⟨(R u113 Z2508 113),(R Z6800 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3801,Z186,Z186⟩,⟨Z1023,Z4922,Z1023,Z1023⟩,⟨(R Z1622 u87 87),Z5664,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6966,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4130 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1160 23),(R Z5079 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨Z2978,Z7233,Z2978,Z2978⟩⟩,⟨⟨(R Z511 u78 78),Z4516,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1325 30),Z5202,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨(R Z3263 u111 111),Z7558,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4803,Z906,Z906⟩,⟨(R u30 Z1527 30),Z5446,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u49 Z2530 49),Z6827,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1039,Z4956,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5715,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R u118 Z2781 118) u120 120),Z7013,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4154 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5117 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1939,Z6122,Z1939,Z1939⟩,⟨(R u43 Z3018 43),Z7403,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4562,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1358 u94 94),Z5241,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2223 43),(R Z6606 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3328,(R Z7612 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z941 23),Z4849,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 Z1544 30),Z5487,(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u49 Z2591 49),(R Z6871 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1095,Z5012,Z1095,Z1095⟩,⟨Z1775,Z5760,Z1775,Z1775⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7101 u104 104),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4196,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5139 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2017,Z6222,Z2017,Z2017⟩,⟨(R u45 Z3113 45),(R Z7434 u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u80 Z608 80),Z4652,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1393,Z5271,Z1393,Z1393⟩,⟨(R u45 Z2299 45),Z6717,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3412,(R Z7649 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3713,Z158,Z158⟩,⟨Z995,Z4893,Z995,Z995⟩,⟨(R u23 Z1586 23),Z5610,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6934,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4052 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R Z5058 u78 78),Z1133,Z1133⟩,⟨(R u107 Z1830 107),Z5842,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2921 113),(R Z7160 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z480,Z4364,Z480,Z480⟩,⟨Z1290,(R Z5165 u78 78),Z1290,Z1290⟩,⟨Z2053,(R Z6378 u104 104),Z2053,Z2053⟩,⟨(R u30 Z3165 30),Z7489,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z724,Z4750,Z724,Z724⟩,⟨Z1450,Z5315,Z1450,Z1450⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6752,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3463,Z7685,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z7742 u28 28) u104 104),(R u1 Z8 1)⟩,⟨Z750,(R Z4756 u78 78),Z750,Z750⟩,⟨(R Z1464 u124 124),Z5326,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2338 45),Z6781,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z173,Z3722,Z173,Z173⟩,⟨Z1005,(R Z4908 u78 78),Z1005,Z1005⟩,⟨Z1591,Z5624,Z1591,Z1591⟩,⟨(R (R Z2675 u120 120) u124 124),Z6941,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z317 23),Z4088,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1149 23),(R Z5064 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1849,Z5970,Z1849,Z1849⟩,⟨Z2942,Z7190,Z2942,Z2942⟩⟩,⟨⟨Z489,Z4430,Z489,Z489⟩,⟨Z1301,(R Z5176 u78 78),Z1301,Z1301⟩,⟨Z2062,Z6406,Z2062,Z2062⟩,⟨Z3211,(R Z7506 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7821 u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u94 94),Z5381,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2513 113),Z6810,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨Z1028,Z4931,Z1028,Z1028⟩,⟨Z1656,Z5678,Z1656,Z1656⟩,⟨(R u113 Z2719 113),Z6975,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,(R Z4139 u78 78),Z356,Z356⟩,⟨(R u23 Z1165 23),(R Z5090 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z6062 u28 28),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2991,(R (R Z7251 u28 28) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z522 43),Z4548,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1337,Z5211,Z1337,Z1337⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z6494 u28 28),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7571,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R u30 Z1532 30),Z5458,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2551 113),(R Z6841 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1058 23),Z4982,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z1743,Z5730,Z1743,Z1743⟩,⟨(R (R u118 Z2786 118) u120 120),Z7029,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨Z382,(R Z4159 u78 78),Z382,Z382⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5125 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1965,Z6158,Z1965,Z1965⟩,⟨(R u107 Z3045 107),Z7415,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4567,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),Z5251,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z6634,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3363,Z7625,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z972,Z4860,Z972,Z972⟩,⟨Z1575,Z5587,Z1575,Z1575⟩,⟨(R u113 Z2612 113),Z6888,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,(R Z3980 u78 78),Z276,Z276⟩,⟨(R u30 Z1103 30),Z5020,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1782,Z5768,Z1782,Z1782⟩,⟨(R u56 Z2846 56),Z7111,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4232,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R Z5147 u78 78),Z1254,Z1254⟩,⟨Z2034,Z6306,Z2034,Z2034⟩,⟨(R u109 Z3134 109),(R Z7450 u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4732,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1407,Z5284,Z1407,Z1407⟩,⟨(R u45 Z2308 45),(R Z6725 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,Z7664,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R Z7754 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R u80 Z755 80),(R Z4760 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u30 Z1468 30),Z5353,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6787 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z177,Z3738,Z177,Z177⟩,⟨Z1016,(R Z4912 u78 78),Z1016,Z1016⟩,⟨Z1610,Z5641,Z1610,Z1610⟩,⟨(R (R Z2679 u120 120) u124 124),Z6954,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,⟨(R u23 Z1153 23),(R Z5071 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1858,Z5998,Z1858,Z1858⟩,⟨(R u60 Z2957 60),Z7197,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z501,Z4476,Z501,Z501⟩,⟨Z1306,(R Z5192 u78 78),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6426 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7523 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7840 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4789,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1520 30),Z5417,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2517 113),Z6818,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1032,Z4940,Z1032,Z1032⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5696,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u118 Z2768 118),Z6980,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z363,(R Z4147 u78 78),Z363,Z363⟩,⟨(R u23 Z1171 23),(R Z5094 u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u45 Z1905 45),Z6089,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2995 u124 124),(R Z7278 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4554,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨(R u43 Z2212 43),(R Z6538 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3320,Z7576,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z4836,Z927,Z927⟩,⟨(R u30 Z1536 30),Z5465,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6846 u28 28),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z255,Z3876,Z255,Z255⟩,⟨Z1078,Z4991,Z1078,Z1078⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨(R u56 Z2795 56),(R Z7076 u104 104),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4168 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1218,(R Z5129 u78 78),Z1218,Z1218⟩,⟨(R Z1969 u54 54),Z6182,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7424 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4586,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1386,Z5258,Z1386,Z1386⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z6661 u104 104),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨Z3378,(R Z7637 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u87 87),Z4867,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1579,Z5597,Z1579,Z1579⟩,⟨(R u113 Z2617 113),(R Z6895 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,⟨(R u30 Z1112 30),Z5030,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u43 Z1801 43),Z5778,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),Z7116,(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨Z1278,(R Z5151 u78 78),Z1278,Z1278⟩,⟨(R (R Z2043 u104 104) u111 111),Z6330,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u109 Z3143 109),Z7466,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4736,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1411,Z5292,Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z6735,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,Z7670,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R Z7797 u104 104),(R u65 Z23 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z4767 u78 78),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1504,Z5367,Z1504,Z1504⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,⟨Z1020,(R Z4919 u78 78),Z1020,Z1020⟩,⟨(R Z1619 u87 87),Z5661,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2699 49),Z6963,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4126 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1157 23),(R Z5076 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨(R u60 Z2962 60),Z7224,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4513,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1314 30),Z5197,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6450,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3242 128),Z7541,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3601,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z4800,Z883,Z883⟩,⟨(R u30 Z1524 30),Z5442,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2522,(R Z6823 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1036,Z4953,Z1036,Z1036⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5709,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u118 Z2778 118),(R Z6999 u28 28),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z372,(R Z4151 u78 78),Z372,Z372⟩,⟨Z1201,(R Z5101 u78 78),Z1201,Z1201⟩,⟨(R u109 Z1930 109),Z6110,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),Z4558,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1354 u94 94),Z5236,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2217 43),(R Z6550 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3325,(R Z7606 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z933,Z4843,Z933,Z933⟩,⟨(R u30 Z1540 30),Z5472,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨Z2575,(R Z6863 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R Z1091 u87 87),Z5002,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨Z2827,(R Z7085 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R Z402 u104 104),(R Z4184 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1238,(R Z5136 u78 78),Z1238,Z1238⟩,⟨(R u118 Z1988 118),Z6202,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z3105,Z7429,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z602 80),Z4620,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1390,Z5268,Z1390,Z1390⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6678,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3395,(R Z7645 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z150,Z3708,Z150,Z150⟩,⟨Z990,Z4882,Z990,Z990⟩,⟨(R u23 Z1583 23),Z5607,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6905,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4046,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,Z5046,Z1127,Z1127⟩,⟨(R u107 Z1819 107),Z5826,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R Z7146 u104 104),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z472,Z4331,Z472,Z472⟩,⟨Z1284,(R Z5159 u78 78),Z1284,Z1284⟩,⟨(R Z2048 u111 111),(R Z6362 u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u109 Z3151 109),(R Z7476 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4741,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1442,Z5302,Z1442,Z1442⟩,⟨(R u109 Z2325 109),(R Z6742 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R Z7676 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7806 u104 104),(R u65 Z27 65)⟩,⟨(R u112 (R u80 Z821 80) 112),Z4772,(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨Z1509,Z5374,Z1509,Z1509⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1024,Z4924,Z1024,Z1024⟩,⟨(R Z1623 u87 87),Z5665,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6968,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4131 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1161 23),(R Z5082 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨Z2979,Z7236,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨(R u30 Z1326 30),Z5206,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2176,(R Z6470 u104 104),Z2176,Z2176⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7559,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z4807,Z907,Z907⟩,⟨(R u30 Z1528 30),Z5447,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u49 Z2531 49),(R Z6829 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3862,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,Z4960,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5716,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R u118 Z2782 118) u120 120),(R Z7016 u104 104),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4155 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1206 23),(R Z5118 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1943,(R Z6130 u28 28),Z1943,Z1943⟩,⟨(R u107 Z3037 107),Z7406,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z559,Z4563,Z559,Z559⟩,⟨(R Z1359 u94 94),Z5245,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2224 43),Z6610,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3337,Z7613,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z953 23),Z4853,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u30 Z1545 30),Z5493,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u113 Z2602 113),(R Z6872 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R u30 Z1097 30),Z5013,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1778,Z5761,Z1778,Z1778⟩,⟨(R (R Z2836 u87 87) u120 120),Z7102,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4214,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5140 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2018,Z6226,Z2018,Z2018⟩,⟨(R u45 Z3115 45),(R Z7438 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z615 u108 108),Z4668,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z6718,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3415,(R Z7650 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z996,Z4903,Z996,Z996⟩,⟨(R u23 Z1587 23),Z5611,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u56 Z2647 56),(R Z6936 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,⟨(R u118 Z1134 118),(R Z5060 u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1833,Z5862,Z1833,Z1833⟩,⟨(R u113 Z2924 113),(R Z7161 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z483,Z4366,Z483,Z483⟩,⟨Z1292,(R Z5166 u78 78),Z1292,Z1292⟩,⟨(R u56 Z2055 56),Z6382,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z3179 u54 54) u64 64),Z7496,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4751 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1453,Z5316,Z1453,Z1453⟩,⟨(R u45 Z2334 45),(R Z6754 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,(R (R Z7691 u28 28) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7745 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z751 80),(R Z4757 u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1465 u124 124),Z5342,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2339 45),(R Z6783 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1008,(R Z4909 u78 78),Z1008,Z1008⟩,⟨(R u23 Z1592 23),Z5631,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6943,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z320 23),Z4096,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1150 23),(R Z5065 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1850,Z5974,Z1850,Z1850⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4466,Z495,Z495⟩,⟨Z1302,(R Z5177 u78 78),Z1302,Z1302⟩,⟨(R u56 Z2065 56),(R Z6410 u28 28),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3232 u64 64),Z7507,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7825,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4783,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u94 94),Z5383,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2514 113),Z6811,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨Z1029,Z4935,Z1029,Z1029⟩,⟨(R u128 Z1658 128),Z5685,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2720 113),(R Z6976 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,(R Z4144 u78 78),Z357,Z357⟩,⟨(R u23 Z1166 23),(R Z5091 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R Z1889 u104 104) u108 108),Z6074,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2992,(R Z7255 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z531 43),Z4550,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z6510 u104 104),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨Z3317,(R Z7572 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨(R u30 Z1533 30),Z5462,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u113 Z2552 113),(R (R Z6842 u28 28) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1067,Z4983,Z1067,Z1067⟩,⟨Z1749,Z5731,Z1749,Z1749⟩,⟨Z2787,Z7041,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z384 80),(R Z4163 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5126 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R Z1966 u54 54),Z6162,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R Z3047 u124 124),(R Z7417 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z589 u28 28),Z4568,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1383 u28 28),Z5252,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6653 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,Z7630,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,Z4861,Z982,Z982⟩,⟨Z1576,Z5588,Z1576,Z1576⟩,⟨(R u113 Z2613 113),Z6889,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,Z4008,Z277,Z277⟩,⟨(R u30 Z1106 30),Z5023,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1784,Z5772,Z1784,Z1784⟩,⟨(R u56 Z2847 56),(R Z7112 u104 104),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z5148 u78 78),Z1255,Z1255⟩,⟨Z2035,(R Z6310 u28 28),Z2035,Z2035⟩,⟨(R u109 Z3137 109),(R Z7451 u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4733 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1408,Z5286,Z1408,Z1408⟩,⟨(R u45 Z2309 45),Z6726,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,Z7665,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7756 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u80 Z758 80),(R Z4761 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u30 Z1470 30),Z5361,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z179,Z3756,Z179,Z179⟩,⟨Z1017,(R Z4913 u78 78),Z1017,Z1017⟩,⟨Z1611,Z5642,Z1611,Z1611⟩,⟨(R (R Z2680 u120 120) u124 124),Z6956,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,⟨(R u23 Z1154 23),(R Z5072 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1859,Z6002,Z1859,Z1859⟩,⟨(R u60 Z2958 60),Z7199,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,Z4508,Z505,Z505⟩,⟨Z1307,Z5193,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6430,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3237,(R (R Z7525 u28 28) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7846,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4793,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1521 30),Z5432,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u113 Z2518 113),(R Z6819 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1033,Z4942,Z1033,Z1033⟩,⟨(R u80 Z1668 80),Z5697,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u118 Z2769 118),(R Z6986 u104 104),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z365,(R Z4148 u78 78),Z365,Z365⟩,⟨(R u23 Z1172 23),(R Z5095 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z1918 109),Z6090,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2996 u124 124),(R Z7280 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4555,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨(R u43 Z2213 43),(R Z6542 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z4837,Z930,Z930⟩,⟨(R u30 Z1537 30),Z5466,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u113 Z2556 113),Z6856,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z3878,Z256,Z256⟩,⟨Z1088,Z4992,Z1088,Z1088⟩,⟨Z1768,Z5742,Z1768,Z1768⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7077,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z391,(R Z4181 u78 78),Z391,Z391⟩,⟨(R u56 Z1219 56),(R Z5130 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u118 Z1975 118),Z6186,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7426,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z593,Z4588,Z593,Z593⟩,⟨Z1387,Z5262,Z1387,Z1387⟩,⟨(R u43 Z2244 43),(R Z6662 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,Z7638,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨Z986,Z4870,Z986,Z986⟩,⟨(R u23 Z1580 23),Z5598,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2626,Z6896,Z2626,Z2626⟩⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,⟨Z1122,Z5035,Z1122,Z1122⟩,⟨Z1807,Z5788,Z1807,Z1807⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R Z7129 u28 28),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨Z1279,(R Z5155 u78 78),Z1279,Z1279⟩,⟨(R (R Z2044 u104 104) u111 111),Z6338,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u109 Z3145 109),(R Z7468 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4738,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6736,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7671,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7798,(R u65 Z24 65)⟩,⟨(R u112 (R u80 Z812 80) 112),Z4768,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1505,Z5371,Z1505,Z1505⟩,⟨(R u113 Z2506 113),(R Z6796 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z183,Z3771,Z183,Z183⟩,⟨Z1021,(R Z4920 u78 78),Z1021,Z1021⟩,⟨(R Z1620 u87 87),Z5662,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2700 49),Z6964,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,(R Z4127 u78 78),Z348,Z348⟩,⟨(R u23 Z1158 23),(R Z5077 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1866,Z6022,Z1866,Z1866⟩,⟨Z2965,(R Z7228 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z509,Z4514,Z509,Z509⟩,⟨Z1317,Z5198,Z1317,Z1317⟩,⟨Z2155,(R Z6454 u28 28),Z2155,Z2155⟩,⟨(R u128 Z3244 128),(R Z7552 u104 104),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z4801,Z904,Z904⟩,⟨(R u30 Z1525 30),Z5444,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1037,Z4954,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5710,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u118 Z2779 118),(R Z7010 u104 104),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4152 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1203 23),(R Z5115 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z1931 109),Z6114,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7399,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4559,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1355 u94 94),Z5237,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2218 43),(R Z6558 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3326,Z7609,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4847,Z934,Z934⟩,⟨(R u30 Z1541 30),Z5475,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u49 Z2579 49),Z6867,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1093,Z5010,Z1093,Z1093⟩,⟨Z1772,Z5755,Z1772,Z1772⟩,⟨Z2830,Z7090,Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4188 u78 78),Z406,Z406⟩,⟨Z1239,(R Z5137 u78 78),Z1239,Z1239⟩,⟨(R (R Z1991 u104 104) u110 110),(R Z6210 u104 104),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u45 Z3108 45),Z7431,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u80 Z603 80),Z4628,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1391,Z5269,Z1391,Z1391⟩,⟨(R u43 Z2251 43),Z6682,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3397,(R (R Z7646 u28 28) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z154,Z3710,Z154,Z154⟩,⟨Z992,Z4883,Z992,Z992⟩,⟨Z1584,Z5608,Z1584,Z1584⟩,⟨(R u56 Z2640 56),(R Z6911 u104 104),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4048,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1128 118),Z5056,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u107 Z1827 107),Z5827,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2893,(R Z7152 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨Z1286,(R Z5163 u78 78),Z1286,Z1286⟩,⟨Z2050,Z6370,Z2050,Z2050⟩,⟨Z3153,Z7480,Z3153,Z3153⟩⟩,⟨⟨(R u30 Z688 30),Z4745,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1444,Z5312,Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6743,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7679,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z7815,(R u65 Z28 65)⟩,⟨(R u112 (R u80 Z822 80) 112),Z4773,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨Z1510,Z5375,Z1510,Z1510⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3826,Z188,Z188⟩,⟨Z1025,Z4925,Z1025,Z1025⟩,⟨Z1625,Z5666,Z1625,Z1625⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6969,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4132 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5086 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6050,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2982,(R Z7242 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z516 43),Z4528,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,⟨Z2177,Z6474,Z2177,Z2177⟩,⟨(R u128 Z3294 128),Z7564,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4811,Z908,Z908⟩,⟨(R u30 Z1529 30),Z5452,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2532 49),(R Z6833 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1041,Z4964,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5719,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R u118 Z2783 118) u120 120),(R Z7022 u104 104),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4156 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1207 23),(R Z5119 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1950,Z6138,Z1950,Z1950⟩,⟨(R u107 Z3041 107),Z7408,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6618,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3339,(R Z7618 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,Z4857,Z960,Z960⟩,⟨Z1572,Z5497,Z1572,Z1572⟩,⟨(R u113 Z2603 113),Z6875,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z271,Z3976,Z271,Z271⟩,⟨Z1098,Z5014,Z1098,Z1098⟩,⟨Z1779,Z5762,Z1779,Z1779⟩,⟨(R (R Z2837 u87 87) u120 120),Z7104,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5141 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2020,Z6294,Z2020,Z2020⟩,⟨(R u45 Z3117 45),Z7442,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1395,Z5276,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6719,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,Z7660,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z999,(R Z4904 u78 78),Z999,Z999⟩,⟨Z1588,Z5615,Z1588,Z1588⟩,⟨(R u60 Z2648 60),Z6938,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u23 Z308 23),Z4080,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u118 Z1137 118),(R Z5061 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1837,(R Z5915 u28 28),Z1837,Z1837⟩,⟨(R u113 Z2928 113),Z7164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,Z4368,Z484,Z484⟩,⟨Z1293,(R Z5170 u78 78),Z1293,Z1293⟩,⟨Z2056,Z6390,Z2056,Z2056⟩,⟨(R u128 (R u118 Z3186 118) 128),Z7499,(R u128 (R u118 Z3186 118) 128),(R u128 (R u118 Z3186 118) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4752 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1460,Z5317,Z1460,Z1460⟩,⟨(R u45 Z2335 45),(R Z6758 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R Z7695 u28 28),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R Z7746 u28 28),(R u1 Z14 1)⟩,⟨(R u80 Z752 80),(R Z4758 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1466,Z5343,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6785,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z175,Z3735,Z175,Z175⟩,⟨(R Z1014 u28 28),(R Z4910 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1599,Z5636,Z1599,Z1599⟩,⟨(R Z2677 u120 120),Z6947,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z330,Z4100,Z330,Z330⟩,⟨(R u23 Z1151 23),(R Z5066 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R u60 Z2947 60),(R Z7192 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z499,Z4468,Z499,Z499⟩,⟨Z1304,(R Z5181 u78 78),Z1304,Z1304⟩,⟨(R u56 Z2068 56),Z6418,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3234 u64 64),Z7509,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R Z7834 u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4784,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1517 u94 94),Z5388,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2515 113),(R Z6812 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z193,Z3831,Z193,Z193⟩,⟨Z1030,Z4936,Z1030,Z1030⟩,⟨(R u80 Z1659 80),Z5686,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2725 113),Z6977,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z359,(R Z4145 u78 78),Z359,Z359⟩,⟨(R u23 Z1167 23),(R Z5092 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1890,(R Z6078 u104 104),Z1890,Z1890⟩,⟨(R Z2993 u124 124),(R Z7266 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u43 Z532 43),Z4552,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨(R (R Z2204 u108 108) u110 110),Z6514,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨Z3318,Z7573,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4830,Z924,Z924⟩,⟨(R u30 Z1534 30),Z5463,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6843 u28 28),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1754,Z5736,Z1754,Z1754⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7047 u104 104),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z385,(R Z4164 u78 78),Z385,Z385⟩,⟨(R u56 Z1216 56),(R Z5127 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1967 u54 54),Z6174,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7418,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4582,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z5256,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),(R Z6654 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u87 87),Z4862,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u23 Z1577 23),Z5592,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2614 113),(R Z6891 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z4010,Z283,Z283⟩,⟨Z1107,Z5027,Z1107,Z1107⟩,⟨(R u43 Z1789 43),Z5773,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2850 56),Z7113,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4250,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1275,(R Z5149 u78 78),Z1275,Z1275⟩,⟨Z2038,Z6318,Z2038,Z2038⟩,⟨(R u109 Z3139 109),(R Z7462 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4734,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1409,Z5290,Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6728,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,(R Z7667 u104 104),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7757 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z764,(R Z4762 u78 78),Z764,Z764⟩,⟨(R u30 Z1471 30),Z5362,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u49 Z2492 49),Z6790,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨Z1018,(R Z4914 u78 78),Z1018,Z1018⟩,⟨Z1614,Z5652,Z1614,Z1614⟩,⟨Z2681,Z6959,Z2681,Z2681⟩⟩,⟨⟨Z341,(R Z4124 u78 78),Z341,Z341⟩,⟨(R u23 Z1155 23),(R Z5073 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1861,(R Z6006 u104 104),Z1861,Z1861⟩,⟨(R u60 Z2959 60),Z7200,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4509,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1312 30),Z5195,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6438,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z3239 128),(R Z7526 u28 28),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4797,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1522 30),Z5433,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2519 113),Z6821,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1034,Z4950,Z1034,Z1034⟩,⟨(R u128 Z1669 128),Z5707,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u118 Z2770 118),(R Z6993 u28 28),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z366,(R Z4149 u78 78),Z366,Z366⟩,⟨(R u23 Z1173 23),(R Z5096 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 Z1924 109),Z6094,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2997,(R Z7281 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z548 107),Z4556,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1349,Z5220,Z1349,Z1349⟩,⟨(R u43 Z2214 43),(R (R Z6545 u28 28) u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3323,(R (R Z7591 u28 28) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,Z4838,Z931,Z931⟩,⟨(R u30 Z1538 30),Z5467,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u113 Z2557 113),(R Z6857 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z3880,Z257,Z257⟩,⟨(R Z1089 u87 87),Z5000,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1769,Z5752,Z1769,Z1769⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7079,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4182 u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u56 Z1220 56),(R Z5131 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1976,Z6190,Z1976,Z1976⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7427,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4600,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6666 u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3393,Z7640,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨(R Z988 u87 87),Z4874,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1581 23),Z5602,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2628,Z6898,Z2628,Z2628⟩⟩,⟨⟨Z292,Z4028,Z292,Z292⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨(R u107 Z1815 107),Z5790,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7131 u28 28) u104 104),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z470,Z4329,Z470,Z470⟩,⟨Z1281,(R Z5156 u78 78),Z1281,Z1281⟩,⟨(R (R Z2046 u104 104) u111 111),Z6350,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R u109 Z3147 109),Z7469,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4739,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1440,Z5297,Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z6738 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7673 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7803 u104 104),(R u65 Z25 65)⟩,⟨(R u112 (R u80 Z813 80) 112),Z4769,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,⟨Z1022,Z4921,Z1022,Z1022⟩,⟨Z1621,Z5663,Z1621,Z1621⟩,⟨(R Z2705 u54 54),(R Z6965 u104 104),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4129 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5078 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1867,Z6034,Z1867,Z1867⟩,⟨Z2971,(R Z7232 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z510 u78 78),Z4515,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1324 30),Z5199,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2172,Z6462,Z2172,Z2172⟩,⟨(R u128 Z3246 128),(R Z7554 u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3603,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z4802,Z905,Z905⟩,⟨(R u30 Z1526 30),Z5445,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2526 49),Z6826,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1038,Z4955,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5711,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u118 Z2780 118),Z7011,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4153 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1204 23),(R Z5116 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z1936 109),Z6118,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7401 u28 28),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z557 107),Z4560,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1356 u94 94),Z5238,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2222 43),(R Z6562 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3327,Z7610,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z4848,Z936,Z936⟩,⟨(R u30 Z1543 30),Z5480,(R u30 Z1543 30),(R u30 Z1543 30)⟩,⟨(R u49 Z2588 49),(R Z6869 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R Z1094 u87 87),Z5011,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1774,Z5759,Z1774,Z1774⟩,⟨(R Z2834 u120 120),Z7095,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1248 u87 87),(R Z5138 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1996,Z6214,Z1996,Z1996⟩,⟨(R u45 Z3111 45),Z7432,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z605,Z4644,Z605,Z605⟩,⟨Z1392,Z5270,Z1392,Z1392⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6713,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3399,(R Z7647 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,⟨Z993,Z4892,Z993,Z993⟩,⟨Z1585,Z5609,Z1585,Z1585⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6933,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4050 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1131 118),(R Z5057 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u107 Z1828 107),Z5837,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2902 49),(R Z7158 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨Z1287,(R Z5164 u78 78),Z1287,Z1287⟩,⟨(R u56 Z2052 56),Z6374,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3158,Z7481,Z3158,Z3158⟩⟩,⟨⟨(R Z693 u16 16),Z4749,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1447,Z5314,Z1447,Z1447⟩,⟨(R u109 Z2327 109),Z6745,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,Z7680,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7818 u104 104),(R u65 Z29 65)⟩,⟨(R u112 (R u80 Z823 80) 112),Z4774,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R Z1513 u94 94),Z5376,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3827,Z189,Z189⟩,⟨Z1026,Z4926,Z1026,Z1026⟩,⟨(R u30 Z1627 30),Z5670,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6972 u28 28),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z353,(R Z4137 u78 78),Z353,Z353⟩,⟨(R u23 Z1163 23),(R Z5087 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R Z1885 u104 104) u108 108),Z6054,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2989,Z7246,Z2989,Z2989⟩⟩,⟨⟨(R u43 Z519 43),Z4532,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1335,Z5209,Z1335,Z1335⟩,⟨Z2178,Z6482,Z2178,Z2178⟩,⟨(R u128 (R u112 Z3300 112) 128),(R Z7568 u28 28),(R u128 (R u112 Z3300 112) 128),(R u128 (R u112 Z3300 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,Z4812,Z920,Z920⟩,⟨(R u30 Z1530 30),Z5453,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6834,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z4965,Z1042,Z1042⟩,⟨Z1731,Z5723,Z1731,Z1731⟩,⟨(R (R u118 Z2784 118) u120 120),(R Z7024 u104 104),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨Z380,(R Z4157 u78 78),Z380,Z380⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5120 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1956,Z6142,Z1956,Z1956⟩,⟨(R u107 Z3042 107),Z7411,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4565,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6622,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,(R Z7620 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z4858,Z970,Z970⟩,⟨Z1573,Z5498,Z1573,Z1573⟩,⟨(R u113 Z2604 113),Z6876,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z272,(R Z3978 u78 78),Z272,Z272⟩,⟨(R u30 Z1100 30),Z5015,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1780,Z5766,Z1780,Z1780⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7108 u28 28),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5142 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨(R u45 Z3119 45),(R (R Z7447 u28 28) u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4688,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1397,Z5279,Z1397,Z1397⟩,⟨(R u45 Z2306 45),(R Z6721 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3418,(R Z7661 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨Z1001,(R Z4905 u78 78),Z1001,Z1001⟩,⟨(R u23 Z1589 23),Z5616,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2664,Z6939,Z2664,Z2664⟩⟩,⟨⟨Z309,Z4082,Z309,Z309⟩,⟨(R u118 Z1140 118),(R Z5062 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1841,Z5958,Z1841,Z1841⟩,⟨(R u113 Z2934 113),Z7165,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,Z4426,Z485,Z485⟩,⟨Z1296,(R Z5171 u78 78),Z1296,Z1296⟩,⟨(R u56 Z2059 56),Z6394,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u118 Z3189 118),(R Z7502 u28 28),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4753 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1461 u124 124),Z5321,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2336 45),Z6779,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R Z7718 u104 104),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43085 ok43085)
