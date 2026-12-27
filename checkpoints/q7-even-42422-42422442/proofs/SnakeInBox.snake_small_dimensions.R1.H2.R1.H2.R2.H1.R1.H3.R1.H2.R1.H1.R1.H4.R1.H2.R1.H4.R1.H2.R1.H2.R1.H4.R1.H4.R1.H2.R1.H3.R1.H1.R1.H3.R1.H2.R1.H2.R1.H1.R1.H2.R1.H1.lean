import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s42448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291885248) (lf 114361021104176) (lf 57349)) (node (lf 999887088878043286) (lf 954862082686615587) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11585104751532957843482) (lf 9371783745845017919518) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 1004403882979688484) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 3195179) (lf 13490004103) (lf 13490004103)) (node (lf 57728185999399) (lf 1135030259721961539) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 98967589650476) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 828750301493657608) (lf 7315693637) (lf 7315693637))) (node (node (lf 10805698701) (lf 3473755) (lf 10805698701) (lf 10805698701)) (node (lf 130303739125925) (lf 9297996766251510611992) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 9371846811632964010042) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1062937482922655764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080563219) (lf 10200834072) (lf 2080563219) (lf 2080563219)) (node (lf 64324987412501) (lf 927843783054671900) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 9298167932724164952142) (lf 729111) (lf 729111)) (node (lf 7986913385) (lf 1062957274937262148) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3178761) (lf 114361557975096) (lf 1597579)) (node (lf 319523) (lf 900822184887869498) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319))) (node (node (lf 2885804043) (lf 3178809) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289447) (lf 837753097467166744) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 9298113870836938735660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 96766150443016) (lf 7449944167) (lf 7449944167))) (node (node (lf 14027202697) (lf 3211625) (lf 14027202697) (lf 14027202697)) (node (lf 16040468647) (lf 9298113859841822457880) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 7527172407557188288576) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 129752305074196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573011789929414664) (lf 123156241842204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702591025317) (lf 954875276826345500) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826967) (lf 1004399483054063624) (lf 1826967) (lf 1826967)) (node (lf 8523833403) (lf 6789194542823244169252) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 2097214) (lf 10000343173)) (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027619828400288) (lf 7527109343968265453608) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8302034753247350751392) (lf 122607895035960) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42333143932939) (lf 3178821) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118009301034107016) (lf 9297870665461944008728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 9298023803242437673012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 6272631652368769122316) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 167129056116776) (lf 10603446300) (lf 167129056116776) (lf 167129056116776)) (node (lf 114912858317001) (lf 9298113881832055013440) (lf 114912858317001) (lf 114912858317001)) (node (lf 64329148440629) (lf 792724804620124198) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6789122479188201341064) (lf 13087522846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135252279705750) (lf 1144052852273938460) (lf 135252279705750) (lf 135252279705750)) (node (lf 15101272277) (lf 14966423564) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756252) (lf 17181212708) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 1153049061915164752) (lf 13355786375)) (node (lf 1384615) (lf 1008918479804039244) (lf 1384615) (lf 1384615)) (node (lf 117111478853765) (lf 9371873823335123632168) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 2097363) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 8633913990596238000266) (lf 8264916047727113371672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710733) (lf 9371954894725486215220) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 9395748876) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920815357025861650) (lf 954857684640038940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 138551887888456) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 882806692772347960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 12550627475) (lf 12550627475)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 122606956314666) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902398014) (lf 8707655929791062081578) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155655) (lf 141304157438144) (lf 17181311024) (lf 155655)) (node (lf 10805829785) (lf 1008905279020490804) (lf 10805829785) (lf 10805829785)) (node (lf 137451504287914) (lf 9298023791147809767454) (lf 137451504287914) (lf 137451504287914)) (node (lf 8389369941) (lf 1004410480049553444) (lf 8389369941) (lf 8389369941))) (node (node (lf 11342520453) (lf 3178801) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128485) (lf 16912449571) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 7822257251347178405932) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 140748226887688) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879440521) (lf 3408225) (lf 11879440521) (lf 11879440521)) (node (lf 130304007577741) (lf 8265006119719660945432) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 113262180548666) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893319) (lf 1134990677302861848) (lf 10268893319) (lf 10268893319)) (node (lf 64324987297813) (lf 1135009369000722460) (lf 64324987297813) (lf 64324987297813)) (node (lf 778263) (lf 9298167936022699835476) (lf 778263) (lf 778263)) (node (lf 1693418338862825528) (lf 1099005863165591656) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1089541) (lf 3326217) (lf 17181376568) (lf 1089541)) (node (lf 1368227) (lf 12483584058) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 139648580960286) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 140752455024682) (lf 1827023) (lf 1827023))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 97318121808009) (lf 1008889885857382424) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 139649520484396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489046913160) (lf 3178861) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 16040419471) (lf 9371954879332323426328) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 9371846814931498893376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 8560226080294565445652) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560971784) (lf 139648916504604) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098979476296319140) (lf 13825064988) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002143725928598) (lf 936823494854443016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599019) (lf 1153018272636338212) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 127557308317776) (lf 11074117765)) (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1044957721445335096) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3293509) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 10994736873683535806474) (lf 7084306412609045069848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302231115) (lf 9298059832039456702516) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 1153011673955860492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 900812289282998300) (lf 12953460909) (lf 12953460909)) (node (lf 14027448521) (lf 9371954901322555981888) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 140748629737510) (lf 7852564533) (lf 7852564533))) (node (node (lf 7969822190145161576584) (lf 878300894658461736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 7527028273677414498334) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 140752454778892) (lf 15101272217) (lf 15101272217)) (node (lf 141304224768237) (lf 6789194543922755797030) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368199) (lf 1008922871206674467) (lf 1368199) (lf 1368199)) (node (lf 125908377182341) (lf 9371900844932887904296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 134155384815678) (lf 1990891) (lf 1990891))) (node (node (lf 1216014781350232070) (lf 3293521) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 59926672416811) (lf 6862999526919656341528) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 7379562422871689527354) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816485367955) (lf 837768490630152220) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 9298086866831360507980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1098979474886524984) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164980977407000588) (lf 13087604776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526425) (lf 7379508364282998194206) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1310803) (lf 1810587) (lf 1810587)) (node (lf 141304358985967) (lf 114360618450986) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 7674674294856513683506) (lf 1138821)) (node (lf 15100813471) (lf 12080144436) (lf 15100813471) (lf 15100813471)) (node (lf 1126002723126591642) (lf 9371846796239801221150) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 1004396186532397094) (lf 8389369885) (lf 8389369885))) (node (node (lf 11342651529) (lf 3162419) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061833) (lf 17046986878) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 105564659515436) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445))) (node (node (lf 10805682313) (lf 3514795) (lf 10805682313) (lf 10805682313)) (node (lf 8707655931444491223180) (lf 8265042148516679974936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 9298113878533520130106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 97866467393556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671546503) (lf 92369915805724) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751741415444) (lf 12885426204) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038938879508502) (lf 9372081013107238862932) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693417238545760312) (lf 140753864228980) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 1153035866164822072) (lf 4630585349)) (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 7084360464600666636328) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 14966718512) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3244351) (lf 10403045515) (lf 10403045515)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 8264979113515059462196) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 1071953479747289230) (lf 774706000279355420) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092016033906830) (lf 9298077853035035983936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 792723705108496420) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349909) (lf 837759151492251678) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416606375) (lf 14227767324) (lf 12416606375) (lf 12416606375)) (node (lf 729173) (lf 1004380791624548364) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 7674674287159932289060) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 134155988795496) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 13423370312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 105564391079976) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 14966882372) (lf 942183) (lf 942183))) (node (node (lf 9887797121271134789636) (lf 3457353) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11611234443) (lf 8264898033328603856920) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9298077846437966217268) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 93467883945996) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581233) (lf 1008898681950502940) (lf 1581233) (lf 1581233)) (node (lf 15101206733) (lf 112163608428616) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 828759099197292592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378251) (lf 900812289282998307) (lf 1946378251) (lf 1946378251)) (node (lf 31339638497305) (lf 92369580261406) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007709) (lf 1062972117136277518) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345131228) (lf 101166210285606) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 14228414548) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 138549740404776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819))) (node (node (lf 10671480967) (lf 3473749) (lf 10671480967) (lf 10671480967)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 105565599039546) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 1153051256375050252) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087250813074) (lf 878304192119652376) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16308920467) (lf 954862082686615580) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 123158993305676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974951) (lf 13959954512) (lf 974951) (lf 974951))) (node (node (lf 1279072873654419468) (lf 1008913530458210348) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 101716973658265) (lf 98966650126366) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056403) (lf 129753110380627) (lf 2056403) (lf 2056403)) (node (lf 1153061709118554334) (lf 17181261866) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 134152364916786) (lf 1138823)) (node (lf 123708011454617) (lf 1144013269854871604) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216705567) (lf 8265096195010743402526) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 1062972118746890278) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793297612932) (lf 3326259) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1144052856904466556) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 9371864818334892130348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845))) (node (node (lf 14027071629) (lf 3228003) (lf 14027071629) (lf 14027071629)) (node (lf 11879669927) (lf 9371864807339775852568) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 9371954898024021098554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 9002839851673342902292) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13745439023113) (lf 105564055535644) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 1008916274136809500) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 139654889193596) (lf 2023641) (lf 2023641)) (node (lf 8389615723) (lf 8560036937906308562980) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 15570108478) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441873584) (lf 98967321215016) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345474209) (lf 1004417077924724784) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 13624500363) (lf 3440961) (lf 13624500363) (lf 13624500363)) (node (lf 6789194545579406164104) (lf 7084261376612771282968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 7600923348458071916596) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 792721504743063564) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 918821190502694940) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9298086860234290741312) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 1044925284241702948) (lf 8389566579) (lf 8389566579))) (node (node (lf 101715631349897) (lf 954849988058570782) (lf 101715631349897) (lf 101715631349897)) (node (lf 16577405095) (lf 1135030259721961500) (lf 16577405095) (lf 16577405095)) (node (lf 6510288921) (lf 1004396184787566604) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 114360215797796) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 17181818990) (lf 4764803079)) (node (lf 1324080283297005574) (lf 1144024267454660680) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 117111747322053) (lf 9371846801737359360040) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 15839518828) (lf 1925349) (lf 1925349))) (node (node (lf 13758472325) (lf 3490125) (lf 13758472325) (lf 13758472325)) (node (lf 12550758539) (lf 6641602569237720039448) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 8707655913298387664908) (lf 8255283307) (lf 8255283307))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460905) (lf 810742494416699420) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 116561655005256) (lf 1745107) (lf 1745107)) (node (lf 139104664461493) (lf 11946688562) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959676955) (lf 954870334661230632) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 6862963501421172195358) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 122605479116820) (lf 1007691) (lf 1007691)) (node (lf 1139548161054703836) (lf 17181229094) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9740205152083657170950) (lf 3260711) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31339370061863) (lf 1144030866671910996) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899528711) (lf 7379508371979579588652) (lf 4899528711) (lf 4899528711)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892837519) (lf 3424599) (lf 13892837519) (lf 13892837519)) (node (lf 97318390292645) (lf 7527109335172172431384) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 7822320309438543102010) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 828750302298963988) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 918841536568459288) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 1144013269854748700) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 139651667968076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 2097312) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777399822) (lf 864790095440904244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576115755) (lf 7822257243650597011486) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 17181179987) (lf 2056347) (lf 2056347)) (node (lf 141304359002305) (lf 828759092620623920) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 90117) (lf 1157564759124213952) (lf 127555160834096) (lf 90117)) (node (lf 999887088878043278) (lf 954870335466537012) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 11585104749883086422042) (lf 7822284265248361283614) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389402717) (lf 14161313828) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325703) (lf 3244331) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9297969755648862617644) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 10738532360) (lf 7315693605) (lf 7315693605))) (node (node (lf 11879440525) (lf 3490139) (lf 11879440525) (lf 11879440525)) (node (lf 130303739125901) (lf 9371783742546483036184) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 8265060181606887161914) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1098966279941685268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563207) (lf 10939990040) (lf 2080563207) (lf 2080563207)) (node (lf 31339638464533) (lf 954865381221548060) (lf 31339638464533) (lf 31339638464533)) (node (lf 680007) (lf 138552290541646) (lf 680007) (lf 680007)) (node (lf 7852597337) (lf 1044949473497514064) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1335443) (lf 3211529) (lf 127555697705016) (lf 1335443)) (node (lf 352291) (lf 1008908582051905594) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 9298167906335885885470) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 1044957720505810986) (lf 1040479) (lf 1040479))) (node (node (lf 5033287691) (lf 3211577) (lf 5033287691) (lf 5033287691)) (node (lf 128105521160359) (lf 900803493189877784) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9371900847131911159852) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535))) (node (node (lf 14027202721) (lf 3228009) (lf 14027202721) (lf 14027202721)) (node (lf 16040468623) (lf 9371900836136794882072) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 7822320312737077985344) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 134150351650836) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560988180) (lf 123158389325852) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702591025301) (lf 13690830876) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023623) (lf 1004403881100640264) (lf 2023623) (lf 2023623)) (node (lf 8255266875) (lf 96768029491236) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 114362363281476) (lf 11074084997)) (node (lf 99517145063557) (lf 1135012670153392192) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 7600896320263237877800) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 1004410481391730744) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 24740957888517) (lf 3195205) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 9371657641756916432920) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 9371810779537410097204) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 6493992581253686394892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496403) (lf 3424633) (lf 15944596496403) (lf 15944596496403)) (node (lf 167130062790700) (lf 1134993975837704220) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085573325) (lf 9371900858127027437632) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 828753601639153702) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969714099905612644488) (lf 1134993975838007326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107986675349635222) (lf 6641584558137745408030) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564368585) (lf 1004410478438940684) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065690716) (lf 140748494716964) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 13691805772) (lf 11342766215) (lf 11342766215)) (node (lf 125907571875973) (lf 8265096200508301541416) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 2097247) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3539279) (lf 43432789794827) (lf 43432789794827)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 138550545711156) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 1008900880973791260) (lf 12550840499) (lf 12550840499)) (node (lf 64327135043605) (lf 139651399532616) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 936849888300892216) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12550627467) (lf 11274616867) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 94568603549726) (lf 12416622761) (lf 12416622761)) (node (lf 1810643) (lf 122607358967856) (lf 1810643) (lf 1810643)) (node (lf 14093884496544365527102) (lf 97867943788586) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1153049059767681072) (lf 155659)) (node (lf 106113677910169) (lf 1008913530995081268) (lf 106113677910169) (lf 106113677910169)) (node (lf 137451504287898) (lf 8265042151815214858270) (lf 137451504287898) (lf 137451504287898)) (node (lf 6241820701) (lf 1004417077119418404) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004101) (lf 3211569) (lf 13490004101) (lf 13490004101)) (node (lf 31338833158153) (lf 16912769148) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 8264979109117012951084) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026924169) (lf 3440993) (lf 14026924169) (lf 14026924169)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 9298086856935755857978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 91269397528596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253527) (lf 1134990677303123992) (lf 1253527) (lf 1253527)) (node (lf 11363446580124630417428) (lf 1144016568389681180) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974919) (lf 9371954912317672259668) (lf 974919) (lf 974919)) (node (lf 1693418338862694456) (lf 140753058922600) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 872488965) (lf 3178765) (lf 140749836894264) (lf 872488965)) (node (lf 1400995) (lf 12482797626) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 9372080983420424912926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 1004403883784994864) (lf 2089183) (lf 2089183))) (node (node (lf 10403029131) (lf 3506491) (lf 10403029131) (lf 10403029131)) (node (lf 128104984289445) (lf 10200776728) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013061) (lf 9372080991117006307372) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1153022668803866632) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845490254889100) (lf 3195245) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 16040386703) (lf 138548666662936) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 7822338327135587500096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 9003056024455457079316) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 101715631349911) (lf 139651063988252) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319124) (lf 1135020364117164060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1044957718224109576) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 97867541135396) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 129756331606096) (lf 13221601413)) (node (lf 125905692565637) (lf 954873085252239432) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 9371783751342576058408) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 140751649833016) (lf 876645) (lf 876645))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90068884532266470469812234) (lf 7379454317788934766616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167996939) (lf 9371846808334429126708) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542568) (lf 6494001588452941152268) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944596496389) (lf 3539321) (lf 15944596496389) (lf 15944596496389)) (node (lf 1450157) (lf 918826688060915740) (lf 1450157) (lf 1450157)) (node (lf 15101206735) (lf 138551351017536) (lf 15101206735) (lf 15101206735)) (node (lf 7852433461) (lf 11409817642) (lf 7852433461) (lf 7852433461))) (node (node (lf 7969822190145161560200) (lf 878304193193394216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542185) (lf 7600815249972386922526) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 1004396184921784334) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 96768163708966) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 1892519) (lf 1008922871206674499) (lf 1892519) (lf 1892519)) (node (lf 8412670172896167502018) (lf 123156577386536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1062972120760156228) (lf 1925315) (lf 1925315))) (node (node (lf 1216014782356905990) (lf 3375445) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 24741897609229) (lf 7084360455804573614104) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 7527136375461634375738) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 134149814779916) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283269) (lf 810737553325326360) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213615283) (lf 864790088797028380) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974708232082422267924) (lf 116561923440716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 140749837697080) (lf 2023543) (lf 2023543))) (node (node (lf 1279072873654468628) (lf 1135014319756378152) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12416524441) (lf 7527082316872943042590) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 1826976) (lf 1827019) (lf 1827019)) (node (lf 140204578889967) (lf 127554758180906) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1153022671622438962) (lf 1204357)) (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244511) (lf 112160789856286) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 1004399485067329574) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490135177) (lf 3227955) (lf 13490135177) (lf 13490135177)) (node (lf 57728186064937) (lf 17047249022) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933166948361) (lf 7822320301741961707564) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879424137) (lf 3539297) (lf 11879424137) (lf 11879424137)) (node (lf 1062946280693907596) (lf 109961363914776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 9371900854828492554298) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 7674647256766074994708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302679) (lf 98966985670684) (lf 1302679) (lf 1302679)) (node (lf 101716973740197) (lf 1144019866924613660) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 138553498501216) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 6494001601647080685604) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 1153049060304551992) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 954868685058244672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 7379508369780556333096) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 122607358165040) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 101716705222793) (lf 6346391613663047041048) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 102266661453876) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 17180983304) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 130853696258190) (lf 810734797835190300) (lf 130853696258190) (lf 130853696258190)) (node (lf 1712209) (lf 9371864829330008408128) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 828752502127525924) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307817394325) (lf 878304192522305566) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416606359) (lf 1135023662652096540) (lf 12416606359) (lf 12416606359)) (node (lf 5973385241) (lf 1004384090159480844) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 8560118002699601379364) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 17181769832) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 1135017065582231587) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9371810772940340330536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 14161674320) (lf 942187) (lf 942187))) (node (node (lf 11610988683) (lf 3375437) (lf 11610988683) (lf 11610988683)) (node (lf 15772000427) (lf 92369177608216) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 113261777895476) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 8707628891700623392780) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 29139004465157) (lf 3391869) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766697) (lf 11274616860) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206729) (lf 9371864833728054919240) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576181) (lf 11812470832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959660571) (lf 900812295390167080) (lf 3959660571) (lf 3959660571)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 761883) (lf 122606285127700) (lf 761883) (lf 761883)) (node (lf 1153060609606975724) (lf 8560118003799113007142) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 9740205143286557491204) (lf 3162407) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31338833174565) (lf 14227767363) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 139649252048936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 6124949611188743929864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171591) (lf 3490133) (lf 1171591) (lf 1171591)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 9298023806540972556346) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 129751902421006) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822230218758660702340) (lf 864780748853870616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929061900174174208146) (lf 1008905279020367900) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117540287063797563540) (lf 9298167931624653324364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800691) (lf 15570567272) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 9297969747952281223198) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 134151156957267) (lf 1728667) (lf 1728667)) (node (lf 1153061708850118878) (lf 1153035865225297962) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 17181327410) (lf 1204359)) (node (lf 15101075617) (lf 1144021519816441908) (lf 15101075617) (lf 15101075617)) (node (lf 1432179870104240158) (lf 116558836432926) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 16980353237) (lf 140752454991910) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3391797) (lf 1138699) (lf 1138699)) (node (lf 101716168335525) (lf 711652306021744664) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 113261241024556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 14027202701) (lf 3309923) (lf 14027202701) (lf 14027202701)) (node (lf 11879669903) (lf 113259898847256) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 138550948364346) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9932619796) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 107215269134364) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322573477) (lf 13422362652) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 1004379691844468744) (lf 1777815) (lf 1777815)) (node (lf 8389615675) (lf 6494019616045590200356) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 15838576702) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 12885426211) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441873568) (lf 9297969753449839362088) (lf 140750441873568) (lf 140750441873568)) (node (lf 141302345441441) (lf 1044957720908464176) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 7822131139562495524888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 7822284277342989189172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 10738565132) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 927828389891653660) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 9371873836529263165504) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679253) (lf 1062939682751217700) (lf 7852679253) (lf 7852679253))) (node (node (lf 119307817394313) (lf 954849988058832926) (lf 119307817394313) (lf 119307817394313)) (node (lf 12013854871) (lf 1144037459110920220) (lf 12013854871) (lf 12013854871)) (node (lf 729161) (lf 1004399483322499084) (lf 729161) (lf 729161)) (node (lf 68727732084845) (lf 127554355527716) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 17181868148) (lf 2617368583)) (node (lf 1324114368224616482) (lf 1144024269602144328) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 125907840344261) (lf 112161460944936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 15973736558) (lf 1990885) (lf 1990885))) (node (node (lf 13758734477) (lf 3359055) (lf 13758734477) (lf 13758734477)) (node (lf 15772115115) (lf 6862963498122637312024) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162635) (lf 9371900851529957670964) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742795) (lf 97865930522636) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 900814488306286620) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9371900862525073948744) (lf 1728707) (lf 1728707)) (node (lf 139104664330421) (lf 140749435043890) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579283) (lf 1008898681950502947) (lf 10671579283) (lf 10671579283)) (node (lf 4362543129) (lf 7379472335485979164702) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 1062972117538930708) (lf 614427) (lf 614427)) (node (lf 1153060609204256988) (lf 1153035864956862502) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9740205152083657170948) (lf 3309863) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 15033720928) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 7527082324569524437036) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 81372987424776) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695887) (lf 3473751) (lf 1695887) (lf 1695887)) (node (lf 97318390292621) (lf 7822257240352062128152) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8265042167208377647162) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 10738630676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1677910035) (lf 954870333587488792) (lf 1677910035) (lf 1677910035)) (node (lf 64325255864371) (lf 864793387331960860) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 9372081008709192351820) (lf 729171) (lf 729171)) (node (lf 17114783975) (lf 127554087092286) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 878307492533633076) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11584834533905444192282) (lf 8264979101420431556638) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956932425629850) (lf 17181696160) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 8560118009296671146032) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124213952) (lf 129754184122416) (lf 155653)) (node (lf 999887088878010510) (lf 1008905279020367907) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 102816351084699) (lf 8265006123018195828766) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 14966620196) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3309867) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061861) (lf 1144037461594194016) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503777927) (lf 9371756731943835041836) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 87970057535496) (lf 7852564549) (lf 7852564549))) (node (node (lf 14026924173) (lf 3318163) (lf 14026924173) (lf 14026924173)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 112162668904506) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 140748226986004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893331) (lf 10201096216) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864357) (lf 1008908577555300380) (lf 64325255864357) (lf 64325255864357)) (node (lf 974931) (lf 139651802185806) (lf 974931) (lf 974931)) (node (lf 7852597305) (lf 1062963872007028816) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1597587) (lf 3227913) (lf 129754720993336) (lf 1597587)) (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 9371954882630858309662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 1062972119015325738) (lf 778271) (lf 778271))) (node (node (lf 2885902347) (lf 3277113) (lf 2885902347) (lf 2885902347)) (node (lf 128104447402121) (lf 918817891967795224) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 123156845821996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153018270757289992) (lf 7449927719) (lf 7449927719))) (node (node (lf 792721504878035080) (lf 3309929) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 11476983951) (lf 123155503644696) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717255) (lf 8265042170506912530496) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 17181081620) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252196339615170568) (lf 1335324) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 1135019264605519900) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 14966390792) (lf 1630359) (lf 1630359)) (node (lf 17114833147) (lf 8560081973902582349860) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 129755526299716) (lf 13221568645)) (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 8264979106917989695528) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 936849883133509688) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42334217805837) (lf 3227973) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520700901422022666) (lf 6641584554839210524696) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443753096) (lf 8265042163909842763828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 167130062790696) (lf 1144001175226662940) (lf 167130062790696) (lf 167130062790696)) (node (lf 14027448525) (lf 123158187999296) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 11141382182) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1144001175226703902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135252279607446) (lf 6862945487022662680606) (lf 135252279607446) (lf 135252279607446)) (node (lf 14564368537) (lf 1044957718492545036) (lf 14564368537) (lf 14564368537)) (node (lf 1711436585663037532) (lf 1153049058962374692) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 11342766215) (lf 1135019269370642508) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 116559507521576) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 2097375) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 3211601) (lf 43432789794823) (lf 43432789794823)) (node (lf 26941055131685) (lf 9297933715856727310360) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 139650057355316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 114358605185036) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 11543085084) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 9372081006510169096264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 1044936279357980728) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 837756402512576650) (lf 11275624488) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 9371720695450234617886) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 97867272970290) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 101166478721066) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1153051258790969392) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 12080021539) (lf 123705863954585) (lf 123705863954585)) (node (lf 137451504222362) (lf 109961766567966) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389369933) (lf 1044957720103157796) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001325701) (lf 3244337) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 16912449603) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 102266124582956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879587983) (lf 3473761) (lf 11879587983) (lf 11879587983)) (node (lf 792728653582860428) (lf 9298023787849274884120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 8265096210403906191418) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 93468420816916) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 11363716797751741530148) (lf 918839882200645660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 581655) (lf 138552693194836) (lf 581655) (lf 581655)) (node (lf 13872483031964266987576) (lf 1099008062188847212) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 1466531) (lf 13087752250) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 94569274638376) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826975) (lf 11811840048) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 1134990677302804504) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 7084387492795500675124) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845490254889096) (lf 3244397) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 96768433111182) (lf 139648178307096) (lf 96768433111182) (lf 96768433111182)) (node (lf 8781650092566125297806) (lf 8265060184905422045248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 1153055654958497812) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 756691603313459230) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098977826827436180) (lf 1144027563506122780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 1062972116733624328) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 7674647265562168016932) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 17181573200) (lf 11074183301)) (node (lf 125906229436549) (lf 13422362659) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 7527136365566029725736) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1826878) (lf 942181) (lf 942181))) (node (node (lf 9887797121271134789642) (lf 3408201) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 10994736881380117200906) (lf 7527028270378879615000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214667) (lf 8265060178308352278580) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 8560036924712169029644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460905) (lf 927833887449874460) (lf 12953460905) (lf 12953460905)) (node (lf 123709085556937) (lf 139650862661696) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1062942981286101034) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 864783498371137576) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 7822176178857304195102) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627771322520) (lf 14966439950) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304224719085) (lf 8560081975002093977638) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541666164743) (lf 3227941) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 9298167911833444024360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1062977070374420584) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 3391829) (lf 10671480971) (lf 10671480971)) (node (lf 59926403964965) (lf 7379508360984463310872) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 7822284280641524072506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 17181016076) (lf 16040943819) (lf 16040943819))) (node (node (lf 810731505810817156) (lf 878300893584719896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 900818886352863260) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 9298113888429124780108) (lf 134704738771141) (lf 134704738771141)) (node (lf 974963) (lf 1310782) (lf 974963) (lf 974963))) (node (node (lf 1279072873654468620) (lf 1144021519011135528) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115288703145) (lf 7822230222052832739358) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 127557510103144) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 129753781469226) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 11945885746) (lf 1335429)) (node (lf 12953329817) (lf 1135014320561684532) (lf 12953329817) (lf 12953329817)) (node (lf 69823350956091) (lf 113260301500446) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 1004403883113906214) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490266249) (lf 3277107) (lf 13490266249) (lf 13490266249)) (node (lf 57727649128457) (lf 1144052852273938467) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1153011673687425032) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026907785) (lf 3162467) (lf 14026907785) (lf 14026907785)) (node (lf 1062944631225090188) (lf 9371846792941266337816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 101165002326036) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237127) (lf 107214463729692) (lf 1237127) (lf 1237127)) (node (lf 101716973740181) (lf 918844280247222300) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827033) (lf 139653010145376) (lf 1827033) (lf 1827033)) (node (lf 8523849851) (lf 6789149506826970382372) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1153051259327840312) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 954870336271843392) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197630113) (lf 7822230227550390878248) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348688) (lf 950367285326413872) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 3375425) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289417) (lf 6641539518842936737816) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 7379562419573154644020) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 130853696225422) (lf 837756396002066460) (lf 130853696225422) (lf 130853696225422)) (node (lf 44535523156041) (lf 7822347334334842257472) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 11007164452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 864780749256523806) (lf 101715094446217) (lf 101715094446217)) (node (lf 16577405107) (lf 1144030862041055260) (lf 16577405107) (lf 16577405107)) (node (lf 6510288969) (lf 1004392886252634124) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 1153022670682914852) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 134156257230956) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1135017065582231619) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7527172394363048755240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 14966980688) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758472331) (lf 3391821) (lf 13758472331) (lf 13758472331)) (node (lf 102815948431499) (lf 9297915701458217795608) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 8265096207105371308084) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 3416479) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879686313) (lf 1134999473395925020) (lf 11879686313) (lf 11879686313)) (node (lf 1008921229322191048) (lf 113263120072776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134706483601589) (lf 1044931881311469616) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080595987) (lf 900812289283219496) (lf 2080595987) (lf 2080595987)) (node (lf 3825639449) (lf 9371702681051725103134) (lf 3825639449) (lf 3825639449)) (node (lf 1007699) (lf 1004396185324437524) (lf 1007699) (lf 1007699)) (node (lf 1153060609606975708) (lf 1153022670817132582) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9740205152082650513412) (lf 3211559) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069))) (node (node (lf 13892706439) (lf 3539285) (lf 13892706439) (lf 13892706439)) (node (lf 59926672416781) (lf 9297969744653746339864) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 9371810782835944980538) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 17181032462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 878307490654584856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482805) (lf 12080021532) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 9371954907919625748556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 15839002732) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960965571011592206) (lf 13087637548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 9371756724247253647390) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056395) (lf 134154579869812) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678942) (lf 97868346441776) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 12348538936) (lf 1597575)) (node (lf 1008911880453079192) (lf 878307492936286266) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1432213955031851066) (lf 9298113863140357341214) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 16980353229) (lf 14161362986) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3424565) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 756688302966538264) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527523827993837576) (lf 8265096202707324796972) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879587977) (lf 3342691) (lf 11879587977) (lf 11879587977)) (node (lf 16040468651) (lf 8265096191712208519192) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 139650460008506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300103782) (lf 107762072190996) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 31337759285257) (lf 109962102112284) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702322573461) (lf 1135017065582231580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 122606285029384) (lf 1827015) (lf 1827015)) (node (lf 8523833459) (lf 93469494558756) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 15972810814) (lf 4630814725)) (node (lf 99517413531813) (lf 12886237248) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441808032) (lf 9371756729744811786280) (lf 140750441808032) (lf 140750441808032)) (node (lf 141302345375905) (lf 140752455073840) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 8560081976655523119240) (lf 8264852997332330070040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 8265006135112823734324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274537) (lf 1062937482385784844) (lf 7047274537) (lf 7047274537))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381414440) (lf 954849988058529820) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513254010252525640) (lf 8265096213702441074752) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852679221) (lf 1098968479770247204) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428072601) (lf 1008895937332641822) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167016493206) (lf 16912449564) (lf 101167016493206) (lf 101167016493206)) (node (lf 5973286937) (lf 1004403881369075724) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347548) (lf 129753378816036) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 8560226106682844512324) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 954875282128011340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 9371864816135868874792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 16376389748) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3408207) (lf 112711552835717) (lf 112711552835717)) (node (lf 15771984011) (lf 7527046284777389129752) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 101164465455116) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11289668610479358230546) (lf 918828887084204060) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1990867) (lf 123158724870216) (lf 1990867) (lf 1990867)) (node (lf 134705544077493) (lf 12349341752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579275) (lf 1008898686447255592) (lf 10671579275) (lf 10671579275)) (node (lf 3825541145) (lf 7527046288075924013086) (lf 3825541145) (lf 3825541145)) (node (lf 1007643) (lf 116009483894820) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 1153049059096592422) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10268778631) (lf 3326247) (lf 10268778631) (lf 10268778631)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 7822230229749414133804) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 738678308946083848) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892837519) (lf 3359067) (lf 13892837519) (lf 13892837519)) (node (lf 130304007577771) (lf 8264979098121896673304) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 109963645616186) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590572) (lf 87970862841876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 1008895936929988632) (lf 2080579607) (lf 2080579607)) (node (lf 29140480991253) (lf 900822184887795740) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 116562057658446) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 17181179966) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615247) (lf 900818892459933748) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751532957909034) (lf 102265185058846) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1004393987374891044) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 1153022671488221232) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 90119) (lf 141304291655872) (lf 134152230699056) (lf 90119)) (node (lf 999886538786652302) (lf 1008905283517022260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 102816283967642) (lf 105563719991326) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 122606552858660) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778629) (lf 3326251) (lf 10268778629) (lf 10268778629)) (node (lf 26940786647049) (lf 1144037463741677664) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 7527109346167288709164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1044923083607834632) (lf 7852564517) (lf 7852564517))) (node (node (lf 10805698697) (lf 3375457) (lf 10805698697) (lf 10805698697)) (node (lf 130304007577765) (lf 7527136356769936703512) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 9298077849736501100602) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 90169885884436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671562903) (lf 13087473688) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 12482723868) (lf 64325255864341) (lf 64325255864341)) (node (lf 679959) (lf 123159530176596) (lf 679959) (lf 679959)) (node (lf 1693418338862825560) (lf 1098992669026058320) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 134152767569976) (lf 7158066364012550996100)) (node (lf 1351843) (lf 12482723875) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 138549069316126) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 1099000916034355242) (lf 1843423) (lf 1843423))) (node (node (lf 5033517067) (lf 3359035) (lf 5033517067) (lf 5033517067)) (node (lf 101716705222821) (lf 954846689523630104) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 138550008840236) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 936836692953890952) (lf 3342697) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16040419495) (lf 9298167903037351002136) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 109964048269376) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 9002893894868871446548) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988168) (lf 1597468) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 828761849185206420) (lf 1144026463994478620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023575) (lf 122604673810440) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 8707655926492527198244) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 17181474884) (lf 10000375941)) (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 102265856147496) (lf 1614019) (lf 1614019)) (node (lf 9445746397715736690848) (lf 1004417078461595704) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9887652997285959254020) (lf 3260741) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10994736881380184383522) (lf 6862945483724127797272) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1663051) (lf 109963242962996) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 8707601870102859120652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509587) (lf 3473785) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686313) (lf 810740295393411100) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 9298167925027583557696) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852564565) (lf 91270203031590) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822186296669536392) (lf 1144001175226966046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135251876954262) (lf 7084306415907579953182) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272265) (lf 1099000914021089292) (lf 15101272265) (lf 15101272265)) (node (lf 141304224768245) (lf 1153051257985663012) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 13826023502) (lf 15503532199) (lf 15503532199)) (node (lf 117111747289221) (lf 9298113868637915480104) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 122608700391486) (lf 1892515) (lf 1892515))) (node (node (lf 1215988393071165446) (lf 3244369) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 26941055131661) (lf 9371720692151699734552) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 9372080995515052818484) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 127552744914956) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 1144008871808172060) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 113263388508236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1062950677867495480) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1279038238836817932) (lf 11274838056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526441) (lf 6862999530218191224862) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 101165807853624) (lf 2056413) (lf 2056413)) (node (lf 141304358985975) (lf 107763548586026) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 101167015591986) (lf 1106053)) (node (lf 12953329823) (lf 12080930868) (lf 12953329823) (lf 12953329823)) (node (lf 1126002723126591642) (lf 9298059819944828796958) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 140752454975524) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 16913031292) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 9297996777246626889772) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 6789140484234552836104) (lf 15638241477) (lf 15638241477))) (node (node (lf 14027071631) (lf 3490145) (lf 14027071631) (lf 14027071631)) (node (lf 1062946280693907620) (lf 7822320290746845429784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 116560715481146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 96766955749396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237139) (lf 1144021517937393688) (lf 1237139) (lf 1237139)) (node (lf 11363716797751741530132) (lf 927847081589604380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974871) (lf 139652204838996) (lf 974871) (lf 974871)) (node (lf 1693418338057388088) (lf 140753327358060) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 8560226100085774745656) (lf 2483101701)) (node (lf 1351717) (lf 900825489529700416) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 6862999535715749363752) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 14161412144) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3211583) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 1143997876691763224) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 7822257255745224917044) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845490254872712) (lf 3309933) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 130853696258214) (lf 9372080980121890029592) (lf 130853696258214) (lf 130853696258214)) (node (lf 8781650092566125265038) (lf 112163071557696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 747687708834709540) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954912905) (lf 878294296917508126) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296204436) (lf 1008922871206674460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385289) (lf 140752454746120) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 101166076067876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 129757942218856) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 13422362691) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 8265006128515753967656) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 13154017348) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136196747268) (lf 3424585) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550774955) (lf 7600815246673852039192) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 112162266251316) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 6494019602851450667020) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450153) (lf 954855485616750620) (lf 1450153) (lf 1450153)) (node (lf 14027432137) (lf 9372081002112122585152) (lf 14027432137) (lf 14027432137)) (node (lf 112434676543674628493180980) (lf 140748898172970) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080612379) (lf 878307491728326696) (lf 2080612379) (lf 2080612379)) (node (lf 4362543157) (lf 8264898036627138740254) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 1004417075643023374) (lf 761931) (lf 761931)) (node (lf 141304224653533) (lf 8707655927592038826022) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 14227767331) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9371954888128416448552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 140753059438696) (lf 1990851) (lf 1990851))) (node (node (lf 1171595) (lf 3424597) (lf 1171595) (lf 1171595)) (node (lf 59926403964941) (lf 7822230218754297856024) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 8265006138411358617658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1153035863212032012) (lf 16040943787) (lf 16040943787))) (node (node (lf 954846693886673028) (lf 837759151089598488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16308986035) (lf 918833285130780700) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 9371900864724097204300) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040503) (lf 13154648132) (lf 1040503) (lf 1040503))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 8264952079822667284510) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 127558315409512) (lf 1826971) (lf 1826971)) (node (lf 1153061709118619870) (lf 134151828045866) (lf 1153061709118619870) (lf 1153061709118619870))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 129754318340146) (lf 1597573)) (node (lf 15100813465) (lf 1144013269854748707) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956063) (lf 9298086841542593069086) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 14966636582) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261243017) (lf 3309875) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 1144052852273938499) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 112161729380396) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 6494001586253917896712) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879587981) (lf 3195235) (lf 11879587981) (lf 11879587981)) (node (lf 1062946280693858444) (lf 112160387203096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806735) (lf 9298167921729048674362) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 7674674278363839266836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 102265520603164) (lf 1253401) (lf 1253401)) (node (lf 134702591025331) (lf 954873077803057180) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777863) (lf 9372081019704308629600) (lf 1777863) (lf 1777863)) (node (lf 8389615731) (lf 91270471270436) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 13153894462) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115221553312) (lf 8264952085320225423400) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 1004410480854859824) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476885643) (lf 3408193) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160329) (lf 6862900447727854010392) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 7527136372163099492404) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 738678309214519308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 130853293572238) (lf 864777994168942620) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412365) (lf 113262583201856) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 882795697656070180) (lf 2007157) (lf 2007157))) (node (node (lf 119307280490633) (lf 878307491057238046) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416508055) (lf 15033171996) (lf 12416508055) (lf 12416508055)) (node (lf 794713) (lf 1004393985764278284) (lf 794713) (lf 794713)) (node (lf 9372081034555501134010) (lf 11006361636) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 17181802604) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1135017070347386952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 109962437656616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 15571083368) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3457357) (lf 11610988677) (lf 11610988677)) (node (lf 129205167038635) (lf 9371702677753190219800) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 116560312827956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 8560081960708442816524) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1144006672784883740) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 8265096218100487585864) (lf 696403) (lf 696403)) (node (lf 139104664461525) (lf 1062946279820984368) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080595979) (lf 900827139132686376) (lf 2080595979) (lf 2080595979)) (node (lf 35737953443865) (lf 6641602572536254922782) (lf 35737953443865) (lf 35737953443865)) (node (lf 679963) (lf 14966489108) (lf 679963) (lf 679963)) (node (lf 1153060609606910172) (lf 127554489745446) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 6862999537914772619308) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 1302671) (lf 3359063) (lf 1302671) (lf 1302671)) (node (lf 59926403915789) (lf 9371756720948718764056) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 7600959380553625829434) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 738678309751390228) (lf 1941613) (lf 1941613))) (node (node (lf 954862087250813060) (lf 900827138058944536) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579237) (lf 1135006070465789980) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 138552156323916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783987) (lf 16375873652) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 1144008871808360492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1531963) (lf 7600896314765679738910) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 134155385176180) (lf 1663131) (lf 1663131)) (node (lf 141304359002337) (lf 101166881374256) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 107764488110136) (lf 1204363)) (node (lf 303139) (lf 900822184887795747) (lf 303139) (lf 303139)) (node (lf 1432213954964701214) (lf 9371900839435329765406) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 794719) (lf 14966669354) (lf 794719) (lf 794719))) (node (node (lf 2885787659) (lf 3506485) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402149) (lf 810731499300290584) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 116559775957036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 6789194527430081380360) (lf 1892455) (lf 1892455))) (node (node (lf 14027071625) (lf 3178857) (lf 14027071625) (lf 14027071625)) (node (lf 11879637135) (lf 116558433779736) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 9372080998813587701818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318350) (lf 127553281785876) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10330428896601853558792) (lf 109964249595932) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 1144024264971190300) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023647) (lf 1004392885984198664) (lf 2023647) (lf 2023647)) (node (lf 8523833451) (lf 8707628904894762926116) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 16375513150) (lf 9463472261)) (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027619828400288) (lf 7084387486198430908456) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191888) (lf 14966784056) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 24740957888523) (lf 3547567) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118009301034123400) (lf 86871619387416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 105565196386356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258185) (lf 140748226920460) (lf 7047258185) (lf 7047258185))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381414440) (lf 1008893184392282140) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513262256791060552) (lf 116561118134336) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329415253) (lf 140748495519780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119309428007049) (lf 10940039198) (lf 119309428007049) (lf 119309428007049)) (node (lf 135252279705766) (lf 17046683676) (lf 135252279705766) (lf 135252279705766)) (node (lf 729113) (lf 14161117196) (lf 729113) (lf 729113)) (node (lf 1711436586065756268) (lf 134151425392676) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 9002947964452679057476) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 954875284275494988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 113260972589096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 2097235) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3440975) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129205167022219) (lf 7822194189957278826520) (lf 129205167022219) (lf 129205167022219)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1153022669072302092) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 11289920812058490978322) (lf 927836086473162780) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728659) (lf 9298167929425630068808) (lf 1728659) (lf 1728659)) (node (lf 1135041812513980628) (lf 101165807681592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550660251) (lf 1008898681950724136) (lf 12550660251) (lf 12550660251)) (node (lf 11511056563710483300376) (lf 7822194193255813709854) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 104576584825608356753915930) (lf 122606553661476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 96768432144426) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11342520455) (lf 3162411) (lf 11342520455) (lf 11342520455)) (node (lf 31338833174537) (lf 1135030259721961507) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 792721504474628104) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722761) (lf 3391835) (lf 9597722761) (lf 9597722761)) (node (lf 95119232770189) (lf 102264782405656) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9298059835337991585850) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429720636300764741676) (lf 1044923084413141012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1677910023) (lf 1008913529116033048) (lf 1677910023) (lf 1677910023)) (node (lf 64324987412517) (lf 918836583665713180) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 123159127523406) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 936856485370658884) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 900827139937992756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11585104751532957909018) (lf 9297996769550045495326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 1004399484933111844) (lf 6510321749) (lf 6510321749)) (node (lf 141304291885280) (lf 107763951239216) (lf 141304291885280) (lf 141304291885280)))))))
set_option maxRecDepth 524288 in
private def p42448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b405e8124a3d315642b851e79222243a8f2c6e32289478e0e981eaa3c3068c8efc1eb23bb45d44245163839e05f48b181f6a3b741dc0d151d982fa46628ebc6170fa9475642f895f116a10a28e9c6a70d161b328e8c5810c65473e39187270ce547361938406a397053c8bfc55722fd47263468766a38f0d8c20351c58f361f028e1c363081546ee31191baa383257c48351818c4646028dfc62d237b064c10051bb8c66241c4af918190be25748c051838c22460a8dcc91110b607aa8c3c5b30aae461a8dbc427236b243c48888baa367241c8d8c95f12b93e063768f80a35f0d8c1e051a98c5a46a28d6c26b23570b6c33951a98326419a8c1c4172305469e13583c6a32707ac8c9885aa34b16e431951a38fc225744af91a1916a109a8cfc47b098546764aa8952a33742742b451998c4a104c0ec81f6a32f255c4778568a32b23cc8c9c91112b21f02466c8ed12aa2332477c94511dd4646305918f8aae16b42b4918da13a41928c5c6230f2a45943f0918992a625544b051878ad2068c8c2c8ed12aa21228c1c6230f2a45944a9895510c225848c0c1f70b1e1f828bfc56922fb23bc4a2885703d51fb635387eca2f71f04319908fa11e254a8bcc18b038921964888864a2ef42440f5517592aa21528b9c78b22e3243c4888948a2df109c8b6c85f22d7257c45a51698316459e3be83c0a2cb1e543e0516383d6217c8b0c95f10a5457e0c390668e33189c38c515d83ba080211bc03d046d456e30c84590ae521ce1ed85bf034d1ad603a8873129a2082359c6b50d6616a28acc7b122af1df43f75155808e037a8a9c2d30ce545464a4914f9222213a8a6c85110d1452e34c856f0ed145264468342a28f1ab488e51198d1e44628a2c68b0e25001610f835d000a08ea876c21f07f20bb487651438dd202b418182e0a28302dc2fd513f8d161ab415086caa27b08b489e51378d321d82440c6df2275097602d821f11020974324864f046a44dc89d4881843e21cc43a894d129e21a444082350c9644ea89ec13b073a433a89dc0a1059144e63098574a26f436443448c9920a232289ad0f510d144ce06f913189ee141c2fd512f827644b6023816ca2570bec170512988fe009a893c09f019d4496221856308a943de43590f7067d448e04e80c6a2431aac365511f8b8616a288ec68b0d95446e34686cca23338dc36651178d1a1b2a376c04f0dd9248e49e8922a22b1b8c388511383c60784013482d929e20b2888c61d0fa9443e44188132181202e405800ca21b098415f510b83c2102a884c8890679203e407800ca20f1a5c3885105a1ce0d12239c4470a0a11ca881c4430d0a158c22b5101908624f441745038b8615d227ac50309ea17ea448c83f10a32534448481f903e214287fc5f50a1d1f6e36b86a10dfa1954494894d12291f4e3e985e70fb524ee22384728e9f110c22b874f118e24d449d50fd8dfa0cfc87dd0f712552036397822511822034448835e92631b74111893090ff21fc4a688c0a1f320b487bc94f111524c604f84e91261431611390c492631bfc494880d10fe0b2240ec81d126143d64a68872a1e7027c27490c3059543c611380510d3a0952877c6a70d9521de49486fe9027204c43b491d8caa207448e45278892019429386af090d43b636e82c6a1d71b9437385faa1d30cfc873c873129a2222136c673004e09b433980270efe43960ca83c4a1c7027c17382c4a1c321d486fc94f1101225609a835c902f205c44a50dda1b220aa86dc44700a21a742374845888e014434e847084b7088412d481b82b6206c42250d9929a21fa86bc6e90e250026112800906bd144e2cd83c48a1b144c2f2850ca1ab033c869c92f1063241441850d1905e231649e88c4a19f1ccc1b950cd844e014434e8252a19724b4436c93d10d9432634180390475431e37980b905c1431634d873306e6004c12b49199026246432a50c38dfe21fc4a689288e33184c2e086408e2b1c5432c8718a183088c02d825ca17f257c42f50bd8d1e1b2285dc6950fa142e6399839b0ec9131602b84c4a16f0afc15c86910d9142d605c85faa1671dbc3c790b18856250c4a288b88da71b4c60650af928e42b649c88d0a157189c2e385530c81007600e800f0d3211c2369c6c117a11b4636986570da142a631385590b8216a2749c27d04e23a4a841c629210538de25884a50b5138d671b8e350b51429e3da87b30ce5429683882072147077401344c58d46097a25fc4c50b2e12fa376c4470ade1a6423946eb8dda1bac2fd50a18b96071a84fc5cb03914276484909b92aa23b284cc60b0ace425e0f4909591de251442b50938c0a07a4318909190aa423e4aa8908a11b1324276508b87e205a40e345898b1e16243f050898c5211ec26785410a55421e3d59085859e1032841c47b0a5d151e23d86270a8e14aa840c7b10fe141fe313854d0c2a18fa83ec7ab0fb141ee315877d0f621fd4194840ca0f33a5c74f82811d4541de42f895f108d41d631281d90f4207e4472c7e110ca24444b3453f83a60ffa0e5c6f30bf507060e5859b0381102624884530a7e230c4a788e4880f10242fc8406a0e71a8436f871ea0e306340ed8206a0df1a34364506d879e109a835c7010e0e19ca834c7030e1219ca833c1df0401419630f85ad0bfe18ca057c0ab015e17ea831c21f046d) (q (ReplayFast.packedGroup 6 0x10b28acc575258632441e593150c4e45646545315985a4c4e9428ae2a6230534305930f8e96461a984c60b029e461a1e5c57526121fdc1e58ca8a4c71894931485f8c4a10ac45a88b912be251442f894303ee4c362c7878ea61745d445b43cb8aea4b0c64886170b9230b410b93030da20f2c2dd8c948797105c0e783cb07b2325464086c107ca3d92984c57525c717243138617042e190a649c3d9085523b63608c9487970f2c3b7906d234622dc45c85d112aa251442a88ed128607ac971878f0f160504360873723e6324a983c60b25694c1623b849ea607085c85552e38c164b8a8bfc60b22fd4c0611383a8a5ff01340b752fb82ae07aa977c3a925de0eaa95dc15722fd15d62ba8ca4a50b105c3b783d90c4a05f42df92bb250920660068905103148ae30281cf242f189490b49f586c606a40f081e3250d27ce3ad922a8aeb4b0c648862503e61eac61685b707b248cc487890b122225144a4884b0aea201c315877d0fea27cc10e92fb06c649bc203822b0dde1c9c193831d078e05e44fa8ae3034e0a0c14a8f4093eb30b41ec87910e6e47f43ec89f51ee61a2c33952fb985a0f6464092fb15c54a2e0be81a293e71eac3be862b0fea1894919890912aa23b442a85b70c0a073c96789f513e632049718c9f25fe1c8c393928aa5ff32040f592e30282327c920c5590c36490297ec417084d4bee0be814d03454bd60f184d30bf537ee20b8f5e8aeb324496181f3185a37ec10e92f30c4a48cc4878911129224244aa885507b216dc30281cf25fa4bec97a85590ae94bf62f4861b03524bd26fdd2c31bf645647be8417195115d62e285750e6e1e2c3b78ca8a5eb1894919890912aa23b42db860525ea105c9688c80a5f7062c3d583e506c61f5439b878b25f31dac1e052f7817a04a297acc8525c6328a2bac61b03d605042ba52f38c564562978c557028215a2977c04d04a54bb60c5909ea5d7062c2d452e98126172c973c18b03854b9605e81e8a5c7155c0ab874b0ad14b862e58093025e04b405480df0096011c25e92df8b4a070a965c943128a4b2a479c91111e5236e4af88daa5bb08448d441a98f56470a0cfc1a90b02067a8afc627041a457a96dc5dd0ba207aa96cc38103d54b5e0d192d5a41a22e2969c5570b62055c3a5860b0ad147c62ac91f0a2b715648ad52d18c3e48cc8da906c88b7116c28652cf86c64aca921c61f24854b3622f8570a59722e421645038ab2186c3ad8502a59318b4963c0f7040d48de2d99236a457156430d922aa58b0c941e250799f9a0a5c83c52c397c64b0607b929aa57f0a1c7d752bd921e244445d842ca577257c45a893f108e10ac3c78295034d490e9219232a5731e6c3b792a6a56f05f48b752b5829e07aa8b7c62522dd4ace1f29168a5631e2c93ed27d12a545b6209817d084e45b48cc52afa33a22da956c611029a4894955d1dd034541ee0ef907b25354aa63d092a78832239631188e4a50716fc94152a58b7e18442ab814f0e8615a4951d2550f15468e31191a2a5431e5494c52698aae053c934529fa53a0eac3aa875d0ce54a760b58163004d4a6e316819303be081a94cc74524994a5e0e99224a52b16942d183c0a527186c3ec528f8c564a3a948c4cf0bf54a3e4049158a51b0584013528b8eae1d4433952898b6e41943a59172a50f062c1f283bd078216649298269038e059401352318c3e180c3ca9230a50b217c4ae81f70bba1f82941c1a322a21e2a940c1570c161d2c8bf527f8c4e1fec8ac527d92aa250293dc407077f0c641dec3bd0b4e0efa8c9c745232549e642d891112b149de3cd92758e8a1f02472c8e503ed48ee3be923aa4e71b447b95271831617140e2523b8c561fe491d526f8bce49b62f4840aa4d7155c934c7430ad1499e30885bf0e86472a932c76f082a468a931c1f722da10aa930c17d039e0f6c8f0c5bf0c16053c8f0525fa2d610a292ec14103d546f62f485e12379496e4048f78a4b3187c8bb9232a4af024c84f5255a1362502929c08700fa009a928c74b0f15493e3b7918aa49b187c2db860322f522a64aa88a8a49725043c552498e4649128cdc5570bfe41943a5919aa48f46c449f48f792be23dc2c852458eee1dec3395243a36a10aa920c5c50ae922f645f88bca47f2594470c93911c148f60a78743230d48ee3d287eea4731d6c30d87d4a46f053c0d152358e8a1e2a90ec5590eb64872919c5b70c0a18ca918c7e1236618ca916c7fd245948be3fb922d8c2e190a915c1690ae946ae85391aaa4530d8c1d551ab881610341b791aaa44f1ab43665225829a07aa911c351087146063488250a2c307ac8b09180a44307ac8b0895ca43f18b490f805d0409487e31691bf22ba076c013521d8c3615d290dc6052349486638d8332a3a322d445d895f1222217c48791d103ed44e62ac9138a42f46940be891303ee219e45f8866a42b18542a88640a42717e43ea52118c0a16e48d281a3241f242c906c9451095482e30b92098f561f528b7d16f03ed45ae8b5895ca0cf18b483352078c5a457a902c62b040217e43f751c1a382217a901c5b90c3e07648ed81f6a4031ebc3d68672a3ff011c0b6801f01bd47f62ae87ad0e6947ee07c852aa3f3104c1ff51f58ab247d28fbc4750b5147d630c8574a3e715642ba51f188b215c28f7c68b0e2147b605e81eca3d7) (ReplayFast.packedGroup 6 0x255631690a4929f155c84c494d8c3e424a4a2c1d92571250e0ec931e927b17fc8c749398c224892498c2ef126124de20c9074846f1a2411b49358c3e48ca499c22b225524ae110913a924f09ec7494895844a2252262c2830989246e11190e29223087c86448bf8b8a422a0fcc62503f1096611082588c6f187c31b4361844a0d821afc22506bd0d76112835c8593088c16442c584460b12165c22305950b1e11182c6859b088c16644538886114a22ac44308a9115e22184568ad7155c2b54235843e08d211dc21f0475146e310851a8ad3155c2b445658aae159231ac61f0c691f8631187e083eb18940fa41fb8c4a07ea3f1c6230fc51f7e31187de8a3f188428f45198c42146228ec6210a3908e610f82388467087c11948ad917e22b247ec91111f9216e488885a902324f44084843927a210a412c93d104923fe4a788fe901f253c40748c3929e230a420c94f108121ae4a7886a922f253c49548d79272235a40ac945102924564a28942913b251444e48f992aa23e246ac95511a9226e4aa889a91f7257c47d48a792be229a459c8b3126d24164598926919722cc46548e9920a23a241dc9051075209e4828826914b24d44524655929a1952405c94d1015240e4a68932906b253441a4655922a1952480c91b0ca923fe48b86548bbf24042ef48fd9206177a47dc8fd0bbd23e647f85de8b2323ec2c8481591f21642006c81500192046408800ca6eb1dbc953c7a103b24a9a9b9c6a304bf088412f41f78c4a07da9afc5b90c63187c31851f18b8618648f847e58c461f92966c61b25991fb631587eca42b189c90a532d8b964cb2917c62b245d48b6313922ca20700ec88148818446220285cc69b2171433e11690cea18b0e6c86250818c56420212bc22704ad0956113825488d7111c2354471888e11c239ac55d0e6904fe2af813e84a3089c1284253844e094a127c227049d191631386448c87189c32146418c4e190231fc6270c7d15e62ac85788ae715642b945778ab215da26bc44b09ad11b6223846c88df111c237452b8c5214aa323c6270c8d121e224848685c308ac170452d8c5214b2294c6290a5114be314852e8a6318a429847f58c561fd23f8c62b0fe10dce1168372840b18b410241ff8c5a07fa101c62d04051fbe31587ee8fe718ac3f951fd8b8e4d7a3bbc77723f9450e1159142a18f08ac863507f8b8e41fa838c62d20e14dc60c281c2840f18b4103536f88fa16a29b6c47b0a92130a901c17d24054dae3e6850ca6d3153c25e48cf8c061e543b788cea59b15643ab92cc8fdb1dec3f6530f82a24c3a2b8c6c10ae14d9e314847b0b514d961c383891f5d4d8e4548860a6c307140e4816124a54576316915c921f1d34487535f8c4e18542a68640a6bb062c850535b8c22486a9acc61123c54d5e3a6935691b3244446c490f8aae1844487535191e6256290dc1cf03d5469634886cca32f1e5430887c0a2f7187c8bd490f8f82055c8cb48d18c561ec43f7484f919a1262425c61f234a243c4858911128a2524425932e909b187c90d45718ab201bc2df83dd26a2163c2c581a7109a213c49c891111a2252424e8791089a1cdc2b840ed81da03c401352698b7e1844934532f8b7e0f7403786c1265d448625f84bd0d1a44829abc611257518ce30f8632919f16dc46753558f3649329a9d1df033d4ae60be92b8a6a315642df83dd0d824d3c3c7858d128e252449c891111a2213c24e819f089a05042b9534f8b7e0f7403786c1034e45443c7534386c60e9a90ec76f0f2a18443a288ce92a71dbc3ca86110b621d0c467c78b128225544a987c090ab25043c3457587ca05a493843cb90aa15d464883cb185a0f64646921d194a171c2e088cea66b18940be81f6a663182c0a791e2a43b30b41e58c91268615d442a8c8d07b218ac6528ae30c2e1fdc91793310c7d21562ba93430796215461648cf95c6327c99a8c9490ab181430f87a50c563234571921d0b6e48cc2cc8909121625544a28855119e478c0a78c9f0fea170c3948c95193601bc360934b8a724c1290ec6050c3e2b8c919890912aa215494b91e3190205040a7921d193d15d69a18c9107964d2c2e4857519494d36487891111760f642165181844e46029a5cc9107964d0c2ba862b194a085c9174575985a0f643158c8d0c3e48cc48789111176109c2098be3030e08242ba53318422154c5f1933119294d260a091f2a687324461683d926854d1e0a081c4a68732449a19265195145ae8b58424a68b1b043c75343879632323d4c7a90f4e19ca9a0c5450a114cfe2f485f90fb14cf64a288ce8acf155c0a791e3212a159a99dc06f07ae4cca99cd20f033d4cde48991e310bb22fc42e533580de4cce305814f033e47748f152c78c5a17a496353318b7a01bc0be81a720ee4662997d30d034d4cb60c382090126070a995c3d924cb188c3d09264a6531e3c49f895d92be188c4ae87e0912724f444953278c0a1e84992c1d3083246ee8dd85810afe2392991c77d0c561c6c3fa53218f4a455e3159156a63f16dc3d0841923754c760c38209263547ee316847b0a9247ea98dc62d0ae908063168200a6331e9498949f38b8a27ca989c62d22ad4b0e06c8026a2b3155c2b3457581ee08121e5c3cb258632442ba8c2d22b21fdc9898ca8a62f15c48f8845f0e254c560a692d7a5ae))) (q (ReplayFast.packedGroup 6 0x5022a70c44f22b1537e9a89164a9bb1e2c8b8d1710c61536e2df8915241a1e3c2c781a2a9b31be482a54d781420b12a6acf5906fe3cd2a69c2cf061953461a98316a99f16c43a18609281153362e38642a9971d2c3a28b20a5634ac493b54c9a1be222aa63c1d30c2207b2a62c5b72895486e302921aa93f1814a4f8934a5db025c1f592eca9870e6415c405980b2327aa60c14d211552fe40e86fea973074c0f651898f2a10649c891890fc152d61b1926e80b3324410d8058a5531dbc0be81cf2551016602c8ae2a13b250c56d4177a13a4b4a0b8c177002605c2a55d3e90ce52b7e0a7908a80b32d940a7860b19223294832890922ea426c9698c8100b252aca5c405999222d9456f94b5297e3294832890921364b4c64083e1029e182c2b4873722b21a14485920d22ea241c3b7855717c605f402c83dd211552fea5a8c91247632a2a5ec7430f1552ee305949f20c952e68f18c8ca96b52d45b254b78e861f02a5acae3194a329c832909d24d152ce1f39468a4f70f8493d54b183a6499aa57c14d07aa422a8d6c7592359137e1a6910c80b3187c648923b034223dc018848b00b201d441188c308a6137c90d92ff17ad137e30f94af24362f640e987a109bd52be90d8be489bf07a426f88faa95b1a2c3e954ab87c24a6c1b183bd064a101aa54c795121d529e32a88c0a20f1ba4883549d829e182ca4e54a5a6b2528e848884ca943053c305884d293f24248ba921aa93b45dc426549b87aa4a22a4cc44b0bf5502e3a2940aa92f1a6c3af549587da0afaa49c565089a142aa48c5ff0c61523e8e09064a087113c821548d8e521fcaa45c26121ca0ef41b68026a9130b64a43c269004d52162cd94838b3246baa40c1df03514bfe1b181a907560ea409c92fea8ff012412b547d8ede1e2aa3dc34d28f3098415d46c78d8a1b1c339547784c60ae2a3ac319087149ee1b1927b087151ce48088c908a551c61b1946f8f62102aa36d0d108a551ae39487f4a8d30d3421c5467a33a18243e0540783b2501aa32c2871ff92b7ea328adf0b723272a32c5b30b5a2b82392c8cb10e11c8639287210ce5518e34a846ea8c3073c0fb545f890e16a2a2ec1571e4949562b292550f0d516e3cd88faa87f0f24a1f5459902a258aa2bc74520b55156346906f28a7198c3b054518d3211aa456c3ff115a256aa27c4d30a21513690d944ba12218caa24c949288f479c31954458e621d82a21c9150f1551063d887f4a87f01ac0e4543d83160722a1dc47b0a514d7604b83eb26b950e648493ada2ea46749d654378bb213baa1ac44f1ec150ce26488faa863012c236542f8b4e0712a16c04b0d3211c2a15c47726fd4ed62ff85ad0a76113c9da53b7a76e15a2a14c4710d2a143aa13d3fd0fb121de32a8876a84b1b6c47d542384c601a2a10c0910381507e37b8510a83b02440e4541b86de1cd2a0cc69d1275505e2d381c8921b238448654158a6e4dfaa09c6e30e255046226873723d1503e3fb9318a81b45d40f4540b87aa1e2aa04d2a30ad1501e20c9334a80b012c237523f8a3248fc3ef5403a3a20b02a00d09b0ad14ffe2d38200a2cf064c8b353fd8bea14429fdc77d0fe94fe62c5878aa7ef235c42c53f5803605b2978c73725e14e6e2dc815127354fce1ea81a327e3163c3c553ef87c64e2a276c60f22ea23540f485db09d94fb6969874b25454fae83584d10a114fa63bc83670e694f9e2ee87e0a7cb0b6420645918b2242b424f53e387aa1d2c0a89282a2c717048b153df8b7e4f7a9f0c7950c221d0c8ca9268a7bf0f5490e53dd8f2a1dbc3ef53db83be081a9ecc01f02d94e960c793a4a7af1e849eac76f0fc14d2639b9348a7a711ec29553d18f4a201a9e7c44f27814f36269850aa4631dbc91853cb88ee146a9e4c6930e214f1e05480dea257065489553c581f614b29b5d1f108b24daa84bc611029e425c93453c382fa073c0fa53c18bfe1d0c83293bfa13a15929dec6050c66073c9ddc907217e07d29dcd1b30c654ede84d89090c654e6e2ff874b27354ed68ac909b121218c2427c607089e213c8ac53b3831a009a9d8c76f275f1e543f053ada5b61f029d5c0bd069e04929d4c06b03414e9e3ad8578a74b0d9409f53a38d3211ba9d0c0bd01c2049a9cfd2550ac91da626785288ec71da432d8762a49716cc3a186090ad2461c84d858f24954e7687b9062a73718c484e8568919b233424d53998af2436c1d752bb8c1e053c91b844f25754e5e40c8900a6431fdc99053958fee4bca9c9c68f08dd4c3690689150b7e4c3491b53918c2247128c2c5bf029e49a48c281a0a71f041c0448954a71b098419a538b84c20f12872c26521c94e260f1929ca70f02b406f483fa52a12f2405c80b107d4e1637782e0a707014434e8256a7031e943f7537f899214629bec399053e0f0a9bdc6b905814d7e302935ea6f309849bbc36307794d868f491f302d611ba98fc4eb0bb21f0a98bc04f08dd4c56267852aa57746148ac52b984c20ef2919c245048624ea90fc86f10620342908c14123e9474602080450ae5472e0ca80610b51463e0a08576a2c7184c31f513b809a15da895c18f004d43ce2e29360a1c7156498b50c9879a4c52852c68121e510262218408a133182c95d50938326487a845c61f242141d631291629d27182c8e5495f8c3e47423a7c6850e9d) (q (ReplayFast.packedGroup 6 0x388c33e823510d243d41918dcb0642310c7084dd180b6097a12ec2e31ba2038412e83211c320c246db4e19abe61b7470c4dd1abf257f41918dd0abfb0c241918db09b8b39b41848dc4abf739641848dc0abf30b8c37b86dd06420c8caf955f7881e396c17183750c5218ac35395f10e560c8419186d52be638947088dcb0d06016c11a88692beb43d412c55f39b9a028412e82c91c32220c341886d046957c635386290c561b8c39555ef87ca0722af6c6a504bd56fe05095caa8f31b7cae453738e0a19ca6e7c3e328f1103e2078e049887016c9b9440f881e0bfc6e04c4187c20f12207c40f1b812f2e0e7860503d12f260e3821c881f0c147188deb047a18a4adf840f17922f2c3b789372bce046406d81011882373c29b8c42979718a43158c610232036c08095ed18b92f26314862d1796046406d8101179257b629b8dce881f56fc11e862b0c4e31bc3b7862d0c4e2f3c3158c6f0bde17b449b840eabd716dc31b54918b5a5242207c40f1889579e2f785ed081f0d8c20755bf9bd604446f58e1f2b7e0c2caf355e9a1b24422af3c42101420b8cae486dd1cb156fe185823d0492091c313862d0bc2165408c80db043a579c1d0839f23e624ec72c8da51caa39747288dd700aa138cadf55e78b3a16842ca81c702d253c425e8e591b4a3954728849109c63152af2c25f2bc71b0caf0c90510f9577e05095c9ab920cf2aeec035046538367068e491c560a2470055db8b92190a71dc3831f7d38367068e3b051a37fa706c28505263832aecc03708a6434406455d785ca57560179062aba71a0cae790cb0dfd54fe350953eaba3027cae5553f8cfa54fcae7c03520c5573625790daab971b7c1a095c9a9920b22ae2c05b2b89571e1a090f90195571635195c38682439c12f55c18c92193c37f55bf805a124488195bd80ea56ee4658828ab73027c1645011829a0f448454a5f8b92085c90a4a5d94be29740134fb18b9208640e24fad841e46fa78bc351042a10da784cf091e2e3ec41be90109e27198c8374d67ab72354429c8d669e133c2478983831f593c261bb83791e1156e629b853b1aa956de371870eab6b119428455b389661a3c0228470ab6304e40588026aac716d4ab155af8b6a18da3edc6770fb556b62e2808702ce070aad5c605236e18caad4ced51f460bdc80255a7808a1a3c259846eab4b1ba434b83010e25568e17f804901bd3a5e180956c9d1b1a5434c87d29d173a34144827d052a3a2a746ce8d051e09dc74b5573ab464022746d5731d19568e7e082f11dd956867f58fbb05ca400aacfcfbb1dce0bc4801559d8912114aacdc61d0e0e1f5aaccc8ed1859565e02080989dcb3ee41758ee4aaf7565cabd8ed105da3b12abdc2ef2af5565e7748fbd05d63fb2acac6970fa5564e008801f02dd56461f69468ab1f008400b80deab1b1d641d4558b83ca17eaac4c69704a5561e53e8a510a76298aac2c3f91fe1560e1058200ab03150c31f557f843248b2abec69b04a152b6a5686caaaf70bdc7ce55798092093a85dc61b0eae42ec8f45577909255d68ba81e69f8f074c84c4ec99f523b2417a8fc6a2e345c43c74083811a020c013557385063e4aab8d4a3252d55be154824eaa5716e4a9551b98e6e227e1c791b9113d55b634b8250aad7011c0ba55698c1e03140f741f18c26170432141e783ce174c0f855678b6e18caab2c6010c61202e39b91f0888b01342bc41fb809a01442b941d78cbe0054338816d0ec247ca0eac02d266a07ec2eb81cf03ae075402a881502ba111440555638c0618c2a06d40d10c155862df81a2aabf1a4c3b0555ba3d2556c8f9555da3e647a409d955b809e05b2aacc5e70bd21032aabc2cf061d491e3ca878b248e1f7aaaac5f7040d456e2e1915aaaa7170c2615551808e012c2b9554f80fe03cc092554daa6e428aaa5c2630659428e0768191aa6e081410181912145552692287f2aa8f03bcaa2c0f3004d550e044807f004d539602494e4a49348043f8c7ef24921fc2aa0c5b90c6554fe361890510e14c6e107931aaa7b166c2d284c0aa77153c25f448382fa2b7a07ac48301ea14aaa9ccf591df60df479a5363a6c60ffaa9bc1db031a08029dbc5ff276d54d63928452aa6705f4a6055318d8601d4a97c827124954b6484884caa57053430292aba5564a5aa94c5370a3b132428e55278e6e4a0a9f6c5b127d954962d89280aa1b0544a865523859e101aa90c14d1df5547e0a78efaa76706449d955158c2a5452587c5b10b762c3a9ffc1571e0548163fd93ff0c8616642cd9204aa3b152c60a53ff8bd2179c9ff87eea5471d0c951551b8b8e154c32345918c4211dc2c85519839e4cd2a8bc9150f1d54562a88644a5474a8c2b255138cd21c4aa88c4d70bf5543e3a29354aa1b18248c35195a32a15a2a85c2e1065254263d787f4aa0f21b441755058df21f0a958c7452561540e3a288cea9ff1d143a18cd4a9fb53f4a8094ff1fbd540617282f11da153fe1758ed4a9fb3e8ca7bd4f71f3953ee17282f31fd953e61769004a9ef0b9c76254f5809a53ce34d8256a9db16dca7651db82fa476c99a54f1809e24eaa77c5d10c6553b62d885bf163953ae30385688d571aac35485a8a95b1a34a5654e984460b9411b54e7a0b6406c1bf8fc0a9ab53547bb54e58d2e0c2c12b54cf8ede533aa71c74b0c0e) (ReplayFast.packedGroup 6 0x38ac72082350b3e16846488bc71b9a0f141e38393081e0cdc6d28e0501fe0bac6e0440f8586385c7028e5904ee103a6e6ce410bde17b4161840d06420c7c6e68cf11cb618a43158e671caa34ea733c62d0832301a715c59f0b4209bc1a68e2a9cab145c6f581231ca939761cc840a9cb3387c1768e589caf016cae144c5844213126d2cda51c0a09d470b4d9d850e3672728c22b05c219ac0134e4785ca3812721ce591c620bcc7024e41884238fe6d98e649c7336cc3eb4805900a3992719c0492b1138ae9c583e3178d26de4db8e329c2b1a44703c04904a5380620b8413160537fe71482eb1b91372e6e588829b37189c3168d9a9bb31b7c1634dd39b82374c7024dd785120bc46164dd385e238c26dec1d92669369e313862d1b4d36ee3488dba9793189c2d0862d0b2a2f226ddc2b11b57010c1294da7812208726d1c0751b43209c4374d9f8d9a30fe3308712900b17b42f087d910092cde41a80e894bb0b9cae848058c56189c4024235869608d24e5c5ef0bda421212ec2d1004d08d612e83e104ba08d413789cb1c1a37f43568a1d086e44740888316943b287452e8dff0516368252ec291050a367a50ece2b1c020a1c6d149cb84ba091c1248c4104d2167c2d083c106ce0d944e58399073610e450e8e3104d610dc11a862b0c4e29746e987fe94bb09bc314862b0cd61b2c3958dab020e0cca50ec22705a60b4417f830104da111c2f085eb0a22375c6e08e5d1cb22974728425d84ba37aa4dbce41050a381a4cdc1b10439097612e83e51ce10976738823504ba0f6471f425d8b3a1684316859504ba26d44db899b038e057c61f826901e601a24cdc62d136e26d42f781af274a2cda12ec23504ba36ec6de8e31046a167c2d0899b045a0d9472083c5050a0a441348e071b4e272c1cd8399187e56cc51a8e691bb2158c733499b8b3e18ac31385a10b2a0f0c11482691c2a071c0af8c3f133628745249327147138562d0859f078609a411485ef0c56189c2f08595035e4e9461f8a1d149228e44a184470bfe15cc51a4dbd9c6238fc1498e569b770b3caf3425d8bde17b484286270c5a36ec12e8d9b87ca366a6ddcdbb1c2a36f271ac2d1290d38562cf85a11ba638541d083970eb21d4c1e3822904d619cc83482d3061d38562f6862b0c4e1784705c8070fa9374e2f6859f0b4217841e283c1045209ac1b390690fb20e6c3ac9153061d36f631586271006399261fc5ef0bd6189c2d0862d0b2a087459b81c702ca009c16880ef01a602ea59bc5ef0bd6044461f4ab98c5a2cdc6018ab9029e374a6ddc62b0c5a28745248419136d36d66da8dbd050a38e42728dba9b7b36f42728e469b6b36d42728e0a9c1316742cf85a10b2a382471a82851c85384e43490d9110137f66fe8e2b1bfe09cc7094dfda38637f41428e14a38709e41388e0092631a044984a5d8ac613a452e514d8dba0b221aec35d229a08ea724ce65086a37aa620c59f0b4231026d5ce49238636aa724c29505223922a78c6d70dfd4c9628b9072a3870a4c14a8da29ce3189c316821c9cd717bc2f691c29c2324448a68894935f01540384235846a02f47088349135e0c3411e8249048e089c2f685ef210a10841718e311c9a387c1f0809f0bde17acae486d51ce203bc05d49af935e39324e5c5e10b2a0e641cd91f2935f0b4416985ed0bde38448428349046a02f473589af264a0c5a4d7ce11069239ac1f084390456167c31586270b4218b44e589af29e1272e4e58e11069239ac1f084390456167c31586270b4210644f694f0939738441a485ed0bde421473583e1087208ac2cf862b0c4e16844e594f187820f141b3826b20d21ffa992c22b1c22091c12483e11ce3167c2d0862d264a53c44d78e70a9e3167c31585a1083227b473853258b3e16844e58e7187820d941b3826c9cd738441a4823d07da10dc7358325020e0ae2735c2351c220d241f6823d017a534413082bb2be20cd2708ce111cd60d1c72683e304b939ae2f785ed1c9a42145e34e25a26a1bf212ec25d1c6138466288e11046a0b8c1ba86270c5a0d1c7128e6b043a0244736c261057139ae313862d1c4f0fc410e4e259bbe378c87b95dc9c470c9c1e34e21aa0e031a708ce112bce0b3c7084e199062031a708c23d178e393261fc10724a60b4405d4bc78c5618b461f862b0c5a38445e3841918a53846315862d082610545ea4dd5867e22346e5c81304b5371e397889306bd3716308879b2649370e02b95ec9b7302841644db780ae097a6d9c62b0c4e201a207d5f11cad09762118e3e846b0dd4207825d046a37026d8c6df059108d611a82e3068136b635086c29b3708746f54235843e0b8c446888910da436411b8233046a000c01780390cea192c33e86870d06366c18182c91c42375471385050ade53c26cdcdad1cd91bf602d95ec84bb103c1ba825d1c620bec6cd886921ea0c6418d8db71b62016c12c425d9c62103c1ba86fd04b9366e10f82e3046e08cc11a802f007219f434386831b8a36b41848dc31b3636cc6e58dc68dfb0b8c37e8db910d208d434195fa987f30fc5e28ddb882e312a6d6cdad1bb639c47358dcb8ade56ca6dcc6df21ea436444082c91b9a001c18f95ed1c2d1bf61a482e31b720c2471286830dae08d4438881d0dfa18ac31387b9100a38a212ec40f05c60dd4afb8e5b04ba)))) (q (q (ReplayFast.packedGroup 6 0x2342b28c7b90ec6590c7c844dda33a426c30685b10e86159426e807aa77f14ec22793bf0c61593eac18926ac9b1a6c3b0564b880e0ec41975509ab6e542438756478bf61bacb2350b58c561ec485a840cac931be43df56478e52135ab22c3dd07aa30e2a71c3d529c5590e3a1874519ad4e662648b1a8f7b4e648f944dd89ba1ef29ccc5c32731128636084a0ac83089c1d344df87ce137ab1fc5bf034e1e3c03586b9057d58f616d82d904d958ee3ec90e38b86438ab1cc6012a81483e945920f2a8158de37b87370fb14e2e2cc859b271558d68e881c2a4fb49f43c44aed879e0f6c576563382fa4a9ab18c42722de22dc2ee919d24e9538ea71858f261d42ce20b92630b0242cab17d1cf0fe9588eb118f5ca343105c8d0962ba17e46c4b15562d882e45bc2ee91a2a86f1744a1b51a187b64682987c607261d498e3b784170856498c45a85dd12b958ae20b9629a7aa177499a516ba2d6521a83bc41302fa36f483b8872ac4f42fc8d881f90bba4f52b12c5bf07b61e3ab11d0210c7a40a29c0c7f72701588693e87bc998333043a2874319753306660874b1a81587e1a3826122560b44196561d87c608f415c503ba0763fb41fc9016ac370b8432c8256ac3311242ad85a8ac2f2e6c3608b52ac2b18ac2ac861b0f4a02bab09c0d301ae009a9b8c5c502c24dc2919d53d24660b029cfc5b1273d584688e868b187d583e19087f4ac0303cc1349600ac1b0c641e2560b86d258260c2813ea85f1664a175607831201a2b02c22d04520f0a72dc18b1cb60722b01cfff200e158c78752df8b2e4b7ab00c47f00d1396620b841517cd38360498e591c1957fe26184bd0d1e24ea928c5b124a101ee2ab860711f101e603c800100f557be0c595ee8f131e242bf8790a73f4e7c3c8545b83b2516aafec18b01220fac0e455fb8efa57e60c583eb271557de1f89420a3171dbc20b918aa7a715249e950bb8f4a1fbc3f88599217557ce37c8be2a547183422792a2a9c716fc0a894e2abe30814101859b0bd21902af3c1930409575e3068743089e47149a88564aba703ec394852ea15f47cc1fe8737089a1e448578498aba3152c32085970b3614ac2fb81fea9c3181ca70554f869e553aae4c2f72ba5571613e95c4a48f1dbc923550d8e9a5432a85c0b32a154f3e2da93ce909f16bc4274c418dd23102ae1c2e72b71568e34690eeab130a1caeb4e3b870e38eaa7cc2e529f153dea8094f6a78316b49e05183839e460aac1c6a72239560630a9580aaff061cac1556f815a568aa7ac0432add2c3e2df8b0ea90b0f84a424237843e08da8e0c18723810ff62e083fca9771724abf520584264812a4dc3a529e94b362e192cca90f1e8420a93d4a8ef1eac91c535786d61dda975c35b08060b0c189523d8c2248f27d8c3e903163ec27f4c5b11fd1485e0ab94ba9bfb1e5420b91ba91570ffc45588a910ca25846fe4bc786c609141218bc6a38708640f851c18416419a88fc559223d46be29c84770a31465685f86250f3646640ec858711f5446e3be91aea087062c04b88be894f018425384869fd34d5c2ee890e9dcb077c31687ab0c3a17ea749c1df03fd39c61048187039245749294da78a92369a735c7fd03e139a61a8812e9c57111c22486650cba170c7154e6786a210da72dc5990785395672a8a030e86285272cc6650cba1b2a72ac74b0e8a29da726c74d232939262e0861323d1391e22584490a9603ec2954e3d888e112c30a85510a1138c622384490cca19742e385531c5712ec25e8e27812a1b2a70fc4470cde19742e2857323d205a43b04e178552094a6cec0e100d60492493ce8b1b3a249c7cc82871d39383622384490b961302704cee51fd138161a484389bfb07646f1c4190fc237862c781f69bbf0d5c2204dcd8f561f5a6e0c62b0ab611246dac77d25d536be3d585fa9b4f111c22480930b9612f26d2c535208536767458ea31f4a09d47e64d9b85563852643d35f21224a5a620c2fd0e2524ce17982ed05ee3fdc7f28edd015a24ca5e4c3db2ac12f1e1de826504ce444c853840a943b08f41d449b78ede526a1fec6130ae50fee1fe85dd07f51f162d98e928f7f1efc2e887c4900b172491745e187c210da2cfc635238207e2207c5d10bba485a11ac59f046a17842078c2d04c23102207c40f1ba6390c40285eb9c62391c70f45e18b3e103c2f083e11bf917862f5840f0bc2167c50e8433136d17ae20785e10bd526de6ef8d9d1bc517ae7078daf050e38f22f0c59f07c2017c5e3826f0b3e103c11a862b0c5a38343568e6b086e04448a385e12b4e38242f584b71b6a321c64c8bdd083226da2f5d11b075e06bcacb45e18bd6178408f850e978f167c2078dd31c860f8450e8e0d01fe57c47359143066511ce025869508e5167e2078e310b3e381420782351c8232442cf8dd305ca390c70f88059cd6450a2d0c07f28ed167e313862d100a37ac71388051bd6167c6d38bc88b3f20141cc859f0b422ae613083c2900b366c11a88051572094a402c6970d36201255cc04d00862f246f5440f9c9a39042078ab90c56353255cc40f1c8217bc2f68ab9063210347338cf095732f1c2078e410b3e189c2d0862d0bc216541e283c707ca0e541cb91f3043a2ae25e3c40f1c8210647358cf0881f103c62083191bc210d4714440f9c9217bc2f682c3081a) (q (ReplayFast.packedGroup 6 0x2f02bc5d78b2e4f5c9c671579b89d21262b93d77b2f362ef4bcf8d64a15f42bc42b925c9acb07c4210880094ab073c2e083cf20da45bc45b88b90b1e45d448a878b2e4e07aa529c3cf14aa294cbcc8d64af3f1df4a2087292ef61c643be94412f3a1c6c0e785330c2617041e7860f1ac2360c2dd847726fe237446f9175282207ac3608141029a31c4bad8b2aaf3b184c855579b879e2ee453f8a812886365cbccc7490b025cd2bcbc4131ed95e4ebc59792af2b1084bc9c80319ce5e4620b8f7caf1718bca21c421251d37de3688f891ab21b0463247498c1e073c1e7876f082e510cb9a906d23461cf43a48181030622d445b88b90f3e46c48ba89150fca07ac0f6878f0d42054cbc54df59bee37d40c5877d038651042d491cb0d5e1ca4243578f87d65e3636896171f115e2e0609396a13316c43a59098af13477c5e45787889a12fabc1c14f15e55deebbd978319ad5e163b784170f2a468abc1d7830ec61d147bb57839b1a5deebbd97818e865dfe3b18f76aef75dec3a58ce2aefb0b3caac577b99c616c45de9099839e4262bbcc413084d5dde209906caeeb0f641e78c3aaee7104c65957719a1e335cb219754aedf1df4b57576d997e0f4c6285709ae125d9abb5c44f2ecd42c620b90b0aed3349cb318c50999333243608c392eaa311a664ccfd2eaa4abc66457678b62181c2b25749ae9217eabb2c7291afd42c63b792630b0242c29b7c77f26dd5d8e8e881c6aec31df4a20575f8d2a11aabaec18b07d6071aba1c0e12e85510e20b876f2c5a109c2c09443117144361f5910caeb70faca1055058c1a5412bacc60d23895d5e3ac87530ce55d561e781d908265d44ba9c58122dd5d4620981d9079e41b48b79451117149562d89254ae9f1dbc0ec84190f425b8c9ea896112c622a448a878706f60ffaba6c813105d5d2e1e79264a54f1dbca4392a712c61604a21573da1b65cf423750b1a1621e2a957c413238a4abc21357498f6242d420686f38de6135a2a3c1d9082647144a890bf232a131c2a381f8ae8f105c9d85451922a4fc27bfc5351efe51447c344f1ae4a13c2ba2c0e1017a01acba1c33902495bd62e09138ac875bd4b218ce2ae8309241875129889244a2b9fc48d10295cf634a830eaddb1d14b76573b87c64de2b9cc3e321c95cde2e095512d9d5cd63b7962cae6720b44115411922a4cf43c89411093145468a88872a7cf0f6c2df876f082e4f9ab98c26107c60ae2b97c8dd11c6467443392750bba07d2b96c3471921373e1a38dceae570d1cb0e57298a9603d2b93c1410e6e44e22a3c0e10a8d5c9622687371c915c8e2a587189c9b0544726572185ca3f02656ccad26ea330ab8fc80103e133d63ca879b19e95c7634586c8ae370f8c11e83550b4101ee264807a8d6b131402b86b4ae331f649f49068ac3b0984b0e5717867610b2b8ac7590ea6473ab89c8090fdd5c463ab91f283ab0f6c0be85bf0c4a1dbc20b87950fc258a44b18967127e211c432878b10e6068c3a181d4ac5342fc8d89628ae1f09841a7832cae1b152484155f580f2015cafa8820ae174dd46a4570991c223c22efc4c92e0e24fc3c5858b0b0a146447085deae0f132446d88fb0b064dfab82d70519de105c68c5705882610646a457038cbe5c063388760adff0124b3c54538cae514ab7ec3db22d95bee1e783d516115be67d7900f06fa3c52456c8ad23895bde32e866f0ec15bd6b21874b1b195bce32e86650d915bc635586c8addf0fa421b56ed8e86336ab75c65f0cce1b2ab74c5b128115b9e0c583c4a9ff53fc7c856e5878a0ef43bc8372a8330144a0c56e38ede1e8420c9328a95b1fb4a5656e1873e5b7e0268254a7cf1e2c49f90bf23624f9c99a56dd896e1b42b6dc04d29115b6632c865b0f6d5b5e09d8372adab1dfc3bc9068ada7197c3368712ada3436c72456cf8b8244e49d183fcad9b44ac2d456cb8f56102a23fc47f223d544e32d9512ad931ba417056c7844e08ac18656c585821b1cb29426d845a0db413656c3a3624f52b60c75b0f79594e16082b90d5a41ba321c7fb2ca6190ab5fc2c32d7b0d6c20154d1847a53429c9c4ad27255aee13483c6ad7304ec20556b78b6249aab5ac34d086d5ace1ee8ad8ad631a5c12a56af8e525102b56c30d2d571ba438756a98ede05f49a756a78df232a2b52c5990b360f02b51c17d2505098e13182bcad4319643348760ad0f5a1caaf569f82fa0f543b79282ad3b1fec8ab569b86161c52b4cc5b10b7e2c7ab4bc69b060a381ab3ad67515e20f4c568569584c25a4e1de83c5031e0dcab48c699009624eab47c77d0fe55a362ca85faad171cccb2656898d261a542bc56878cb619a43875685869210daa2dc62528b5355e2d885bb1aad5a0e3a29654ad0301ac096567f8a6e5592a44c69704ad136e26d88fa93d708ac4f59488acfb0b54206567b8dee0c4ab3cc69b04a959de1e48438aceb0f541ee8c36ace71cdc1ad83aaace31e943eb566f859e0ccab36cc37269e3312b35c76f2c653d8e0d384971ec559a6314847b223d599e167832eaccb0f9c95c56638d82181c227939eacc31dbc9a751738e8a45cab2fc5b70c021d2c9df565da11e47128b9c76f22e5596e12383168a271664289565988324f5a71ac3351c6a0cca6e7c23d1b9d595e29b8d36acab16dc319890b122a48349f956538b32) (ReplayFast.packedGroup 6 0x17041ba91392e6e1d741d08ebb2a123cd47ac8efb018a38447ba4d6d8c22073c312916f084e161c45a88b7117245d48ce8949122a07b49f887bb2e4915ae060841315fe1c642a98f5d0efa51041b186130b8215ac1d1816b28e2101c9b081e304560c9c32e8cd1a2560f1a2b5c6130b8244e42b996cf0eba1d5422381d5802a473a060cd6d03aa15ac0609794940316dc20b876f02fa58ac20785d3920e174c47240c1818235b40ea8cd10ad6108430a8a011ade2bd2500cd6d03aa10842b5971f19b2339c1ed817d2c56211c91b8b7683ab35b42b584212f425d1c4b391e71402200cbd281d50ec653fa0ead74712ce479cbd28a0503aa2bc44b091752f0a0f249388b7302824d6abd2c5b72ee12806bd08d6d0ad603042108a012f4a18546b757a58b925d1c4b091752f0a0f240c581c502824d6c5b757a38c125ada500cd6d0ad61084b8f8a010e86460c9f38a9e940328040ea8aeeaf4315ac6b68ce4af3f073cba1c1ed03ea10b405e9742aa771b043c44d7b88b2024ca9d4d6d8ad610846b68f4e9adf2004aed4d6d8ad61084b8f8d6f1ada297c6bd91a11b2242645e04d7b964242645564d6d9ade10842b5971f079e03046b68d7b0ede49444a0909b25a62e926b7c4210ad635bcbc9c8012a2935be210856b2e3e03041e79785174e3fa46b754938c12155c8e2895112b2516c47984c729255e4622c85c32252020425e578f9aa21b0462d4df587b6476a2b5c56b1bea338ab97c141293d37d62b58df52e5d5e36afd8c2ea68f073c0fb81eb02f24d1a98fcc3315da1714afe4df59bea510a2a1c5430c8137d66fa87b10e6e1df4a0d94410ad6030498f8cce83af008c0eb531f8e6e284c5079643239e37de2328e489beb15ac5ba81cf018215ac98f8ccf0b7612247b487631bea2bcc9338cd69beb073c2e495fb1bea37dc0a0917ea63f15ac98f91fd198d4c7e2b580c1199d1bd626882db0de9174e2e986328ad715ac98f578b8bea179c8f88459288a1a4c284577b8f264932bb8c6030c65543630194dd8b6e53727c3c8b9122a1e222efc74b0f1115ae2ef80c10ad6297c6bb456b8bbe0f3c0608d7723fa154438c8763161e36345958d6102a24a2c424881f2136252cb218f870ad6123c3c445df81821d14baa85df2a1a297c682576f82a2492aa86c5df0e8a5d540608d050e8a5d541e78aff02fa5434bb88f698aa21c622efc0c10bbe5dbc3b1977b0e8a0f3cbc58f68ad771df4b5d578b974647f4bc7577b879e5dbc2ef8aab176205f4a8656318e8a0f3c21388b9122a4fc4b1885d322dd4fc62c093f0aedf1c642a885df01822e8a2efc3cf01823fa423c85df0ec65dbc58f415382a645babb7c745079e3da41f58df723fa35aaba9c62b0efa062ca2085210b515d1639493fa8bbf0f3c3a281cf08f2184438c8551162e1c642a58613215615442e085590c561df40c594410b5256b435796cf090e050403381eb078e215c1ad889d071d030606085df2e5f5e5c659572787b64a2ab92c60d11f613843e155178b1e545a98fc42124b544de2109712999315cc89b91f28bbf108492d80c12ef61c642a985df177a1d14baa8b868bbf0304bbd83cf039e183c2ef8d1b08265d4c52a45df879e3d7430780c10e8a11e4baa8f7728a641bc7b98cc907d62bfa2bec4e103d903062ef84212ef65c7c2be80c10c1a4c7c5b985b70c66241c8d8974716f14c7e2ef84212ef65c7c401857d0182073c306931f1bfa339298fd79119c1177e2ef857d16e9252646a919d12925c943df45df8afa0304bbd85df288542be0be81f48bbf073c30686250e32170429985df0e6e44e47248141089a07ac429885910ba235c4ad89490f761df4a20871b2e0e5dbc66949498c1a4c7a2efc5c10bbe0f641ed8948942349e40f64949a15e2bca2efc7190aa6152c29981cf0c1a18943be94410e365c9c0be85bf0bbe1e2449f89411292252c85f9175229e22f4506c1f503da21ccba2842c8bbf18345088cc7141a334c36086bf0d7611dc2ef937f0f321e5c46e88e3123245d445e888d03da10b40628340ae4f1c642a985c10c1a1364a288789128245d40f581412d9e2bcc0c595aca8a3331c57986c1215f57f461c4d6584c20fd22bec57d2ef610846b28f4f90063de2476c5bb0c261704a0890ae8afb03041e7977b0efa5104a21857d039e11e4bce87290e8a0f3c7a789410f1222dc21688dd0e3214cc3be94410e364fe40c590a908ea4dfc3be94410a4e0ce439395fb090e019c1968c5f059e0cec47653f9963650ac5894f4f8b82183426c917503d605041fe913921b61a643b087332a71294e16783108afb1df4a20871b079e1c64299857d085a5e7419c86130b821ca43938a53175213243a2860d15562e6c0be857108ee2d4c28c88dd2e5e467407096492e1e0b3c5b24a538efa1d140c595fb215256b4bc686d1090e59e40308067124e2d4a2bec71b0e8a0f3c45a88b911b624543948ba926fe15f49fc4479839e05f42df92ac82a722e40a2c58128a1030621097270c5e5e4cb9386010b6e18cc485933d121245d431783f72ef610841e7978b039e4b44a4f81ed082e05040a98145029a0314060928f10062a5c54a8b2f19563dac16785c503160fac7a781c318ea0b1403580931106294c408853b0d8211e424f578bae4e18042db8633079e244c45e978b25fa))) (q (ReplayFast.packedGroup 6 0x73c5d94ae593d62a543ee846101821084931817d28522caa4f5ca95082e1dbc23080c106724de457283c907b20f6c56a85c90aea45e46338b55028205940af860b039e07ac42991b12c4e521c3f280e118921c6c9bb89eb06652b965728421152a1f74060942987ca4f4e4008f6a95cb2a549329379152a11840608ae502fa16fc9f392852c561cdc423928b02822d5491b96f518cd2b9656a8b0106760d8ca918ae4a6f32a543ee84211e9d480e07781249b7b50a42854cab8b9257f25d9cc6716aa182c0f5930b08512a56bcb8a94811b02340b281c0952b2a541ed83d908c203045d98d1f2e7631d25d9c461018236f4580973b15a92a560608421152a0f947b58801018211849678d1a952b32ac5d98a9501820d8cb9d952324052a5e3078a96a40711847a48b2b18e205f421688b9122a483491b932f1b1a5e746b04f4998e23be619d8ca69957118468d4bb388c22ef254ac461152a365c5d983d907b631b4afd8b269767118454a8d972886345c20981d9018210848b68427164e22d44539202952f03140f64a9588c203042108bb30aea0f946558803152e2a546c88f6b0bfe41941ec8907121231d485f91751df20764209919903f206040c182611e92096443d8bc123c607b40aa809d10313be61f293791a3d32ae06084211956073c49a8907114e3be42099203a8564acc3c9835b07fd3be665589351216245406092cf08c257ec62483d92e5e15d468883e522f23be40e085cb19fe1b047b287892b66158c7b04cab88c232ac1ec95fb16a936f696795fb189132ae06083e508c25de49678b88976716dc23080c108422ecc49a8913117a36f44018b2f07b641dc7b58d1f07c60d8c63a95232e2e32aa6decdbd226f11841ed8b2a9b7b16dc23084211b7a41dc9478b00a0ef104cad54dbd926a242c9068915120e42fc4848605039e16dc210817d15be422c8cc81f502820384947817d10e61df423080c10842189468891370bce1e4c2fa8dbd07c654226decc4900de33fc8ad85c327a6341c8f98d0b0e6e13243c5858511f12ece2308bb328862f025d9d07708c2480c2098aad1766523c6de520388c22e2283bc46120ee05045568b8907b6104c901507788c25c9423080c120ee0f8c5c4977988263d7a83bc4611712104c5568b551b7a41dc85f806f120e2e74b1c915b17495d662fc942aae4b0f6c556571382b64404065570983b222aab5bc6092d031d0c8e2415382a6109aaebc9150e6e4fc244ac895103704d440d550990123daaa49c65d004d50ae3be9712a73f07d40d380e12d014e663ae84650af14d6e3aa8734a68f133c2a2850e88c31084230925aa55f2e1cb7e8aaaa3170f6c57f4791920e24248ce972488c3462c3ee84610b92108440081f12bb617f43c892af07925e12957d74712ce21944b09175082e4d1c5d8518ba55e462c23080c126b61d0c30485c922f20504b5b88ef12ae47145c3535ba55e462c23080c10aea0f945c18bb5082657ec5a783d91ebd4abe8c581cf08c2172406092af0b621d0c9cc52af88c21724060857522f205049ad9175116e1724afe8d0f18ca0f64bbc518ba3164abc5df518ba3161d0c2d884610b9203040e79399a2fe05048bcc3e522f14d8e8568858a317462c6c792af88c24b3c060518b88c215d40604b0fac2e3dca40dc81b112d1e463a1918a88c3118420b87dd084220047be446188c21084bc98791255e3dfc9578aaa8f234abc8fe8f69161e03043c88aaaa2a35cec5a4479182fa47f490a859b17621d0c3c883e322351e465cd83db2c2e2d4c3c8806f22a14abe7b481cf255e4d8c1ed916d24ce343a9b1c6151ed247f458792af0aa2184457f8b1f0f361d0ca4987c1017a256442d94c6a55f030490a859b0b3247561b19441239a0f1a2b5c363288247341de4547aef22bfa230c461084220040f88b2d02fa2efc1ed923d1b1d11862308547174511862b5854708c23dfe1ed8f63a2da2e1a230c56b0a8e1df4a20871b018247540be83db0c1a2ec43a18f7f0b7e42ac5cd844f2cc611849cf976716a62ea447a83e30a96207c7b14461889e5c24708405388c24744aa881fb00a5475606083db0e32184c2e08553173615c45a988e387c63d722b5caab0a8f073c2b5854711c6499c6b54af9a3aa07da471cb170a8f238c1ed83d9079215ac30880c1163e5a64569874326f22bfcbac95d712a22c4c8ca85472731238e2b58af9039e499c8b680c111c6343c5388a750efa1ec41b194410e521c6c6be8e111ab2154c85585e908220b641948327063a0f1c096808b2255384629a942a91c705f430888dd11be238c8ba920d10ce22f4439806b2f3d22460ad889106bd2be62b5861101822c7c3a1877d255e2bfca20872916362be470890ab1eff17a4a384e11963e2c4c2278f7e95f31d0c2a98f5d16260f8cb318ad28ad703042b58e1107920f641ed8acd0efa073c1309377078a0ef457c817906b6104c3cd9363233138462b58b170b8216fc70881410e3245b406091390eba1d54a845795a39e4feaa84c6130b8215cc22385532d9e1df400a91cf28823412a7fc2611adf1df41e24d6d86c651c4203822b222515ae7b6856b07b60f641e480c108262bfc1b183bd04c22b4a2b5c7190aa614cc0608d6d082615ac2df8e110efa05047ae85c122720e5c6b74e11a51647749ad4d6f8c26) (q (ReplayFast.packedGroup 6 0x47ae04a834f0c0a47aabb4d4ff15a55d0e4b8896f158e4fec04a834f2e6f098439183bd057e5c6e1b386c6ae0316dc49a90650c662a9c300875b23e22a922a3c913117a151a576c7a515da4feab00d1b1217e4664581841727aa17740fb529388f6574a040c08116230654b004b0583aa2c14588929329555ab65bc815117694a4e0f785b70f564a4cb1c893520ca18dc5d896518a6638ac9668ba3134a4e7c8f8529387b616dc0be89071212242c48990bf22ea483445e81a700d64a4c0f785b707b6242c48a920d25160504b288bb102a22dd2b28c7ab259a186c2e191f30ae61cdc3a884470f161dac3fa91cf2c3b08b41158406962307545828b112957201c7bc53cf926a41945da4b11962207ba949c1cf0c0a5d0a588cb112c7224d48328ba325262ec2588c5b707b605f4485920d034e01ac9458141120e42fc3d583630efa06a49fd973b2a46101c0e681e323aa0c74194859b0b4a2c44092854f01be55bc02584792b461302582c3db22da2c141ed817d279d519e8e7875123e54f3e65994c1170d4e7e3a89794960b0f6c8b68a0107b605f42db81ef273e242c906928b0282140c5828b8b15be344a9cfd639126a41945bf8b8325271d6c8f84b0587b605f458281eea4d71d6c94952558c365b026bdc33923d52c163d28a2d170e28a456f93fb1a1e2bb639187270eb64b34a5541d59aba2c4c0ea8aed02fa2e6ca608cc683ab2c14589817d07b6075456f8b9a83ab07bc6bd8a0107b605f492a81cf126a422c483890b028242fc90681f5034e038403581d5100e51dc6ad41d59ab21eac3ad861b0af241f48f986950b321fd40ea84f90a0a049a0eac44726ae075423752558f562e5c4cf899d173e1d6c30d907d26ae495483587070ef658ba92ac61b0eb62e54b1c890b241a4a2c0a0857921b611e26bdc3db22da33f2588c17d273d2c162db85bf162111e61b183ac83df03046a581ef08f2297c0608d4503de11e452f8809160a073c6bd85b10e8618242b080c120ca4f047c88909089a1d8c8ba909b233a47b493581412bee1efc37b850d0a9e5e5a6fcc79b28cd228645083de9af7030423c8d3f03de35ec52f88090b8a0304afe97969af7153c8ad816702d247c46bd8df90d1a5c026fcc5c50c3215648ad845901265e2c0b084bd0b3a44a405788f189a64de226ed3890af112768ba921a83df030469784dd08f2172430680c1031657f40f784890b7637e43a1844f18a25da42b286c1079223c40e490ad00d612720f7c4dd08f207bc0608df924aa2004a8d8d26a4ab16c43a185c90316183469390ab0aa6024c92b85e70bd257bc0e183c9028249ac84d88ef1282255c3c486b9097e013c0ba813b17224e4467891398efa51041e38327082137e60f780c11a7d25261e9921c893b16ec92a858b09391e46856930488f311e4b5641ef818234bc26e87190aa603040f785bb1a4d07be060847909ba5c7c58587911722073c38c85530a6617042ba818b2bfa1df485495ad08ea5b3c0a08d270c1a184c2e08cbf18a25db436094bd282225044a38857129242b4bcd81ee8f23170439b874522722c2c0b48cbe89bb03046a280c11a5e11e4b0e96ad101216dc06086251722073cbb88df90f22137404985cb2bde594226ec5b72ee2242430193cf25e634fc3a193bf09ba1e5469456ad81822c2a9e7cced279e33a2b29c6950d2647a2b0ec8091bf22c140608d451a5e16dcbb8879119e2587465f92990f2a4bcc6a6561d818211e42ba8b0aa7ef49c49c4c14124354d8e023816ea4b70d5404a961c89db0d2c64844798182352c0608b05039e496c23c92150b8213b223ccb05039e030423c84eda4ce34fa23cc0c1148228f46978b05039e496c38c85c10c265c7c299855327ee349c648857118a24d8c678847907920f5465f836328e25c6c11e9389074d11e61aa85530a6634bc2df8479197e08f4276875d2ca65ab418b56538aa6184c08a97370746594a276c6130b8244e472493610282113434a928b062e212405e84eca6c7170430987190aa6349c2b88c510a9634dc23b81cf1a5e14cc9fb8c91148228f42df817d2f560f241ea8cbf26c64e444a890bf03ea0384b0f53638b821cdc3c291391c920504226935926c61262bd5c1cf1a5e1c6429993f71922170430985531a4e15c462883550a9634dc23b86110b7e11e44768cbf0d7208f4bd481412d9e5cdc8e88125057a0c9418657a9a6b25e9e8ee928aaf431a54388525ba4b603046a25437898e23ea9fbc0c50df249e454b93f7286d49e63089278af3f5cec65d52798df22a5c93c87c2a62b151498a5797aef2349a92dc62f24b5587e1a594ff2c3a0224b0f579395be34fa3c8c90922ea073c312879b0f22531a582c0c11721120e58284831a455e1609280c52e595de63688f8b2e4b1b04628560ba946531aad9c6c118d554ee3308710aa13356429c8d7ca9df258c48a8786a97b0f4ca9d548f85b20ccaa21d547024950a6233850aa7a71d0c9aa4e4d8c1239329bcc54f08b2142a985c75527d1483e301920ea5470f8ca7f52638b6252f292fc5bb25451186214930b03d9030623080c119564de289bc02f04712ece20b8a95a4be521a060d13708c203041f18a950fba10849e94ae5a9de4f524f5c1e12c15118654a841708c203044f58ae507b20f6c56a857526f217248bc8b550282) (ReplayFast.packedGroup 6 0x202c0f789ff133a267c6ad8ba713f9267e0f7880b03aa019c043807d01220f947ae83d913a6275c88981a8933b267c4ce8b97173e2d248899065082e46d464949ff93e64a244fe83cf07b24c7a4fec935122622f452c92d1248627fc4fe8c330676444c8438c7894b3105c52d8a5918b2444c843842d06760f2a944c5b7133e26745cf8b492226105c6498ae5916a22ec8d891e715c9324e649833b210e2d6a5c0c1d500ce01f4043880b03de4b3c2928b80a4070f3c5d3c3d9186514960c5877d14aa510431587ab0ab2186c2e28dc10b52444c35784870a4a17ea033c06703aa062c5d392a72512356c90183c907b207249c58c32a4074a246ad92032bfa0fac9c54d5ba5a2426420b8d5aa4074a2449a8913117a242c48a85b7199630cc3b7841724054a265cb8b6d173e0f3c3b79288a54f07540c580670b8a57f40e181c902820f24a4f85b7173e2d243b78417254e18cc2e891a2a54f1dbc4858913122a22f4901c78f08560a547424ba783aa062c40595ef07ca520a033c80b03aa07bc967806717032e6c5bfccc7213235625b8c2311e7125361b6817480cf062c3be8a550b6e17149b895ad129a37040e483c900cd29561168229078d019e3be94410ab218ac2d4852700ce049c092853306724af431b40678efa51042ac862b0b521abc30d87ab2c2a009c03383c706de41ac3ec8757239d25363be94410ab2062c31585c50b52149c0e181412bfa3704ad6861b0f562954093812d017a585406f830905f61f642068407039a25343a88757045a1c846b3494d8da216dc4a696171f0529562e285592ea61552478c125025e0384299851a9017075452a880b11e2104c0ec85cb0126062c0e18d5302822edc21388b5116e42fc8ba81f923c6079c070860f017a049c2a78d7091e3172c0498b85031657bc47881c31aa632c4b828d19028241b43b791a3144722dc8ba92da91e318ac0e78a230b96024c0f7818b0efa57bc0e18d531962050484c8d0d0c364dc4ad6911f225258545b888b722ea07ac30788f11a052dc621683392405202e0ea8a5516fe2e042db85cb0126062caf79257079241dc9b385ff0c02202cbaa92650e6e2ed48f88ba690172de45b88b6f10164a9a9b3c41303b2250c4af977716f12e062e580930316070c0a0949f170d2dfe5bf841303b216dc0ea85cb0126062c97695ef24ae0f2483b8b752eaa5ddc8b78737116a22e445d895f0b1e229c48a91e70ba21e3c31b83ff0d7214cc1ad84bf21e253525bfc1ef03aa16dc2e580930316070c0a09467293e2dfc8cd8b8296ff265c2e58dc10efa062c3d2862b0126156430d93712b5a447c23f936708ea009cb0a8b8111e22dfa5c0cb810c0218cc48388db26465052a33c0930b96062c0e181412bde527c5b44e5b86464fea6a9c3c90316495a67cc0912bee0984a618e5a962b257c2134a559eda104c67e45478ba229520eac54703aa07bc30b90ab12fa2c54553c4171ed9151e0ea81ef0c2e42ac2a3932123420f6c2df8ccb173e053484c81cf2516356c424871922ea15440f5860f1aa5151e1ed817d03aa07bc30b90ab0a8e2a9c4be8cf92703073c8b752858eb65bd28a8c3632a4533e65cf928522a12a9e0f786172156105c6b1897da45e16649c0454787b616fc0be81d503de185c855854712fa2a9c0e7916d23b634040a0814f27ce33e4582c7372de92a9e5be9375173d25f60f7932103a9151e20984172642340223cc60f03d5075623c81d503de151c3d58b0528ce25fc4be8af12df62aa484c8b1d259a2a9c20b8b290efa4fec8e7953d8ea2506aa33cb0508f207542df83db28ce46840be8ce1177605340e790c925160ce44238849217e45d40fa81eb03ce038430780bd1aea153c09554678a8e07bc58287ab03aa4fec393946704de02541308b111e8a3a0c02b825910f6209c03a8029006200bc7b78f35088e089c34e91132355519e1ed8970960b11e42a381ef160a52aa7a3c27b1b852c16b9d8b050f560d8c9fd8407063a3d4a582cbb706c6548c1e5896b867631aa2a3c479164a0f6c8b68d1488f311e42a38b0503aa25ac7a391eb900e3df27a3c1ef082e2abc57b81cf0c0a24d484c83cf120e24244858b23293e42fc8ba89150c36170c0a081ed22b647cc58c8737018a4fc457381f5059e03847ae970f07e92a9e7af83f504de02541308e852bea3d1a4b5c1ef0f562a9c1e483cf07b225b44b58ac527f602541a782610e460afc1de836f0d8d2a9e4b8826f012a098474195f51e8925c61fa8f5c88f3151c58281d5295607bc3d583632e761df49fd840723aa0c74194819508f2261c6b64479811604940238049009611e4ad1953c92df0654b5d4547960a07542a381ef12de25c48f58935153e5d2c557497192e20f241e783d9153e2b1449a94ff120e05e485f919892e307bc3d2841303b216dc83b8a9f20da5d4445d895f0e96479c3008aa72ca218da4b7cae912e22a844b792d12132527c7008afb0efa05043d292cd0c36170ca3387f4a3d7241c48991b1117a521cbbb8af68a8f07bcb8089071212244c85f91b122ea22f42a396011c02163cba183c907b25da40ec948703f22abc56b80e123d55da68d88b03158e589c3f28095069e0984070871b024a04b415c83310a9e55baba1ce01084d151eb808907217e1e942a383c907b25d0c8cc81792ed1))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb4b8e906f0fa1131e0f79321098e07bc3d281d5039e019403385bb164a05f41ed916d1a2a4fec38d973b19ba43240a683392516211c4249765217e236c8ba847703ea07ac0f380e10b9e02f428c85330255131e0ea8935120e42fc0e7806500ce07bc26383c9079e0f6c57985d711da07da2ebc4130a3f5cec57f44c78efa24d448988bd121245d448388db0c0a1e9431581cf0b76122483b85d72132527c21681ed029a1fd405e898315fe261c58f871b0e52553c2ac861b163611dc29c91af0a3e131c07085fb1af6022488945d7a0ee24d448988bd1216483448a890922ea241c85f8605039e175c5068af28baf1e943be87f50c4a0f8c2eb86b90ad62bfc0be8873069e098403582be8baf379c137878f1eca1dc43b686a70d925c7433a868f048a3d9c7b08f330886087c01e823910d2195436d86d911f1075603281d50bae32ac5db45d780ca07542eb83c9284205041e7862f00ce16ec0f78b7513e62ec483293b50bfe241c4848ba32362426c30e85690e6e57ec4038bbf082e4f543c987d48baf075403280670b76175cafe975b0b8a05048cd8bb08baf18bc03281d50122019c2dd81ef16ea27cc1f895f717623dac740814120ca17fc40389071212242c85f909b122a456424a878f0b1e46649678b8683ab1afc4be81d500ce2aac5df848d82fa16ec312876f082e58ac431893f108e175c2ee848d0f1d1aee242806883ab019403381ef0d7e25f435d9395155607545db49d1ac260c4a0eac17d16ea1df4a20871b134a269c3d2862b069e098439481d5175256bc9cd847718aa241c4858bb11746236c90685590c3646bc28f8873098e038403585fb2e1e04945a4840501b233424bec3cf07b62a7a476c17929fd238e17b8f568ad71df41f1856a9133257c21446bf80ca238c1ed8aaa8d773d8c5554525857e4df415c448d90e64f54246945888d7439c12c4147916621f2032c1ef00ce25f452689d118b2019423583cf07920fdc24486d11ee61afc35d87851872279c4f18c7313e60d8c632814718d6297c6a9978e828f182c20b81cf0c5e46ec8c888070f3e1e740a38f5b123a22641b0446b879e4b3c61c40658a4a019462c89d1149a25f403385bb091207bc4768c6b14be5e3c64989f306c60f94632846b286923b6292806709121b444e88a4d12fa07bc7b28f8b07ca201c30b8a5f0b921904299854b1866073c61e8c5d18c24264307847711da31a2649c9e713c630e4639874918b514960328a4d12fa37ec0f7406598b2019c4e88a4d12fa07bc0328c9318e501963158935122622f448491750c0a073c244818b0efa4b3c74285590b8a56b4292842d0b5201f40328d7a9d0b30e484c8c649bf720146354ddb8826376a62cca4d18b23db26adc14123c5354e2278f6f08d7436cac6846a992724d448988bd25f931e62b993a323e531662098c4698ab11dcad7890711b650525cfcb9f084d30ce20b8f7a976b43c418b4ba7a88e22ea5cfd16f2a2e22e25cbc76f172e1e3c2e89448972f1dbc9944b818826105c5c54b7f88263452587c61d01b61c349a34ae5809a093a562c74b2cc525f64be8a4d15a525f6033897d149a27440e78c7310c70f6c0be85bb0c4a1dbcb15841711ca24fc42393350baa1e3c439973f10c52a16572842692fb07bc4be8a8507b20f6c5694a8580ce12243688a852b663dca542c9d1149a2b4c527c935122622f4485920d121245d448390bf0c0a073c506c17d1419293603384890da21b047b949d5a7d2274e83587d893a3019c244880b8da22c3a3c1c3cf07b20f6c56241d58a722ea2033c1d500ce1724afe806703de185c0ea90ab0f06315c1ec861721562e6c5bf86170b92190429983e52c451e0e03381ef0c2e42ac0ea89f3240607540f7806714be201430b90ab0f06021cb6781b51bf6358a3c1c1d503de27cc0338a5f100a185c85585c91736065c6b1878313a2275462a979918651e0e20b86d11d0a3deca2882952f1e293c52690b10f061d2223fcd6324ca33f2033c1d51016019c4e9847f25da2a125a4c0ef015e0492542ca5b16922a145c08ce12132362a588c8b708592a160f792cd0c3627fc12a80931c1a2c444038f7d1e7e105c6708a8518de08c4889908707952d2604985cb14b64b9c0a08d5303de2eec5b9876f082e2d245d785b10e964944a04893f0ba25b0a5a4d2cd0c3627fc12a809316e62d4470689a11622444c8438b63100e08c47e149eb82be27aa23fc1d500ce274c4058b49259e07bc23f8b4f9b0e426466e40b5816a04925a4cbb713a7019c40581d513a62d242e5809303165cbc0e14b4994b6172c049818b038605045a48b4f1703105c8f54ae58b6e2b925a7c5b7279e2de45da89090bfe1d2ca004b4983164bb47068a5b012607bc96695ad04aa2c444038f7d1e7e105c4d48b7916ae444c118908716cd296e2e580932bdd29661a582cf0659274e0ea880b13a6019a4ffc5cb02ce014a4e9c5cb012607bc3d5818b25da57bc92b81c3028211fc3758175008e0134a4f85b713a62d1c8cd8b4e93a70f244e989fda0ca2ec24e9c9d313af0d2ca6949d3922622f4216833b16c91bae09c813b227111fe0c5877d14aa51042e58dc10c561eac2ac92cd0c36447c23f95ad08fa444c375913906de19ca033c0671ab9267e8ba899da4ba47ca033cb8103aa019c048807d010e) (q (ReplayFast.packedGroup 6 0x504263908a98ab13740be806503de31546498a2f80ca075467684dd82fa07540328a2f09ba2bac4b894a1197925c60be897089bb28bc26e848903de1e940ea85bf02fa073c032877d18b20f8c6748d3d0c16053c0f588570fea0d3c1308727241a4ea485b4a2f80ca3514517806503aa05f4a578cbe945f01940f78a2f09052d3e05e88f0945f1df43d287f50eb6187451e8a410e4e27524b8c3d52621137624181ef00ca075426e89710a9e1e940be8b4f145e05c4a8f8aeb9a7a52bc65d4a2f812a28bc518884d147228dc62e4a31829e182c0be81cf120e242485f917503ea4e840f44a2f946a28cc62e4971839e3494a4e8d2289bb0754241806503de13742a7915b23e238ac3ad897d1692131c4b8497d802a008c0b644dd82fa349442694af121232d48ba875b145e28c43d2861d27f61c9c39193e90ce6119426e448380ca2c2c0f784830c2e42ac032817d195a33e45758d3312fa34ac3b7937527c633acb9d8cb695d701940ea81ef0906185c8558cf91a4e05f45758d291a7e538cb9d8cbe9a5316fc6288d3f07ba4aea67cc0651a5e33e424185c1195a07bc30b90ab15d634a43ad8e4920fa1a549b04d2980ca1c642a58d3700ca07bc2e081d50c2e183c23b85bf02fa073c3128d4d197e1dbc1ea814d25164a0c42388490e6e23dc8ba955d25b23792575c06502fa32b45754cf9890607bc30b90ab19a301946934cada64207ba62ec09507c60d3cb9b93fa95db0194585448380ca2c2c0ea806502fa31745768cad090633e42df817d03aa01940f78605109a52bc668890921365e7c56f814f0ad20f24a70873725fe32da241c1d518ba2bb4656817d00ca120c67ccd2d1a9234f49ba94e319de5cec65e448383aa31745768cad02fa073c03281ef109a241c48490bf22ea07d40708cd10906025440397931d1206749d58bca99a305f4426890922ea019490d814f159132b62df817d039e01940f78cad147228dc6968d490c1e4dd46778c55197a0f540a6928b109233e48ba807f011207a488980c5210e3242656c17d039e019442694af120e242485f917503ea03846948cad196e5c3c1678cd09a5307bc62a806519db35349938cf098ab201ca3b4c33815e037a576cc5d0b7e05f40ea81cf00ca2bb46198c551a5a34f40a7844f29c2253c47588f5017a031485f881f192207d40d083551b39315603281ef0f4a213448491752436053c695853b27f61c6c3948c551a6930ce0328d4502fa2134483890922ea236ca5781ef0f4a019490d8c33196e1df49fd946b0e36384465c4c3398660f2430d81412d8130ce3ad861b02fa422c0a091f30b364a8a576cc5d03aa01945768c3319da34b469e94e30ad632f2676c17d03aa0194a57856b197d120e4268909213605f4a5785bf1a42348c2418cb5029e53ac1e4873725fd30ce57685bf02fa01940f78c331a5a349404a8ced197a0f540a68cf9251533b604a8a390b7e05f4281814102d633e4676928a99f3183c0e78847109242fc8ba81f503d203846944c3395da05f403281ef295e30cc67c8cbe9a5302f4bc24cf9909a24248ba8cf903dd30ce0be94af196a28c430d87a502fa1d6c83e8c33028205ac8458ced87921df48728d6c98674d5c5178a3123e65a242cc962e95db07bc3d2806518662bb46748d25197a025451b8a39069e0f8c9fd94ff04c21c8c919971b077933a6426890922ea18140e792b51a7d2bb60328c3303de2bb40328c3302fa073c0f7884d120e242485f917503ea0384674809519da0f241a782612e1e0494ab782b899f318140e7925d0a0533b696685c30c361e940be908b0282140c8f989f913f64e7a674c1cf1a4228c45178cb507c6587c668ca971921313e62796611a9132ae24488072ef1324eb858cee98c31cdca3e4c5d83aa01945a78c599a8a18144258c50986716fc0be83d5029a53049458d2d19de21243079175252d2bb651c8a371a4a2bb465e4b4f82fa07540328b4f18a2351469f83dd15bd2d3e0be81d500ca07bc6288d451a4e0f7484590110282140c65f4b498c3a153c04a91f108b21d4425f86c527d61b1a583d1f30af2170c86d4aeb9a9a4dd46784ac99a864dd46764a4f9a524dd46744a4d8bfe05443a5965494470d3c7364a0d8f4a4fec693872913c714e469b493b8d2a24ea4becd331a423134b548b0691571cdcb5146d99a9a59ac67846bf898e2b241e98aea898f0f541ee8c3088f30bb47a541d580ca2e42033ce8d2809019623c806500ce0754afe975b0b9217140a0949f169d12368d18a23084d11e60328067069e0fc467c406783aa0194033848903de131c35f848d08f1151e06d9404891b0f3c1ed86d907922cb45798617039e147c3b794870f424dd449b896112ca25a4455817901c222a447088bd06b6100421482c30672098419883c30e36166490a8641162e14cc2a593f888f31afc26381d500ca019c23c85bb12fa12345798b2d21321dbc8d18547163d12360e785bb091a476c0a68ce492fb11e41f18f5e88f316ec20b8413039e3474596973b19ca42640a68d8f25161704424921522ea11e46bc48eda1ea097a35fc6bf07b62c9435f83cf07b62bcc03281d5098e1afcb9d918b07b61fb69938b2c8db3105c700973b15ed1afe26381d50d7e1b6459281cf256d1b6620b8d948d7f24d448988bd084e105c5278b2c8baf) (ReplayFast.packedGroup 6 0x5974bb8476787361ccc3b34de383b246c485f87a11bc525764ae88b48fcb42fc8d887e30fca17746f04e8186265ac41864e2b85ea3b12700c04d04ad37eea4d96db0fb137be1798c2c9bdb0b3c1a583129bcb112c223851084db0dbc1364dbd8f2a1f0a6cec7291969116e2a7845a81770b6405d449fa1120c8c24f49e393c6349a6bdc5b9241d35b63be8a552f29354e1f594fe8ba715048d5440f881e05f42db876f2c52174a6a4c7a527f65c5439397189a7715249494d358d2e08f438944ebaece58dc27541ef8b6e07ba699c34f04c2551c15c83bd057e0cb41b786912c7934b62cd93ee9a57180c93b4d2987920f02692c189038d275626980ba8eb327543a986730eb22752691c55b293111c6866869d26ba11c2690c7431a2533e6a4b83a699df21b4ae74ceda0aa3fbc17490069573062c1f58ab899d7180c8b24ce986da5822668c321201532e61349376996f08b4b204cb581f61514296c4cf0a5932b638687d8995705f45e44c5d8f363156301977118a7423c3e14c4f879e4af2618c5ff0ac92bb61e79234949f0f54a814a2f8c524a42506c4670ae522ae8ad91f10282549a427c04d0571150613583348a4b230c49044dd8e722472250c249062d127e267854128750cbea85832e83df0f5494541b787aa4c3a09fc36d027d049e2418065024e128452f8d44824f06dc093848300ca57f42e28525172106de03284dd2e4a122436881270b7607bc250861d0906297c0c581b70a6607543028631195637bc6f6890b0efa127c292cd3f02ee32fa24fc5bb0b8a47dc24f41b78906019426e972509121b442508a5f03de32ac5068f8282bf0d3ca2141278906128452f80651a8a120c093809100d60f940c581ef13e613742dd84890942187452f806503aa1814319890b267a32ac3be960502be06dc29985450b76314469b86c1260906de0438dbd089617dc2698a2f24a606dc9d2415f8c0a18cc4849175039e47b2093c48307ca062c0f784dd09420194af788ab0382165cb02815f02ca2bb40938a4f0a4a137424184a114be019451c818b11565814aa381252c1a213c01384d3017617e46558ac9ac1e0f12527ca5f1472293a093ca5f14720f940e0816502be062c455960513e6122430e8ac9024e36f426995449593297c51c83e5038205940af818b11565814af7859715912bb60ea848307ca07040a084dd0b76296a564c0d5004e03cc4274ac58c0a512c5e54a4f81aa0414013884f84d2581a292c261069e149226ec4830942297c0328d450906334404985cb0316070c0a0925707921374250854f109e01942db8b91039e181431989071212242c85f9175122a2f2c05e812701c207d42c78a4e811b0fc40464a2fabde45e4043807d02be009c26980d51b79213e2508065109e153c693484f89061714afe84a119a2024c8f88459224112860328d2f145e2bb4241806503de128430b85c90c8257f4299854b109e0dd469f8c512eda2b12427cd3f197e314469b91790d8211dc0a0884e894312845644a2f80ca07bc517861718612bb60328d2f03de186c24185c5031656b4627848918f20504afe8065094227cc62a8d450e3214cc2a581d5039e2bb449f8941128e236c8ba90ad2ad2324462e8c5299270d2caab4c5d8b763144bb68d370d825b8c23b84c91c22146c678871b01c20d2cb374c53839e55a4648860f0b76314c69d86c108ee1324982806b06964b944784aed83de01942418aed0b8a57f462785bb18ba1dbc5c68c5098bb31540328d4c98b312042d44c5583de120c03284a1100a3512627c1ef00ca186c5178c31a156349a576c9f3197d1286576862f094105de0bb9064971b1b041e9878e95db0194241862f145e07bc2e295fd15da18bc0328caa95db186c2e2818b0ab218ac3be85a908ea5c9469785b70a761804318890b093f4cf42e29411287e127a575c5a52bfe013c25e4a2f945e2b260328d44945f01942418a2f0126349a517c065145e348403284830b9616dc9738141171a296e302944c949f32fc9288d3e945f28bc250c4a100ca32fc5c892171a7d28be24185c525ce050430085b700ca51345c844a180ca12846a248ab8b32505a250c1d50c0a13742dd863312164cf40f7848313e60194455806b012234bc29d85bb1a7e314422784a09157120c1f286050b7618cc48491752712070226ec4dd19a11b6688993e5004d137652d8482898f1e3c3c3838703d5120e576848303aa019426385510e32137469f8971197d1376263848309ba48542cd859906c61b641f183c08db301940f784c7090654543fb861d2156349c0be8d4d0ede4d3c62844dd80ca07bc26384832a2a1fdc36c44c783aa05f403284dd098e22ac0b88aeb029e201c78248ab89ba05f403288ab145e352462793752e7633ba517ca4f145d22ae0328d4503aa21344558a4f83de1eac0ea884d1212426c30284c709ba16fc241861d00ca201c3ea87371a7e28c60a785689157242c90684c709ba07542df817d090601945648a4f029e153c0d0806b1461131e26e81d503de120c0328c55098e22ac6a24b49817a079a455c5bf02fa073c3128605109a52bc4258907198630c485f88db23621dbc0fa80e1069e4e3438d87df0baa176447b91af08ea4c5465c44c782fa131c6928cbd1a9247c41ea814d0ede22aa263d4af196a27e44fd915b1692))) (q (ReplayFast.packedGroup 6 0x2a5c2ee9504acef18440a696829463182c518566187b64fc45e452d5885a4b540cf5577829a55dc0cf565d82d6014ab2cc3ed2d695946305814f03d1591e3fe8644ac83084c916563d8c3617ea6fec1cf1bf951860e7841703da214c85f91b128c2163c9d7546b843217241f7816928d60702b1bc2490ce54d369a68934a68b0f649a256358122071ab17c351087958ae22e85f70bd2153c8ad9379279a04e48da80d52f224a7222ec5f70bd2153c22e80d90a155836b3b928aa84f18743869426a323061c8c8530f8d364c3ab04c22d04520ef2890c67b2241500635286df2801581e87a90d92182193c495517187b21b043b79170ac03186422c8508abef03f43fa85f50bf214c42d28206a1771fdc85d55f58c121d0c92755efa9fa0c346485339a67218caaf5c74b07aa5ba2a8bd3772a2e101aae8d0c70dd2450417051b7a36e2132addc14d0e8a3d6aad9c1412de956c601a95af8dba027c06795aba1ba0b225f4cbe9089e2fb2ad4c0c117c5568e3a2874b183936d63158db4aa771df42d44f9b85de3e6a254c6572a7501862548061090d44de3439136866308a41158330ab1b1d0c3a28becaacb18ac3f49646aaaf105c0e787952346553e2c7916ea9f7172410b95fc9c6f38dc36854f9aa9e53eca7c8fdeaa9f3e8c7de82e91f3953be3a1939126a34d44bd154ada0523f041398fd8a6cb1dbca779658a01f416c3c2905286ff1e94a56435d86ba3c521bdc37f06f60e147d5437f9f5e0dfc80752fb9c760d769b2902685970aac8c041ad804e444cb3e407d80fa024c0d6945e8357182c97d400b837a06ac2d44005800a220c165800300160d72002c86d11260012aa2c68305ee573aa93c431077d150e30a8542aa3f10cc7a95517863210da8bbc14122ed54361f08438aa17064c105957f086e08149b8831f0b320f12a81c34925d553ae0a694a48a7f1e6c29f54e18ec6515aa69c1df210d48c62db9230974f2e9c2145499920e42fc0ec8413233205e46945191841a1724a4c9190a9870384af35499a6e20802456c79b11594ee62db93b9290d525e3b783db2345524e1768ff0a9070f6c93252ab829a0f34955547790322212a39d1d118f151ae30991d12d9d27461b289d0a8cf064c96451eb8a6e55948f58906a8b3110ca39510fa21e24aaa28d6890af247cc28285c3280936e636e8db8a89b138c2488452a897172432354498da21a341d983970e661b2c35585c30ec9511e2828c408a7b145c29e54439eda0fe47a5543f8dba0b2aa1ac6910d5a1b2a488c3891221432e865823aa7e712cc9f94e259c4a08e280cc3011b750e0679a8f5304e23d121bec37d1e0e3efc1c08faa86fb0df4788837f1e450df61c4837d203112d625a86d0a8371cbc1af40398d0e0e2401c82389b4300c46d08074a82f00441688252a81321f4443940184be001c16453f9882e41d29f9c68f0d9d4fbe2a985c70c7d4fae10b95da810b172c8948027010a12f2738c1411f6107fe0c381c91ce2042c0ed81fea7cb0864aed45e58a9617929e6c0930b96186422c915b0a9e27fc25e8161225203549e6474f8e5e1d3a0acc13502b14f567e08f2506fa406a9e7ceb3092a411a9d4c01127514eae09c81e4a337062c8cd4ba18bfe18043028ba0a33708548cd53a981663a029d2c74d1f8d36866d08236a747183c3088d72a2e316dc8b853a18c0a2f2c9cdd175121218d29bec7452a193d462db93bc8b3f073c2cf4f37842242aa428cf371ea1194687a88511b6e19441af40798cf6125403c95bb08a5372e6e582c4a12342449ac53718392071402e80412b610956113949304a94d9e02193618d220952994cc390d82331a98fc66f002e0dcc0ba942f07814c560c3820b04094c462e281672c6904be06c812ea61f0e94b6f530580aa4bf60158074a5db19dc35184970d854b9633d84c5257b114c46188749e7b4a74b7a4e2b9e7a38aa95dc1df178f1ec4315974880a7170c02942df84320162132cbc706c6101c1de83a70752099c132929d0eba1d5416f86728de31bc417052b7a0323efc1bb9026a54f08c479a5293abd646cca434d29920e244c45388bd07fe109c1ad8d2892bb1e5420b81cf15f210a42c7895ca5231d0c9f352898b7e0f6c3c5525d8c2245d48ce9359160a471292bc85312a249469ac9391160b0504582443b87c210ea91ac7fb03e148ce1d09678a41f0a24ae75203813a032a7d0cfa11f6609f47ca4f519e623ccc1498f389e7b3cf4ad482f11dd13cf617b82f31da938ae7de8e2b2b513cde79b8289050a3d9279bcf55051a3d4277bcf3d1dee158c79b51f78d66517a8f6c7a50c2e1fdc3ea51eb8c421804a1951bb8c361e943e851b5827205b27b1c421024d1f8e4268913117a24248ba89072362229c30285b90f4210540e987e3080256ac21481ed07ae29722f2c0f91ec608442f285e90a5616940ff519b87d2495a8c8c187041a08128c5c02b0cee13a4890c49508a5439e0ab8eb4a15b053c8ed50a5842a57f284fc17d295d33e667c83aaa11f082c0c583e9213e023c8494fc38c0a18ca7c1c14f20e93df60ec841303f13dee90097949ecf0f348b64f6384225742674c1e119d130c62d68c309ec31de4a0d4d578b6e355a7afc5af29c12f1e1138bc69eb716fc9f94dfd8c0637f2746c2232149102601884089d135e842854e858c06) (q (ReplayFast.packedGroup 6 0x3ca2b11c98707b6111c00b802507fa39240b683a3203e408c2479622a98729045338a511526520c4c394c32e6e2702a61ca932906261ca43896511c211dc10697d714c6132429a94c30a355f5e549948314be261abeac7a52f155f4e307844f0acd5f467f8900905d2415abe7c6191c3d5f362ad84490b8a36d2be5c2111ed15f261fe949b1c915f1e317821caf8b17246da48558f82467442a567f83264a8a95bc9072cfd0dee1bd92b6af871e6c30894c726b21f0c019809f01965f0686e914caf7f073cbded1df25155ee63d597b89c9b16cc72657bb843a0302bdcc62d03be348abdbc7ab088e005c33780250cba1ff43ea816d07fa1d92bdac219002e00947d8931b02e95ece3098e1e9f0b17147c252598282074c3029258a6cf0ac49b35769aed23cd2bd8c20f2d855e9e2f885ed0b514d2e2da934aaed71d0cbd15759902222c2b80c4131a393d2e2df83d51e955ad6bd381e6ac53186c8f456258c2a18faad4c6170c7d56563be8806907b1b5c41e5137870a44daa1cc84d029a50e23b3c69b0ecd549e17c8e16a99b0ab491953858dba570a277c621099223ec277532d8742565412952efa6024bba96ac1dd27092cc63d09496927f329c49f8b308baf1e942eb4c95829a4b52598d321195124fe6538b3119221ff449f94b319221ff410d86d12b323e2a598d719127e3254598493f96ca12240e4876f16624cb4b8c821b19220f2ca4182612e760f8c1a7809517b20afc20b86b92c5224fcb12532d8ede2cc430b932d19221ff4a66963319020f540a696a30e6e4824646532da65a105c5f1848904220722a89c14d0c1657aa996cb311902053491746e18dc2544a598cb3115c509ce1398ffaa5c31d4cb5a524b8f425c22598d24b29765c64a7d83cb1661492ea5d9736a45f1dbc1e7848c992b2f8c5b28c95039e218a903c31f078947362b88c2ca26b05046555097829a486a833c1932eb24b227c6c77906de0f027c2c1690aed3e061f4943c95931df45644f01aec20d8c1f08c99a39a4dda5f2c1870412419a575c6330b024662469cc991b8507265f28c95039232545f288d30fba4c0c30b88012a35234e64a8be511a64c0c2f48aeb1e022cc2575c8d319222f8c9038f8091a732446548805018113be46984ee83935e748fe85c90aa6546c97080930862072457581c09f034c0c30b979d2b52323464f8ca72e024cb2780c18704012a5620a8a9497cb2f9464a4ca18e525b7a64cd1352ba9323e1ed924a97cb2d945f2979d193d2f965f28c9115c60f6c8fe8c970b8e492ca718ca7190248bc1e58ca924ca5cec6464be5992a2f94641d1bf0bd242aa5f2cb6515c6320c6478be50ff6546a647c5c7245a47f40e78c8f2a361fec38a8c992d4e154cbce8f851946053c84b87431e0213947c08f8c991f171c9168ca69907171c9168be302fa546ca9393752f3a323c650951712e2320aa93d79d039e05f49ef937524ce322463e951787c20d8c2039527086d4c6e1b183e12a2d2d3e2cd931a919b01ac5a745bd8c1616f4466915891d723dc475976aaf5f18549f257ad8a963e0abd5c1fb29e542b61ed90acaf47073c3e257a1802a25f4b67579f8d1e12b436641cb83961042a89d477059147768ee81a09d1f3a7c74c82711d1d44463d391112a255e6e331877f06e60f02bccd331246f477491b512180624482a0ec215283946ee3ad91baaf2f3f4c1448fc8af27153c2874173808205cabc8c3cb16c942b60e785b321595e2e010802503ca348aa66c617299a084c5f15751876e0ee48fb5393842646a2956d57d088a093a7c1c21728953dc63058f829e97073c0be92ac9e8b073c8ed4479a2ea4cc201dc47900763cd2741c4fb272523b6347940480ef5d44976403b80763d2c17486f705c65d0c7b78f530d3a433470b826f05560a647418f731e8a1a8c02b811b1ee24bb4476891e805b06740168076901b1a844065751aea2247abc2c6a305061b0caf090c0907b1a9428b80e90e3e22cc41e574992061c7aaf1c5c523d14496141912480773d2c17484791e6a3d4c01d826f05520aac14c8e831ee63d14892c6a3092a1a04406d5e3098900ee37b84791e6a5d0c0248f4b05d23d4c171824f1c2a5a5c1ba8f731eee449477d97491eba0e4c7ac81350d025e14406803aaf0b12540898e82a24b0ba47a996971eee0b8c0248e151ee6093c1cf87851eb900ee01d91248ca304d432855e584ee1a8c02d95e4aef30a849134db7a1ea36daba1d7431d755da623c8f7485670acc0da83f49c2f010c70b5767808a518a153c3a1054e55b2badc2ab2c215d4e4109751a1ea1312ba4c7851eed5d0e7ba82ef1e955cfe1718714ae6f085c09351f784d247dab8dc7372ab95c6610896c2ae1703b44aa524b829e492ab80c14129dd5bee1e694c09a5343342bb47e5882e1f922c4c96110c21e842c491988e4b074c69444558d1211543928236adc73d0479882751cfd216642c8f5e888b014422256dfa37e17e49fd56c381ee579a83ac60b029e104c83a56c187d235ba5a7c47709922d3c84656bb839e2be4214858f116a22dc8d8917525b61f82b5ac7a727d15ac630e870d1b9945660a791588907087424156a9882e48aa46bc20f2351216647588db1c2117660be81cf082e2392278c85910ba235c4ad87c30f7e1764278568386ae59f61078436aa0b) (ReplayFast.packedGroup 6 0x323c53a43a3a986269c308806512da25dc4bd81cf0332111c2e083fd1c92558c0a0873707460e740f5918310ae24549069661131e25fe64c976092f707ccbdd8a3892ef530c03289a712da0664223897714722a0c5288a87082e460cb18873714063e145054977a98601944d3896d14822a3cbd985c91c1a37048c18a9292db530c4d3806514ce25dc4b6897f14ae25ea532c3e903161714a0e497b842a5bdc0e7844714da24d4484917512f628540bb8a7707d25a14be785c50aee329c53281412ad125ee0e7821514da5bdc5098935121245d4223817725321e5496d897b14f129b6b7b862115062a1c50586110f2a3fa43a28a6d22ca37ccbe789511aae23ea52bc19900ca25b4525c3ef002e19bc32e94b506c6387c3af83a92e764544129497f92da4aa44b6821500ca5bdcbe68df90efa3954b7995f91f1125ee2e2918e92db530c0cc8065134e25dc525897b088e295c4bf898d131e1e5494c896d290a52d48f4873724992a163ca927894af05f453e87ff295e49ec5094a4b934e01940cc94c3151e261c7a58f01142525ee00b802502de19bc67c897a94074ed4541497ba9da39544bd8a4b14da29dc50186052871292e9db8971141525ee4bf897b02ee25b24e4c143102125de03284470cde19744bb821b06a227224bbce31088e3924a6189a700ca0664bda84471c92005c012816f150a25dc52b8a4b029e086c7814a85888e39247068a8495bf19ac32e8e3c950b2a145478017088e3924012816f2de6261c0be814f230a3c9c24a8f2a950b111c7248a7493931d7c3b083fd11d70e8c21b455b8b62155c310847711d5131e1e78a8480cb530c2ad84c72476019452044c78ab6530c7b189c90ab60664a618a7d14822a4c4d3962f0ede16dc0e786051f8624244859175122a545c1a88a13086e05dc26383e907ce29d482f905c9393156c0cc89c90c2e290491694bb290a5eda4e4cf632985156e0cc94c313922b7c2ad92f303e61fdc4d1821d14a34b3cbe68a0b213229b22add34315be0664a618a7d1526156c0e68e3114a2218c10b8986a68727245204adf93920664a6181f30c5e5f1c56f8807134e4b3cbe68a13213229d256fcadf03324bcc5494adf9392530c31787dd100e290420b90409393530c4e48adf2686269c10a83510b6e3f0c485920d122a24248ba876f130e425cb06814f08720f241f3878f20ba0f8482f8a02a68748ec5494adf843629f24e4c7fd14fa19ac332819924761caca6189c9042a261a4e4c4350866065c0be89c90936269ca579485142527260cb8017004a05bc4d3817d1ea252bc0708adf002e1974b37938d04a64d0c4e44adf87ba2b7c53a57d58ede1762be9c3fd0746392290cd2190fbd5e2e8f483a50ae5597e1cc839b0af1588e0b68578ab0f38ac6165563888e005c012816d2dee15daa89c14d2ca94ede0a793b6a98727049608199833228b2a51c1df259129265248a79153226ac647898e94af295c525541f8e861efa67cc36307c233e27c4d05d1f114efe1f9941ca74f52ecbe24e3d9c7a4e9c9df4daf8436546a2adc6270896156c30b8dae8b17073c0fc457f8a6e18042bf858b0c6224349bf50a18126428295bc5b51c22236c95b53bf888e112c2a886150a154ad606d870d1bd94aa61f78f16a5271f347154a63843607c20ccc199134d10ee30292b483330664533843b14c65ec44e04e4fadbe0cac1024a638c0a16dc223844b264e3f0c549890922ea467491d8a8f0f364d54a638e4f1c1a1f0c05e929314c510ee53e8199134e10eca5d8a8f2f664efc53a443b934e06641fb898729462a3cbe287fd283e29d4549876f2552544c4e08a13042610eaa51c9a7088e52c453a83fd1c9252460a087370c6d507e30b8627240a5f529dfce7129dd4ed63a18a6ca74f036c3884e4fa33a45d430281d30f36531c8f587c309d2393a949c619283d417e2e1849b8c36111c00b8025093615ca4bcc44712f225dc4c6897b0a6a1d0c227905ea4b31d0c7c4505d94a21b044f44f2992f61d0c4c64e0d94ea1d0c5474a578e86295a6fcc5cb2bfa3832643c74310a906660cc8a411bf2269c7188935121245d464393311e5140b60bc91989e5318140e98935121245d40f58141130e172c049975d1c19321e53a860503a624d4484917503d605049dc84470b8615cc2bb85e70c361cdc9aa8c869bf306647188a7c9aaf13245304c87a8562a623c0d4a3266118de308935910ba256c8e2449bac4647a20ccca671e5237e40cc861b088e294453e85bb0a72126c4c38637121245d44d38605190e478c5098141274d126e22385c5134e49642b941999e524a4cac385551aae5bcc5338621088e294453e8a7514c611dc2ab94910bfe4ed422793bf2cbe241c485905d0f021e14509933d0d8223dc816849b13d206641f88986a52729d452889a71bf229047948a7d0c3a0fdc5338539126a4a4c484917526622a4c4c38e410f4a4c74bc54df99e52299c52094c314a229f45478a750a7252443a18df91211530e533844714a229f454785390f36180cab18907121246c48ce9487238a49d4549873714263e144c396fd10962704b3f89e89e53290479494c2af8b111c00b802507fa3924b11c75b02d93ca6b79855b08922944be289a70b76005c012898707b6588c53a816f0c16053cbe985672666298c24884950aa2)))) (q (q (ReplayFast.packedGroup 6 0x18ec22a877d1aca1ec43c985e71e2a5bd4aae955b026e09841e34f1582e21d1479189cf1c9a0534813463f884224cc10e8d650f4a18fc2e094e08c7f1084499821d0bce4fbc22a8d650f4a18fc091811f1e2a514ca2b4f158f5a1e9413094572c9a41bc15e4455926635943d284550ac21d3478a501f8d5e121a78ac42107ea1d8c80f445592661ec43d685f91e2a1154b6b946708421eb43d287b10bce464c10e44559e2a24cc3d287b108421eb42f39185043a11548c9cf59204f2e0c2098b3c9e2b24cc6b287b108421eb478a81f30826073c10e90270f5a1e943d885e7232605347ac8afaa32718443c991929e2b1eb43d891b3230a3c54813d6d708ab1084499821d0efa1e943d887ad0f5e179c0b885c102e210841fa83c1031e05b4aad80410e6e0f3c22a4f15884224cc81383cd07ea3c528d9c9330bf205040a69467204f10843d687a50bce087455d8f598b823322499c77d1aca1e943d887ad0bce24cc7a98f590e8a37bc3b18f23204e082460d4baf967a08349268baea04f055c1048b40a03f0f3c8134f599aca1d1420987b10f5a1df44998f530f4a179c6f787631e463d640ab8b869eb31ec46874f5383165b5c0d883c09267359406089330bf246fc3d88bfc926717e48df87a50f621eb42f3841312665b5c6f787632b463dda6f7c5c5199124ce20985f9237e062c3be87a50f5a179c1e083c707d6062c7ac944312663ddc3b196f70ec2593434686930b8a332498881611e6a3dcc7ba83191ea60c941938e0d051237ba499c7372b4653542e290f123d11156753902722961d84b26868d0d26407c7d79023204a1254147893308a945be0c3820d040144de1958fd89beb18443c985e722ea46740f593490f8135968c287a51aca37d46134f539eb23d4c18c94429beb104c3d887a51a35359689b87a50f6210848c291b3039e1eb42f383cf25a242646fa91d5164e2c842e08cc92dae45bc3be8179078e359480e51d5a1324b443d687a50f62179c8ea8d890b8a3324b6b916903623db28ead0990f4a36347b685c9079e1eb43d285e7199206c480e51b38f4a309a6fac14d1be9469e3f49040a31f0c34a7e8ca69d133a2438a51858bf2519a8acc77d078235941e34f97851e3e5a89cc35b078d44de3d28bbca20f02441a782c09bc3105c6f093aea1f305c4a2e50cb8d06432c37f50e187ca071a85ad0f9068141e636b84e90dfd417e13e8c42a0bb09f4ba68c4290f3229443c42bb857609cc6164fdf8dc61a4c3e687109b8f371c4414fd38a4a1b0a49dc04512753f3633e82770d461b0a0b9c1b502e53ca624a8f289f932dd40a78cd69f43015c12c4c7d8e8631f27cfc05500e9164e2c9968c91cf138c4734f998d4a1bf40a3871e9da721ec41d80e89d8f401476a82ef1fbd3b0676082f105ea0b9c7cf4ec19d823b1c1728ed29d830ba41798ec09f2b436c98791e8812f172c04b919e9c772454906932e86bb0d7471d8f07070a3c8a7c9c6df1b864384164483d80b620f2473ce9909222314473853c907b027441e4f89891e280a7b1c1df28dd3d868d993dc9e871ec43f84f2980624b9203cc03100f13c9e05493a8972f16dc5cb4a03807a280a4d7c02b135d3ade2d693b69b7b18446de4ea383e65f1a22ac03d08a93a7e0c596c09d3b16cc8ac4e998d025132747c2f1241d2a4e1778a9294cf1a245334db985d236e2746c301220d395614591369c8f1b8c8f74a318b6628c271ec605274529de3d98a7681831ee40604e339c8e01926cdc04329991bce1828d9a8c0f0c2c71940b981721bca275c60709d538d61f1961e9c6316eca0845d38662174a3acc61d0eb138361988e349bf3186cb1d46eb826e1baa6fac5bf1be937ce3d891389aaf1884b83447180a211c25c6c5bb171933e62df940a99331df48ea4a9983c642d2549c6dd1d1929e62dc928a94ef1de4a9e47838efe469a35fc7830d7d29b630c937894cf00f422b489983b2180c44c4a57a0d25b54528c26b078929260c395ad2a9928e657b814f16f128d63d98f60941b0abc9194a038d1254d411b439f809a0e7c1274473809611cc282955328c527ee3419062939f2c7c7f48aaa931f0bcc17a8eb692ff5b8c4c7897f1e5d263e13d82791d1d263630c8a0c92ff0a147a1428d851a25fc83c829305223a724bfc28d1d323f2414a8fd2851b0a344bf827b04fa3aa24bfc28d1d3e0a0c7fd428d84f20a0413f8ea284e70a341398fa104f20a047d2428d92fe5e5c142828d1f9925fe7ca8f9305263e62139c27104ee09ca4bdc6832ba9023e2e5808f038525e6409825892ef418c3248dd092eb064cb72496da1ee55123afcc190e86308a2cfc6050b3d0e8e39495f6833308442a895f0831305d4013818921e501960328a8f134e0e8ca61819900ca25b4520862f1bfa4a3c54943f186764d321d2c3f12c690e8ea618065134e25b40e7819912ee25ec1d18a45131a05f41ed83a523c229da1d2c98d088e17041fe8e492ac65f4c39b839d27ce25fc54c43a3a98601944d3896d12ee25ec22383a312ea3d2c4fd875f07fa3924be98141074a0e744b689a729863d2c4fd8611039e06649bb973b080e273c18c83dd1fee4afc9a9475f92ea5dac51a43a3a98601944d3896d12ee25ec533819901820e8c3af8a492aae460c1ed8f288ebf19bc32e875f25e618f47188adf12f2) (q (ReplayFast.packedGroup 6 0x29b41bd4cc1844e1a74422936f0ce5305e22a8cbf08aa06ac31d8c0903a62c2c49c8857241a2454add4c0988aa1ec467881ab0f62302460b85211a29305e3d88c090c7606ac2f392050a822ff47a58afe917722ec49a4c098f6232ca5f3c3e7153918c66298630961b1eb43d8818b07d245a4b6b81c494db06c41be463b8c762dd23f3c3e728f518ee3f3863b176d29161f396948fcf1e9452287630fce06ac3a287fb20b529163f387fb14c51f9e22a8b908c772dd40d585218e8a5dea100c3e729fd07d61ea81510e963c620d5c7a5177a17e40fa81ab2afe07d40d581870c7611543d687a50f6217e42f38201041a351c3028cf303a62f9c8bb8934835707d43d281ab08aa18ec2908a451a96073c3d687a50f62179cb4787e70ff6062c1f483c12dae37bca928d88948b1e942f38c09184615063fd93e4835718ec3d281ab08aa30242a081f48fd71a3c34691e88a831e942db87b117fe074c3d685e70efa062c1f483c12dae37bc85741ab83ea18ec3d687a50f62179c2a0877d03160fa41e096d71bde1e942db8fc3121245d40e781ab1b1915063d284550c7607d43d685e7242e3504b978dee83eb07d48c287eb0c760f543d287b10c0a0534426908b121205f48ba929717fd07d63d281f51b26148453641f5a30a18ec3f5852108aa1e946a38c09024e1e9460487a50f6233cc0a6817d03a6291452187af0bea179c4b8903d1a82211c42485c1217e45d4b4781f5252e079c31e80e10c1e02f4698850f2ca61c44900834b0a8129b63fd968e8fd71e9459545218f4a148459587eb0fd208541f48e9f064210fa3f5c63b08aa1e942908b0d14da351c3d887a50f5a33cc0e987eb0fd2179c2db92811a8237bc7a98f7894db14843f587e90c7611543d687a50f62179c5368b0d2bb63d4c5f3cdef1a82055c6604a6d8fd2179c9f287a5165614863d287b11a361e945f384550a42351c81b81d30c7605343f587e90e3617d42df83d5250236242f88c232516211c424948d11b645d46c0929703ce173c71e80bd0a3229b423b8d5e8be317e47d64521832e1fac3f4863b08aa1eb43d285e70c56409c2e091631eb2456432b965322961484ac084650be114860a687eb0f4a35a4307929710ae483429085bf07aa34e49459205182d148629097a702f240f26b4c7291ad1452e2f390270b82065c3d287ad1eb24564b2986570fd207c481b87eb0e3618ec22a87930c5614548c9914b234e17c410d8d308be317042fa85f10bce41fc288955102da006c09b945ea34f074c3078d5710a64a5a8c9c6570be2179caad91e9003604dc22f945ea2b3179c3d281d72ac61fac3d687612402556c35781372f4d409e31d814d032e11543d28171204e065c0b8863b029a1e943b196431e0542be9408c1ca06f18ec5f3814d032e1fa422a87a50a6642bc81b915899831d8c66051598f4a364a857c53317ce1fa43d285e70c8a364a81ec3d52ac140de8b18171204f1d8c10d8cc199823c8a6b2c11108792f9e22a863b17ce35927cbc6052ae135963d287b11aca346c1ea952a9acb1e942fc817902fa081c6134be781c218143d287b10bf2346c6a5929703a6214c85f8fad215e309a31dc7a519c511563d2863b08aa338a5d7c20d2bb52cd614a8eb291772cd4484463f863a3fc231dc5f9117646fc10488bb0f4a108483388bb0f4a10843d685e70c7e22ec2fc91bf175e064c22a863b08421eb43d287b10bce2bcc8ac8c8f2dae332466b4baf88aa2dd2499c42120cd22ee22a842112662ebc5f38b332dfa2a7c6b288bb23ce5e94b9b8b729acb115421383d92bf62d1a5f3cbaf0c2224cc22a879317ce45d4454919d0a7e5a043e08d65032e478ca63881b826a00cc40d941a9acb18448ce96811aca2ad45f683db236e49745f74d658c224674b40842101825bf410e925d15dd2f9e22a8933175e2f9c5f896fd15e52f9e45b877d0f5a1e943d885e72bf62fc40608f53084e37bc1ec8763186a1d0c81f4baf92661ec422a87ad0f4a1e4c2f38b6917ce2ebc0e78d6510c222dc99a842715d20f64bc649338f6211544994d658c2245d48ce81eb0f82050439b87432dea32ba5d7c42116d22f9c65880c1293e493410e81410e8637bc6574b358b8a37d2499d77317e11a6610e8f788cab0de47924455926611546b287a50f5a1e4c2f383cf2c621d1421388b7233a49d43048611203a19540d881bd19922eba32ac7a50842359422a83cf203a1e4c21388b7233a49d430686090e8a1efc45c8915234e1eb41fa826f0e8a0f3c3c48677207e40f43b0964d0dae1a8434c8fb7206e087c2218a671182232432a89250eda1b0c2dd8aec95373e5c7eb49339eda11566b285f908aa46fc49980c1168124ce22a8d650182359430887b1153605042fc8455237e24cc3c98b351e2b1d1493a895912ae453c48a8f5a966b2adc3a2863695372a6c2fc8455237e24cc6b287931e2a3bec59a814d01824a6455e4b358bf211548df8a9b1e2a35943d880c1166a543c59f4f158f5a1e942f38f58953717e422a91bf126635943d287b102e23c543b18a9a9e2b409ca908abb08262bea54dc74d1e46055c0a88aa108262a6a22ad18508a918fe31f8f590ec6590c82d463f83261eb43d896d722b1115622a87a50f5a18fc3f48f150ec25934346834f04c20cd408382bc9e2b1084499821d0c7e) (ReplayFast.packedGroup 6 0x360c91a8d990a665e746b092051aee0dd4a128a89151a188c3b785bb08ee07fc68d9393184e2ef43ed8b2b039e237446f9175122a2e3463883f327b25a140a09569127d175626484770b761dbc3118e11247e237c2ea8915102a2e340bc93bf18e11f6e0a683d502fa073c94588471092207cb5188db11ee45d44a5873d26fe37c4ab487db0f1d07fe10d92351cd607fc7658bbc83ff184c1fb821b2156170473592350e32346c71981fe9517197cb81914a83ff2cac6cc8d61151616ec1f490a503fe31c461386c12e9d3b2e2df83d5029a3664bd88ecb184d50962e096872ca6452a517c615145d50860118015036205b2a0ed4fd061a30b263ec74518f95046116822706f9502e75a8f2105de3c32096ceb31f820a3c829412b825a00fc0954ba1974218ca803c5b92671348e03286291a453efe7df900705e23baa9fac5c5036a51ca0dfc5592aa230ca03ec1bf00f94f6610a83f32841195632a901aa78b5224a7987d29f53003c00c80de9d57015c3519530988744146214ea5a01232166428ff09d2b3a947da8fa905223a52752d3c51d560a1475253c5851651929dbc0e91076223a9dac64b0e3d4ebe7f89721201114a6224844b0a5201929d6c2af1c294ea67fb8edd05ea4092567c36922152b3605691430de21f5a565cacb159e4adc5665237815a3b0a7f6c0ad05c13d1633987a78c361e9c3a887d49daf34e400f80110c36556c9a685c328c53b468ff94509d9b03147634ecb88323d12763c1cf02fa48dcb28407b8c4201ea73cd0071dd60b9c7f74e739ce609f413d8e789ce739cc14a8ecc9ceb39d476582831dad32161738eec98ff3b1c63f8c8505ce3ba2642cfed18ff0bd41748ed098ef007c00980de97af1564b1e47358ce21de401383710e692d6663f8c8516b231dc9938bd6a74700540118174a12b055c96990952ad14e6ea5d8af2a6870fa421f4f5782ae053457d4f4d84c225d279dc5c526d93af60c592b904c25b941e2813b285d3ae601d8ebd1d723d5a761c03f01bd3af601d8f4c9d730b9479d498fa68630f2471c8e3131e3cec1788ebc91c73cc44718eb89d833b0476153798ffa54529b6c61b27065eacb14534d8c3615e27cdd7ab23d13b66130934c9d9f04f40f24ec39db23b0c17b8f9a9d873b0c1768ecea69b044415c4ae9829e2ba2899c013027a44ca367c6ab0d9d4d260be952aa02305f48085343a64e2f0a9a0c605298a07b299bc1af008205b299ac69b28fd4afe14f9180a52f010c127503fa4762efa778c3d5029a16fcb5a4ec986723b2417982f11de1407669c91b52a2140561d0957c8ef71b2c877877a9ff71a443654fb38e4e1dee3bd94409f4b0504b39446388c612fa727c77d0326393c1e24f1b83e205d26f0c7ab195b18746564dbda03a3edc6de8385070640fc89e8f1a9b7b40747db8377202922b60e988ac90ef17e49894861aafe17a45d74087842a021c0e047758f561b623b9c77305160a447d247739ff60a1c7d946db882e4ebc3b987750b0a1e543118611039e460c4ae8de128c221848ce88f91b7a1b6c33f82f509c221da6f0c1cf1bc14a0630c944ea4fb172c9b640b18be64eac05780b1024949361e494dca493133c9a0408387e6020c0e0520f8f3250943e1520584363da28eac6112f113f863d884109db33b047d38fe105d63b628d9c1fb049d469e302933720c9464e3838510a30b0f2c5ac51778c365c4258ac1d908262c528acc6112759452e72493172de942be1cd9678906f1a0401b84528ca720e441b889321be0d7c32982c8a11719f41479062a06f015c13a8074987f195c61f502785061ad27f4c09f04ea0bac7c94fad8c3a143a35ac02b0d693d4e01d8ebd1e9a0bac79d4f2d8d220aac366413fa22644ac09f4e3d8d220aac3654d818c3a142a604c2751b4118ee03292490e5517c61748db929920d022e6c6052736079a290c75d23e511562a593c48357148445d84550b9a302431d81ab0f261d149268b251e96360222ac5f108a9298e2fa85e72b6922ee22a87fb0a4222ec5318170917722ec22a87fb0b9a148431d81ab0f5a1e943a285e71eb21d8c58f814d1e5922ee2e6863b117630222e6c52115e606ac31d8c0908aa14842e68fc91c793c663d687af239e552271ecf531c7a529478c4f53a9de2bba71ed2050f5a1ec42df94b117da5ea41e483dd0efa5a4c1308c348b9b11542908c090c7606ac3d687a50f62179c2e68f530b7e33749028f5917e20504b6b97a907924ae471e4f538a422bca2e6c52115e6115431d81ab1812074c3088d410b36170c663884b040230e2255c4ab0b993c6657894b119a93a6ebe184029c7b59145794a1183a6184450893909bdf55b479a4d81a9d630826b4c5c12ab52c3682095852035243e00793f49177074ca924541a4fa4e42290c1ab0c76302422a88bb0a4235a42f385410f262c342d585c5121e361a290c1ab0a4222ee0d5863b181222ec22a4d698f2622ec94c88bb0bce15040e987ad0f4a35a245dc5e70a8233740e987a5117636026b4cd691bde54946c34d81ac864d526b4c7ad0f625b5c0d891689abf06d413a8eae95372a6c74d4d4784ce0f126a0cdf52a5934e600893d8982f5934b6844558c7606ac6048455182e32fc30887ad0f4a179c93b8fe912b2216c9ac81411bde34fa698c6b3078d33ce3d2880894db))) (q (ReplayFast.packedGroup 6 0x2ea06ec0dd2cb52a2e5458cd6951b0f3c2164a8b989e24d24ecca8b0e0a18bc6b5818b1a7e2becb9d9151259e0f94b0489d910062a341ec902b082e0fc465149d9a2a25cec3c183cb07e2276257dcd3f0c5e2dc494788030ec62bec96884171b225bb482d4b719a7e2dc4afd8b83256a0f2a5c1c3f118c92dc669f862f100e5ac45b883eb2bf24ae4130938b0b461dfc1b68091069e5d7485b8175009e4da25b8c3cb07e231a420b92d118692bee66d8dfd19b11e0e3d583630f06101c16d8758951b319c6fe8c68951726e438249bba382306a4dcc3e91e2d25362988064929701344a648dfa2ea46740f687c3017a59ea3edc6730e165d02382cbb10e0a343a3dbc7db03d51c1638287b7258218bc10e862f251e18bc7a747b7a5821c143178d6b043a1edca559761238e1bbcb0e87ab1f661ca403287588f6f18bc382821d163e05c44dc87b70fba252c0938bec8f6f26e431788070f6e237a4dcccbb213e300a1ebc3d72e2d252e426890b241a24248ba85b90c0a05341e68efd03ce068c99c928b03d6107c015817b02fe26ec4dc81d12eb11edeb5487b71e0923763ff84388e0b237468742d38e0a0b4c18948dd91ae2374317894b151349ec78087fe93931ffc93d494b963e237447e49478296272247ec1ef19ad23ae3ff922283df213430288eb029a242c90681ee91d73074ad1943891bb2c7c6b588dd1a1e064c30e87ab2f72077c8d4929b29025874205840d06de23ac21a8433064a0f143bf906b23561f6434d868d0fce09cc63248eb8f561874904959b0ec9237668788dd1121237e60f909f19b52376b0e88d98f560d8c1f091c7077a0b6c13583270eb232d403248cda1720c3a448c84d121245d466b90971835206e06a92c2902b547c80447db839a4b223dbc14d17d91e466888b8315f659dc65747318e6e1bdca8183aa8af71bdc28dd2eb07550ff610c83492ddd0fce049927c831308342e48f81212601047d8418583a614fc308939126b2531c96c881a82bf04d444840b18c2e591a00dc21b2f3a1704309920507e6006c0d2851a80370d4410d979d0c260fcc36887190a96481473585c10ab2189c00d91d12aa2205405840b5862e02d418640b1a83a02c418b80b5aca65aaa058c7152b0d006e10d979d240a5b3c00d815f0c261c642a58e6b0ab2189c05880b52d42062205ac21b2f3a4814b6788eb003502c610d87190a9648d4309865900361d74349865b2f3a4814b67815f030a0ff200dc613043648d471987190a96481473585c12f3a156431396f523d2452c02786590cbe006c2bd931b2db2553405885fb09ae02bc05a457b8b82184c902821b2f3a452cb29865b0cb247a4b7a804f02be061438c854b246a0ff673585590c4e40743db8c93190247fc715401b84361c642a592350c264814bce914b0cb2170432f91e92dea013c1f9815f1c6639ac31380990032006c26b90932ab6156498d96d92b150fce10d81ff86b20f9c21b41a5a1b65e2a0c4d4452039057e902821b2f3a51ac0af83e904365e742e08613240a51ac28d8e6b0baa061461c835110a1061610d9235240a39acbce83750baa15ec6b18189030a31cc1e986c1204506160c2837502bd06160c481ff0c26481410d92350af635e430687450e32152c6c2979d1ac611dc2dd8e6b06ea175429985c1165a0f540c28c7306b21cc4b67814107e6163c1fe895112b2255c46d914f11b238c40d2849511990ff610d92350af607fc3a292051af218341ba91c52c9234741fe8ca887e7086c91a857b2f3a358c0ff8745165a0f549028d790c1a16ec1ba8cf92562250468e919d07fa5924654418983fe086c91a857b0e8a1c642a58d852f3a358c29983e9165a06141f38c72830b16ec36094bd00de1e444a3415f86a2086cbce8e6b240a184c2ea8a8b1c6617049df83f301220614883873102be062486d80d32f911cc60fd94028af707fc10d87190a9617042bd8731214a2c6c9ef8ba88e6307fc10d979d0b8215ec39884772bfa2c4c9ef8b9a8e63086cbce85c1240a1c64735837503fe15ec39884c90ede1e542ea8533247e1c6c1ac84df02164e32398cd510b761f6c1ea90a5162d15ee0ff821b2f3a39ac9028375151638cc38c854b0b821cc42bd8d510b761f6e90e8ba28af7086cbce85c10e3248142a58e331cd60dd454581ff0e6215ec6aa85bb243a2ea22bdc1ff0c1a086cbce85c10e3248142a58e331cd60dd4545873109921f6c5cd87450f2a188c90e93df22ca15ec589895911fa29240e78c0c8fb71f6c0ff860d0ede1d143ca85bb103f1b0442a4815886e5d4449347db84365e742e08719240a152c7198e6b06ea2a2c0ff873118ae16ec90e8b528e631dbc3a287950a660f241ea83d318b6317c5698c57099229240c58f8121e611dc5e88b530242042c91f91890e36523c62345d58c261704a2a87eb22950ff610d8e6b240a0ff4309979d284a324a1fec7190a96184c2e0979d0ab2189c86d81fb182e0ff472486690e62407228dc1fb1f2a59e458341ff8436184cbce85c11cd6481491a87190a66152c0ff8d1b06ea2a2ca128e331b3235846bb8d8315122a34311876f0b7611dc2649393184e2ef43ed8b2b0baa1c6c1a888150a36038419982cf05b224fc0c486d118e246cc3608b7083134efc1f993d9030a059c0c44815843639ac30987190a96) (q (ReplayFast.packedGroup 6 0x3ecc9479151059e548c545955906de0ce43184b1f8fee4204b8a920a95f703c4034494b81220d3cb9d95f907d609842cc92b90572252cbae49d184d20c9c4e84a01a7f633ccb47487395f62f7c58f8a0110e6363ca4192dd1a1d21ce57d8873281e280257dcbdf163e21cc5008c1b07b645b4687817d07b64e54b9a8d8e950b0c3416b96c494032f7c4398d87163e28046878a852582306a542c84d12164834484917501960f6c0e7817d19562a5ca608afb1f9128066c38b1f109a24248ba80cb14ea29c40f79483150a3e5c46f8d8f19ae280464f4631a0d218c2590c19328ce03dc040845d12a92c3e1f18b0e9403064c9638d4891fb152c39495d30b465102439c1ef10e618bc4048d3f11fa2c845d08d912906280468892c118392e8659081ef25e63444b7e9067183923f643980cb03de34fc31794ed09b22e844848b83163e327c47e8bed1b1e520c8a88d0e97db07bc439862f10124bcc6879067150921ce6c681ef10e634fc3ca8b1f1b0e520c68797d525ba306a58ec32b07ea0f12439cbdf163a363c0f792f310124b74bb08b1f14e229d460d8d8d07b605f40e780c117da184431e836322a25cec4b78c9f18ca0cec21688b5116e22e485f91751706245490693c303da35ac439932f01c202f40358d5902520c747f08b2388ba444a542ca8518352c766878b1d16452f7e0f78d3e9647306cb8c8d86963b07bc5424aefae56041c71a4a859a7e5bf458f48cd8ef20f021f9c6b907e518c6466907c83df18c40f783e91ccd18c610a81ef97622a1431881ef15771ff4448c21b2c5d18c66c68abb112218c46b58c1b1b1e073c3ca927918062fb255dc89124fe07ba448c891150b5c640f749cf843610fa448cb1f11222f7c687489183de086c6c7872586a210fe3fd879107c210fa0f7cbb1163e1c9446b8d8703de1c94448961d06c60f848e39377252a102c97f82db04d60c94193853100ca5d5a0f7c1ef11ae1c9247ed67719ad07be0f78abb039e2c843188d6b0e4a23f44e78aee91fb3c046018a851645102e2fa85f7081507be39281ef163a23f460e89c9213e336247ecb1d11fa18c46b58b1d109a24245c18725180710848a8805926352e0e8ce91752a0907be58e872503de3c0466b4b1d963a30643188725039e36246b58f4b19aa3c046c5879524f22e0a59ec5f50fa91e460d591568e4b343c5d88d870f221c9462b4b0fae1e4ae4b9582d106ca550a4ddc7ff1c09237e0e98a968f232ec46c386311ad626ec46f87b90f222c7ca758cd69377074c68748df87c2343c306879b163e213493c89071212327c453835711bd190e8fb83c48c632cf461a89bb18062c3c9bc8c35161e300c59e86150c864e4c98d8630986b2c3c6019379161e297c5d88c03167a4c6c5f68d8c983f17d42fb90849807086c5874bed963e3d2c66b4b3d967a343a5c1d15119392d3e81282f31f5d2cf65878a5f161e2cf45c18b1f1b1e59ac60d8b4f24292e0e587821317062c7c5efd66b18352e0e6c78b3d961e1fec10d9514961f13640658d868c6318c45f648bb91765a72575c0f7033106261f496090311210e1ad97088e0b10648204631967a2aec60f93df1839167e867905a8957180c3cd863081972ec4006c00d263a032a0add53701da0812065c4ab001a1c140e98605189e032c69f815b1835032e38284ab01960034627877d0316074c302862f1012167c60e893526aa1e6cac6890712120f944539175233a07b43e192b3078a1fcc05e86f706424baa2cfc705001a12ac0658d3f032e104c6c68b831269032e382800d0956313c0e98605019634fc5ef815b8826257c2148c9f067657ec63240cb8e0a00342558d3f18360b8c0c5819703a618146b58b1508262bac1e491e303da05040198b0f2142542431a859f120e027485f80cb233220bc0c08843079e056a5efcbdf07e257ec5e64aeb90a645d485f890915d52f960d5942a971b0ca409447e181225caa392d23b1b1912ae382800d09560fa48b4923b06b6074c30287e10e4a24d44838909114e45d48ce81ed1b1a1e6c5f287c28e4b074c65389350f361c923f0c00d0e0a12ac1f4916924760d6c0e982e3126a241c48488a722ea46746c6879b1d351c964838909114e45d48ce8e9a89571c140068c4f07d2582453a950a801b1c140e9860507ee18bc6b5800d163e3e5c426890922ea1c94315877d0fc2064ca3383a314aa17a42f985f70bf2077403293fb0e461c9c83381ed017a335c95192e11a925e5483583cb05c2464c7d684ab19822e347a947e18e0a003458f884d120e42fc317821d0fc2476460d4817831e03bcaa147e1824e300a392cb1f109a1c1400688171836064c69f8d8f120e46c43d084150fc21dac3924817909a241c85f932723b2350a006c70518ae2c7c4268909233a45d448388a7217e3e5c91d86051ad65ec46ce81d314de29cc6c68d7d18361e6c9ac94c70f821f0c9e1814b0286038c0728947001a20bc40b8c350195237e8ce91750f36237a62bd7b1189f363c9938c1a91bf4d643e08fa503a6237c2014c35a8362f961778402971b048c7604b83920e24244539175233a061246fc2c311bd1c165d887051a1d2dc612289d99db238aa382c70513b22f9460d4afba2a2327a427c26127160d3c95c809106da34cc427975c93d727ac1b192868177035426981e301de) (ReplayFast.packedGroup 6 0x18c427886110c2617045168bfd145234140e7817d23aa0504b7a85210e6e1d5454597950f2617d46fa87c108aa25044a88d092512161431047b3aeee5d5445b873722ea356cb7a46538ca603a2077c0530f662cac4c1898715fe084492e8abf116e104cbbb842715e60f640778ad28f6708440298adf0f6623f661396fd1a351ece1ed863109e21eccb7e8d33062226fc1c380ef0da51ece2e0863109e2184c5fe8a29039e05f48ea814122b603bc67e8571188d13c65f896fd196503be2a885c114e2184c31380ee870f2454a6d8b050f1103be07792a28623255c42b925080a7014c210880122c6184c2e0821114e24fbc2a5812302320c440d283870e2a13c4715893e89e30c4430985c1034a0e1c38a842110021ecc0e78f531af232a4b5384f08f67304c5f195f31d9240321c3c6130b8202d2188c613284a0e1c188893f1c5615be9c197c88623184c2e086270ab20b3c5298311182e31e433487b320390e1e2b78981130a2bcc55f8387165915be3188bf11e323392029c0530ade227eb0e87b106c61df49ad88fd12de1b6c03290a30eba078c79e456fac3a1ec41b1877d26b62b7c840979480a7453c2b792f30c7a014c59592f30c7a014c671817d25e618f402981cf029a40f4424917503d6183c6bb4053839e3e0457988fd0c2617040eb956308422c5c58d889f02823d641b7946f12de444c8e881fb00a617545898df30a6a0fd4784489f8e8a0f3c30886130b82075cab181eb113e456442b885d06b622dc44e895b28de25bc21683910f7e59248898339045e1bdc571955114a53e060e7842107b63d2c0be91d50282184c7ac836f0b82075cab1946f12de444c8e881fb00a617546f983f52652408a6f9c261069e0af22b7d14f0ade170430981d72ac63e940a08df3165615440be8cab108e212485f9175278603842df83db25ae079c19c92f69be734e430985c123a24cdc8da912b06da37ca2b7c6110b82184c0eb9563039e3e940a081eb10ae483465586110b82558c30981d71f4a05040f5885d12b634e43be85511f023f8439b856f0f7e1bdc2848af30bee227c1ad946e9f4b1ec451796f528a602ec7d2514f8422309c108913b957e2fc4318c3db0e8a18c40a685dd22b247544a093f0a20f1d6c8f650a38c26156431385fb0172103284bc7f722c61d6c8dd84f91c91424e3d585590c4e1d6c93584f51c9142063ae8df6a0eb46c492b498d82d626327f0c42107921afc1a78fe09f4b1df430985c10c4e3d647d2873312dd3f86130948b23a207ec15c4fa58ab2456c4c684872d993e063be8df7146a1b6a077c195031e206c130834f0ab23e0457780ef09a60cd4196850f0fd257427c0d29d131a44aa7b7d2f32aca5d827afc77d07453d4e30881cf082e460c3ca87372dea05048b04ce982c233a26fec4171bf93d3ea91908706b655740e691b89e83184c3ad928502c605ac3ba8e4920fa0204a3144f18c2203142788a969e3318449fc8b05230528be2a886130ab2133c517972903c2206ca1491128a4f064c1088f372dbe149c1024f158fee29c2782c5c12606085ca3992e69dfb14843394c59a17e18842c391988c5318a43bf8c58862355440fd83109b1f13246c74ef98892112c4a64ed98f4a186c8bb939f23e51fc678c87f09d9741a49354ec18b32169c4ce92c89d37184c2ac86272606382c8fb4e6b8c1e5ef25a4d175169122b630888ac8397429c0e586729c17085cb914dfd839e553c2464df18e6e48426e0c71b0fc93646083954702ce071a6c7c535279536360b3898c9b0b4fecb048a8a9afb2fc47cb8abe9ab34d5c36dca8b28810e1e30881cf2aae460c36d8387244135560be96fa8c6b14dc31a9528933b17a40e6899c921b0ffc4548d548c6b243431a4d55916e109a295c52b00c935469c1913a96230cec5c18b109a87117c2bb4d33a2b652448f84d11845208ac1964d0fa1d61c42633c60b18cd342e2e48187041a0f948df95e72c1203f403293709a0f0194aa346218c4250ca67fc5e90bf2382a64fcc9f075133e6070871b06720cecb378ca68c6f050431b4cf381e6551cb09824713ad336e048975c99b3454c1884cd59df22b52660c04d062d32be0ab978299472cb461490751a392fae3058bfd17d62fc23f1cc4718d61f8c5694beb82ae478a421d70519160f2c3d0884315712fa65f48bea9943105cb5d4c9fa5e20e9a64ac1df210931a618d8ff09473055c51c4c67a2fa3d7a2b4d4df0ad1295e2e48dc103161df4b02919089434b843d2877d2c0a4fec5648a8b14ae12824e8d2e10f4a062c1f2877d2c0a4fec56492b3078a295c4e8470b8e164dca1d2c5990b4e0e923a9c75326ad3196a5c8c5f85ea1f0a62bc40105ce07b2211d041084640a2627c927283930d60088252983b03e4aaa91fa98373284a9b80652145300e77d8f6f0ac63dda5f6c7f319e61fd25efc8d10b4e4f6a5d7cf411eaa0a0c73f4ba1861e5bfc1894a8b8e5201948e748599a1633fc42c8d0694eb100c539c2ef2f8529c62a8962494df45445794873975e17a48b743cd879a3252318c611029a3c52065c87314de032c0f7973710e5032e43981ef1b0e032c3188a6fa63a306a318cd3f1b0e24d448491750b6e18145398a6f039e2a5c64f86311b1e4ee43a48d0f22a2335a318cd3f1b0e16dc53a8a712bf631941ec90771a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c2d883751f8e04da29fc4cb25ba4e5461444cb80a6032c96988ef12ae23d442e860b02ae1d2c1ba81710ec64b6c78192750422309a212c05301950e1e3b793ed019504de68e940f17d5014e21081372e6e014c09b84cb0a7e0e1c4f985c10c2632cc0e987a1290e10544b0896312ca25a48ba88a911c222f42008a5f17e2284c5078ccf030e08349818e0b22ba1c649888cc719a643cc29996cf1c2211dc6c783c90282028471884252ad21b04ae544cb8a7e132c29f83872e965c645fe453f826e1084b9b8053026e184c293d71909a34fac3fb8c28870f04dc3099303026e1084b9b8387026e085ca7d8984870f457c09bc4d107b604dc02997c50a7e520c329838717fa26fc7a084d107b614fc3298387137e520c5fe80530a4e04da1c3c4d10a7e520c09b8053250a05acbe28387145223f229fc4d100a604dc94281410baa2874883853e943b04dc029928502d65f148838a9111fb0844aa645d589a20f6c09b8053212e175468e97cb22da30a22eac053026e425c5488527af8a4b84942816b0eb6170430985590c4e41f4849906b03c6444c3bf84852d990e1e02981370c2617043ad91e9250a05ac2ac862703be1eac83e838721d6518c64a90e289a3014c09b928502821d6cb8c8abf220e2cb42688aff0a4e0f642a6d73b15a5149e0298137250a0504b8c8abf220e37f459644d1882e073c3dc8de3176616243d092652496214c45483c907b20d6c0f3840115a62874173893e870f077c849413780a6184c268854d27de1fdc09b8af317e233941ed8652826f014c30984d10a9a4fbc3fb83cf026e1ee42e08527029a14fc8d0948318262ff43078f4f127e4db406281e710ae45d49068387116e067c35c8a8d00d60cec6f98bd08a9b184c79b84d18a9a13441ed81372f42014cbe285d517e2194c85d8ce48bab153426883db026e5e8402997c525ba42ec030454dae3213440a683db026e014c3dc85c10c26153429f91a12906304c6068bfd0c1e15c45e88f4f127e4db406281e710ae48341c3819f0d7201ac6f9454da642014a29fc5bf07b630a46bc81cf1cd51346579971909a21f7429344d180a60e3e9908b2c826f014cbe285c10c261564313838f20fe1534966915b23e211649b58d39121e25f43a887cd0a12554401384d1026e2f0a1c7c5d50b82014cbe58f1511fa0e3c672865317e10e3e2e08a710aa223f40a685bf2f96014cbe287b90c260e3c8d09483181a26fc5fe85710a7e2f4439b87cd069e4ad4a3e893f26da25045a48e2a871f05342e080531e2a5f143098c2915223d9c7788cab1a3a02f4424853f11361cdc3e6838f0a1e0d6c20548fd8b82014cbe58f15182a2ad447e8af6982b17040298f150a4d2f0e339847d0d5612ea2eac3cf07b62bca293cabf09962cb2030cce524ca32ca029c06100a607c42108801024e309c3be85c10c26156431381930a4e16a2030c05303e2170421080c100c20f241e783d90baa15d44008a572bfa2f0a2eac06107b60f2402980c103e210844008e4f157d018602980c103e21704309842100c215d40c58c1510021df485592152bfa3c1474d85d50da63e547eb8fbb2046357c5e84c1580a60184309818b26225ecc0f8842110021df452a815a80c3014c06086110e3217043098e8f0a9642ac90a806103a61e6c55f925724ba44ec4a08849181a3054609932f0c422f441f18de680c3014c74780c100c22ff2747c05303e2170430985590c4e10840c988010a4e54ea104c2091491226620988988f6b4cb4127471f8d4a1c7a37ac7b50de93a0e33b94f09bef18748c948e78062239a328c3790ca1159e30585669b1b0a0c9764d31805e422a41bc4e9106d316610d937892bb0e6cb4542a7860e0a9a472c60b1d3921960188e988bb319f474745878b8a36320fcc04b1d0504ce3ca8611082e4ec44b0919d0f86316431281cf0ede23942c388f909c225744b3886503f245d40f5803305ea02742ec81332c6257d4b894c61804a4c7a36cd61d0db109961f18264901b0a0c4064c598c22518260bc3e92a151bae3d886ea8ca309fc3284b058cfa5792577d1110fa5159e2d985668b1310642c4489f82a257aa030c053113e15d40c591a903e21c6430985c10ab210847b4979d0a9653ec0938f051f2a175436988010efa5d846da8e9b0d5e01847dd8eaf1fae09d45e84adf824e2afa44fc053235210840938c2700a607c48d48f690842049c400889f22752616369927291fb105c3b7962d091a109c0a088b92bae5bd2199d523059e0da467983328f67099c1de46538b7e073c9f384170e6e56cc8ed453f8c26170431385592aba35a451a8df703c2063c29f45858a2e3e6229fc1cb0efe34c2029c21700a513c60c590e08997105c1e7922f20da4e040a088b90b025bd448a8c6086230f3c1ec95fb187103be308916527223002029c05301de0c445958b2d15fe41d4a43431180a603bc1ed83111b32499468d43118622520cb7e821118510c4668e8f1904222ff2077c05301de0c445958b1715fe184410881d30f36495c55f8c5924f242fc453919508261ecc8cc8f7d099614fc20081810306194a188c21100a603bc47e85bf07b6184c2e086110c6213c42c281d30f365bf492b925d182627044df88b7109249e42168be315de2f442b88c0d1a760c4460a83870c420a542c381a68b0b) (q (ReplayFast.packedGroup 6 0x57ec3be942b17f62f3c1e287ad07b209ac2668c190ebe53bc2a081410d8222b2470c8b5116e229c8ba919d030922b68508c0a830b5adc0c2485999f64d14622480587b21e3a3e2c05308422f942ea438d8c2245d444d919d03da1efc05e86f714a608bc878838d0ae60d6c93647998ac6032a3c1c0530e7630823b8d3b9188d1db61ec8c6a8e8f200c814473ba63a01ea35ecd211a3d175e0298d148bab014c6ca45678d4a097c0a3871c8acb1e14801454da8c60c5a29fc793099a52dc644452795da1d1445887990f2e1dc43c487bf0cee2462268c7eb0d9513363d785e72f9a17140b48efc88c7184493b40bfa3ea436a03dc42100a601ec10e8ade80f702fc03d80f708c64b04266860507e24ee4563834f28ce5c3c96a938c899b4b0407b807b00a62bf40e987a1290e10544b088a908020b0cb87932b15a1118e03d92c1017e014c5708adb0c0a4ee203dc07b017e014c59283f128ce4b0407b85f903ba2cb49fd872308c62b4a24cc5c32ab501ee05f842115ce01ec3d283cb27f64b04a3380f70e460774231c2e12e1d04de17894b8817f118c05f81370c0a4ee457f448384d64462231d2c1017e118c20b8abe88c7118c8a892d115e5118e02984212582087405f8aa7157911867af80650efa064c52a87a5040a056c72d8329163a08fc18640bf817e014c212c421071f07cc24140bf817e04dc1c78abf126a244c45e890b267a24248ba890711b618142db82e300a610844c18987165a2bfc50094b923c61c6c05e80330282519c7af85e90bee2c6c6a48af3195e2a340658ed90b862c4c95b853908ee46bc58b84cd0e1a144422695c70d8212621c7c0bf29a62afa09bc053164902fe5968abf00f724cc029c053084201ec05f97370196182c3dc8461071e105c8568137127e102457f413780a6108403d973701960e3c20b90ad08c2182c2d8813715fe2bcc2c4924b24ca426c1ad83c907b2327c11e8ad2871f1094210807b017e5cdc1c7446180a6108403d80bf2e6e032c30581cf0f72118c20b90ad09a224fc293853f162e0314230833b0a9914fe2109737130e260c20b973b0f0606a40ca8b2315a62c4c36886c12071149e029842100f65cdc0658463082e42b42b244d180a6108403d97370196118c20b90ad026e29ba231c425017e108403d9737272a2cb2212c05300f649840654409882e073c3d08589152a45d44548c568117182c3078d6a80f71024b8c80bf0c2e014c04585c9084a032c5fe81d30f42521c4b08a5f042e304c320807b2a3910960459719017e04dc5f889c1137e27d2045c4092e321344b8c813717e25cec29380bf026e5c642128bf10c2e014c0658abf070e1cdc83e92e1181a154c4df89c122a202040d491c7187e584488982db0ce6022c2314527ae32109409b8c0d137e27045f880bf03520204591442588125c6421284d1957e520c5fe442580a6032cb8c8abf07b602fc09b971917e2053c30581a9039a5cec9a9806f17a1102605f86170a4e13440e98425017e185c3fb93ef0bae5c6402980cb026e18bc5f88c0d157e4cec0a783db0ace4ccc3e28bd118ce1a14204849507c6304c2a8902e89a35c6421280bf272a2ff2212d71918510e1e30584d082ab3734b0e9068817f014c21083870c461dbc21281cf0266105cb9b80cb0aae182c856898b131202fc29f8b00817f04dc1c3842502661084b9b841700a6032c8568af51312262c30581cf0ede4544b9d8ca715aa335457c8ca108c20f640c0818302aa02fc85890b32346206439d87470d7a1e7c480453f8f4216249ba8a95126e23e48ba88a90302060c05191e3297210040aa82e70dc110962129719184d147ea418d1a884b0e1c0298611084a172498e8217031653ec28f83c907b207145e681410995147e02989530195132e2d887430ad110961c380530196254cafa841507b2323c212851f15a5109602980cb191e15921c3c421070e5cdc1c384cb263a309a1c3c4cb084a182c1c381cf0baa2caa1c3c4cb184e0e1c29f84cb084a179410880f715d6080c10295f10bf205e42d385530fea1c6c595814f07b65e6442c453f88421db4b9b853e86670d2c199476d8a7e073c212860b0baa132c59545d5829e477c2d8814f2e4d14fe26592dd184d132e210853f2e6e132c29f8425191e17543be8aff0ca7073c3a184132d6e22b40a9895106b60f2485f902d07811756212853f099607cc65144cb8a7e1084b9b853f039e18942128c8f0aca5cec8a88c8f13022b4c2658ae28acb04dc57944cb87b20cec58884ca8a7f10943a1860b0b6204dc02983870baa17240c5853f14be085c2b292cf17e117562128c8f2e322afa2b2cbfd2d6e53bc4ac814111e645e40e1856501262fa2265c74307b217542d8874322fe05543058557085a132c45a88b70ee21db484d919d0aca507c907868128b117561ec86c11f0e10b2268c14f07b6134229fc20d2efe0f9452b44d1a30e163cb744387870e108440088731851132e965878a870f10946cc8c8f165904de02981372132032a09bc137079e014c1c34137826e132c30b84d10996185c09b85c9079e014c10688050c82032c2a9874b14be358c6bc966329f631ca265c053026e14fc1ba8763099608347bb453f86ea590a265c0530196182c969952511de17744ab9275184d04de29f84cb00a6032c96988f510ba) (ReplayFast.packedGroup 6 0x1cec5e883f117c50c460aa973b05720554051807b08420c441e583f113d227944fa4311857205540518935122622f448391b10e7601ec213842907920f647a48bd12e8e062c88d8c72857345440aa41b999524ee46464155814624d4485933d121245d448390bf0c0a16dc03d81b9057205549939077082652e48f191991efa2e9c1ec8033028206040c183390622027450c8a17187a2044407935d035e20e44118ccb0d7203a44d7934a82ab06e40aa8cb285730ae40dcc15500f6062c0518935122622f448589151212426c2db83cf25a24b4c2049777293e105c0a084870372032c2e292410c361cdc2b9878b088e1dac52a8ed91a39121eafd841f1a2506e6029842117ca10840aa80a325a2102420b8935122622f4bbb8a8d079e242c48a807b00a6200c6ed8d1f1ef240a43a281b9166a1e22204c0a3126a242484d92d3079e055403d818b121624548ce9175120e46c430285b70e76014c21080cb0b8a121ca438d2b23c610240a0861b248215cc39b84470f161dac52a8ed91851121e39d8bfc88132f94615438daa8e38320aac07b02aa0facafc82612c121dfc1a78091081242dc6d3806482ab121c3d5838d02aa01ec0c580a3084216042c4841719ca5d843be8fb30e5229542e84589926a241c85f84210b16038468885892ec23ecc39485d180ca149c2e84589926a241c85f858b01c210842c485d1a30a0fc461c4589acde37046724581926a244c45e842106720d2c8c283f1085210b420b83c9159230f2293c2cf2a46421c1b7906917424cfa246c241062d121e1c68155014601ec029842110124bcc24383eb0919121e029842110124bcc2438ce4891b58242468133142a1022246c3eb2c12286c2044487926a241c09984170fca589cbba8c3b19f2490a1c6c155039e01ec0c580a3126a242c48a890922ea18142db83cf25a24264a4f81ed082e050405e838d0196171430d9241083e15cc39b844721e21e2c3b58a551db2028c21089d707960fc4639441f8b8a336a1c6c1550146527c0a0909900f6032c2e28cdb00f6055484c80cb0b8a014c210880925e6028ca4f8141126a244c45e8a8d06724b4420b83cf039e24246cc8c730e8a37d41f8838d1951055639d815517e110261f5884e82ab055403d818b014624d4484909b22ea181496984092ec21df40658a550ab2171453b861b1b6a1abc54587290eae4b34b14899d090e119400c8f6e8813028c49a8913117a2a34484909b25a60f3c0aa890b122a45d42db873b00f6014c21088070196171420f947d0e6e1024920936d0282079c5f183f105e22f441f58fb4883f1cec614440999fe421a0aac15505731cec5f8415580a6108494780a3079e1cec1fb85b702aa487461341af812244320aac0a325a20f3c49a890b122a24248ce85b70e7630ac4e289c7083e149c94c40a380f6014c0d787830146055415c848d0b02182c2048d148b0302440c588bf0195123602982b90b0206bc3c180a302aa01ec048818b117e12343ee8421191632744218de30c160e944298d5a8b0301ec05187e102a9123609980531a2e362430584092e56329a15cc0a32e76055605181af0f06105c3ee807b00a61084246858907920f3c5058a0702aa32c46f193751766492c429858106720d6c1308ab90b321dfc0488cdb057e0ae40a0804d0d721a448f1936504ae1ea42fe8737100e5b543e8415580f616241e783c9035e1e0c0518053141612343ee8421100e0d3cafc894b0ef21dfc30d8155012212342e2936d1cd9162603d81af0ba21e0a246c13300a6337c1e787488147194c0d78783082e073c3b7862300f6014c33c89f3091a0f644ed89df18c6155c305875f188a1e846f19375126e162420488f910a606040c188a9014607b40f5840100661b823afc1af0f06194c03d8679091a0f6402989dd13c227d2246c07b035e1e0c3298417039e1dbc0299265084e58b42468153117205e42c081410e6e24541f290a12452216233cc41702661f74029842118da200c1ec83e52055194e3c181af00f6014c32985d18e92105c0e7876f00a6468c213962d091a054c2e8879f0f3a22d445b85810302060c0a087370fca589c8ba8b9f0d4207b433c8033013a49043af9099141228149cb475f94d229ac9cb4749882e04cc0e7805314fe2a0466f9099270248bc0a98d890b02050439b85c50e9247d46b94653879e0f6461b45d5a75617ea0d7c07b0ca61e0c2ea95fb0f4a01ec0298421024e06bc06585b10c1642643af8c6b0f4a4fec394806500a6108419d83cb13a233723afc1cf0ebe014c47088b722ea07ac0a0876d0316217c61b8c4507ca104c5648ff890bf2dfc0c5885f19ba1b041f290a11ab91d7e02992cf19b906be3d293fb0e5201943be818b14aa18ac2ac85c51db236d40b08167036206bc6c88ac9078a09a48fb8027259a58546c281290ea21d7a3e2c05318411d7e25196288deb1d4c7d9861d20d641f4b8a86f52ead070e08b81130385194e03d805308421f143af81cf0ca6365c96795fb2856345c63692b30f26104c1ec835b1219194e02987c50ebe01ec1f2818b0842175496795fb0efa50ac52a83c50f261eb413584cd115a34542098653084e0f6463148e1885210b420983d9188922b63088053116e4674a5b8d0d082623823afc07b07ca062c39d8053084226f46128c23259e))) (q (ReplayFast.packedGroup 6 0xc444258c10868f07f48a880a317f907f6029807b032e1084051821d024e0cc40fe80a317e10cc6029807b032e1084051821d024e028c3e241fd926a244c45e890922ea241c46d860500a601ec0cb84210146087403f83db298235540a68f97031a2a342c6900703ce07342ed833900d602f484388f1024a03ec5fb40a380a6108403d819701460f64198877d07460194500871b032629541a38935121245d403f81550c0a4b04a338cb319a64cc48f180cb028207f476c8ccf0b864adc66343d981460d1c0aa807b25820f6c03040a3a8ce17a40c9807f01461df41d18a55074b01946a440a380fe1084029807b28ce17e440380a319fd0e1e3ab939e868f0d1c029842100f6065c15c833114021c6ca3381db039a17a403f85bf07b63374bb2814d2a4a032c0fe8d710c1e07ac955885310ae163c46d89150f16384439b84991ab90d1e02992c11a2907f60fe877d074601940c98a5503b617dc2f4870d01b614447d68467023e5c2c8da826900d2165c76c433183261df452a80530842280403d819728ce076c2fc81cd258201fc1ed95e708c2306c72d832b163a02f401f804b0092011c1e382bd219e1ae49a680cb261a215cb2842b9a58206be03d80531b2a520c68a418d926a24248ba8605244a01ea03fc07f00f6014c2108809032e1a6203fc07f00a6108483392c100f6147c6cc407f80a61084404807b032e1a640c6807b07b624d448988bd085a0ce464780cb121246748ba8907114e181402984210326419ca338185258217a40e685f903d607b40a080bd035e01fc3cd93910f861cdc37b8ec127d215e49758a55088e0f1c134826b2e16091c2348cd880ff0634029807b0842419c96081af126a0f6c48988bd085a0ce4485920d0b7e03dc68882b92e56373c92d96f300fd0ae6210805300f6065c0c68c8f01960f6c49a8913117a10b419c90670c0a519c96081af01ee17a40c289072362347451687e327ba212c38d847f2cba38320d7c07b07b659dc030418d80a610840d7807b031a5bf48338c20831b014c210880925e601ec0cb9067043a06320d7c13300f6014c0d794831b2906be8a885d68267014c210880900f6065c09981ab1ef24c4c10e413380a604cc03d418d9a2e03045fd41338266520c67086311b2d04ce029807b0266345c6cb91a12582308a099c07b00a618c46588ce102664b045f74185831a076c964418380f6060639b875b1d6e032a0aac935121245d4302807b07b653040a681790f6d028e91c8737070e032a03fc06b011201fc0d3954d02f24e3a03dc053084201ec39d80a30c0a24d448389091226229c8ba88bd02aa06040c194b923c60504afd92b306b606140d783cb0572104c1ec42b9830201ec0c295fb081106be1f2818b0efa0f1485095fb084250ac3c9949910122fb436886d3084633420c2c155030201ec959836707ca062c0518935121245d43028183297202f40d7834b00f605540c0877d2566028c49a890922ea18140c194b9017a074c8ce8907114e1cec029842128561e4ca4c92eb0dee1f0c6134183830201ecafd82b90146060c1f88c468307028c49a818300f605541f2818b03021df41e2826b25660d9cb0282b912124674302805308420f2c653853f2855060e0aa818100f64acc1b383e50316060c0e780a3126a24248ba860503da02f40c281af8f4a128432e8d84830b028c49a89090c0a055403d83e5031606043be83c504d64acc1b3960508420ae48ce805328561e4c26680cb296e346a0c1c18105720554051893512124674302873b00f6014c21089b113662f141f88bd903160f943be92b3078a0d941b3826904d6584c2508bff28561e4c26694b717f106060aa80a3126a244c45e890922ea241c45390bf0c0a01ec0c28487039e0cc40d79327082652e48f191991efa10a4019809d028206040c183a515720d6c1ff83fb0f46088c17382c913ee51da0fbc61d2b4906be03d81850146121c0e78935120e42fc1a3841703ee05e40aa8091117e1084198834f0ede242c48a85b7035e1ae43c380cb00a6201cb98949f0282158c2389046868f0ae468e4331830a0d1c0aa823d066201ea1ecc42905ce0fea198c0912e61061605182b9030a0f6430287710b12061624381850572028c49a8913117a108419883cb07e2376c21343318146121c2db9077126a241c0c282b902aa244c45e890b122a01ec0298421100e347420b87e52c4e51f45cb842b0e36038439b833906621f4c6238a2d0e121c0c13e83e525c219cc1358fd4830b0ae40518605090e120c1ec8185277204cc6244185890e0ae424183d91bb6028c49a8907121246748ba88a71896061463a458185c60b9c17a82f11fe2415c7e096c90d2e30d2241c0530842028c401807b02aa121c2db907707ca392c0c582b91c8224d448988bd12162454a4f84270282105c6ed90a11a021b043c7878920661dac39b86bd078a120c7c244878572028c49a890723621cec5fe948718510c465ea93b917890ae615c973b02a90ae61888155014601ec2108487082e0ae42c083cb2c3a0fc40c583e5223627b44fa458185720c442438417014624d40e783f702aa0dd448988bd1216245448491750c0a16dc03d805308422024a4f81ed0066062c1f2911b06c64be42c0858987b231ca2c0c42d20261e2c7a487431129121e15c84098146) (q (ReplayFast.packedGroup 6 0x7260e48971019507260e4966b03f907260cb85c10c260534a91955d0e6e5a7a0adc15b194a07241d183cd87d20854b4243a382b62c920e4c17f02b701840ad87b9127e05ec0e483a30ffa52ec3828afe87471ff4a5d83a315ed07263fe86171b9a4824384801b0eca1ccca91417bae6e068a0adc15b02f60f3410c801b03de182c1fe8ca7039231f42d78e710ad10f663ca876f099616c43a1814110aa4f6499443cd95e60f340ad418d8c221e543a2818d0f810f3600d81ef0ec605c40ab94cb1e450cc60ab860b099505ee0ad8b2d07fa32a20adc33100a6074440081a31a9618440ad80cb02ae132a0adc61327d50186030815b02f60f3461097b102f50f363fe801b0573065c15c43a3803601ea198c053197d05ee0bd817e83fb014c678415b80c207f40ad833119b90d862188347885e3de2198c06103fa056c188c1af1b250ae60f78171044b053c792415b82b62fc40ad81af184d056e1128ce3042646fc0e6815b24ce07ba0adc2132a6e46f49c985c102b6067c8e681c8844b06bc6538213237e07340f3939302b507f60308053197e07f402993df1a9507f60298cc31a9e06be3a2814d22b225044248f5a80c301840d781fd044a308410583e92d0a3292112c061035e05fa0fec061035e2c920f3d52503dd06be3dc893f035e079c02994bb180d079e0dc80cb297607440ebc76f00a628f45208cbf23220f249f641d180a635320dcc20d2976014c51e8a41149106be0d187fd06922afc109843c8347014c585413384263de2030c05300c2324409989f115c227bc60b8be082670184653813317c6014c6488137a2be01fa099c05319222b9c5598ad904260724a9b85bb129230b48d4819e80c304dc030817f02662af45f78c2317f6118c4ac83e911e64b4c0f781a3042a49c20d1cbef17f6308c3a286368267064c59283e92afe4c5410596090bd203f475e813300ca07bc9b8908f0b56068c6cb8cdf18da1dbc1e993ec8347182c0d18795295230dc662876f0e86207a0d1cd19274a33820cfc3e71e9905fe0298d4480c304dc0bf8349033e3094611806117dd067e09b817f069247045948af100c22c9a0bfc0531612014c98e8c04826f04dc0bd817f07fa067a077d35101dd067e55b8ab51582118c0c6c95911e64b4c0c1c01b03dd05fe109807f237e07340ad81ef02e21d8c0bf952515e905fe579874d27fd056e10995e701fa0194a9b91bd00fe064c1a485c103ae35a40ad9453219e55440fd830d016a0c5c192870b0ef20f1a0bdd71902ab014c6034137826e0d249c983fd15822b0c55a80618ede1e54167840706de0fdc02980610e8a106c8cb88af12a2437c8d887df0e363764b338fef04c2557c5d0413780a6301c029915f161504ce2e28e1f26e101fe10c83e903160624bd98c6080c31d14030407ba1f207ba030c611249d014e030805300f6065c212406182aa014c03d8197084204cc10e806107b605fc3d2817b0c0a24d4484891322ea22f421692e127f61ca4032807f07e226fc5e897950ad60f8c1228bfd026e3cca03fc13300fe2f8a0bfc15500a601ec0cb84210266087403083db02f6181449a8909122645d48ce88bd085a50ac94787931eba0f8c0bf83f1178a31945e9417f80c2014c03d8197084204cc10e83db00fe05549478f5d07c650ac0bd8605194e2f646168c8f03a6212c0658d410b862f6a0bdc053026630820aac07b00a6065c2108133043a52aa099c06100fe01ec02984210326519c0e685f70bf204cc3028935121245d40aa967f1ebe419c1e5806525c20fc454b8d6d087607b462d80cb017a11946fb41558266108402994670bf207342f492c1100e05540c187d482ab014c2108807126a244c45e890922ea181403f807b07b61d1c0f6842d07c616040dc41338842014c03d94670bf2064c960807f07b60ae4b3f8f5f20ce0f2c03292e11ada175c4b5842d026622dc23c80ca82674b3403d83db00a610b445c920d122a35749978c6a81471dfc6a34061826601840aa8bf1026601840518155835624d448988bd121245d4302807f00f60f6c029842102aa4b04216877d27f63d7c833819328ce29543918065039a077421d81eb03da0b840658141017a0e1c9a6938329ee3202030c13300f60f6c0bd8061236e05fc72c8bf482ff04cc0bd8061014701ec7cb80a280c301ec1ed815500c105ee1fb92c117e2028e03d8133126a244c45e890b1212226c8ba860500fe0f6ca608a4d0c6205340c69655151a05ec0bf80cb200e536c0f381d10e7a0ce414a802b033e0bc41c5822506c2225c40c89c3014626b20cfcca7185a028e13080a28267014c66e81a30356067c029813318424fec39480650e461c6c3be807f00a6064ca338a55039a0774a9282e101960e1c6fc8ca5035e0cec63580f72e1d06be03d814d0b7e0f6c029842d079a432445a88b71172163446d917529b607ac2e78d5d1afe125c28c41a3835e067e02992c11841028e2df889d241a536c0d1819f0d7205e403582bd045e4db41c58599227101fe03d819700a61084051821d024e0cc449a8913117a24248ba860500fe07f4970807b07b60c443d293fb0e521c9c0328347266252e421680cb017a0ce4b638eca862307f48a88331126a24248ba860500fe014c03d81970842028c10e83db068e520c8f193311eba050406583e30a06) (ReplayFast.packedGroup 6 0xfc45c28409167d109e1908fd8884b0ae49718bb688372e045bd8419172510263828bba87e348ec15cc2b9176e085c7bc42b987e20ae45db83fb1c0a0ffeb4e83e103550fee38a83fa87fb0f8481443fb844a415a1f8cb41255e2e421d1d0572ebe411a198c2a11fb10b0619882c12e023532198cc07185210545fe42c1882e106467842b9970e2aac5a08bbd128a2efa112cb6503132e8c37c8bbc82ff0c84a564139a1ba36c2077ce4909f21c62061c65b0cd21c4203dc76f0f2a321a030c05300c20b8c03d819703061ee40618e651cc204e40bf8171121e25f42b0861b031232f450580ef23fe011c26c881b278a46d409d8fc1203606e42829131208e1f2c01e874f20b506e61718dcd20ae2b34a49417f8272030c03d80611e4a053c0bf818919b905fe02982b9197504e6061818300f6065c03082e3029a3c940b8861b027203bc023816d278a46d409d96cb159a4ebc0adc1171ef103be1718eed01de5b6c1a8957282730184061807b032e05347928171031205fa077c2e320ae1f4c17b80ee8187030c0c18cdd00a61ff465f413785c641f43ec86f129f1030e030807b0306030c0ad8139032e05c430d82e303721f243e681371da2011c28284f7236a164cb14413782b60184171807b0306030c09c880703725b6c3e687c9032e05c430d8d391ba653f437496c91bf2079c00980412ab616642cd82250662155461f80fb2e3a0494acf843305825e3c06281371db90cc63e687c909e62f5c202837b08665352112d4fd1cd204a421992c483cf05b48da96b88373060c03d819702e2186c69c806105c60fec8ff804702da46d409d81b91bf638043d58a632c36046401dc03b1ee906e61718e4329f206e41f88bd68373102c863415b80c201ec0c180c3029a06e40f38f0f029a032c0ad8f2106620bcc17a82e90c3a3c1c1d190e683cf018403d8183018604e20dcc2e30c3604e4787822505c60bcc17a8f071d6a4e0c99a934c82730d4440340c3832e0b8c30b87fd018605c469c813903ce0fec05e91ff2f96014c0dc41e7832e05c41fe81e7032e0f541ff8edc83cf065c0b882e30ade0f540f382f707fe3eba0f3c3ff2049030e30b814d01863c3c0f380cb02b60cc61718f2105e60bd41748f0721ce3c340249335015a41f4b0d41e785c615bcb7a8f070f9a0bcc79040c3829a079c065833102b6030a1ffc34f07e90cc60a681171df5030e17190e70662502c06180c527060b2ca7a83191e3a3c7c73d8f0b092a4b920f3c2e30ade079c1fec11b022e1c621fdc2e318fe38ac6fd83f18f561bc21eccedd1f5e0bac7f242259e421f349a6945127063ad41788f0682b71f343a58f22827317042ac86170c4e1f243e696531c9235a409c84f502b5079eb7a87cd0661060e1ec822500f6060c15c8061003633841a883f117de59ac0f38cb087e3083c21e422587b2060c03d819700c2014c65e818902e2089465d43d980c201ec0cb8183029a3c94188817103130b8c2b785c10c26458c0f88a710232048c0c443a3aade3c320c1c07b0ffe065c0c1880086633c1c79082f71d69079e66f879517de073c93c8ccd02fa1dbc1a881e707920f9c455966c83cf05f40e78cdf0c22065c2df876f03ce05040f5885310ae42fc8d8920d27864f7494580e10e364e34b3a41e78c32456c662934f186e4e2c95c836f1991075eb298d0e83733bc4603418da52e093c02681c080ff55f46a8824e80f701fc4dc807a83130b8c0dc41558f9a3b4209bceed1d8a10d41c28e2b0f9a3efa099c7ff1ef1022e3bf8a5080f701ec592407f82fe01ee03f806102aa01ec045939b2976073c62c801b03de425458b408b80f604dc0998a5f003607bc045919b07b2338a09bcaf30267073c00d81e680f704dc3fe94bb00f604cc55a407b826e1ff4a5d807b29761704b208abe826f075c00d8189026e338c3b182e30e2a590ca6c8cce826f063409b8c268313006c19882190b92150c032818917e10cc60f782190b92150c0328331074505ee062817a8747062461341d78036075a1c5cb2b0df22c5a0ebcaf303de182c0ab84cb165505ee37c8ee882ab05ec0aa41d1827655aa0d1cd4b0df234ba0aac07f02aa068a0e4cd27089e34ba0aac1550196014c0eb8c06837338aca7e965321ad05560aa971f00a606e46034155841a05520add0eb0e2501fe030807f1b2a07445968ce5003607bc0e7909514be35e203fcce500c201fc6ca40efa9363f0203fc15b03a207240f7838b297603bc03f8c2a81df52ec3a5815700fe03ba1c5c1571606074ca779095165e316458c41c983a22cb461494bb2f6606220adc1d102b64704614415ba7262b0a030c06102b607246408ca51e9624fa0e4c38b02b6072466e81970307060c00d817104363bea0c1c14f03050e2e1f8806102b607241c583a307f60d240a6817d039e3bc4b35876f2d3e40f405e8d170e6e211c42490bf236245d49e181eb25b6038430787df1a061c6c3869427271a2ed21fdc14d02fa1dbc81e8349108e212485f91b122ea4f0c96d82cf01c248621f8c0611e96056a1c5cce500c2056c0e483a3029a05f40e783d5035e3bc481e8d97017a21248ba889b069207ac3078d750e1a0c5c117838b07220d6c39b94272cca43c21d1c01b12e207ba0e4c06102b607440bf8053039232fa0fec34b059e2964b87826b0a4d)))) (q (q (ReplayFast.packedGroup 6 0x3bd424187b720a5120e02a84cd208e40247e082870f3e155417183030a2a08dc7f8886901422cda230c10d1ef10bee82b84831dda0bec29384831dda415c23082fb85f64132230c4610b323aca230c53309063bb482b900905ea20e4230848909d2411c2569053052a162e2f8875f1de911862418eed20ae162c23048399dda00ac82b900905ea3f0414395450f0721bc41891231dea17c60878f788907415c2f8811b0206044c8268ef51d66120cab783050de63fc48298677092e5e147ec8299219a411c25f84e31729120e7598fc109060b8c1768ff1015a0c7406f90590096239c82345f18996402482b8eb30f0655bc7f8883920a60a542f883fa9073415c8048eb30f0655bc7f8804907461a44421826f05224d84814837507420e4cb70905b20363c9409a88391dea371c6dc4843a0ae40243c1956f1fe20e8c2f88ef5107341340ea8ba30a6e03ec5d447839d66402482b8fc1005e0a1c179897b10de209c1d1878309121de240fc32b1de916262c48fd8903340247f893af2b7d1f966d8800320c51f8ea74886921b222043f0c0ff1de91f462c28ef48f3b3acc82393cf006219ec7cf952f1b591b9e345904d0e26504c373943b0f391f161438da100aa0fea3dbcfc10cfa3acc02a9009050e00bc82393cf1f3e36844108829275e43d4482905f1b5a1e8e7ec832720b11e7e7e090090d1607e43899413208e1ba482c86891fe24ebc709958888db0b8c236479d992e14dc64d471f8d461b0c4829408828f3d1c0a3871e8f0f0c947ec4783a09a11e43bccf9f07f51a3e13a83191fb1120e7e08eb31cca14cc3c190470096120c0968275051623b425884a51fb240a4aff83b70772447a241c6831d6600bc4bd886f10e2209c48284830d1e414c24b8d8d0d863f64350877889073acca02848900ea015402b84828f073f043418eb30922138c4328a03119209d44978fd929e21de619090588ee30d04446888912464364164864b0c9e1b0a3b6c02b10621d1a3afc02b22465ccc7cf47499dda3acc34a84890e921d3e7e082eb18823fc23a4ceed09423f0401580c7105e20ac41290d90e923bd418f90371fb11d266208ff11f823bb4982888104ea1d223a6c09f0dba3c9437f803321a91d2621390588e8f209c063800700e91cf6776904d0e765694752473b89ca00dc33c80d10c9619ec415905321b24064adc8ff08e0b122427446e18d2e0c1c70b46bda0b2119c7f846998bb221bc418912302163bd233cc03709ca51b40684669852a248c4128dad00ea3e7c82c865380ae191e89b8ef48c8b12242749057006e413427280d1105e20ac46290d908a6192cadc95a51fe113a601b82f509d220dc86880d08c6f3bb480480371f8255cc14382371b4221bc0038e188c630c1c226975b097d188e19490588bb71394aec45d7863e3bd22e8c09d20be016c76945cf891e114a2e4cff1013e36c22cfc59f1f8116be04f80370b5e150c415905321b2164c6d890588b773bb401b90091f8255cc2cf886f1062448c77a85af021641322d7c2b901a1167e11b85d904de09c48298fd90d16489a2ccc11f1ef1164e35382b12349162e826802b03aa18bc17a868109d203444158833106a207483c90590aaa14542918ef500aa027407440399e4a00e47e04495852a29747f8802b092a19ec6d68eab124a3f6441393050b130c9477a4039abba00e41ba859f27a9150e24785428b030c8c77a455381a2434ca78454389ca14fe33d95d88a3f0b8c69844a1813e027425044cd8d2a501223cc4970922414c476904687f73bd40808f78858b04747bc42b989ce139482b9767208d07565db82c503aa11e49f7951b0aa6184c088904d1dda13345d141d5858a075480482b91cc239941fd87b90c2e1eac3ea893f0fae1a4c38990eb0dd2078c7618c8488f30b1423c8eed099704447bc4479858a075415c84cb08f22e8a162c2b9058a171c9f785532b525df41fd42fb89ce2e8a162ceb3058a0bec776446d8e261ba49d742fb85f60e8e08c8f7885f7458c8269431208e12445cd42c583aa0ae405e82c507f61ee430b87ab0faa1f5c49f869321ae3a92162ceb300560b1415c41d585720bec08e81210212044c0f8951b0c8e4134776859b07463a4c59c889103a90bee17d93ef0c2e0d2c1fd42fb85720bec1fd87b90c2e1eac3ea893f27d61f5c3498c411fe211b47e082eb1dda045c08d864488db30fc75982a721b6526c79690291e4a414c0ce93cf15450bee75982b907ee0b8c28f8eed022e046c08180d705f60c240f8904d1dea11b47f89057208e0284432887f287d147e1aa8eb30a3e149e0918f788a3f3e0c23c8b95154a01bc5a544cd8932139482b893b208d132e16780bd058a0c3401b95cd208d0b1617183f7059e3fc404f82c521ba031a257c0bd20ae0c5c2748460894331a477a449989ce13a48268487895e411a241cef5063e3f6223fc3b50b5111e68b183a3209911c682c846786523bd2163d0f521b2535c16282c71dea001c32786df04be44dc82c4461a1b6411a216cef52c0e3f62214d383208d109608895728747139c27283a2883757147ec42b985722edc1088f7887e321dca3342b9857210941f886990c2e4fbc5c893211682106c55596fd17162df4a4b85dd10c50fc615c83f1085252cc368842bac2e414a214c61727dd102620c8b8687e3) (q (ReplayFast.packedGroup 6 0x20ac417881321b24e147f895c1064e3f6413d8dd108cd002682b900920b253c47a38e830c9a19fc7ec905320b61ab414f8a0d261e59e485786cd20523c941ba901b09120a44004802c8747136417a83a320b209661948ef500aa0c9c7ec827b04b10e8ea788f471d061a047ec9053208e1ab414f979e85f7415c04a8eb320120bec17197d1015a11e482683a30dde0c9c1708fd908da414c26295e11b190e8e7598479209a00e426c905907464334137847f20a619dc24b8dad123e249487a88e91e8e14f42c4447f84de4eb414f8fd91e8e11f687a888908460d1223cc0ad1d6600e426c84fb208e0e8c82c86ef064e0b847ec8f2920a611b634893ad26ee51fa1d1d0470d023acc01c84d90746414c14a8457a79e4484216c5251b590e8e36b80310d02110c01c84d90d2238549d6947f053e40a41ba8fd904423d1c352887510fa247448b8841118622cc37d845308ae1c743dc873f09261584304905b0ad21d9c0ce815920350bee0a38b648573402421184391921051e06d8038812b3acc804803909b23f040178287012a051c776957302bb42d40684147a0123f04143802f09b21404282904d208e1a242488a0308a64ebc46588291f3e01d477a80570f0d025601c84d92012415c7e0868305e63acc017828713f621c440e94f120b221a486c90f5028e3bd402a8db9012a3fc20a3cfc120120bcc7598287005e27ec43490f506563e847ec4095864e09647ec4039812a0b1401c40c7a64a175a04ac03905f6031c34b80430572051c04a8252828f031c23683a300720bec15c84890e7a411ca0c85611dda40240a3905300861a5c17183011fe2027c3b8826f05263a0481483752dc20e4c792901b006604d4216910102b90ae62368eed074641340a39053018e00e486d82b9208e123c5ca446d8746051c063803905f6181c04a846c8747166401c4147818e00e417d90191b76569c7f882e30616411c7768147209a1cf424485ae828f0bec06380391b760c2c77695a7208e00dc25b83a2818f402401c82fb1f82031c82681471dda55cc01a8479208e569cbb3905309121764144953f10de21c482c8831120a448c7e6864688f33f0401a82fb0d12139433c80d1091220bc436859e88db4134829803905f65d9c823848f1735051e2658038818f3f048048039022a3bb4ab98035018e12dc34c9052818f00e417d81152ece16ec823403985f63acc01c80c7060e07e47768147209a11fc2448631208e4334155829920a6409c7ec41f98d2e0c1ca0990592ade181c08d8ff1020609bc14c904d0dbe3bd42c28fd8818f00e475982fb1f82051c82681f91dda1284063905308da12243a490470d12176a063ceb3028e41340fc8eed00720bec2508fc10a86031c82386950e9d11b6345977918823f647f88fe920b247941aa91d283f3051c8268eb31f8200bc01c82fb0612040c77a805503f212242369053025a12fc03a804b0d2a208406f9413120602b482c93251fe111b677a904d05f6479482c908303ab145c5d441478a4e00e2063c02f1c4234c201cceb305f607548048039028e3bb4063904d08fe129482984bf052a111ca0c85c3233e130c23e84b108f211b43748c84896311fc24482e30ad9129601c814705f6402425295a5190912965b28eb30072051c77680c7209a11fc804802b05f61a5c11382e3060210b43228ff11056411c04f90d9088e50646d890590d4e56dc3d3906888ff436c82384e509222e52063ceb32012051c776802b00720bec23f8489018e414c14a95a51d4a162a241c6ed1e49031e77682fb0d2e089cad28ff11d4a027c063882b21b256e46d886d520b21a9c2a4863a88ff3acc80481471dda00ac17d80390d2e436c82383a320a64f3c33d8669105e10b4a09849520b110b61718301018e027c7f843a39dda0bec0ea862f2b4a15547f88ea5013e031c41590d91b6241648e9852304de0a7c21641478072402475982fb2ade0c2c02494e50c0e3fc4ac793c71dea07e41d1904d028e12fc239941908fa11e437292392d3511e634b82271e8a1c5a236cb5d0a6e2d7a0a3d1e5053e41647ec86df0a2e051a0fcceb3074611e48264039a0123acc7308e651f820a1c01c848903f23bb4ab986370eda411c43785d92b9e577482986870962129482d86ed1e4a4f541c19029076611fa0fcceb3007207e42448fc1201211b482984bf0096120c1719387275d120e143802f090634c2236c1f920120bec0ea868b08da12247e08287005e398473286e70f8a411c22384832baa08cc343837520b61bb479293d5070608b4399902928921b148349686890721bc413877883f312248048fc1050e00bc17d81f91dda55cc31b9047095a414c33e85d90cd221bc417874683f340247e08287005e041477a8f9f1042208c41490f510d624140fc90530cfa34c482f8dad0f464eba0fcd0091f820a1c0fc879f208e0b8c11b40399d6600e482684832ae63bb48048fc1050e13a42b6c76d111e0d02274c1d50a762e8a241c039209a3acc23cc479173500e675990091f8200bc17d81d50c5e120c77695730072414c3c185d88073075431782fb090655cc7768eb320123f04143802f1cc2399434587832b9e08dc1198687208e416c223975f28c64c5c2b6801300724f542748c3f217913a6789868b2d8e1b44b7883b31509120e75984cd020a) (ReplayFast.packedGroup 6 0xa2409cc3a31dda14147c490468137026c7e0410b807e450c88985d28137402482c802d001200e426c809b1fb209c409c8eed0a0a042c82387e31fe104e601a815c82170c0c61682b70571026e0168009054a451a01bc02d0012402401c84d909f214048238eed006e026c021869702160b8c6428dbb04a6414c14e8fd9027241641948ef5013a051c82f41398012026c01686970086042c1718253053a3f6413780390a023bb427c9047006e136409c81d59dea027437e8147ae9a032209cc009013600b434b804302160b8c1299489007214048048c8501665cecb64410b805a026c34b80090072140477684f9208e00dc80484d902164164371846720a604e47f8809f019e20bc415881321b20b2432781471fb209f412d4147844e1ac42a2863a8273002404d810b20b2119c829802d0d2e010c01c85011dda13e4823803720120c0419482531dea0a74891905d1fb1042e016809b0d2e002402180390a023bb427c9047006e13640858ff10602094c15682b88217027c09c80ce813700b401c85011dda13e48238037201213647e095730d12026c417886d118a56742cf409b8136416401680390a0255cc77684f9208e00dc26c9123019e3bd404f847e813700b401c85012ae63f0477684f9208e00dc80484d90136414c14485d90d4221a443790f51062448c0678ef5000e027c7f8825f0f0d026e01680390a0255cc7e08eed09f2411c01b80092012136425b859f10d221bc87a88312246033c77a8007013e3fc41928fd904e257b2016d0090072136482b814720a619dc0168eed05ea042c82c809b03a909660838f78821719dc7418553125e000c04ac831019900b6085904d20ae051c8298677201200b4004803909b2025404d8fd904fa1a8c12c82e32fa20ca477a905f10fa43d448288890d860d142478423208e0ab4866425984b20daa23fc3291fe1026e82b900906563bd41938ff12fa2026a236c5850fc10256085800901fe0252085d057028e414c33b9009005a002401c84d9022a3bb417a846d0216416423f81d59fb209f435181d51fe2121e19495c51de911fe14e9599064e0c4a085d057007200240a381151dda402417a905309b23a0c4978831007213640858ef5013a0332236c00920121c142434147805a002401c82b1028e11b4353846727e61432236c147005a0024158803920b211b428684b30da111b682b9009028e3bb4004802d1b760b8c1588691007213642368fd90d4a042c77a809d1cae033413c8833205220746cd94f10cfe416a236c4b7244d051e004802d028e36ea233c4b70b250e8e01a921f0bb10dae77a83291fe2075636e94bf281100b682b900900723f04179868309b200b47ec827103aa416412c8ef506523fc436e86ff125224b486c886d229a000c4fd42599cae0d0487d95c083ab09c4179868329e224a449690f510da57b400089fa805b415c8048fc105e61a0c01c84d9005a0cac1938ef51fe2026e36e90c31b7100b682b9009005a3f041798095064a0c3c5b24095a0b2413401c8ef50a5a0752016d05720123f0401c84d9005a3bb418b809b1fb2025482982892b921b5c36e9059064e3fc204dc03520120bcc341803909b209c44fd886910de21c486c8831103a4e1404d4095801212dc7e0803520120bcc341803909b2017c1528c2d050a40a41d89041203602549ea823b10d221bc43890d910622074876809ba24653c435e4095836a565a016c1150013402401c84d91d660254004825905c600b482680791dda321404d9053052a125c17d8ef5064a1ad47ec42fb8056027498297330191026e759803920120254004825905c600b482680791dda00ac64284d901363f6402b827b05f641641948ef5013a03244bc882e85f709ec02b803900f23bb47a3887b21ea209c44492fd068a124482390cd055e108a04dc6e90d2e089c356829f08fe4afca0b90cd0a525b24339836b081649bc285407989b21414303904704de00c424882fb20a619ec03c8eab1fb20a6c814900f033a526c792402d85c61a5c113803909b213e428090471dda321401886e9005a41641948ef500aa0274064882f1056231441a912120a61a9c07485150c7500b637480390a023bb427c9047006213f426c849520a647bc0168fd900ae09ec7a3887510f620b441380c900ea01c404d84892d921eac3ea949b1e4a067481482af0da1096600480951d66402401c84d904b241341d18eed00560344417882b1026209486c846708da414c14a849725fa1d7c329446d8072025400490091d6609641d18eed00561364068882f102620ac86c846708da3fc4adc864f08fe3f6402b827b04bd11fe35386e30d2e089c195829f23a611e6844863a88db002401c809520123acc12c83a31dda00ac26c80d1105e204c41590d9171a119e7768eb3201241647a38fd90b920c9409443a39d660964826803909b214141858607208e124417d84bf16b50bee018826f053e3f6402b80751042208c87a88c308a6192412f42598072136427c8501208e3bb401880d1105e20ac40988c521b24484829802d1fb2015c13d8f4720b209647f895b90c9e097a016c6ad053e4472004c0951d66402401c84d920ae0bec776802b05ea0344417882b1066224c409882521b220749c28ff10746143434e805100123bb417a802b007213640688833103a))) (q (ReplayFast.packedGroup 6 0x2401c84d9019e3fc436f810b02923f6413a8eb3012b044c77684a10129052601b868b0012416401c84d9063e5de477a84891102220c44288c5106203347768505208e00f4344845282173fc482c8c2d056a0a847598fd91fd2370c77688750a0a21ac11b9046819f002401b8fc101a2416401c84d906363bd40858319056a3f64616805b295a044c77684a1006a033c417882b106a04c482384f9209a145c0744131918a21b410f84430d12299c408823b0ac204c40a4837502e63c92085cfc101a2002418d8ef520b23acc017810b1dda448c41788130d1e30b437e83308217002401b831b1dea015401c85010a0a00b482690471fb2124460440d1806e4164004803909b20b8c18482fd1dda3fc425086df012b56ac0664037a0b2002401c9057006e02540858ff105de03420aed00f2051042e17190570dae136408582a91b7653d470b8319219a414c33a869b1fb2411c350831b20b608842218ef500b604e404dc28120520e7c1c9809b1e4904e611086a10dae57b443a891711fe1ce437d410ba0ae3f0417b80d182263bb204ac03705c6416482b86d7001200e426c8eb301a2042c7f8822305de3bb402486f320a619dc3508139208e4f3c04a803128b209bc14b9697049e40a482d83930e5e406a09cc6f320a6433427d8299209a3f6424b880c82173acc82b86d7001200e426c83191fb204e48298677050602540ae8eed0056042c0ea413980120c647ec8057044200e426c86f30d220aac8c08eed04a64334015804d208e3c94221831b1dea0274064882f1026231440886fd220604d413f905b20360e5c81440d19d6600dc82c90570dae002401c84d91f821a0c17b82ed1dda3fc40688fd904ea04e4829809502bb13ec18d87d1209904e682c86a504ea415c01b82ed1fe20bdc776802f0d061b5c01c810b1dea389437e88750272411c27d8585209904e6461837520ae0bdc7768683043e1b5c26c844311ce299c47f904d0ac21d0439684ff20b606e48e4410b86360022068d057006e3f04176802d1fe102567598457208d00de82c9057001200e426c803720a63a0c494892d21b2231404a80d11d66042c7ec81391fe222046d88ef5013e03fc77641398552549c17c869b0d3a30b482d90470502440c814839f1e49042e18c8ff11102175a068c09520b200e426c8e83125e20c449688c5125243d4890904701a213147ec40d1801200e426c8299063243347f883051dda027c01580ce812b416401c84d91d0624a486c90f500123f0404a8ff111023bd418f8fd904ee5002066c035224d025601c84d91d0624b44368fc11a623acc49490f5005a3f6413b95450dfa1f847764037a0ae4164004803909b200dc37986911dda033475995271fe2027c04a8db0819b00243798eed20b200e426c802b019a0aac34886d706320be47ec8253230230b486682210d4a013413f90471e4a40a4221868107420e4c82d809ba0360176881872f294d00de82b9059001200e426c8fc1006e3acc04d8eed006a0174066d5af1fe102cebe080ce80bb00e4004905920ae00dc02e8eb281373f0434184d900ba3fc407f809a80bb3f0434186d709b20c6c18c8ef51fb21a9402e904d29e2145cba4892880bb0ad4b6e40379f821a0c82c8009007201747f880370d06136418f809b9dea2204443881d29e10176341802d006f3f6413a88d2805b0c64004c03909b24024004802d006e413402e809b00861a5c0599053019a0b8c129826f053a0ab47ec8001208e141464283291dea11f482f40018d4619ec2478000819b402401b904d0166414c04d805d005a002401c84d901a23bb40858ff1013e0334415883121b2223c48d834104fa0a4c7ec902907622c32085c69700860c0419482531dea0a7420d40d189b21414303904704de0a7433d848f1fb21a8c000c6c3123e248487a88c304be000422940b38136017401b904d005a00246dd82b105c60c2c8e98eed091212cc39d90468137017401b904d005a00e47e0809b20a602ccab993af064e0ca42828fd91dea411c2478b0481673f04804809b20a60a2401b904d005a00e426c813881373f04016805d0dc600e434586a701360b8cab993af1c8e0ca4283914304561eac31d87d5211241ba04dd00900720024016805d01663f6413884d901363fc40858eed006a0344417882b10da4364831864b2b85042e80480b31fb209c435384d90a0a411c50184892e3902ce353868b0dc608a415291d3065611e204dc05d005a0024804803909b2026c776803501a220bc436881306523bd41938fd904e225da04dc22b0d4e1a2c3718303065218ec15c9089056e474a02ec037209a00b4004900900724164294809b05c6042c021869704a609bc14e8fd900ba3fc475286df08d9017634b804304a60a747ec82ad1b76414ca4482271d1a0574776805d1dea145c2e8405d80ba02cc01396c903c20da4b65415da6ee450a085d059201213647e09573275e1414823803d0d12042c8298289091e10b4229410b821603fc19a410b8d1608ac02f83250215026e01b904d20b200b4004803909b2026c12d905306d63fc436f815d0a0a181c823826f053a123c33d871f1fb10dae04d802d06022d9212dc02d001200e426c90191b763fc4185815d8dbe3bb4adc809f012b0254442409b806e41340169009007213647e0809b20a6) (q (ReplayFast.packedGroup 6 0x502426e8c70860b415c17190cd224a411a13cc2a91fb2415c80482c5001209e461686d1060a3accb6e84b3209a411c2718c5b01b61432182c6d10912415c80482c5001209e46168053060a033404a9058860b402482b8fc1061e00bc4bd886910de43d44138f471f3e11c213cc27104f609e47e08eb320521a446cd96e11e4a416c36884b30972411c2bb879885fb43a482f42fba61e48cc8578f252052406c32a819d0ca2228217cceb320ae19dc804800900a63f04179802f27390b1617182f505e63bb470a8fc0857343a426242b5928e4522154c2a90012014c1a88c508553056c7768fd920ae0aa41628eb2855309d41418fc120a6033482c8f7902460434826883d1de90a961a39028853b300c0f742818bce43fa13bc5e727f9096e0298aaa8477333c5d18d2f25a235c210fc2ed09d90756628805316a506e66a28053176d00d6337844b151600d20bfc19d204105260a4904e82e705cc7d583791e0d05ce1bb83831e21051e0a38a9a82933eec1768fea828f051c13b82831d21051e7dd8eaf04ea3f5a09ac29b0871042e30c87ea819b1a4487740c9a766081a059c04900a2144204dc7d307424f1204ad0e91e8d01de03b8eaf0522408a03bc29505263a9a02ec2f3209d00e679a82f31ee900de00180e8806b11244a6402d82021102004c009005a017401a86e11d6601dc82980370506109a01bc009005a017401a807720a61b84759803909b200dc77684a100560c847ec8057012a13e4826849701925ccc03a409580721364004802d00ba00d43708eb300ee414c19081311fb101de3538e3c806f1b8475984d90a0a1bcc303904720a60a648908fd911821a8c6db4035805a002402e8fc1006a09bc1908fd904ee560c82940359f82017401680090072136401b8eb3026a3fc40898eed006a0bac066882f10da418c11b867d208e414c15a84b323a500de7e0805d0072136401b8fd900ee413409a8ff1012a3bb417580cd105e204c7d0409580ae00bc26c8505208e1a2424895bd08a501de7e0805d0072136427c8501208e3bb434481351fe20bac06695072ba9017601680090072136482b805d20a619dc03b8eed012a02cc137809b1d660c847ec82812052042c286869d219a549cb7082e30e9a3fc2085c0090136048475940b380720024016905700ba414c03b8eed06423f6435183211fb20c8c77a831d1fe21b74177910e8137017482980371fb200e4004802d20ae01dc776802b09b2026c77a809d019220bc40984c481370024191802c812b0174829802d00123f0404a8277084d025601c8009005a415c02e905300ee025477640778cee136418e8ff104461b740598fc100920c1403b826f2d2e093c866905b208e110c1908fd90d46026a03bc10b06423f640a380772099051e26c84fb02633ca482340b386423f6413b83211fb21a8c18e8ff105da1b74887858080bb415c016800900721a9c01b8fd900ba3bb40a38f2d02620024016831d1fe20bbc04f803909b200ac05941478072002401680371fb20174776905709b23f0417b81352b623fc209ac009063a00b2098ceb308ce12cc28640d18912209497e409589b20bdcaa2886f1062033431f405d8d4e415c26c86f31f820c747f886dd05da0174137817f04ea3acc1918ef500b602844958883012a4fcc8234095807a04c202ec6f31f820c747f882ed0d4e0c8c77a960710d225ec11b8eb3208e0ad49f94037805a0c84004402d801200e426c9059006e00b43708eb300ba414c04a8fd90506031c77684a10056051c6e140c78d423acc26c8505208e4f3c33d8fd32241025602e9053001200dc01686e1060e00e426c82990c0e43347769047279e128429f405d801200dc01686e11d661a5c18390590072136437982ab23023bb412990cd094200ac02690471e4a110c04a8ff104461b7c0638fd90d4a015c06788751b8609fc81482a70726416c80d868500b9033e111844321be230c40782cd220604d41fb905b218a406a063c037227e002204ac02d006e002418386970556094c00886f31dda1b84759803909b20c6c18c8e8d2d923bd47ec861d0f561f5436882a7091240a413f82fa805b00dc00480391f8202540679053005a3f640688ef506363fc41758eed0a021414063904d208e232424789251f9903467e080cf20a600b47ec8277006e4164004803909b21bf443a882d1186031c77684a1006a0322063c67d09b21404282904d208e00f42e7402da0b2033c8298fc10cfa025401b8009007213640168ff105d63bb42808505209a411c01e848f08a6230448180c6819f02547e0803720b2002401c84d9227e3f640678ff105d63bb42808505209a411c068810b82263aca068c689007a09d402b8491257a57b2067c039001200dc7e080d1227e3f64345905909b21ba418d91ef1dea016c0678eed094200d4064882f1056204c41a86fd01d209d428b8eb302424132067c039001200dc18d8ef5045641647308e650a0213dc8a1904d0a5214b47728f430f56145c8209131080a2eb459d84171ef22e3c21783bc812b3f04067905302923fc401b810b1d66416436f80090072136404a410b80721364698886f106223240669121021505267e080cf20a619f401b9059001200e418d8ef5005a3f6413b86fd10ea21ac11b95cf0217411c2828eec819f3f04068803720b2) (ReplayFast.packedGroup 6 0x9ec0048053000212b413c90471042208c413803121ea230c4478dd1067a1924171845309b24792142c4d9092e015c00084c51e5221ec82388270a0a4bf47764079a0120004171832928264ebc03c8c8484f312242568f9f0062411a09cc5010271088600480531fe23214110422380a62e6a10fc6b104521ca431d40a58d2e53940528672812b02544d0415b8e52019411587f0827334d4a7241159ace35746b885351afd04160658bb081ff5a2438840d188720f9cac140a78dc6089c34b863a814b5d5c577409580a628da03bc449089614aa039c3011d2e094c00896c908720e84904405f9c0638bc1788dbe807f187459e8d80807b5394a4a8606800b3ad477185631dd5000e3458cb52e1a367a000c00104c20004001832720ae000400180050632402482c800900a600f402f82ff1dda00fc823950d21e1017e18c90090012014c19290cd1dea411c01f8eed1c2a01dc8298d650f3900fe34082f520f243ec1a1403d864e00f417f8eed05c6002402990570632402482c8c510686222c48b943520a60a547418eb309b21264257403d8012014c82b831920124164628832519223bd416282f520a63bb414a956f1d6632d408a8d370a2e4132002c00504c20002002cfc120ae001480482f30006000401e8c2d062e02f463580090c0a40241798c2d0d060c9c82c86d700a6397c731833f21fa0b3c446888b188e21b448b81d30f36531c508891129e2214c26d85cc807b00fc82b8fc120120bcc19390590dae0a14143828920523acc82986ad087a0ec49f99047007a047c82684e3222e539c865403f9f82415c80482f3064e00240298c91062e00240298c5120ae4024004805305e632441148285050e40a4759805f07720c9401f90410fe659bc1db8ef912aa0b02002c00306320002001c001000600140398299026901ce002826f0006415c7f8800900a600047e082ed0d060d64804809500e6416204dc2a30871025619f888d111221b486c87e480e709bc068881e800f22344369588800b3fc4004805320ae000403990092fa2001c03990571fe2000c00290092fa2025418986dd044600240298e5f20b2026c82986770d42029463589e721fa0cfc44688891116248c48c8903058e245c361879720e6074ca7885b523d50296804829509963aca04dc001286a001204ad0cd185a411c04a807780923854127905305260ff2039d0571fe2000c002807700e60d1c1a49029219a411c04d9053052e3acc70b869b201d026e379809592623bb203bd0571fe20bbc77686f32d2e403c15240058006415c7f886dd001200047e082ed0d0601dc804830f185a0a14143828920523acc82986ad07d20ec49f9901b161a101c823800515b62a4cabb407786a2000a039c3491859000e00082611fe2002402990570002025480497d10006001e1958ef51b7243644448342800701dc04a800900a65f446488313009240247f890571cbe398c82c809b205248cc3e9905b1a8a352c30287bb01b60d0c697888d1112209486c8db11b72000c00380a7014a3bd447d810501fe241c8268eb3109a14ec039409b8012014c804800118a20a4ca1a9052812b415c7f8800900a6056c77682ef09d901de00480531fe2415c7e082ed19220c3c0048053043e415a016c07720063fdc14b8ea08003000413790571fb2025404d9009055200b477682f5055e414c09c827905590abe13782b90273415c8048eed05ea0024029896d1f8100b6804800900a63f6482b826f005a414c02d8ef5055e03fc09c42af84de3f64804905300b63bd417182f301fe3f0475982bf224a0fb4214405b8012014c621402da0ae4024137805b1dea00b47e082f91d660adc21c402d855e00b2154c09b201200240299057000209bc7f897d10dba0aa477695e92b850aa604d97d1201200240298fd9000209bc158809b05520c3c04a800105730abc21c42b1a0a60ac417e87e11d650aa604d97d11fe240247ec905700021b74004805304de0cfc02d888d1112222c77a886d1026436448b80ff01520b24759800712f6097c7e095c10092136406f409b812a0d3400040959fb2415c000826f012a414c35182a92012026c77682f50012014c6ea42adab8a3bd4004805302730ab4759409b812a414c15490090012014c7ec800104de026c07f8c431de9026e04a905320ae0aa480486770012014c7ec800104de3acc15f82bd00ae0f2402482b105fe55bc04d84d918863bd41949059147e06e46a586d70ace04e446742b1a012002402997d105710346804800900a6415c7f897d10dba577a04ac00900a6415c000826f0552402417d8eed05ea0254446833c812b002402982a920123f6482b82fb1dda0bd4000826f19220c5c1588eb3012a41643538057055e034485b42fb855200048048fd900b60fea17cc2f30012014c156c0950c45016e004805304de016c235834485530d3c0004279855a10e212cd1051e8d0886b03910880030aa47ec827920a6088400090092b8a096477a400185523f6413c90530442402413e905705f20b8cbe882f5219a3bb482381152ade413426c800085f3402413e90570012014c7e082f3185a0c5c19f888d01fe204c82f8ef48443402413e800900a63acc17c8305185a025482c8221090e0c4a110c27d185a415c4f386770d46088402482ff05f63fc43e9905b0dba))))) (q (q (q (ReplayFast.packedGroup 6 0x5f40e791e080ab1544097403f82e22dd455581f5176100f65ba8ba31556538c5d8403795e62fc4a038cb28063014c5df402f80a62efc8d08b408013014c5de4007828213c2001c6090b6201ea000c00708c2001c0158eb30012014c77a803d209a00048298497000600fc82c400386420c747ec8ff1050600ba000c03d209a3bd401b90590a2e0004003803100560024029834b000634da01bc007006200041a586a723a61b8c72391e5093e0dfc3954031806211840034031800e00ac759800900a63bd40188fd90542414c01b9059007a413424b803f8a2e349c8418d36806f001c21380319d663bd402a826f000e00c4829803f20b21bf4293887b209a209c41d84970a2e00dc03a403f9dea001c759803f209a18fc017c4970d46015400090c10d6a0a1443d8eed03f2209c7e0802f00e900fe77a803f000d00c67598ef500aa09bc003802b05563f04017803d209a00c482c85170dfa21ec413883b00e203ac0cb8f7903e60872018cef5000e18fc01e904d1d66001c1558fc1005e0004345805504de00ac00480311dda0c24a098505208e12440398074807b149c003403180a60bacb964007800e40240158eb30012014c0189053052a3142018c031000e451c00040319d66001c804802b0012014c7ec827b18a1001e003803d064a026c018904d2012414c015800900a63acc24b8d27097e11346a28007000201e469b85371a5e141422c8c85019632449e0870d1a9501e682690530012014c24b8d2701f2025c6038ea31ef100f6000809b006241348049053005600240298eb3092e349c25f8695000e09bc7ec82bd04b2416403c8c91007a0c047f8409b800e09bc04d829f054640a41928fc1201200ac759800900a64ebcaf790f7005e000411b82331caa411c1c1905b0a0a120a04dc0010d1600c4826800704de40240158eb30012014c7ec825920b201e4648847f007b015c004805300020cf414b888d11121924327886d21b25624ae18fc106163bb2018c5f1000f00ac759800900a600040189053000e413424b8d451a4e04a425f850508e634bc23d9656800f00c482990091d663bd402a826f005600240298001000e41643ce86a11a8a0d1434a84f9111a222443690d9106a240c0538ff10dbe0284166871d264e039a003c03d1d663bd419386b100021b8c02a826f000e1a5c0748515043e1caa01ec03120a6402477a826f0012014c6218fd8806309bc018826120123bd482c800900a63f6488286fc80633acc77a826f00623f6414f8327000f3f04804800900a63fc49d795df067a192c00340318d4e0004371868b20123acc77a805504de00c403b809b045600f43398e4723ca2bbc837908902b61caa04dc6a700021b8c804800900a63fc4110809b05c64ebc72382270149026e14b864f2bbd00c680486a700021a2c75980310d9100f6004805300020b8c1818301052e0cf47768fc10c9233bc446402b86a240247598009007a414c14a80cf0056038421e8c6b041e08545e88ad300b705f42dc93bc8057033c8048eb3007a414c14a802b0012014c0008ef500b641643ce83450d2a2234436809b014e031c27c8128814f04e4000409ba01200047f8881914ba181c776405ba012015414a800900a61ac41938ff10142026c804800900a6000434b8607014e016c28a8130819f00ac0688eb3007a414c80482950012014c19280ce81a34024759803d20a60a54015800900a63bd406890590d421e741a2888d1112248c4818135209a125c28b93b51b5904d680482950012014c1a2888d10da000434a84f9026a04e637495a50e26147c7e04135a01200240298ff110320284a3c829b190a046422040d19d6600f4068802a82634edc19e40e9a012002402980011fe20284074883511120cf46428139275d03468049053052a00240298327019f04d404dd3af1f8243dc698403d80021a2c01586ad0d96026c015cfd91d6652cc01e802b20a6033c82c80d11dea0c6c7f8813102063bb2098c283001212847f48f931f820b8c06290cd0261034614180570dfa149c43d904d104e125c13c40cf86463acc14180571dea00fc82684972ea609e201fc11b1dda1284759828300ae000426286b510f612249e7883b09f203a428a8554805700f4a598eb31fb2015c000868b007e0c6c7f8832320b21b7c068904d02063bb4250802b1fd23f041838253219a01348238f2509ca033c7bc8875085e370c13f902881a3000418d8ff10d160024029811b1dda3fa47e083070596094c1ba804d1e4a3de4217902904fe06746e1887907bd00fe000868b007a52cc7ec8eb31dea034482c8527209a07dc13a827f1f8240a488e83070de60a9c330914523de433401f41f78a2e015c0008dc310f6209c41d827901d2124405084a1208e3fc4a238eec81a30004345803d2966474c06890890692504a068c6a70dc61cac1a4923b1c8d01ce0008821104643d4461825f0c92114c26c941318820b8cb038ff0807b3f64759800900a6402413d803d0525016e0008ea52ae63a340fb8072807b3f64a59805b1d66402400080d120a61a8c01e827b00ae00240298297a1d2097a01ec329275e00f464240d181a2000213cc00125fa01d4776802f0c0e3f0202dceb3201209ec00480531dea016c82982790527096482c405ba0123acc13d805a84f3560c00040318912) (q (ReplayFast.packedGroup 6 0x7b45108a1f27861f74029809d083a36744588cf701ca251a180c03315fd0a4e169803380660c047cb8ce305260c0401980c707c205f42db8fc31216483409f83050343170c8ad845923e2153c0a081a0860b0f84b0485b71f86241c85f93c301c218ac09f86190ab218145478d6106a2212c21c8c71046e5c3c9c690c70dde0b843f4914083af4ae40eb938c860300cc59542ff8b86456c22c91f10a9e1d741ce9295077a12ec25e86ad1c4d057e0458f7a80670a4c2db8fc3120e42fc484919d22ea229c0e984d9027e15843cd94c705fe543c9aa825903ea00cc39c815f2786050c539840306b60d7c44b883124060bd415b96a482bf00cc3cd8909233a45d448388a703a629cc0af840285270a4c14d85b7027e13640c08d3326aa096439b814106020d6c1d583ed0da21b4c82984331ee50c060e98605126a24248ba81ed233a241c453879b14ea07d2063c181018e2ff431787ff060a087e0e7821e818f18bc3ff8301264e031c5978f9719ce0c161f092228603060461380c78f36074c31787ff027e1864302861f0056397c49a81f51ef2241c37b811f0222031a0d0c1a1073a01ac41f42ff9d0a37c412c421f95fe087c65942fda13a2b9a16ec181157d0a8e31787fe8527060461341f98c3a274a0abc6d126523dca09fc9b902ad034e06b80d3027e584a0abc15703de07e48328909195e12720fcc1ef02ae05dc0c08bf0806b197401a415782ae07e431783e126ee471c954831908723c043ff8b2d05264bfa0fcc1570fba18bc1f093772c12471c19392a9063210e43ff92ff04d60b6c1928ef92ead055e0f7815705ba4aa40fc923b03de055c832890921362bfc9348d1a82af07e491d81ef0546055c9e98ce2854707e495481ef24761e049e98b2a84f70ebc1d58249048e0d941b3954715160a8a0fcc1ef03f209ec16ec177196509ee0fc8d1d03de07e417e906512164834484909b120e42fc2d68a29145a0f8413d8cfd23362bfc0a7817d278649a453c81a101c2346c1ee8351010201ac9708c472572137cb988b0f2e1e090c1b286c705ba394213dc5ad0ede4194485920d1212426c483861f04f63c5c57f427b82fa09ea17ec1f905a706045fe41f983de07e44dc829b20ca4c9c4848a39093907e695481f903de52843f640dd81b64b8438682d301ba0c5c189824905a219cc895808a85971f24ae841f983de0604832890922ea07e455f429b830235f212ac7a90fb1082e9398205ae4a349a0e2c22d26010706013912915f5060698e818081db4c4460d408380860952031c0630302082c8de818705fe4c4416540638302082c0c38205237a54dc1f4960900c64c44076406383020bf41f4820b2a6e58240318175002e305a031c20b030e08148e083e92a6e25d4031979b237e17e48ae9609038a07042e596a506e6433c32d866f05361b240418043063e214461c42fd8302061c10583e9040a54dcb0480ed0416061c10285e102ca0bf217fc20b030e0814a9b83e92c1203b217ec3e9285e481a17dd3af159a55ca165c17703dd055e0ab91a68593047c25d418185925ec40c08053258232fc7cb8cf0843f213448491751f2e24e468d4181a582087c0c982cb03021df452a94671ebe17a41d24181843e5ec43178053100e519c17581811615087ebd8805319e20b24bd8862f28ce17dc2f4906710060b2c0298d4b109a24248ce85b90c0a18bc029879b2c1609649c880bd043e1f0c00094ab02821cdc37b857923e60d2c08f80450b86143c17cd0db0a990bae2f4921285970b2c02997b11922064ca3385e9039a17e416492e10c0a18bca4e884d121245d40f58a97028200343ad923924d64d344039689088e35b2165c0532f62352cbd8862f05965b0c40482cd823a0002165c0532f623244164884d121245d48ce97b10c0a18bc029819328ce528c0e6880920ce07b48048cf518bd0b2602997b116150b1e1b388cc858b4334b2f40e98c0a1e6c4268909233a1f0c8ba8907114e16e412c814104421cdcb0581d30c3e014c1d5835b08060bbc04f97c3229a138486c80e911120d0c71642c187c20eaa15cc75d02d60eba15bc36110290ac630281d3298e4d649c8879b0f8602f40a08730855f10d401540e98c2203a20fac60303e9056ebb0815a855b0f54bb742ab832a508a147c757051d0aa64f98f3a854f141426642a5803e44ca151cef91c190a861f58ebc853f180431a429b8cde1cd214cce731ce90a5e3098f5885271cdc3ad829281fb1e6c426890922ea241c45385b903a6582c9ac84ab017a05042bd40ed81fa019407642939d6e07ba147c46926990a161a7954a84f7155c0a788e511ee122c0d040f5899e15149a380f5103509e6b358b3e826b08a409a425f819e301a12dc25b161509668489770846f38d4b958817254508ce39b8e848443180c8bd421f909a24248ba8d3f03f3074c21d41f7828205a4a7781ee83eb314cbd241d786ce2a2a0adc77d04c20cbc9c641398dc64fea09ac27313b904c62e18d42825f18649cc40eb946207ba074c79b03a623ea073c76f113d03460308b90819f014c5a040098012352a063d4370a1d02960e7817d0149029e8af8cf0814b16cc983814f23b9028658583d5197d026e5df809796822e1cb358aaa80f739fc7aa828f1e6101e62ac81d680eb2ddc0fa8aac80e7049cb8c8c0680e3) (ReplayFast.packedGroup 6 0x2e1c5de810faa1e2dd202ac05506ae48ec1f383f705c60a741f488d707c209240af805b0ab2272c1679523256a2e84b25944907621f34381832d087a0404083810f01f6275c39590f10d3e12fc08a8ff31dde3f6c04f8dca810716dc49a890b122a51f49f8808284931ff410d843c82bf0f8414e805506ae0f9c84389cb059e548c95a85f31742592ca2483b10f9a0cb421e8107021e057c07d90f1097e04547568fdb0506418203dc07b049239f414a8f38853b01543d5835707ce587484382cf2a4617a40f082eb08660f841d8832d01f603cc03296130db2275c8788445009a0a72143c0d702da5142027c04f05f1016e0f7805b027e2f3c61b897115a109763e68ba0843f1c345d08de08107530456b405b953a2d5c5a389b716a1015616784070692307cb0e805b043610fc719805506d20e4c6798333061a0c3c52c96130dc61ac4b94872a80ab016c1a4821b059e38cc203961d07ce592c1b683b1065a3c9c07981d72a8e584c6f689d72b6e020c02a415f8656593a0a5cbc119ce25c461541458afe4df202dc8d700b5031e3018a9f0b6e45ccab3405b843e0b3c1a4805b018e101c1e48145029601840af839303de0c3c186860b0dee02f412c8c231d8e2c9a12cc76f0f2a09720a5c3c91b2e30945948f4b02fa338491e815f1b15051610f82cf0692016c06383ef0305031e1f48aa917762ee41e485bf07c2592c5b9871b04b1016e10f80c7027e0fa40af8605059e101caac834907ce0f24b2583b10e360cb4070814500b62f4c5608bf31096053460796550b865c6a02dc05b165505160a28f61126905160a5805b15ee24d47a88745028a242a063c21f07ce031c5ab8b5507c20fa4132cb47149e2a72063c3e9059e101c1a4821f0792031c5e08b43155a1dbc0be934f173a0f84b2583b107660ed45bb871b065a26dc07081ef2cd222ac5d5829f1749031e1f080c684bb1d0cb109262818f0fa416784070692087c1f383c92c960db41d8836f0e360cb40638b4504ba2cca063c6032c3a031c1328f612a81099654f825d8b6e09663a29246818f26ac5578d7b02825ab40eb8761018d052e6158ac3035e2fd2010c04103cd007e01080190022007c0a5424980f60a241438e86843f58743d892f32ec210c41678729210a101c03281e107620dbc196979503af03ccaa381adac26092c4eb41a799ba2c941888bb682bf0d240af416baaba442caad40c7859e55642bc90f1018d05a6b0e8313062e0b5416b823f0ce644ac051416387de05a465b85c506c652d452584f1074e14841328daa82631b443bd86570261057e16795232efa0e5c1ca839323e615e4187830d0b860a9a0a5d61d035904c63bd9117026103f6b0e87b1006a2b3c36c40c78af247cc4eb8c930d2a170c2a340bf873202fc2bb40b58eaa4d5a01ac06501f600d204ec3991a5101b61f08363077a471c3178f010ffe51d2019c18100da309c09f855900da031c30289430066171404e80e91b31027604e8033806601b4595817d295e338a019c14b00da0f8449a890922ea031c46f8ca706ae05745958935120e42fc9e180e107c25824036890922ea031c46f8ca706ae17840e98033027e181401a823701fa057c638884b1ac234ec6c185370169057e1f0960906ae166cb528d6f058e0d94134815f2c26092415c825d231d057631788dc829701b40198d7681fb1e4c96d930b02825e543ae827a816b13249af8907217e4f0c07086050c3e23ec6ab83050e364fec19a85e70f5e1eb413596370169031e68d806d81fa031c03681812a1e2fc207ec0c72f4a24248ba94c7017a241c45385b704b205043cd81f50dee4d5439b81d3006604fc1f083af01fa17142ba8f8509e2569c86d845f02ba410c6d584350a3503f6063806d00660f84bd2890922ea531c9aa87370f3607d40c082dd0296139caf9835701f9052e0c08c12818f06045fe806d818e01b4019950f199e031c03697a5121245d4a63890711b61e6c0fa950f1b8a181427084e719ca516c0d5858327f61c6c394851919a503a60d593fb1d3e1df4315818b2336075a063c0e9018e5e92074c21f00db01b404ec13f042a15d2036c033060201b404e83e12c121e6c0e780e924f2261c57185b726aa0d5c183825881d300cc180806d013a0f843cd97a503ea241c484838b114e45d48ce82b115b902761f0879b039e04fc30285b92c1605f442682591d0a4ef448389090282052c39b809d114e467416087bd0f860d6c2f3840322ae0bbc8a688851062480c27080e928b610d46f4406d80da2bfa0a1c16b02c60e32036c935061224245c18907217e242c18093c3241a0f8464680530fba48ac20e88b12c12038401a817d0b7218145878a271456311c1ee884b1af6069c67e814b028601b469d881101c63422184c0331a090c1e39b814104f50c1605e811902224e84722819d1b510c061f082d38c5e23aa149c5a30fe9075e39491f683431b0467e40c7921245d410a81a1027d00ce0638033027e08542db8fc3121245d40d0c3e927ed031e169813f006616dc3028fc3121245d410a83e91ab649c2019c2930066087c14983010066031c1f0817d126a242c90685b7027e075c0d0830483af24d448390bf121245d4302884b24360f849e180e1027e05040978c4706b258240eb4305926a241c85f922b121245d4302921b039e))) (q (ReplayFast.packedGroup 6 0x50f49a18113031a0154051955f1f21028e79f8f8f05ee3afa02ac6d11ed606347c58f3f070a4ca201ac01f02c617142ac80e8804b059cbb1401f81a6015400f8e672e56496c6e79609020e5bcc587401f879a007c1ab80552cfa48ec08580d30146050c012815f01ae2a1c5948c6f184a03742df83dd1aea183c01a80cb24aa0504bdf415f9a2a2c94b358c2082174544069c01f2476028c01280608147007c0a1802501462e141ab8055247659f45dd8b3f0ede0f34b198aa88147454408580a3003e050c012835700aa2e145548169177659f413c40a3803e050c01289a113462dcc0698b3f24762eec1ab805502162aa43b7817d087210dc9f181ef01462d449a78b990b860684167825c8287015410d87fd1bbd042e012801f29762eda01bc7f905ad00960fe876f00aa0d5c00f8025021648ecb3e815f027e0f3401b875b038a24d448391b103ae27045fe87a10fbe1c6c06e814324a907f600f835700aa59f491d8c2903af057c00f835700aa59f491d83cd004a042c01b893506ae01544849175027e075c3ad81c50c36036c3868de501b9075e9c49254806f24d448390bf006e33920afc35700aa59f45a081d702be0f342078aaa83af057c1ab80552cfa042c2048b4082d348ec00f410ba2a2007c012810b027e0d5c02a84372c3a10e430d908703c205a4080806b13ae37b43e6844482d3284c0fe410ba2a200945ba40d380aa5a0a012c10b079a092400f81d7027e186c0c083750b6e034c49a890b122a483416e83d51f2e0ac40128bc481a7092408583cd03ae4c9c84f8afe814729dc3d580a30f9a05a4069810102220aac2d190e4814729dc3d5861b20fa41a40b5859b014509260eb83cd003e042c91d82b903022c0c84f8c0082170154911810b003e075c09f83cd06ea0d5c02a92b5210e0b3c0f082490f9a37b45d081012e1d09263d5861b06ea41f416a828703ce11144eb42338c0a544c59641d786ae0154b3e815f079a025c00f835700aa59f41e683752c3a2aac4d38b4102fa4ad484381fd1746073407093bb2c71068630d87ab02d5057e81f801e826b556caae818f078103360668ffb0d521fd206bc2270269029630c95e2803f0154b41801e80e3073ca06951880d703ec683401f86ae015406b801f034100d603880a500d609fc148828b005a3f2ca1a8fa2803f007c0af81d700aa5824119803504922a0c11b4249803e057c0eb835704663c0401a823d00aa184413d8bfb03a6092213dc611047a0d5c02a81cf04f609263cd82490dee1f0c4a88959114e216ca639359017a050418696bf074d09ee02a96091e0208cc0af8a25046d09563d6930a806b007c0af81d70466364c12a801f02be075c1198c211e0208cc0af835700aa0b04a5881ef18d6582401a85bf07ba5ea47fb814104f61cdc3ae87550a823dec13e826b1fa10b060af8d1484ab007c0af81d704660d5c2f08215164908ce780803283af2edc5de85b7079a007c1ab80552c12075c01a823715562d045c38b5307ba35ec0a0823304f5075e780801f80aa381400f835700aa035e10d8436803f01543ff9609006a1ffc06b801f16ea00cc66e41ad864e0b0206bc7ff003e0d5c02a8437042a0be400f835700aa10dc10a81a7177a543c5c3401f8356007a069d60901ae034c0b4401f803e0154b0490852a4607841b78d8503ae296413481ad004d035e0f380d7198100963b7826100aa4ae4b04834928fa1e3cb1f87370d7205e43f396e501460904012837120d20952177c5c521e207ecb3c95e285d707ecaa8831681d71cdc3ad80ea85ab2c1c1ae42c1a25635ba14dc62f0ff6060a14ac03317790a0e5bb813f19bd09263cd81d3047a0d4c02a94d1061e02f41618a11298e1cdc42983a9114e5af2117c7ff296507de0a686110e8a16fc1ea903d26a60e442c7806b045e4dec3c64169891a05a209dc3af02760ea20afc05502bd068602a89ba821f043c5c340c7953e0f4c063415f8ff638120a5c1f7030504d6b75813482170154b4240e782161dea031c7b12226103202ac3e700c60d5c124806301ce01545a9814b003607bca588c7082970b041ff829c80ab039c02a8c4681cf0f840af806306ae068407383ff0505039e00d81711556092400d81ef0ec6039c3689617052a2ddc3a581511e55039e1ff801b03de086c85585fd237a0a545bb80e702950a563cd8e4d16e90686031801b03de18bc1ab919b29761d8c0d089cf030506863688b752c2e1d2c828415f87c2018c00d81ef043601540af829b02e20ffc14a8617245a02c485584b505aa068477f42d59eae2ba214dc21b003601548cd94bb0da21d8c68d81a124b1057e031801b03de0d5c02a83c916d20fa455083ff02a22e2ca6782491711018e0318301060a0f84030406386020c140af8063053601541f482eb05de0b52175cac707c20baa14dc30506020fa4031805507920f84158829b19ca30a49a48b2c860f2fd47cb8ac2860b5ec402a830107d2026a180d23b02bd0be601981a6805740240158fd904e209f47e0936720a50bbe1f08055247601840c082eb1f2e263a175cc2f213e2f1216bc7a524710b5656b932715610b1e91d806085830fa45f3429b8c0a250c14d42b99f2e2cb2158caff17fa4044659429d87c20a0a14ac62f03050a0e317806082bf057c1f083e9034d057e02a83e10066) (q (ReplayFast.packedGroup 6 0x4440108e2b0f9a0d72051c61b080e53f4a7c836d0f9a44b4a28409981460d4404c40f598fe04941928baf05320bd47ba40998056026400f862f02ba0f8407387ff01ea4a5c00040f58c5e1ffc1f0802b003e329c07a80ffaae6044400040f59e7e08c467140df81be08c47d783d1165502661a882a3013101d609f81ef02e21d8c03a40e781ce2d52074c02b1779039e0c08c3b01bf2f4c84f8ad4819b16dca3e8232804b17140124099842a4d0a015c02b03de16b409f80990e86033204cc09900563c0497980df08661ee4bc081ee81bf02643dc802b1e021d8c09f89b9007d026601581ef027e037c3a185ad0132419206fc02b03de1ee431787ff24f61ee431787ff0ec61d0c82d40cd9d0a2e1a05fc07f058a5a9204cc909233a33ac7428b8a80db101caac836d01e900e601c82b680ab2d3c7fb402baf62007c317805500561ee454480e880ab00ac1f087b9003e18bc02a835900da0b4c3be82552c1234b404c8715018e091404eca8b02b5026630c8079018e5e2c22c80bf257101e631580792ca617e409c871080db3c043ff959080ab1ee4015806d00660f8400f862f05a602642e196a50da2585c1a880550e2a031c06f82c480ab1ee401580990b860d441f082d32d4a007c30c82c500a902663dc802b07c20b4c04c83510f72007c38a802b00da00cc1f085e1018e4334073807f0bce033407f92950736027207fc2c90981039e31786d12c2e069406fc5e701be4fea05fc39b017d037e39481150aaa4122063d4f91c5602b417086f10e464fea04cc7b900560f84169801f0c320bfc03f835100ab00ac12a87b900da00cc1f0801f00aa178203fd0cd2f15015630c86d12c2e567cad081192286035486385090de211946c2402b803e00ac5b2802b021e015401580ff07ce031c3c8843300fe170c405407f81fe015401583e7018e1e44b0e97610e3610c421983c90f72007c03f81431d72238c056832706521ca404c91ff01be48dc098812b124e14cc5a38b4d028a2d2a04cc791086210cc1f3809916a5031e3dc862f0ffe180c07380c716ea08c408585c310962e6a085c01f00fe3f0207fc0ff06b201543dc810b014604cc2cd8200826706ac9fd801f086e1e443be81330c321c544ec801f27061df41008a452572063c32d90cf1c0215da099c04b026a3f7c4ec410b81fe01543dc862f01bb4e2c06e40f592ba03d206ec0dd03fd03fe015810f0056015407f85ab0b86144cbb88909233a042c3c89761064e2dd409984351eba0f5455541338266007c63f957929f104ce37b87450f7d042e36887b90c5e1ffc07380c707ba585c81940c7818e2aba07fd609005601543dc801f00fe050c08580ff0f225d840998435063a5da2099d761003e1ee4b04814300fe38aca7c91ff064e04c41398b528217007c3dc80552c12050c03f956301fe0d44bb086192c1215647158a9929f203640d640ff8f720b4a073c26516ad035e37180fe8057007c02a80d700560d641f38603126a2424485889b233a245490680e70e8a3202073c7c10bba32040fb8ae281af00ac3dc803300aa18bc07380d681eb1114b1140e787ce1ee49c580dd87ce58241ac801f028610e43ff81ab13b24e0c025926f12ba15dc6a881e681af07fc015404ba7063e6a015c7b9003e18bc0258c2d01ea035c2178433190200ac15b80010762044494b94e71dda3f04a2991171bae414a06bc01f0096035c2e186d12b323dca06bc7b9006603d402a801f0096035c3c8961d086230b40af8143013203740858f748133007c03f81ab0efa18ac2ac861901ce01ec01091cb23a2456c04c40f5803e01540258c2d02be03d42e186d12b32408a07ac1330f7200ccb04801f00aa012c616815f2ac601fc0a1816303561e4421a80f501ba4094085d5f3190254cc57140f5aec258242ac801f0c32039c15d8327080e10341b683bb2c5603d40854163803e30b40af87b90c5e1ffc7da9035059a3ff474a82710512044408f8fd520663b7c81886ad0da21b2c273845b192d04ce00f8055009630b40af81330b861b44acc8f6482bf0f4cb5941338f7200cc02a801f0096035c6168351003e01fcbb088510262039c375816d23fe0104092832b12fd012e00f862f0266012c217843300024a5c212404b826601543dc80330c06007c0af81ab0f225d8421a804b0b56144cbb88327121255642069175039a07b40f580bd028253f463f968904a1012e01997610e361e4421a9609003e18bcab1807f028653e471580ad064e02f408881190e5235bc2d28195031e44ac40d8047009604c425e8273022a2b2c2e6817f1d59050e38a86190285057e09987b90c5e1ffc16684388287558c06184a92abe594caae955b0ce6429c0f086e9082104ce02a87b90066180c00f862f1cce0adc7bc87ff035604cc2d585c32ee21b444848f7322ea1b4c0e781ed05ea375c6f78f74826701fc79a82f105e63aec7ba87150186141caaf816a82171df4315864281d300cc5b240dd97ba31ec7a58adc81af1ee4317813280ab15643dc801f0c5e171402a8215233642942ba86d12b3203a43ff8f8a81a70c7418d8ef880ab17142ac87b90c5e015410a919b214a15d436880e90ffe10aa051c62f045d01560c58055040201543dc862f0ffe0fa4a34405587d2062c3dc80331f1a007c0b185c50c5e00d43ff82152336) (ReplayFast.packedGroup 6 0x3994009c5c50ab2062c31480b90efe199c332936f0b5217ec63c8485016e4a32007c5c50c36059c8e89241001e004c00b82eb0f9a56a400040178696003a009c00f02ce49043a8861b03164c4400b80150b8a004c834812305d5004e2ac85c50316186c98889ff0b0e18a410b8554801f059c30d818b004a49041f49311002e005400782170f8e0e1c403400f8c36062c9888217002a005c2c38167051e490401a861b13fe15640c585c5004a0fac01586cf07d207ecaa891d1002627cc00790cf006500d63d2838680674f548c280330071003e30d818b004a0fac1f489ff0b0e4bcc0078c91079630b45b18b5d16ce00d45ad400f93e6059c30d818b004a0fa497987ab0fae0a3c4ff85590b8a0fac01586cf03f655448e893110b0e0054ab99413006600e49ea83b1001e1014086833680732d1c5b98b7916de2dac5b680358c0214ec8b8403380a604b477680c5189900ae30d818b004a0fa471f400f8c3627fc2c38011001e17142b9844722ee29dc3d5818b0ab22f5c0158673039613541da945e8057198431484d6804300ac01a803307d20f841e48021003e18bc91d803900b206043028b59007e54cc7cb8bd880b3007c5b28039af62008401983e107d20f9c91d809b06c204fc30d801f255a016402d80830072055c15b8f350f9a00f48f88ed12a01016e09f861b003e4ab417d4059803e10bc21982fa80670164a59803300b201d409f8a6506b201b402d923b0042007c13092b90a2601ec03b861b0c0a3004183893503a61d6c4cf890880f70d6c30d860500ee2ff40e987a1126a241c48488a722ea100c0f681eb058602f40a094fd218a47ca03bc61b0c0a073c49a890922ea486c0f68141017a47cc3e690c51c5501d6019923b177e01640108077042a01d203bc02100b6025a03ad659054101b6019805b2476008400f8b6517c632a49938c8c80b7083c02c80212a6e59640cf4059af62008402c8f17012e016481f803280b3488c0198f17027e186c302923b0042007c3178059185a24d401f8c8d1212242c2dc8f97213648345ac83dd01d602fc1d7814125162f8a02cc0331e2e04fc30d8021003e399c21a805900ea1d6c05f813b00b601b401e8e2a80eb186c956805b218e00f4715811902225804368802d00aa5914569403d8c3615643e491430079016e30d855929fa53e42f580d50f9a1f2427b85d528a1016630d8935121245d402c92ad00b631dc036815529f101b686380ad228607943788e4317ad016e71594fd0f9a3b5cb6440598c36156405f9255046a050402c80bd1c560b2ca7e40598c0a2f2c0f481d317f900fe17e8ab2807b374cae8403580420a52019c021006603a2010c02b003e18bc01e923b0efa234478097610f62329c01a83e907ce10cc21880e7007e00e401080c32abe07bc1418171021d00fe94b824f2ada460402480f4804310c4219801f00721c54254911d0c3201ec01080d6806b00f400f802b2476329c780862f006a016401e923b005600fa02cca6501b900d601e8f01247600ac01a8f1700e900d61a8802b007a48ec00f8f01006a039cbb088d700b2433494b918100da0c9c1464059a476007c6538bbd01be338a01fc13f177900f601e973b007a0f9c04c801f00b2016c09f8059007a0f9c1ac8437042a4ae485c803e80b74e2c9b64059807a0f9c04c8359086e0854b0e801f0842016c02c8a2300ee041cb87405b807a0f9c1ac85a101321eac02d807f027e265495c8a2306da022436c407f87ce0d6421b8215087258740518077a5724e2c51182d906da126caa1405b807a0f9c04c8359086e085421c810b144500f604c961d003e01dc01e83e1255252148e39377296a4b8403f8327064a4bfc77c91ac807b01dc04c961d0f56007cabe824f04a22b9451a80170cae0a3c0fc813f00b60fa401e405b80ee007c04c835115ca093c128828f23024a5c46b862f010e00b402d4077813201dc1f08363074e0ea40a087370eb624f40f74077803e03fc640801f01fe01dc1f48101079202643d584211ef2016430d87d50e6e033207fc10100ee18bcb17842f01fd040600f81011902040403b843108660fa400f83c9024a03360668b64824b30b439b94d507620e02080c0770132235c08081ef07d205c409f8431086618bc01c87cd00b62dd4087cdeb2a720ecc1da83b1046204946ee8e371ded040603b843107d20264051810f16ea0fa421880a30f5610c4219801f00721f34a6a83b102021b445a9812584623cc479c827d1e5d043e21987ab003e020c01c87cd02ae04063748df8807310cc01c408388660f2495382b71e6a0bc449a808312120e24aba4077a4463c5c03b813f03de05c45ba835d0e6e24f40a88aaa819b24d44858915019901de04c8f17003e04045b28e6706a229dc30d961d0f56007c05182d905b601dc6fc87d903421b442cd96a50a26022c1b6840504d2348c8d586d92d12011cb0b959e820302641a88f170f56007c0808c2d126a057c640890b122a033439b81a106ba170c01086d12b321dcc75441019cce0d4453b861b0ab258743d588d7003e028c16c82db00ee04dc6fc86d10202068499485952d4a567c20291311da10406368860506f655741ae92fb06da16ac0b68633008e2424acf917524361b4a03bc61b0f9a1d5c7158119020201dc339808b0b365544895410b8f56)))) (q (q (ReplayFast.packedGroup 6 0x7c01a822b044e53e4b69822b003e00d411394fd29f21414032822d161a1f3403bd41112fa02949d1406580ca020c5ba406580ee01945f8807f19ba084c0f8807f19ba01945f88213010e2bcc0b88fc91df5021e0328bf100fe33745ba80530106218465f406580ee2dd40e7806515e62dd4041801f006a01fc66e801b043636bc66b8fc92a2a331c2d98ccf089e03144a74065839e020c00f803500ca339403f8cdd297608649f2944b23865ebc67185fd0a66335c66786f90f2a155c06284ef2f5a334a032c065197e01fc45d8cdc8107014c65f807f19ba1ff414d407f80ca008465f4077997e01960298b7480b7016c010806500b6020c53e406580b60194010801f006a19ac32e87172b1e01dc54189a302f6298203bc07f088e5f2403b4065803e01fc03284470cd6197430c87112491020e9d3807f9c66016c4d3813f14f901ee1a5803480ef00d401e80d31c5501d663f806d862600d202dc9a700a6290201ec3152af600d65b28035007a01b40c1803516ca014c64881ab2d3a016a036cb6500a6324491d8b65007a00d40304059a19e459a01ecb6500a600f201acb6500b2016c646893f006a014c64894b129de05047d88ae280b72d940298c910042329202ccb6500a632448e383e126ee0d8c193961d00424c6c65c82db05b209ac1928ef9253e329416f8c90807b00846484035806a006c01e404fae8e4f9c4b18737241a44d4b7a403d9922014c5b2403583de32440298b60804b0ba47f58fef0f0a3f92009c00f0efa062c11682272c0a0f94b81802b14da5352007d7cd03161e9401e97cd004a003c029923b0026301c2e28ed90362049a009d23b0302503c0dc400faf9a004c3be818b2c0a1e94007861b0ab217146da862b006900963d28013001e186c2ac85c51b6a5f343be862b03160094b0280359db20e1c9fd872915920584af183c523ee129c1959129094658540944025a47600d40128b90806b48ec99081b8804b27cc30d83eb05de00d4027802516ca2d4c5ba82311f6d013e3d297cd031600f401a83eb079248ecbe6862f13e62e1c2db82091682076458a8153173e180439b961723e208ea01ad23b001e5f343be818b14aa00d492081b1009e2e1c2098c1b1681013e8d48127168100d63be8a55006900fe0c08998807b19c432f8d6c807328f4019c053134900ae4fc8053132500964f9861b07d60bbc1f48013031617143d58a7700560b3c187821f081a00e4384870309a217bcb0c867304520094493809327e900ae16787ab0316171420685ef007258643d5961d14ee004c834861b0fb21d5c4f983eb05de0c546e6802b006500e61da840680670fa408b87192b2a1b6c403402b94ee004cb0e90690c3627cc1f582ef02360c52012c9cd00a6264200bc61b100e4c0c015401380260fa40c5808a802715642e2818b00264dbc6d985590b8a062c732936e8027005c1a7801706a2186c33386650b8a003c0098c7914be009476c8806804b27cc2e28017002600cc007861b18f20bbc3bf818b0ab20094368870d04d600e42d486b71c1e39bc18e8dff2b3100e6007861b0b8a004c2b9818b0efe005c63c8033004a1c34135855914be49043e586670cca1674357848509ea444cae8800102120cda012c7d72f4e00941404033822e044c973401393e6186c0c580170efe198c2e2855900264fac01987d70bda1eac35980388067186c00993eb02c227cc0c586670cca005c3bf8663001e00cc135954700721eac05d86d924a61aea01cc18b2dae0f0c15980008067005c1a58c3e8027005c1a580128057186c3e6870d08de578a009c6650cc6195c0c580130f9230fc6b68a5f100d004e00b89f30c360bbc32b800f0f7200ac313893f042e3da438c914b02361f1c009957a8057199433186570316186c01587c71ada201a015d3d10fb10096090812325bd005e3bf818b14a209ac1f48e3f07d60fa400b82a9005600947159790804b00ac00b83e907d615642e2818b26de1aac3bf85a9090a0094154861b00661eac3e38acd29f256646168fc5201609c47ee40338056003c00b83e907d615642e2818b0efe16a424282a90cce1994330861b015e009c67482e129f25e42015c00f002e0fa41f585590b8a062c9b786ab0efe16a424280250cce199430d87cb00560a9c057928d0ae500ae007801707d20fac2ac85c503164dbc355877f0b52121401287cb0f9a0aa430d802b00264fd4627402b8552199c33285c50c361564015857309ea444cae894fd2f2100ae0da89272ae630b2012c2a90cae186c92095e302c206c40da9317124e30b401280ef0a0a5074ab9803d1f66201a012c6670cca206c7154017802e007c30d80250bda38e2012c00f0ab217140c5936f0efe16a424280170cce199430d8025062e0c3c056802702c2036c63c40258ab217140c586b30d5627cc30d82ef07d600ca00bc5c50ab2062c3bf869f13e6186c386801705de569418583eb04ce00ac1e187cd004a1aac019c091057d009613782e31b9238a470d809f1b960fdc89e841e802f1c3400f800f0316171430d8559002e0c0c01995e3004a5cf2019c0170e1a1dfc3338665001e062c2e2861b0ab21f34732936f0b5231e424281612c25005e386830d002e00ae386801f0316171430d85592482578c0278025a6de17b46d987d4802f003c30d87cd0f96) (q (ReplayFast.packedGroup 6 0x5ec46104037837202345db8b25011e30847b895191b0e219c01b896927ae3652047d7b1037102360dc82c7176d01368a88034807738aca7e86e927920d741d78064805b00ec016804d011a30840108c06811b060453d80bb0371013601d804d011a26e4053408d807626e4603404d8c5e00b401d804d180e1ff43fd8c2702963ec2026c20d009a1fec3fb8a3d001203b40328c1b041a061c0b2808d011e082a076ca3d041a061c231895911e64b4c69f861301d901363178d0b00c100ee029802da63a2d02012ce1d1c5e0b947014005803e00d42108139000a526c34d957d0eb642e41298dab1c0e0dd401480250ffa1f3401d93a9024200b417a90171e420134758402d803e00d49d490cd08423fd47878fff1d42067409888c1118e19444528fcb07be50d40164131a00a462c41b900309121b42090c005003e1a6c703957d0eb642e476d8139000a00943e6801f0d36381c01a803b27521ff412980292afa0dd46d5949b08423b5475a8e77009b067414883df114621040ac8131026500ee00280250f9a007c34d8e072afa1d6c85c8139006a10d41df9742804b0d4409c8438800b00ec00f90cd004a1a5c129804d269a004409c813b25de181c01a81ef000a0d8cb64403b9576007c01286971b564334129804d269a07bc1578c02804b089c00f87d3267e04dc70386570cb2196c012843500761eac090956f081900ee00f80351fda00ea012c01f006a04dc70386590cae196c09f8fed1c2a04e409a8ced004a40943c2904e827f089c3d5907d024255bcaac4137a67e04ec00f90cd006a0d4409f87ab24d6397409b413f86a2007c8668035027e01340a1413f86a2007c8668035027e050e9a68136827f007c1a8807504a61964170813b027226e4ac9861b017d04ee00f824f15ca0944147956d2af2433401a81ef06a204b209cc01f219a0e7c80a81392ada55e409d4139803e0e7c8669015269a04e40f7839324de48242198c028273007c1cf90cd202a4d3401a81390022012409d96c903de00142178c02800b39e4b01800505ce3c342b18fe682774d3400f80350fa610c409b4139803e0e7c8669015269a00d412987b50cb21a5c218843300763fb409bc12d03dd04d667685651fed026606c809882670084568413193e604fc635412dac06001417a8f21208a158c82a412ba0963ee41799000824b368c11c405b80b61b62090c05b03f1046e02d87da821f016c0e040c980b60322086c05b0de9042e02d83868213016c517410780b61c2a080c05b13a103fe02d8b2281eb016c59040ef80b62c7a075c05b13e903a602d881a81cf016c4f540df80b61dd206ec05b0fe1035e02d954281a7016c9d940cd80b63d0a05dc05b182d021602d80848173016c6b640b180b61d62057c05b2e29029602d82368147016c136409f80b6584a04dc05b2255026602d954c812f016c0c8409580b61c82048c05b0f51022602d9244810f016c900406f80b641aa01fc05b0ce5009e02d80268007021c1f080890006006c04383e716ae26e455781ef003e00d40b88b792d5a08c43a58f072afa3c8a001c089010e0f9c5a980890036021c1e481ef0436007c0018daf215647f43fe85fd044a09645de4003811200fc00d81ef0aae086c4dc8aab2d322e6cbd8876f00de2d040be80910162000c5de40918a66152c2c88ba881130a74043c21b1ccd018e02d80628107045470440778a22046c284405d9f760174801403f84de585a019c2cf0069008e1ba8060802f00f418e8e2a802b278c6a2401380ee00cc00a89f9002625cc1ea8999030254cc4da401380ee00cc00a803f006601dc4da8017148600544fc899902ee24d4519890922ea00ac39b8013004500ae9c49240804700cc03b8015148e266449a890b122a16dca3e83c92c11005e03b803313f2005400b92a1148d005e4cc8177002628ca00ac09b00ee19c41138023002a197c116802b010605b41be87612642005a041c0770056005c04187f72e06504400993a28107005c03b802b044e08b40418a6d00ee19c432f80130ec9020e0f88088802f01dc04380910106005c03b802b00a60ce4b0e8997079e45aa044c22700460054116817501120df2048c0770121020e03b80830123291c02989a8810701dc041808780c22662041c22b045a101c0298415132d005e04180770ce208ac113865f045a00ac04a808b012e005c1be87cd010e1d9404c8090802f025c04882270456022c03b866d0046005432f94211e364e8c4be87190a02005c38940978122089c115808b013e50849d185c10c26025a04fc0770056089c116970306f9020e03b80830055025e336865f0c8214043874083810608b4113970306f5020e04d82270456022c1168617012e020c1bd87cd013e4fac4be409f844e08b40b9409780ee00ac1138617045a0decb7c809712f9026e03b8094813304648b14097844e08ac04587cd27d5024611582272d8e53f401a408b861e53e401a40898ce2197c3b24083805601de1a8822b044e007c01a94fd29f2197c33680830e2e141403286712abe01da043c6710cbe07c43b24083810608ac11684071451020e032801f006a08ac113822d0106021c0448fab05da40ec58684310f9a0dea044c08700ca08ac1168407044e0fe46de84312081021e032822b044e08b47f18f9d06ee3f942188b0c8107) (ReplayFast.packedGroup 6 0x4640978157075a12fc20281151ca62f1a041c31d023a048c08b955920fa055434b8695097e020a059d4a30439029e3fb9670812f025c40440a19fd60b9c801409986ea0dec897835c812f025c010c021003d01a62cb859b00d1025e3fd8002811f03cc142401b80365cda046c9b92e6d01dea7e8070807f08b4399803e80e7157c0a1406d8f4a042a02cce2b011d01461b183f480933ac475082f31d210036029800d1a79010e3be83c6803b014c5c34011816618bc01182270022007434b804f00850076011801100f61c9c024805b01ee02cc317822700da02f400e80510d3a43c406480dd010e17a42fb9793108a49ac404401d802201ec02d806d017a03dc113808d0022016c011807b009209dc09b80f720e24c74059862f044e036c03980dd101201841fa8058802303dc113801d0242004404b8077022e026204bc01d00461c8c3938227012d004600e80230e461c9c1138011012f1a5c03f8131010e02c2008c01d0242008c39180f70166089c960801101aa0364046c0c90bd217dc04b4011824203dc838931d030201d405080112502029c0b7869b025a2ec200ec34f004603dc8388723016618bc113801d00fe023405f880901ba2f7c34d869d048a028482d92812c8502fe06a80d902b2077c06440b381ee066400f408d80ea0a140744049803a008c07b8199044e0234021c80901b9007601180f720e2089c30e87a50086016c030804f01be023403a8a8b064e02f43a880d70192034c013810f0bee007404b404380461e9430e8727044e010c3ec869b015e2a2c05f81450e6602cc03a8f6301fd010e01187a50c3a03dc113862d00de15740248133008613cc772813f2e1d012601187a50c3a03dc83882270c5a090c086813f00920a14013409781ee089c05985090a22046404b40778a1a048c10185e90bee01da03fc6970235012606a81dd13a9010e0248043025100de113802701d201442854031a31a30c2015c25b00562cb4010801f005f086c392402b8fba008e0118021006d008e03f802f1722008c0c1807f005e32fc0118d4b254200c2011c07f005e32fc5c8802b1616008c0c0909f180d00ae03f802f197e2e44011803100fe1dbc0158737005e32fc5c881810b6e301c7e181771212242c69f9175122a1e2cbb69389083d00ae03f802f197e2e4406886050302301cab38177121234fc8ba802a81a301fc068802f80fe2e44018802f0302301c5c8932719e218bc01c91c705b2039c1c7407f80a600c40ae802f02be014c018802f02ba01fc0758b8716622aaca43896723ce27cc4fe40eb8062057403f802f00a605740b08b410c5e00e4918838f01d62ef20b0d48102bf48c45de415d80a6105420b8b8725822d0203fc02f00fe131c018415b852e0db4aae816d2abe2574aa8803c82b30b8c7f6411b85c64452063c2e3018d0276171809c80f30b8c03c404b85c6012a01ac11b0069055e171923682ab0b8c8f240c385c6030a0a9c2e3037d053e171856e820f041c01a4101820200d20a6c2e31865052e1718fa8828b0b8c99a414385c60a9209fc2e32ba104ee1718fde82730b8c74441379bda00d2052c0a5006904d6a91803482670b8ca44409f813e00d2098c2e32ad904be171915482430b8c86640ff85c6431a076d0870069037e11f803481b7091c01a40bf85c6095a05ec2d1006902ee11e8034814f0b8c12940a185c60b82047c31700690236120803480e7092c01a4071861a00d2033c355006901866568034809f1c3401a403b9762014c69f402f807600dc00f804f042e084412d802f042e096c1088617180e28f46a68b912cd605f43b78cf10f56018403381d5269e0f7469381a9238e2b3c1678081006a037c07f965d1a5e3b3408240678c2e085c1088c070ede096cb358cf10f565cec030c25b02fa2e4403280a127c6053494181050e6e17040b5404f803e00dc093804f00e5016e06d8034809f014cb8c8b40807700dc00f8009100200ec018c0311a9900ee01d804f042e096a027c03b024e096c439825e80771dbc01d951b2a2a049c027874300b617940308b911a5e07246938d37254a156c23b819b0a6a16f2030c05307b62e8c92f8b9a80b730346038c1307b6497a027c1f1020900ee3b78211007604142e0861322c629c49f78123023e013c02993df180e349c032817d269e0694b9881d4809f2e440278b4080774f845c89291168100de001801f811e02ec00281a7176e00dc68a81d30372007c01a80051b261e6c05d92791ae22c941f0805b2962361c6998d5d04aa184453d8e6706a200ec42b885d1c76256c63587c3013a1bdc5b8403b84aa18640f681eb017a0504097803b013a02fa02dc0371a2a02ec6108b252cd6365201bc1b9000a2edc01b89c900c100de05d800503723c040d3400583725ec404680ed1b2a06e400f80351842016c01b84191a2a5cec93d83e106c64c6c002843525260ea201bc1b9003e00d45db80371ae20314770805b9842023401b8d71176e183c0dc801f006a03144dc8b25014e016c0388141029e361c3ad9255269a140c219806680b700dc0dc801f1f5231dc0768d95083234543d5805b07c20d8c0248047074d029e04680ed1b2a06e47b68419014d03b691d81b8806f00dc05dc9b90371029e98d8d14806f06e401b8d15011a29ec46c4037837200dc91d8d950832))) (q (q (ReplayFast.packedGroup 6 0x244032874b0ac21d8c791400d801a008c3d880050c2a154402c976128e20d8c8e38acf0bee078c193804300824ddc0ca80d907c600dc28580210da2011418e89268063028401d400d800a297c015802300b2171c78a8009055a0194003c77d2ec251c41b191c703c6117401f40058062011c00a8033000a007c26c8059006a172c04993cd001a16b490b8a5b000e019201ac01500660144001403180a600c45a0800500b203d2018c00500b200c402d81048063014c01a8b87003e00142a7802320ca242c48a806b01264b3c03283cf0bbe1d2c35c9787006100d6029806f006a2ec2037c00500b2016e9e6806a806b104c0ec801f00b2008c83285ad0bfe241c4af88a700b600243d293fb0e461c9c058906d00c9001600f8023004e00142da803500a62d04035806f020a003c00480972f4a4bcc4838b87114e016a037c023000a00d40298b4100d6062c00f80270b6a4194483890b122642fc48a88bd00ba2e1c209919920da163c03283e500de0084b0b880480df53fc011405d803e008c002805316824194485891500d6062c9678065079e177c6a9961680b7104c0ec88990f360ce462a84010dee0ba4161805b00e900d603b80470046001401980590efa1c8c393806b2bf61b44037801325660f941b383652dce0c9c1348321006a03a402e4013803e008c032801302ee003c082407780d2008a039cf370021013e5d18053009d000e0018126801b000c006401980060062037c003040901b600196568013000c004406b80060e3a034c0031401018e0018a3a80c3000c51f405180060872027c0031a5d00ee0018d368073000c1fa40338006301a016d1ed014e1fdc34980dc804b1ca42a584550a5e17d4149401d80220844641401380062f92005c0910f6200cc20685f72ab204d47d9807b0016016c2a8813700e2142c083895d26ae43c2005c0330f6204d4047840d027a018c04f800a80235c64002c0050006419a002d40f000a0052005c0df00ed0016a07801f004e4c64002800303e600ec01685ff0056212c52680212cfe0192002d319281e07cc0138005005a00ac00587a524d60094029884b1c76180445c8ba307ae013a005c003263207cc016802b07b6004400586d107ea408a005c0030c361e9400e931900220fdca078a0100721f643158f5f030a0984393801300a25c7482483730016155201cc003007201b2008c00300a64c64a0787a5003a0fdc31580272c2e00e4002819314021c6c9518f5f030a519c1308ba900a24adc1b98ba3001601b499f400b800600e430d85590f9a018409f8011001501660018038803b000c83d801d19e101260018cf0803b41ec00e404780062e42013c223004d00f6001877d0032049a013c0031a4d0096b3f80218006075200ac00300fd004e001801500a62e6c5d48539003d000e00180208017008c91d8013007a01dc054808b0f4a020c06c809b004e1c0438380890a0a009431591310a02011cbb0840700c607841b780a300de1abc35395a100b20fd4042800b0091011e04587a51d9e4ebc3e687770171009e01e8077011602a4012862b0f4a44c400981db262601943e6931d01b202641fa80272e1d00f63be87a501520d3cb0780ab263a1df43d2960f01520d3c05596e727f61c9cba2862b002601a401e806b00de157403e804680d31df43d2960f01520d3c055818b008618ac0098117001e07440e192e900d21b4402480e900e60522055c01307ea1afc1e283d9032a063c07440a9809e016c01e40a78c2e029a050c053175102762fa85e70aa204e414040918f62185c3fb91d7014e1a4c0664083815a02ac2f58025226101a6081811300d1020629b857f29b901fe00f818117210186331865b01220182035d11d007900be1a7973b07c64ae4b048367014a5cfc04e8245018d000e017800280bf17043098033026a0dbc0ad4027815203c4013405d81423b9a02cc0d704c5015e2a8916280a3064c0214049824e1b4a023c14703a9010604d8042807f026c711402981360f1a00cd61d1f66510439180191ab200fc203832700520e849bb402991a2587400c86db0ea64a3c31e94411f661c8c6ac803f080e0c74b578329064e49bc2ae8f6308161cdc02680c3016a1ec45678059042e04449b18049074e0f240149691285a0204074402980b204ac1ba87b10c5614240a68029008e01040288b91067604145d18ba916823ef46d28ef3208a1144072812480a3032c015930902f23262020c3751ffe3e9c7e7849104ea0102023c1a300a60622020cfa71f9e1a2402b81248033510402680190d361a4c346804100b2022c02e8111064e3a2c15e81d4803315aca20801900830c748e340198032085c468863d0c7258740779441009a1ec4567805f21020104023869d00fe14242fb9470808f0ebc02883ac808305bc0238041049a2e3403b405fac3a1ec4567973f28e20d8c0f1896f004e09341d6804700b10066a2096af009a5874947810d015e020c00c859b01665abc026961d0f622b3c2e581b3037a06ec2aa83af049a03f4035814b02510066b0e9441251e02bc3d88acf0c56017c126869701fa01ac83e933f003203242f1926f1cba08748e583931a49017e02696af28824a3cb0e810d015e020c46891c705b2017c99f947080bf1f3c0aa8695017a017c95d8bc7080a0ea44cd83ac817b) (ReplayFast.packedGroup 5 0x16dc0018005009e18043d2806b0c66242c9fd800f259e245438d810500ca01743a583cf01021e241f980308013505439480308007008c0008007003e011c00a8033001200ac006800b0126172c49a890911aa16dc0018005009e180469d803100da004c4f98019009a04142d3876b018a2b1484681410ac649340e340138026011a006c007003e011c0118001126a24248ba8015006600240158005009e012446f81010025002e003801f000a013c0238023000224d44849175002a00cc0e7800b2d5e1ca407d85a30a6217dc54b80ec8017009c003801f008e008c0008935120e236c3d28005009e00c49918e108013065c035400780460164016800180460004019801d012e008c00083f1006500060048023000e00ac006800b0002011c0608217003e16dcbb889070efa4b3c95988a70fde2e1c1ad879303b247e2000c0070056002c0048005009e014c0e7801700921e6c01081050036007c0008f79268207d408f84e7209900863cd87430b620234110801e802f0034003802b001200140278021020a005c046801e802f002400b906480430014027801b003e5e9400bc90917060132006c00b0f22008a005c0070056023404b4007800a013c011862b032e05f4003806b00521ec40058065036e041430985c100be4fec025973f02a6005a005c007001200a406080230efa0062003c009008e001c7a58064800f001c01e8022800f011c0048005009e01240058007001a0412005c79b039e065c31281f30c1a007c02896390b7231746f48907121223ec8ba857c800f0024024879b008e073c0308063000a013c30680230b7e3d2c032927924ae01ec85f802f2786008407083dd004a5ea4018862101ca038c15a8e2c800b001c01180050c2a01cc0198a5f0056002c0829321001b00243a180292f46011a005c0070046001430a80730066297c01580570b821fdc004800d131a00a402380491a66002a014c0531efd00360048065035e3dfc023400b800a154402c802321020954005809527f61da424080868017001402b85c10c2a008c52f802b004e15c4010877d2e720f8c84087f700b2002c3d780870f660d94074809d0149002e3be973900ae1fdc2e085590c2a154431593fb203e42a40c7809b01d2134c2fd850f016e01e403380bb00e1001e0028615004618ac02c87b1001a04142ac85c102124bd4005898d0efa0d8c003809b23ee00a2019c0cf0065002e0028023001a041402b87f70aa21c643d886150b82297c015805900ca0f54bb0816b001604ec0a78017022e044406c805503ce00e48ad82971e2637ca006c023000a297c01580590ac20034032817102a2)) (q (ReplayFast.packedGroup 2 0x8c00087a527f61c6c3be8007000a013c00f86010b6e18cc485920d1212426c46a890711b6000c315801103264c7401583db183a00c42648537282a147423a858d01c2447c10381050bd213ac5e485630101002e003801f001600cc0118005009e01a494d871b01c203e414f80308017001c00f80010046) (ReplayFast.packedGroup 1 0x6014c0058b87000e007c00080230b6e001402786010f4a18cc48390bf11b64fec38d800d006646642c68008801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42448 : (runProg 6 (evenMask 217) (s42448,get4 s42448 0) p42448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3312 u120 120) u124 124),(R (R Z7654 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R Z773 u95 95),Z4445,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1490 u30 30),Z5267,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2331 45),Z6312,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3519,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z998,Z4703,Z998,Z998⟩,⟨(R u107 Z1827 107),(R (R Z5439 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z6769 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z381 72),Z3738,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1128,Z5010,Z1128,Z1128⟩,⟨Z1985,Z5724,Z1985,Z1985⟩,⟨Z2768,(R Z7184 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4105 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1317,(R Z5141 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z5845,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 Z3054 60),(R Z7379 u16 16),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R (R Z7735 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4519,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R (R Z5303 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6424,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1022,(R Z4910 u78 78),Z1022,Z1022⟩,⟨Z1863,Z5497,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R (R Z6820 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3794,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u87 Z1181 87),Z5045,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z5753,Z2028,Z2028⟩,⟨Z2827,(R (R Z7261 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z587 u16 16),(R Z4170 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1348,(R Z5166 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2237 107),Z5984,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3121 45),Z7424,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u65 Z63 65)⟩,⟨Z922,(R (R Z4576 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1677 u94 94),Z5365,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2483,(R Z6540 u95 95),Z2483,Z2483⟩⟩,⟨⟨Z256,Z3632,Z256,Z256⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨Z1887,Z5615,Z1887,Z1887⟩,⟨(R u60 Z2648 60),Z6933,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z5069 u56 56) u78 78) u120 120),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,⟨Z2076,Z5777,Z2076,Z2076⟩,⟨Z2956,(R Z7308 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z612,(R (R Z4240 u56 56) u120 120),Z612,Z612⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5192 u78 78),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2269 107),(R (R Z6068 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R Z7836 u64 64),(R u65 Z118 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4632,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1772,Z5402,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨Z1093,Z4961,Z1093,Z1093⟩,⟨Z1953,Z5646,Z1953,Z1953⟩,⟨(R u49 Z2700 49),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R Z1280 u27 27),(R Z5096 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2155,(R (R Z5812 u56 56) u120 120),Z2155,Z2155⟩,⟨(R Z2994 u124 124),(R Z7355 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4296,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1440 91),Z5217,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2313 109),(R Z6244 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3234 u64 64),Z7574,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3316 u120 120) u124 124),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u1 Z9 1)⟩,⟨(R u72 Z808 72),Z4451,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5275,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2335 45),Z6324,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3545,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1002,(R (R Z4713 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1837,Z5458,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3759,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨Z1990,(R (R Z5734 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2778,Z7196,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z547 107),Z4113,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1327,(R Z5146 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2221 43),Z5855,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7390 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R (R Z7740 u30 30) u64 64) u94 94),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5309 u56 56) u120 120),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1027,(R Z4916 u78 78),Z1027,Z1027⟩,⟨Z1870,(R (R Z5505 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6843,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z402 72),Z3810,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u87 Z1190 87),Z5050,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z5760,Z2043,Z2043⟩,⟨(R u87 Z2833 87),Z7278,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4186 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1355 u94 94),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2241 107),Z6005,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3139 109),(R Z7433 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R (R Z7782 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z927,Z4588,Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5371,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3639,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1065 u23 23),Z4942,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1892 45),Z5623,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6945 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z469,Z3863,Z469,Z469⟩,⟨(R u87 Z1229 87),(R Z5079 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u72 Z2082 72),Z5782,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u60 Z2961 60),(R (R Z7319 u16 16) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z616,Z4264,Z616,Z616⟩,⟨Z1413,Z5200,Z1413,Z1413⟩,⟨(R u107 Z2275 107),(R Z6100 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3186,Z7502,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨(R u91 (R u87 Z979 87) 91),Z4673,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1777,Z5407,Z1777,Z1777⟩,⟨(R u113 Z2515 113),(R Z6624 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3694,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1099,Z4980,Z1099,Z1099⟩,⟨Z1962,Z5708,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1286,(R Z5116 u78 78),Z1286,Z1286⟩,⟨Z2178,Z5821,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R Z7360 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4300 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1445 91),Z5238,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2317 109),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3239,(R (R Z7599 u30 30) u94 94),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z7691,(R u65 Z20 65)⟩,⟨(R u72 Z812 72),(R (R Z4455 u56 56) u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1518 u95 95),Z5284,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2339 45),Z6352,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3553,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1006,(R (R Z4718 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1850,(R (R Z5469 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3763,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1144,Z5024,Z1144,Z1144⟩,⟨Z1994,Z5741,Z1994,Z1994⟩,⟨(R Z2782 u120 120),(R (R Z7239 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4126 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1333 u30 30),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2225 43),Z5862,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7397 u16 16) u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R Z7758 u64 64),(R u1 Z39 1)⟩,⟨Z894,Z4556,Z894,Z894⟩,⟨Z1669,Z5342,Z1669,Z1669⟩,⟨(R Z2457 u16 16),(R (R Z6460 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3609,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1031,Z4921,Z1031,Z1031⟩,⟨Z1877,Z5603,Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨(R u87 Z1197 87),(R Z5058 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨(R u113 Z2924 113),(R Z7295 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z603,Z4210,Z603,Z603⟩,⟨(R u91 Z1388 91),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6032,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3147 109),Z7447,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R (R Z7789 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z931,(R (R Z4608 u56 56) u120 120),Z931,Z931⟩,⟨Z1748,(R (R Z5378 u56 56) u120 120),Z1748,Z1748⟩,⟨(R u49 Z2496 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3656,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u87 Z1071 87),Z4947,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1924 109),Z5630,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6962 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5083 u78 78),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u72 Z2090 72),(R (R Z5792 u56 56) u120 120),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2978,(R Z7333 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z627 45),Z4277,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1427,(R (R Z5204 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u45 Z2300 45),Z6156,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3205,(R (R Z7522 u30 30) u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3496,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z990,(R (R Z4678 u56 56) u120 120),Z990,Z990⟩,⟨Z1781,(R (R Z5413 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6696,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3712,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z1968,(R (R Z5713 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z7033 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4080,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1296 91),(R Z5121 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2202,(R (R Z5828 u56 56) u120 120),Z2202,Z2202⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4352,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1453,(R (R Z5243 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u109 Z2323 109),(R Z6277 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3261 u95 95),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R Z7703 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z822,Z4467,Z822,Z822⟩,⟨Z1588,Z5298,Z1588,Z1588⟩,⟨(R u109 Z2360 109),Z6388,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z191,Z3561,Z191,Z191⟩,⟨Z1016,Z4732,Z1016,Z1016⟩,⟨Z1858,Z5487,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6796,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z394 72),Z3769,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u87 Z1175 87),Z5035,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,Z5746,Z2017,Z2017⟩,⟨(R Z2786 u120 120),Z7255,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z567,(R Z4150 u78 78),Z567,Z567⟩,⟨Z1341,(R Z5160 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2229 107),(R (R Z5871 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3113 45),Z7406,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R (R Z7771 u30 30) u94 94) u95 95),(R u1 Z43 1)⟩,⟨Z907,Z4572,Z907,Z907⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5348 u56 56) u120 120),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2477,Z6472,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1036,Z4927,Z1036,Z1036⟩,⟨Z1883,Z5610,Z1883,Z1883⟩,⟨Z2628,(R Z6920 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,(R Z5065 u78 78),Z1201,Z1201⟩,⟨Z2054,Z5772,Z2054,Z2054⟩,⟨(R u60 Z2947 60),(R Z7302 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z608,Z4229,Z608,Z608⟩,⟨(R u91 Z1395 91),(R Z5185 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2249 43),Z6052,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R (R Z7455 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R (R (R Z7795 u30 30) u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4618,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1768,Z5389,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3677,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u87 Z1082 87),Z4953,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨(R u49 Z2686 49),Z6978,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z480,Z3878,Z480,Z480⟩,⟨(R u72 Z1244 72),(R Z5089 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5803 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2990,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u45 Z634 45),Z4292,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1431 60),Z5211,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2309 45),(R Z6204 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3209 u94 94),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3503,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z994,Z4692,Z994,Z994⟩,⟨(R u43 Z1793 43),Z5434,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2524 49),Z6726,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z335 72),Z3719,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1122,Z5004,Z1122,Z1122⟩,⟨Z1981,Z5719,Z1981,Z1981⟩,⟨Z2754,(R Z7178 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨Z1310,(R Z5126 u78 78),Z1310,Z1310⟩,⟨Z2206,(R (R Z5834 u56 56) u120 120),Z2206,Z2206⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4430,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,Z5262,Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3294,(R Z7644 u95 95),Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3313 u124 124),(R (R Z7655 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R Z774 u95 95),Z4448,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1491 u30 30),Z5271,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z175,Z3521,Z175,Z175⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨(R u107 Z1828 107),Z5441,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3739,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1131,Z5011,Z1131,Z1131⟩,⟨Z1986,Z5727,Z1986,Z1986⟩,⟨Z2769,(R Z7186 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4106 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1321,(R Z5142 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2216 43),(R (R Z5848 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 Z3066 60),(R Z7383 u16 16),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7736 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z5305,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6432,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3582,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1024,(R Z4912 u78 78),Z1024,Z1024⟩,⟨Z1864,Z5498,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z399 72),Z3795,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u87 Z1184 87),Z5046,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,Z5755,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R (R Z7263 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4172 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1349,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1349,Z1349⟩,⟨(R u107 Z2238 107),Z5992,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3125 45),(R (R Z7425 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R (R Z7776 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z923,Z4582,Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5366,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2484,Z6544,Z2484,Z2484⟩⟩,⟨⟨Z264,Z3633,Z264,Z264⟩,⟨Z1042,Z4936,Z1042,Z1042⟩,⟨Z1888,Z5616,Z1888,Z1888⟩,⟨(R Z2651 u56 56),Z6934,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,⟨(R (R (R Z1225 u8 8) u23 23) u56 56),(R Z5071 u78 78),(R (R (R Z1225 u8 8) u23 23) u56 56),(R (R (R Z1225 u8 8) u23 23) u56 56)⟩,⟨Z2077,Z5778,Z2077,Z2077⟩,⟨(R u60 Z2958 60),(R Z7310 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z613,Z4247,Z613,Z613⟩,⟨(R u91 Z1410 91),Z5195,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2270 107),Z6076,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7467 u64 64) u95 95),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R (R Z4636 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨(R u113 Z2512 113),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3688,Z315,Z315⟩,⟨Z1095,(R (R Z4962 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1955,(R (R Z5648 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨(R u91 Z1281 91),(R Z5097 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2175,(R (R Z5813 u56 56) u120 120),Z2175,Z2175⟩,⟨(R Z2995 u124 124),(R Z7356 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4297 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 Z1441 91),(R (R Z5218 u56 56) u120 120),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2314 109),(R Z6248 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3235 u64 64),(R (R Z7579 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R Z7681 u64 64),(R u1 Z12 1)⟩,⟨Z809,Z4452,Z809,Z809⟩,⟨(R (R Z1515 u94 94) u95 95),Z5280,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2336 45),Z6328,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3546,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1003,(R (R Z4714 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1841,Z5459,Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3760,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1140,(R (R Z5017 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1991,Z5736,Z1991,Z1991⟩,⟨Z2779,(R (R Z7206 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4115,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1328 u30 30),(R Z5147 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2222 43),Z5856,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7391 u16 16) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7747 u64 64) u95 95),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5312,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1028,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1028,Z1028⟩,⟨Z1874,Z5508,Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z403 72),Z3811,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u87 Z1193 87),(R (R Z5052 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z5762,Z2044,Z2044⟩,⟨(R Z2834 u120 120),Z7285,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z597,(R Z4188 u78 78),Z597,Z597⟩,⟨(R Z1356 u94 94),(R Z5176 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R u109 Z3141 109),(R (R Z7435 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z7783 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z928,Z4600,Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5372,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6566 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3641,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1067,Z4943,Z1067,Z1067⟩,⟨(R u45 Z1899 45),Z5624,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6947,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z470,Z3864,Z470,Z470⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5080 u78 78),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u72 Z2084 72),(R (R Z5784 u56 56) u120 120),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u60 Z2962 60),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z617,Z4272,Z617,Z617⟩,⟨Z1424,Z5201,Z1424,Z1424⟩,⟨(R u107 Z2277 107),Z6120,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3189,(R (R Z7503 u30 30) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R u91 (R u87 Z980 87) 91),Z4675,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1778,(R (R Z5408 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3707,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1101,Z4981,Z1101,Z1101⟩,⟨Z1964,Z5709,Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z505,Z4070,Z505,Z505⟩,⟨Z1287,(R Z5117 u78 78),Z1287,Z1287⟩,⟨Z2179,(R (R Z5824 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2999,(R (R Z7361 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4308,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1447 91),Z5239,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2319 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3248,(R (R Z7600 u30 30) u94 94),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R Z7696 u64 64),(R u65 Z21 65)⟩,⟨Z813,(R (R Z4456 u56 56) u120 120),Z813,Z813⟩,⟨Z1575,(R (R Z5288 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u109 Z2356 109),Z6356,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3557,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1007,(R (R Z4720 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1852,Z5475,Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3764,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1145 u94 94),(R (R Z5025 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1995,Z5742,Z1995,Z1995⟩,⟨(R Z2783 u120 120),Z7242,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4138 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1335,(R Z5156 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2226 107),(R (R Z5864 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,Z7399,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z7762 u64 64),(R u1 Z40 1)⟩,⟨Z904,Z4566,Z904,Z904⟩,⟨Z1670,Z5343,Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6464 u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1032,Z4922,Z1032,Z1032⟩,⟨Z1879,(R (R Z5604 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5060 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2049,Z5767,Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z7297 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z604,Z4212,Z604,Z604⟩,⟨(R u91 Z1389 91),(R Z5181 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2246 43),Z6036,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),Z7448,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z87,Z3451,(R (R (R Z7790 u30 30) u64 64) u94 94),Z87⟩,⟨Z932,Z4613,Z932,Z932⟩,⟨Z1754,Z5381,Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R (R Z6578 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3671,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u87 Z1072 87),(R (R Z4948 u56 56) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1925 109),(R (R Z5634 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6967,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z476,Z3874,Z476,Z476⟩,⟨Z1238,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1238,Z1238⟩,⟨(R u72 Z2093 72),Z5795,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2979,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z628 45),Z4278,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u60 Z1428 60),Z5206,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2301 45),(R Z6172 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3206 u94 94),Z7526,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3498,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z991,(R (R Z4679 u56 56) u120 120),Z991,Z991⟩,⟨Z1782,(R (R Z5414 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6717,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3713,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1108,(R (R Z4987 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z509,Z4082,Z509,Z509⟩,⟨Z1305,(R Z5122 u78 78),Z1305,Z1305⟩,⟨Z2203,Z5830,Z2203,Z2203⟩,⟨(R u43 Z3011 43),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,(R (R Z4354 u56 56) u120 120),Z724,Z724⟩,⟨Z1456,Z5245,Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R Z6285 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3262 u95 95),(R Z7622 u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R (R (R Z7704 u30 30) u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u72 Z823 72),Z4468,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5299 u56 56) u120 120),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2361 109),(R Z6400 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3564,Z194,Z194⟩,⟨Z1017,(R Z4904 u78 78),Z1017,Z1017⟩,⟨Z1859,(R (R Z5490 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3773,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u87 Z1177 87),(R (R Z5038 u56 56) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R (R Z5748 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2787,(R (R (R Z7257 u30 30) u94 94) u95 95),Z2787,Z2787⟩⟩,⟨⟨Z573,(R Z4152 u78 78),Z573,Z573⟩,⟨Z1342,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z5956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3115 45),Z7411,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R (R (R Z7772 u30 30) u94 94) u95 95),(R u1 Z44 1)⟩,⟨Z908,(R (R Z4573 u56 56) u120 120),Z908,Z908⟩,⟨(R (R Z1674 u94 94) u95 95),Z5350,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨Z2480,Z6476,Z2480,Z2480⟩⟩,⟨⟨Z244,Z3618,Z244,Z244⟩,⟨Z1037,Z4931,Z1037,Z1037⟩,⟨Z1884,Z5611,Z1884,Z1884⟩,⟨(R u60 Z2636 60),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1212,(R Z5066 u78 78),Z1212,Z1212⟩,⟨Z2060,Z5773,Z2060,Z2060⟩,⟨(R u60 Z2949 60),(R Z7303 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z609,Z4231,Z609,Z609⟩,⟨(R u91 Z1400 91),(R Z5186 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6056,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3163,(R (R Z7456 u30 30) u94 94),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u1 Z100 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4620,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1769,(R (R Z5393 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3680,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u87 Z1083 87),Z4955,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1946,Z5642,Z1946,Z1946⟩,⟨(R u49 Z2687 49),(R (R Z6983 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,⟨Z1254,(R Z5093 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5806,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2991,(R (R Z7352 u16 16) u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u109 Z657 109),Z4293,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 Z1432 60),Z5213,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2310 45),Z6220,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3210 u94 94),(R Z7556 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3505,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z995,(R (R Z4694 u56 56) u120 120),Z995,Z995⟩,⟨(R u107 Z1815 107),Z5435,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3721,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1124,Z5006,Z1124,Z1124⟩,⟨Z1982,Z5720,Z1982,Z1982⟩,⟨(R Z2755 u56 56),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4100,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1311,(R Z5138 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2210 43),Z5837,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3042 107),(R (R Z7372 u16 16) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4432,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1487 u30 30),Z5263,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2328 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,Z7647,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3314 u120 120),(R (R Z7656 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R Z775 u95 95),Z4449,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1509,Z5272,Z1509,Z1509⟩,⟨(R u45 Z2333 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3524,Z176,Z176⟩,⟨Z1000,Z4706,Z1000,Z1000⟩,⟨(R u107 Z1830 107),Z5442,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R (R Z6771 u16 16) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1133,Z5012,Z1133,Z1133⟩,⟨Z1988,(R (R Z5728 u56 56) u120 120),Z1988,Z1988⟩,⟨Z2770,(R (R Z7187 u16 16) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4107 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1322,(R Z5143 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2217 43),(R (R Z5849 u56 56) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u60 Z3067 60),(R Z7384 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R Z7737 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5306,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6436,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3585,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1025,(R Z4913 u78 78),Z1025,Z1025⟩,⟨Z1866,(R (R Z5499 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z6828 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z400 72),Z3799,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u87 Z1186 87),(R (R Z5047 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2034,Z5756,Z2034,Z2034⟩,⟨Z2830,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z589,(R (R (R Z4174 u56 56) u78 78) u120 120),Z589,Z589⟩,⟨Z1353,(R Z5170 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R (R Z5996 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3134 109),Z7429,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R (R Z7778 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z924,Z4584,Z924,Z924⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5368,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2485,Z6545,Z2485,Z2485⟩⟩,⟨⟨Z267,Z3635,Z267,Z267⟩,⟨(R Z1063 u23 23),Z4939,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1889,Z5620,Z1889,Z1889⟩,⟨Z2664,(R (R Z6937 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨(R (R (R Z1226 u8 8) u23 23) u56 56),(R Z5072 u78 78),(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R (R Z1226 u8 8) u23 23) u56 56)⟩,⟨(R u72 Z2079 72),(R (R Z5779 u56 56) u120 120),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u60 Z2959 60),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z614,Z4249,Z614,Z614⟩,⟨(R (R u91 Z1411 91) u95 95),Z5197,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2272 107),Z6084,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7482 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1774,(R (R Z5404 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,Z3690,Z318,Z318⟩,⟨Z1096,Z4964,Z1096,Z1096⟩,⟨Z1956,(R (R Z5649 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨(R u91 Z1283 91),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2176,Z5816,Z2176,Z2176⟩,⟨(R Z2996 u124 124),(R Z7357 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4298 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1442 91),Z5221,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2315 109),(R Z6249 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3236 u64 64),(R (R Z7588 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z7684 u64 64),(R u1 Z18 1)⟩,⟨Z810,(R (R Z4453 u56 56) u120 120),Z810,Z810⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5281 u56 56) u120 120),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2337 45),Z6332,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z181,Z3547,Z181,Z181⟩,⟨Z1004,(R (R Z4715 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1847,(R (R Z5460 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z387 72),Z3761,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1142 u94 94),Z5019,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,Z5738,Z1992,Z1992⟩,⟨Z2780,(R (R Z7218 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z551 107),Z4116,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1329 u30 30),(R Z5149 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2223 43),(R (R Z5858 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3076 60),(R Z7393 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7748,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5323 u56 56) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6457 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1029,(R Z4919 u78 78),Z1029,Z1029⟩,⟨Z1875,Z5598,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z404 72),Z3813,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5053 u56 56) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2046,Z5763,Z2046,Z2046⟩,⟨Z2893,(R Z7292 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z599,Z4191,Z599,Z599⟩,⟨(R Z1358 u94 94),(R Z5177 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2243 43),Z6016,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),Z7438,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R (R (R Z7786 u30 30) u64 64) u94 94),(R u65 Z69 65)⟩,⟨Z929,(R (R Z4605 u56 56) u120 120),Z929,Z929⟩,⟨Z1731,Z5374,Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R (R (R Z6572 u30 30) u94 94) u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3653,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1068 u23 23),Z4944,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1905 45),Z5627,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2677 u120 120),Z6954,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u87 Z1232 87),(R Z5081 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2086,(R (R Z5785 u56 56) u120 120),Z2086,Z2086⟩,⟨Z2965,(R Z7328 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4274,Z618,Z618⟩,⟨Z1425,Z5202,Z1425,Z1425⟩,⟨(R Z2294 u124 124),(R (R Z6136 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3195,Z7507,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z149,Z3491,Z149,Z149⟩,⟨(R u91 Z982 91),Z4676,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1779,Z5410,Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3708,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1102,Z4982,Z1102,Z1102⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4072,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1292 91),(R Z5118 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2195,Z5826,Z2195,Z2195⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4312,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1450,Z5241,Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R Z6274 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R (R Z7601 u30 30) u94 94),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R (R Z7697 u30 30) u94 94) u95 95),(R u65 Z22 65)⟩,⟨(R u72 Z820 72),Z4464,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1576,(R (R Z5294 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z6364,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3559,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1008,Z4729,Z1008,Z1008⟩,⟨Z1853,(R (R Z5477 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z6792 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3765,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1146 u94 94),Z5028,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1996,(R (R Z5743 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R (R Z7248 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4140 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1336,(R Z5157 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2227 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3108 45),Z7401,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z7765 u64 64),(R u1 Z41 1)⟩,⟨Z905,Z4568,Z905,Z905⟩,⟨Z1671,Z5346,Z1671,Z1671⟩,⟨(R (R Z2459 u16 16) u64 64),Z6466,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1034,Z4924,Z1034,Z1034⟩,⟨Z1880,Z5608,Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5062 u78 78),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2050,Z5768,Z2050,Z2050⟩,⟨Z2942,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z605,Z4214,Z605,Z605⟩,⟨(R u91 Z1390 91),(R Z5182 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2247 43),Z6044,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),(R Z7452 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R (R Z7792 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z933,Z4615,Z933,Z933⟩,⟨Z1755,Z5382,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R (R Z6580 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3672,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z5638,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R (R Z6973 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,⟨(R u72 Z1239 72),(R Z5086 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2096 u120 120),(R (R Z5798 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2982,(R Z7338 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u45 Z631 45),Z4279,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u60 Z1429 60),Z5207,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2307 45),Z6184,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3207 u94 94),(R Z7530 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3500,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z992,(R (R Z4680 u56 56) u120 120),Z992,Z992⟩,⟨Z1784,Z5417,Z1784,Z1784⟩,⟨Z2522,Z6719,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z333 72),Z3715,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1111,Z4989,Z1111,Z1111⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨Z2731,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z510 u78 78),Z4084,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1307,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1307,Z1307⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨(R u43 Z3016 43),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4356 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),Z5246,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2325 109),(R Z6286 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3263 u95 95),(R (R Z7634 u30 30) u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R (R (R Z7733 u30 30) u94 94) u95 95),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),Z4516,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5301,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2363 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,(R Z4905 u78 78),Z1018,Z1018⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z396 72),Z3774,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u87 Z1178 87),Z5042,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,(R (R Z5749 u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7258 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z579,(R Z4154 u78 78),Z579,Z579⟩,⟨Z1343,(R Z5163 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2235 107),(R Z5968 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3117 45),(R (R Z7414 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R (R (R Z7773 u30 30) u94 94) u95 95),(R u1 Z45 1)⟩,⟨Z920,(R (R Z4574 u56 56) u120 120),Z920,Z920⟩,⟨(R (R Z1675 u94 94) u95 95),Z5351,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨Z2481,(R Z6492 u64 64),Z2481,Z2481⟩⟩,⟨⟨Z247,Z3619,Z247,Z247⟩,⟨Z1038,Z4932,Z1038,Z1038⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨(R u60 Z2637 60),(R Z6928 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5067 u78 78),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R (R Z2072 u8 8) u56 56),Z5774,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u60 Z2950 60),(R Z7305 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z610,Z4234,Z610,Z610⟩,⟨(R (R u91 Z1407 91) u95 95),(R (R (R Z5188 u56 56) u78 78) u120 120),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u43 Z2251 43),Z6064,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3179 u64 64),(R (R Z7457 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z7818,(R u65 Z115 65)⟩,⟨(R Z959 u23 23),Z4626,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,Z5396,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3682,Z292,Z292⟩,⟨(R u87 Z1084 87),Z4958,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1949,(R (R Z5643 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R (R Z6992 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R Z1275 u27 27),(R Z5094 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5807 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2992,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z659 109),Z4294,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1433 60),Z5214,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2311 45),(R Z6234 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,(R Z7560 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3506,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z996,(R (R Z4696 u56 56) u120 120),Z996,Z996⟩,⟨(R u107 Z1818 107),Z5437,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z6764 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3733,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1125,Z5007,Z1125,Z1125⟩,⟨Z1983,(R (R Z5721 u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2756 u56 56),(R (R Z7180 u16 16) u95 95),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4102,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1315,(R Z5139 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R (R Z5839 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z752,Z4434,Z752,Z752⟩,⟨(R Z1488 u30 30),(R (R Z5264 u56 56) u120 120),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2329,Z6296,Z2329,Z2329⟩,⟨Z3306,(R Z7651 u64 64),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3315 u120 120) u124 124),(R (R Z7658 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R Z776 u95 95),Z4450,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5273 u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2334 45),(R Z6320 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3525,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1001,Z4708,Z1001,Z1001⟩,⟨Z1833,Z5456,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6774 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z384 72),Z3758,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1134,Z5013,Z1134,Z1134⟩,⟨Z1989,Z5730,Z1989,Z1989⟩,⟨Z2777,(R (R Z7193 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4108 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1323,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1323,Z1323⟩,⟨(R u43 Z2218 43),(R (R Z5853 u56 56) u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7386 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R Z7739 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5308 u56 56) u120 120),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6444,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1026,(R Z4915 u78 78),Z1026,Z1026⟩,⟨Z1867,(R (R Z5504 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z6839 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z401 72),Z3800,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u87 Z1187 87),Z5049,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,(R (R Z5757 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u87 Z2831 87),Z7276,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1354 u94 94),(R Z5171 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6000 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),Z7430,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R (R (R Z7781 u30 30) u64 64) u94 94),(R u65 Z66 65)⟩,⟨Z926,Z4586,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5369 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2486,Z6548,Z2486,Z2486⟩⟩,⟨⟨(R Z268 u8 8),Z3637,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1064 u23 23),Z4941,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1890,(R (R Z5621 u56 56) u120 120),Z1890,Z1890⟩,⟨Z2670,Z6942,Z2670,Z2670⟩⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,⟨(R u87 Z1228 87),(R Z5075 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2080,Z5781,Z2080,Z2080⟩,⟨(R u60 Z2960 60),(R (R Z7312 u16 16) u95 95),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z615,Z4251,Z615,Z615⟩,⟨(R (R u91 Z1412 91) u95 95),Z5198,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2273 107),Z6096,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3185,(R Z7485 u64 64),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z971 91),(R (R Z4660 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1775,Z5406,Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R Z6604 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3691,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1098,Z4965,Z1098,Z1098⟩,⟨Z1959,Z5652,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨(R u91 Z1284 91),(R Z5101 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2177,(R (R Z5819 u56 56) u120 120),Z2177,Z2177⟩,⟨Z2997,(R Z7358 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4299 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 Z1444 91),Z5236,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2316 109),(R Z6253 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3238,(R (R Z7598 u30 30) u94 94),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R Z7688 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u72 Z811 72),(R (R Z4454 u56 56) u120 120),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1517 u94 94),Z5283,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2338 45),(R Z6348 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3550,Z182,Z182⟩,⟨Z1005,(R (R Z4716 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1849,Z5462,Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6783,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z388 72),Z3762,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1143 u94 94),Z5023,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,(R (R Z5739 u56 56) u120 120),Z1993,Z1993⟩,⟨(R Z2781 u120 120),(R (R Z7229 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4120,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1330 u30 30),(R Z5150 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z5859 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7394 u16 16) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7754,(R u1 Z38 1)⟩,⟨Z883,Z4554,Z883,Z883⟩,⟨Z1668,Z5341,Z1668,Z1668⟩,⟨Z2435,(R (R Z6458 u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3608,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,(R Z4920 u78 78),Z1030,Z1030⟩,⟨Z1876,Z5602,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z405 72),Z3816,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5056,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2047,(R (R Z5764 u56 56) u120 120),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7293 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z602,Z4192,Z602,Z602⟩,⟨(R Z1359 u94 94),(R Z5178 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6028 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R (R Z7444 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R (R Z7787 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z930,(R (R Z4607 u56 56) u120 120),Z930,Z930⟩,⟨Z1742,Z5377,Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R (R Z6573 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z272,Z3654,Z272,Z272⟩,⟨(R u87 Z1070 87),Z4945,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1918 109),(R (R Z5628 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),Z6959,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5082 u78 78),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u72 Z2088 72),Z5788,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2971,(R (R Z7331 u16 16) u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u45 Z622 45),Z4276,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 Z1426 60),Z5203,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6148,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3198,Z7508,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z989,(R (R Z4677 u56 56) u120 120),Z989,Z989⟩,⟨Z1780,Z5411,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6688 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3710,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z7026 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4078,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1293 91),(R Z5119 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2201,Z5827,Z2201,Z2201⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z696 u30 30),Z4350,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1451,Z5242,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6276 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u95 95),(R (R Z7603 u30 30) u94 94),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R (R Z7701 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u72 Z821 72),Z4465,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1582,Z5296,Z1582,Z1582⟩,⟨(R u109 Z2358 109),(R (R Z6368 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z187,Z3560,Z187,Z187⟩,⟨Z1009,Z4731,Z1009,Z1009⟩,⟨Z1856,(R (R Z5484 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z393 72),Z3767,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R Z1147 u94 94),(R (R Z5032 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2006,Z5745,Z2006,Z2006⟩,⟨Z2785,Z7251,Z2785,Z2785⟩⟩,⟨⟨Z565,(R Z4146 u78 78),Z565,Z565⟩,⟨Z1337,(R Z5159 u78 78),Z1337,Z1337⟩,⟨(R u107 Z2228 107),Z5868,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3111 45),(R (R Z7402 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R (R (R Z7769 u30 30) u94 94) u95 95),(R u1 Z42 1)⟩,⟨Z906,Z4570,Z906,Z906⟩,⟨(R (R Z1672 u94 94) u95 95),Z5347,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6468,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1035,Z4926,Z1035,Z1035⟩,⟨Z1882,Z5609,Z1882,Z1882⟩,⟨Z2626,(R Z6917 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5063 u78 78),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2051,(R (R Z5770 u56 56) u120 120),Z2051,Z2051⟩,⟨Z2946,(R Z7300 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z606,Z4216,Z606,Z606⟩,⟨(R u91 Z1394 91),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6048,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3153,(R (R (R Z7453 u30 30) u94 94) u95 95),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R (R (R Z7793 u30 30) u64 64) u94 94),(R u1 Z91 1)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨Z1756,(R (R Z5386 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R (R Z6584 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3675,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1077,Z4951,Z1077,Z1077⟩,⟨Z1939,(R (R Z5639 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u72 Z1241 72),(R Z5087 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5802,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2989,(R Z7339 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u45 Z633 45),Z4280,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1430,Z5209,Z1430,Z1430⟩,⟨(R u45 Z2308 45),(R (R Z6200 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3208 u94 94),(R (R Z7534 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z165,Z3501,Z165,Z165⟩,⟨Z993,Z4688,Z993,Z993⟩,⟨(R u43 Z1789 43),Z5432,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R (R Z6722 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3716,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1114,Z4990,Z1114,Z1114⟩,⟨Z1979,Z5718,Z1979,Z1979⟩,⟨Z2734,(R Z7173 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z511 u78 78),Z4088,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1309,(R Z5125 u78 78),Z1309,Z1309⟩,⟨Z2205,(R (R Z5833 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u107 Z3037 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4367,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1466,Z5261,Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R Z6288 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3293,(R (R Z7643 u30 30) u94 94),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7734 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4517,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5302,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6416 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3569,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1019,(R Z4908 u78 78),Z1019,Z1019⟩,⟨Z1862,(R (R Z5495 u56 56) u120 120),Z1862,Z1862⟩,⟨Z2575,Z6819,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z397 72),Z3793,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u87 Z1180 87),(R (R Z5043 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z5752,Z2021,Z2021⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7260 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4156 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1347,(R Z5164 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2236 107),Z5972,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3119 45),Z7419,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R (R (R Z7774 u30 30) u94 94) u95 95),(R u65 Z62 65)⟩,⟨Z921,(R (R Z4575 u56 56) u120 120),Z921,Z921⟩,⟨(R Z1676 u95 95),Z5363,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨Z2482,(R (R Z6536 u30 30) u94 94),Z2482,Z2482⟩⟩,⟨⟨Z255,Z3620,Z255,Z255⟩,⟨Z1040,(R (R Z4933 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1886,(R (R Z5613 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u60 Z2642 60),(R (R Z6931 u16 16) u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5068 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R (R Z2075 u8 8) u56 56),(R (R Z5775 u56 56) u120 120),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨Z2952,(R (R Z7306 u16 16) u64 64),Z2952,Z2952⟩⟩,⟨⟨Z611,(R (R Z4238 u56 56) u120 120),Z611,Z611⟩,⟨(R (R u91 Z1408 91) u95 95),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6066 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7459 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7821,(R u65 Z117 65)⟩,⟨(R Z960 u27 27),Z4628,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1771,(R (R Z5399 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3683,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1088,Z4960,Z1088,Z1088⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z7000 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R Z1278 u27 27),(R Z5095 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5809,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2993 u124 124),(R (R Z7354 u16 16) u95 95),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4295,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1434 u27 27),Z5216,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2312 45),(R Z6236 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R (R Z7569 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3517,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z997,Z4701,Z997,Z997⟩,⟨(R u107 Z1819 107),Z5438,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6767 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3735,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1127,(R (R Z5008 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R Z2757 u56 56),(R Z7183 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4104,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1316,(R Z5140 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7377 u16 16),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z772,Z4436,Z772,Z772⟩,⟨(R Z1489 u30 30),Z5266,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),Z6304,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7653 u30 30) u94 94),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42448 ok42448)
