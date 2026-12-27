import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 1153055656032239652) (lf 57349)) (node (lf 88521357598865) (lf 116558433779736) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592305) (lf 8265060179407863906358) (lf 4362592305) (lf 4362592305)) (node (lf 9445746397716005191840) (lf 122607895035960) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 40134926082057) (lf 3490133) (lf 1153052362060709992) (lf 40134926082057)) (node (lf 57728185999397) (lf 15033794656) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512009) (lf 140752454746120) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 1062937482117349384) (lf 7047028777) (lf 7047028777))) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 106114751766673) (lf 927828389891735582) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101141137) (lf 116008409350164) (lf 15101141137) (lf 15101141137)) (node (lf 16577880243) (lf 882793497424855054) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 100617327796375) (lf 954875276826345512) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 950357389050527782) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953199) (lf 96767761170480) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1153019372550635562) (lf 1204363)) (node (lf 303139) (lf 1144008873553674264) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 927843785336537146) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 129757338239038) (lf 1892515) (lf 1892515))) (node (node (lf 900803498022609030) (lf 3228003) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167038635) (lf 112162400469046) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 122604942245900) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 8560036922513145774088) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 12214362166) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 9371765731446508404766) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 122606956314666) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416484532) (lf 747685509006147604) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 31337759301653) (lf 105562780467216) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 1144013272942362676) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 140752454991910) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 1098979474886524984) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8560172052492199690288) (lf 9463472261)) (node (lf 125905692565637) (lf 11544018974) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 950336496316022792) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071984262045827155) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 113262583201856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480331) (lf 950349690858405902) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 1153049057083326472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9371954882630858309662) (lf 3557072917) (lf 3557072917)) (node (lf 778311) (lf 130856044986478) (lf 778311) (lf 778311)) (node (lf 7986815033) (lf 1153049057888632852) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094446217) (lf 1143993478645350416) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 8264961099116549947444) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 1098994318964588586) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 1099008062188847212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 1153029269094957112) (lf 4764852231)) (node (lf 127005875298439) (lf 12885426216) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503777927) (lf 950357387037261832) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 720652915320127496) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 3441021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071953479747289230) (lf 116562057658446) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322848423038629232654) (lf 1071972719321268238) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1144045712696983758) (lf 8560054939110678544396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645083369476) (lf 900818892459933748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098979476296319124) (lf 927843783054671912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826967) (lf 122606552858660) (lf 1826967) (lf 1826967)) (node (lf 17114816699) (lf 801732003874881574) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 7527136352371890192400) (lf 10671579275) (lf 10671579275)) (node (lf 483381) (lf 927840486801653812) (lf 483381) (lf 483381)) (node (lf 1827023) (lf 1071979318672736304) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 9002803831672416895012) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 1153018272770555942) (lf 155655)) (node (lf 123705863954577) (lf 7822131139562495524888) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695665) (lf 9371900852629469298742) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 1062950674377629752) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1153055660998295662) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 102266661453876) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 116009215295500) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 6125057697579801018376) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13892706439) (lf 13087522846) (lf 13892706439) (lf 13892706439)) (node (lf 63225610018867) (lf 1144001175226744862) (lf 63225610018867) (lf 63225610018867)) (node (lf 123159128408208) (lf 1044951121959649300) (lf 123159128408208) (lf 123159128408208)) (node (lf 958579) (lf 140748226936846) (lf 958579) (lf 958579))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 1107986675685277846) (lf 1008919572671741992) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564270233) (lf 116009617309734) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118554334) (lf 1071953479075741744) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 1153051258388316202) (lf 7158066364012550996100)) (node (lf 1351843) (lf 6863008534118911098904) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 1008908578629353530) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990851) (lf 134155384815678) (lf 1990851) (lf 1990851))) (node (node (lf 1812045835) (lf 3178861) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 12214730806) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1044957718492545036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 8560054936911655288840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956873) (lf 12885426211) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 7600923336363444011038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 122607493185586) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1044923084413141012) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 116557896908816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 927843789363068986) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 950360687853895722) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 129753110380606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 9003056039848619868208) (lf 10000375941)) (node (lf 1026919682161262724) (lf 105563719991326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 950340894362599432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1099005867393450088) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206973497100812292) (lf 3375481) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879669927) (lf 139650862661696) (lf 11879669927) (lf 11879669927)) (node (lf 15906480325) (lf 950352989393338382) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 1153055654153191432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 1597552) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 918833285130780712) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 17181597856) (lf 974871) (lf 974871)) (node (lf 1693418338862694456) (lf 747687708834709540) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 7822230214356251344912) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341803) (lf 8264979113515059462196) (lf 4228341803) (lf 4228341803)) (node (lf 761941) (lf 950357389721616432) (lf 761941) (lf 761941)) (node (lf 3293455) (lf 140753864228980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 8781713129760258621496) (lf 13355786375)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 116007604043784) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8559928836122088685576) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 140752454795278) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 8560117989505461846028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 954862082686615587) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930803) (lf 1144016568389681192) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 1062965521542905892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1007733) (lf 1062940782262845478) (lf 1007733) (lf 1007733))) (node (node (lf 837756402512576650) (lf 9371846788543219826704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 9371900851529957670964) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 140752455073840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522841) (lf 1153019372147982372) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1044926379994890278) (lf 1138821)) (node (lf 123708011454617) (lf 837753097467265048) (lf 123708011454617) (lf 123708011454617)) (node (lf 140750441873584) (lf 7822284280641524072506) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892581) (lf 1098994319904112696) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342104577679573002) (lf 113261777895476) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15638012041) (lf 1004393985764278284) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 738665109840494600) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 1597480) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 7822230222052832739358) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942163) (lf 1071972719723921428) (lf 942163) (lf 942163)) (node (lf 958517) (lf 8560117990604973473806) (lf 958517) (lf 958517))) (node (node (lf 12282175639) (lf 7822104113566684741648) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 123152819290152) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1044957720237375526) (lf 778315) (lf 778315)) (node (lf 17249059040) (lf 97867272798258) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1153019372953288752) (lf 2483101701)) (node (lf 1351717) (lf 7527136356769936703512) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7822347334334842257472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1062965523690389572) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3244399) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 112162668904506) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1071979316256817164) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 8560117987306438590472) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940489) (lf 13423108168) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 900806794409476126) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 14161281086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 9002749779680795328532) (lf 974903) (lf 974903))) (node (node (lf 88520954929301) (lf 711647908646338576) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 1144026467081896012) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 950367284923760682) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 1044942876427747396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1153055656837546032) (lf 13221666949)) (node (lf 10846928731713944436742) (lf 116558836432926) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 950349690455752712) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1099008065611399276) (lf 16443547813) (lf 16443547813))) (node (node (lf 1207006482650996740) (lf 3473785) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16040468647) (lf 123158724870216) (lf 16040468647) (lf 16040468647)) (node (lf 15906480269) (lf 950360685974847502) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574799) (lf 8559955859918876213260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1144013269854748712) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 950352990869733412) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 90170691403812) (lf 2056315) (lf 2056315))) (node (node (lf 7969822186296669536392) (lf 8264961079325340647440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001260109995) (lf 7822320306140008218676) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 122607358165040) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 747687702258040868) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 1153055657374416952) (lf 11208417415)) (node (lf 57727649128487) (lf 12081004596) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532526851584983048) (lf 1044957718224109576) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15503777959) (lf 738678308946083848) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593097067841052682) (lf 3506559) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62126769446929) (lf 139653010145376) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101190349) (lf 950350790772703252) (lf 15101190349) (lf 15101190349)) (node (lf 1657386792662138928) (lf 8707908114877520871436) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283269) (lf 878307492667850806) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 954868679756480552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1098994318561935396) (lf 5973385241) (lf 5973385241)) (node (lf 1711434936395595868) (lf 792727003643379754) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10551960982613777399822) (lf 11543969816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 7600896327959819272246) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818520) (lf 950367285460631602) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473695) (lf 1153022670682914852) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1153051258119880742) (lf 1138823)) (node (lf 1008911880453079192) (lf 1143997876691861528) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 900822187572265018) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 122608700391486) (lf 1876131) (lf 1876131))) (node (node (lf 684626317392527492) (lf 3473761) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550774955) (lf 139650057355316) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 950357387305697292) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 6272640657369000624136) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 12080930868) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 7600878300367170224158) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990867) (lf 122606553661476) (lf 1990867) (lf 1990867)) (node (lf 134706483601589) (lf 1153049057485979662) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282224791) (lf 11543904272) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 918833291573428276) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 1071979318001647654) (lf 1007691) (lf 1007691)) (node (lf 141304291655872) (lf 140749435043890) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 9002839867066505691184) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 9371846792941266337816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 918844282663174216) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1099000917779185732) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 12483166266) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153036) (lf 140752454778892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307900154029) (lf 140746615668744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10805715081) (lf 14227767331) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 8265096195010743402526) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 127557510103144) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 9002803822876323872788) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349911) (lf 864770297587630096) (lf 101715631349911) (lf 101715631349911)) (node (lf 864792845495992472) (lf 1144037462198173792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 1062965521945559082) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 1071984265401319528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1153049059901898802) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 1409064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 950352988990685192) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 140753461993582) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419471) (lf 116561923440716) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 1044951121556996110) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 87970325970956) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 139651063988264) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 1008906378532012072) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023635) (lf 1004400584444756004) (lf 2023635) (lf 2023635)) (node (lf 1007675) (lf 1098968479770247204) (lf 1007675) (lf 1007675))) (node (node (lf 2080595987) (lf 7822257235954015617040) (lf 2080595987) (lf 2080595987)) (node (lf 137451504222362) (lf 7822338320538517733428) (lf 137451504222362) (lf 137451504222362)) (node (lf 778319) (lf 1044951123838697520) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 8560054952304818077732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134925950981) (lf 3539279) (lf 1153049061109858372) (lf 40134925950981)) (node (lf 31339370061861) (lf 13423181896) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512069) (lf 1071979315988381704) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 801728703729385480) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 87420906365063) (lf 107212047712272) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369155863667154960) (lf 837756396002148382) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15101190289) (lf 950356288330924052) (lf 15101190289) (lf 15101190289)) (node (lf 111830139851395719213236274) (lf 738678309348737038) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7822230218758660702340) (lf 954865381221548067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 927851479636181032) (lf 101717107957911) (lf 101717107957911)) (node (lf 729161) (lf 950352991003951142) (lf 729161) (lf 729161)) (node (lf 14093884496544902398014) (lf 1044928582776586282) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999887088878043286) (lf 105563317338136) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 69823216672799) (lf 7379562420672666271798) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248821465) (lf 1071972721737187378) (lf 17248821465) (lf 17248821465)) (node (lf 3195173) (lf 8781695104366632828964) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 8560054953404329705510) (lf 90117)) (node (lf 106113677910169) (lf 123155503644696) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362543153) (lf 8265069186607118663734) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 950367285863284792) (lf 843877) (lf 843877))) (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 1153055660595642472) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1409136) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270277) (lf 1004380791624548364) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 1071944681372106760) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480971) (lf 13087473688) (lf 10671480971) (lf 10671480971)) (node (lf 105564995944592) (lf 954849988058611742) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159128408264) (lf 122605479116820) (lf 123159128408264) (lf 123159128408264)) (node (lf 16846315699) (lf 1044923084010487822) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 1008913531800387648) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 112157702848552) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 1004400584578973734) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 882802294725836848) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1597579) (lf 3309873) (lf 140748897370154) (lf 1597579)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 9371873833230728282170) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 130856044576830) (lf 1990891) (lf 1990891))) (node (node (lf 900803498022609028) (lf 3309923) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550758539) (lf 113261912113206) (lf 12550758539) (lf 12550758539)) (node (lf 15772262603) (lf 950367282910494732) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992845) (lf 13087719478) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273753084066) (lf 7084387480700872769566) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632852) (lf 116010289201200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 792721505279934484) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 109960827043856) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 837769597792239670) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 950356289807319082) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 140749837697080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 9002893910262034235440) (lf 10000343173)) (node (lf 810742502000967812) (lf 98966650126366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 1004379691844468744) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1071984268823871592) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 116561118134336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980237) (lf 1004392886386851854) (lf 13758980237) (lf 13758980237)) (node (lf 130307833036972) (lf 9003074032256896827400) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 1144001175227334686) (lf 7852171301) (lf 7852171301)) (node (lf 778263) (lf 130856850292846) (lf 778263) (lf 778263)) (node (lf 7852597305) (lf 1153051256911921172) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007061) (lf 837764098355052560) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 819754095744565300) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321741) (lf 1099000916034355242) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 140753327358060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 8707908139066776682552) (lf 9597689991)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1004400582565707784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130853696258190) (lf 123159127523406) (lf 130853696258190) (lf 130853696258190)) (node (lf 12322920488879339945998) (lf 1071979316391034894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 8560081960708442816524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645284720644) (lf 900827139937992756) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098977826827436180) (lf 954865381221548072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 950367284521107492) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 828753601639153702) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 864770300809052176) (lf 12550660251) (lf 12550660251)) (node (lf 532533) (lf 9371873829932193398836) (lf 532533) (lf 532533)) (node (lf 2089183) (lf 1098994319367241776) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 1153018272636338212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 9002812839971183280166) (lf 155659)) (node (lf 123708011454623) (lf 9371657641756916432920) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1008906379606097974) (lf 141300197695649) (lf 141300197695649)) (node (lf 942183) (lf 1062965522885083192) (lf 942183) (lf 942183))) (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 105565196386356) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 122606285062156) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 6272631650169745866760) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13892837519) (lf 327715) (lf 13892837519) (lf 13892837519)) (node (lf 63225878470707) (lf 837764099294576670) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159128375440) (lf 1044957719029415956) (lf 123159128375440) (lf 123159128375440)) (node (lf 7852679253) (lf 8560054940210190172174) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893331) (lf 139651063988336) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 1144027563506122792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 122606687076390) (lf 761931) (lf 761931)) (node (lf 1153061708850118878) (lf 1098975076840013872) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1089541) (lf 3277107) (lf 6789203556619568693296) (lf 1089541)) (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 9371954898024021098554) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 17181597758) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1062965519932293132) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6789194527430081380360) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 12886237248) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 864777997390446622) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 101165807853624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 140748226986004) (lf 974963) (lf 974963))) (node (node (lf 84628054252196339615170568) (lf 123154966773776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 102266125025338) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1004403883382341674) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 130852622024766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 1153049059767681072) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1004384089891045384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 140753059340392) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879669903) (lf 112163608428616) (lf 11879669903) (lf 11879669903)) (node (lf 13758931085) (lf 1004396184921784334) (lf 13758931085) (lf 13758931085)) (node (lf 62129856929871) (lf 720654015100207116) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 927840484519739432) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038938879508502) (lf 17181696160) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872483031964266987576) (lf 792723705108496420) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 6789122479188201341064) (lf 810727105280507920) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 7822284277342989189172) (lf 3959840811) (lf 3959840811)) (node (lf 761933) (lf 1004400585250062384) (lf 761933) (lf 761933)) (node (lf 3375377) (lf 6272640672762163413028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 9003074058645175894072) (lf 10134610055)) (node (lf 57727112241189) (lf 15033172008) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 122604673810440) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1152999579059339272) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 3408255) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416572945) (lf 14227996756) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532684431) (lf 116009215361044) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171752) (lf 1153022669072302092) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190661) (lf 954870335466537012) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 900825483422728232) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 1062972118612672548) (lf 6510288981) (lf 6510288981)) (node (lf 958573) (lf 1071947981517602854) (lf 958573) (lf 958573))) (node (node (lf 1302559) (lf 9371954874934276915216) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1008905280094470196) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348696) (lf 950360688390766642) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8781695105466144456742) (lf 1204357)) (node (lf 123708011454609) (lf 864774695634141208) (lf 123708011454609) (lf 123708011454609)) (node (lf 140750441873568) (lf 864793390553235514) (lf 140750441873568) (lf 140750441873568)) (node (lf 1925349) (lf 140751649833016) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342130966965346338) (lf 116560312827956) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128107668906121) (lf 950352989259120652) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 1409187) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 810734801861902366) (lf 102816619602099) (lf 102816619602099)) (node (lf 679955) (lf 1098994317488193556) (lf 679955) (lf 679955)) (node (lf 7852433461) (lf 9002839848374808018958) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 9371630615761105649680) (lf 10671546515) (lf 10671546515)) (node (lf 3825655861) (lf 1144037459110920232) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1062965521677123622) (lf 680011) (lf 680011)) (node (lf 17249059008) (lf 1044932980823097394) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 828759092620623920) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 7822284261949826400280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943859833552900) (lf 927847083871420480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1062972120760156228) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 113262180548666) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 1098994316951322636) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722662989) (lf 8707691939896383438856) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 7822347315643144585246) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 14966587454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 1153011674492731412) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 9371657637358869921808) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 1144027566593523790) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1004410480452206634) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 1098986071956291652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 9002839868166017318962) (lf 13221798021)) (node (lf 10847144912192706764834) (lf 123155906297886) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302181895) (lf 1004392885984198664) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 1099008066416705644) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3506553) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040468623) (lf 13422690376) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629957) (lf 1004403881503293454) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 747685508469276684) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46730922074131) (lf 878307491057238046) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573461) (lf 837769590141796392) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 950356289404665892) (lf 2023641) (lf 2023641)) (node (lf 1040507) (lf 882795697656070180) (lf 1040507) (lf 1040507))) (node (node (lf 7969822190145161576584) (lf 819734304535265296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816283967642) (lf 900818889037381684) (lf 102816283967642) (lf 102816283967642)) (node (lf 123160135106764) (lf 950367285326413872) (lf 123160135106764) (lf 123160135106764)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 140753058463806) (lf 13356032135)) (node (lf 31338833174537) (lf 12215222326) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527523827993837576) (lf 1062965519663857672) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 747685508200841224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593097067841052678) (lf 3539327) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1369129474381381648) (lf 17046683760) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 13893214353) (lf 1004393986301149204) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792527921200) (lf 8781695091172493295628) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 810731505810817156) (lf 900827140072210486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 105560632983592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 1099000915631702052) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 801734202898137130) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 98966247473176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 8264979114614571089974) (lf 34638576148511) (lf 34638576148511)) (node (lf 17248821469) (lf 1004410480989077554) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 1044925280483262500) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 8560081977201117233194) (lf 1204359)) (node (lf 1008911880453079184) (lf 819749700382408728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 581699) (lf 9371864826031473524794) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 127557509644350) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 102266795671606) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 1004400582834143244) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 6494001586253917896712) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225005488064806924) (lf 13087703092) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 133603213615283) (lf 7822239229252087496734) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728659) (lf 116009618112550) (lf 1728659) (lf 1728659)) (node (lf 134705544077493) (lf 1153051256509267982) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159239) (lf 98965710602256) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 927840490828185652) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 1098994318696153126) (lf 614427) (lf 614427)) (node (lf 17248813248) (lf 101165807681592) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 1153022671488221232) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 8265096191712208519192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 954876378217087054) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1062977062656868435) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 139650460008506) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 950340894765252622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 8707908112678497615880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456905) (lf 14228414548) (lf 11879456905) (lf 11879456905)) (node (lf 3825639461) (lf 954849989938020382) (lf 3825639461) (lf 3825639461)) (node (lf 680007) (lf 127558315409512) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 1153019371074240532) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462601) (lf 918813493921382416) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897460) (lf 7527091336166825705524) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056347) (lf 1062972119015325738) (lf 2056347) (lf 2056347)) (node (lf 3195149) (lf 1099005863165591656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 9003074055346641010738) (lf 2617319431)) (node (lf 12282290311) (lf 12080021544) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 1004396184519131144) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 140753462091886) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040386703) (lf 123158993305676) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556295) (lf 1044957718626762766) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718439) (lf 1044923083876270092) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 123158389948512) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 1144014369366392872) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 950360687451242532) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 140748495519780) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080595979) (lf 8264979093723850162192) (lf 2080595979) (lf 2080595979)) (node (lf 1126002723126591642) (lf 918833287546896436) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1040479) (lf 1044957720908464176) (lf 1040479) (lf 1040479)) (node (lf 3293461) (lf 6789194542823244169252) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 1153052359644790852) (lf 22541666230281)) (node (lf 26940786647049) (lf 13691617356) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 1098994316682887176) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 828750301493657608) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956871) (lf 837748699420712976) (lf 9731956871) (lf 9731956871)) (node (lf 12953460909) (lf 864777994169024542) (lf 12953460909) (lf 12953460909)) (node (lf 15101173961) (lf 1004399483859370004) (lf 15101173961) (lf 15101173961)) (node (lf 16577896691) (lf 792721504877281294) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 102262098051107) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 954873077803057192) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 1004396186532397094) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544365527102) (lf 140748898172970) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999887088878043278) (lf 109961363914776) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 11732696719620923932726) (lf 7600923349557583544374) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 15101272225) (lf 1098994319501459506) (lf 15101272225) (lf 15101272225)) (node (lf 3227941) (lf 1153049058962374692) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 6789194543922755797030) (lf 155653)) (node (lf 123705863954585) (lf 10201464856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047669808) (lf 9371873831031705026614) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 1044951124375568440) (lf 876645) (lf 876645))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 1153052362329145452) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 17047060606) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012101) (lf 950340894631034892) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1098966279136378888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13892706443) (lf 107213927677976) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1008893184392364062) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 950367283447365652) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9224480056519836713138) (lf 1062937482520002574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 107215269527616) (lf 2080563219) (lf 2080563219)) (node (lf 828762948696850582) (lf 1144026463994478632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101272265) (lf 950360687585460262) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 1044931881311469616) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3162419) (lf 9003056036550084984874) (lf 1335443)) (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 130856849883198) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 116560447045686) (lf 15772115115) (lf 15772115115)) (node (lf 13758980235) (lf 1004410478438940684) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 8781397851398063046664) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 8264979101420431556638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 122607358967856) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 828750302298963988) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 112159850332176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 1144014372453990454) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 1004399485335765034) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 107762877497406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 1153029268558086192) (lf 11074084997)) (node (lf 1026919682631049378) (lf 100066161770526) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 639585919447449608) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1071984269629177960) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 123158187999296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 950350790370050062) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307430383788) (lf 1153051256106614792) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (node (lf 7852171285) (lf 864790088797028392) (lf 7852171285) (lf 7852171285)) (node (lf 974919) (lf 134154579869812) (lf 974919) (lf 974919)) (node (lf 1693418338862825560) (lf 1153052356423565332) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715631349897) (lf 1144008873016803344) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 9371765743541136310324) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 140751649718314) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 1099009161700474990) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 9003056044246666379320) (lf 10134560903)) (node (lf 26940786663461) (lf 13690830888) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 950360685572194312) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1152998479547695112) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130853696225422) (lf 13825343566) (lf 130853696225422) (lf 130853696225422)) (node (lf 12322920488879339913230) (lf 1098994317085540366) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946225) (lf 1153018271025725452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190675) (lf 918833290969448500) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 1008908577555300392) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1630359) (lf 1044951123033391140) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 91270203031590) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 9371810759746200797200) (lf 12550627475) (lf 12550627475)) (node (lf 173727132631092) (lf 8265096207105371308084) (lf 173727132631092) (lf 173727132631092)) (node (lf 1826975) (lf 1099000916437008432) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 6789203550022498926628) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 810731499300388888) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197630113) (lf 9371954895824997842998) (lf 141300197630113) (lf 141300197630113)) (node (lf 942187) (lf 1071972722139840568) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3440987) (lf 110510650499207) (lf 110510650499207)) (node (lf 89464347826477860678582280) (lf 109963242962996) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638143177) (lf 1004392886252634124) (lf 15638143177) (lf 15638143177)) (node (lf 15638249672) (lf 6493992579054663139336) (lf 15638249672) (lf 15638249672))) (node (node (lf 7600770206283894702214) (lf 1335336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 918828892587393054) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123158994157712) (lf 1062965520469164052) (lf 123158994157712) (lf 123158994157712)) (node (lf 958565) (lf 6789194530728616263694) (lf 958565) (lf 958565))) (node (node (lf 10671562903) (lf 83572547584016) (lf 10671562903) (lf 10671562903)) (node (lf 1107986675685179542) (lf 1008922871206674472) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1007709) (lf 950367284655325222) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 140749300826160) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3309875) (lf 8560090987698906873904) (lf 872488965)) (node (lf 1400995) (lf 7822239225953552613400) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 900825486107148352) (lf 55531042054213) (lf 55531042054213)) (node (lf 1597603) (lf 17181696062) (lf 1597603) (lf 1597603))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 105565599039546) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 1062972117002059788) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194667) (lf 8560081958509419560968) (lf 7584194667) (lf 7584194667))) (node (node (lf 88520417976457) (lf 12885450816) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825639475) (lf 9371810767442782191646) (lf 3825639475) (lf 3825639475)) (node (lf 8117540287063797563540) (lf 116010826072120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040503) (lf 6789140490831622602772) (lf 1040503) (lf 1040503))) (node (node (lf 10330573028832560988168) (lf 9664593936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 1144016571477246010) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 116009885745194) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 134151156957246) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1153051258790969392) (lf 13221601413)) (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 116009215262728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 140753059438696) (lf 15906676901) (lf 15906676901))) (node (node (lf 1207006482650996746) (lf 3424633) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16040468651) (lf 113263120072776) (lf 16040468651) (lf 16040468651)) (node (lf 15906611405) (lf 1004399483456716814) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574823) (lf 8559928838321111941132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 1008905279020367912) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 950350791846445092) (lf 1777875) (lf 1777875)) (node (lf 1693418338057388088) (lf 801730904363253796) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7969714099905612644488) (lf 6863008529720864587792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8254873651) (lf 7527172400960118521908) (lf 8254873651) (lf 8254873651)) (node (lf 15101305045) (lf 950360688256548912) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 6494001601647080685604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 1153051259327840312) (lf 11208351879)) (node (lf 31339370061863) (lf 917544) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532535098123534404) (lf 950367282642059272) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911015) (lf 720657313366704136) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092016033906830) (lf 950349691261059092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 1044912086343729164) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108257235077) (lf 98966986162228) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 918839882200645672) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 1071972720797663268) (lf 5973385289) (lf 5973385289)) (node (lf 958557) (lf 1098969579281874982) (lf 958557) (lf 958557))) (node (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 1144013269855240244) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 116010422616114) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 8707691955289546227748) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 9003056034351061729318) (lf 1335429)) (node (lf 864779649745617040) (lf 900803493189976088) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140750441808032) (lf 9371810782835944980538) (lf 140750441808032) (lf 140750441808032)) (node (lf 1990885) (lf 140752455139384) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130965958639626) (lf 123157382692916) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262138234951729288) (lf 950356287794053132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 8781388844198808289288) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 1597612) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 6863008537417445982238) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 1099000914557960212) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 1153022669206519822) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 139646433361960) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 1062972118746890278) (lf 1007699) (lf 1007699)) (node (lf 141304291655872) (lf 1062947379332612146) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 8560118009296671146032) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 864774698855563288) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111747322053) (lf 9371873836529263165504) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1071972722945146948) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3342703) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 116560715481146) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052438445024641036) (lf 1099000914021089292) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194637) (lf 1153022668803866632) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 13691805772) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 8265069173412979130398) (lf 3557187605) (lf 3557187605)) (node (lf 729159) (lf 116011631378500) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 9002758786880050085908) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 819734300642836496) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 1008922876307046484) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 1044951123436044330) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 140750643003460) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 140749434241074) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 10604118046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 950350789967396872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 140753327775852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 11476983951) (lf 139651399532616) (lf 11476983951) (lf 11476983951)) (node (lf 130305886822541) (lf 116008006696974) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995278) (lf 792721504743063564) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46732801122323) (lf 107214866432040) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 864791188308672552) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 1004399484933111844) (lf 1777815) (lf 1777815)) (node (lf 1007731) (lf 1044925284241702948) (lf 1007731) (lf 1007731))) (node (node (lf 7969822190145161560200) (lf 9371765723749927010320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 137451504287914) (lf 9371846808334429126708) (lf 137451504287914) (lf 137451504287914)) (node (lf 1826911) (lf 1004410480854859824) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8781397866791225835556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 140753326932030) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 12483657786) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123534344) (lf 1062972116733624328) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908841) (lf 765699906710355976) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155863667154984) (lf 810734797835272222) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101190345) (lf 950352989795991572) (lf 15101190345) (lf 15101190345)) (node (lf 1990771) (lf 9003056020057410568204) (lf 1990771) (lf 1990771))) (node (node (lf 954846693886673028) (lf 864793387533336634) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 1144019866924613672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794713) (lf 140751649669156) (lf 794713) (lf 794713)) (node (lf 69826975227967) (lf 828755800662409258) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 837769593765707830) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304993) (lf 1044951123972915250) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 8560172045895129923620) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 8560090984400371990570) (lf 1335431)) (node (lf 8265006124671624741008) (lf 954857689203769368) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 614467) (lf 7822347331036307374138) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 127558314950718) (lf 1990887) (lf 1990887))) (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 950360685840629772) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005488064806920) (lf 12214255651) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 102816619585683) (lf 8264961087021922041886) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 122606687879206) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 1153055654555844622) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715326495144419672198) (lf 100065222246416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 954862088592457780) (lf 3825655849) (lf 3825655849)) (node (lf 1007643) (lf 1099000915765919782) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 1044936279357980728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 1044931877553029168) (lf 4630683653)) (node (lf 99517413499013) (lf 1143997876692451352) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 9371954909019137376334) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1062977069569114216) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 109964048269376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124504285601103884) (lf 116009215311886) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307833233612) (lf 8781695088973470040072) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (node (lf 3825639445) (lf 9371900839435329765406) (lf 3825639445) (lf 3825639445)) (node (lf 974931) (lf 129756533358700) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 9002839851673342902292) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 954842291477217296) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845495992472) (lf 7600878312461798129716) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 1071972721200316458) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 140753058922600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3408201) (lf 1153055656971763762) (lf 4764803079)) (node (lf 15503646887) (lf 12214255656) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 950356287525617672) (lf 15503843527) (lf 15503843527)) (node (lf 7449927751) (lf 140753864646772) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 3391869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768433111182) (lf 13691125836) (lf 96768433111182) (lf 96768433111182)) (node (lf 61028197523471) (lf 1062965520066510862) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 140748226920460) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981059645284720658) (lf 819754099167117364) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 828761849185206420) (lf 864793387331960872) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827015) (lf 1004403882979688484) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 765703206855852070) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959676955) (lf 837748703044780048) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 9371864822732938641460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 1062965522348212272) (lf 778271) (lf 778271)) (node (lf 3326229) (lf 792723698531827748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 9003074085033454960744) (lf 40133852274697)) (node (lf 57727649128485) (lf 13825835086) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 1099000913752653832) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161833) (lf 87970057535496) (lf 7584161833) (lf 7584161833))) (node (node (lf 10671497359) (lf 837748700024881168) (lf 10671497359) (lf 10671497359)) (node (lf 11879686289) (lf 900806791724859422) (lf 11879686289) (lf 11879686289)) (node (lf 13758963857) (lf 950357387842568212) (lf 13758963857) (lf 13758963857)) (node (lf 16846332147) (lf 828750301896310798) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813060) (lf 102262098124858) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107859607) (lf 1144024264971190312) (lf 101717107859607) (lf 101717107859607)) (node (lf 729113) (lf 950356289538883622) (lf 729113) (lf 729113)) (node (lf 14093884494345342271550) (lf 801737501433020464) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 999887088878010510) (lf 112160387203096) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1581121) (lf 864791191529979958) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 140749434413106) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260709) (lf 9003074047650059616292) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 8560081975002093977638) (lf 90119)) (node (lf 106113677910161) (lf 139648178307096) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 8265096208204882935862) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 1044957721445335096) (lf 942181) (lf 942181))) (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 1153055660864077932) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 100067638165556) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490495625) (lf 1004384090159480844) (lf 13490495625) (lf 13490495625)) (node (lf 15638249700) (lf 140748226887688) (lf 15638249700) (lf 15638249700))) (node (node (lf 10671480967) (lf 878301993096364056) (lf 10671480967) (lf 10671480967)) (node (lf 32439284441139) (lf 86868935114782) (lf 32439284441139) (lf 32439284441139)) (node (lf 113263389507728) (lf 1004410478975811604) (lf 113263389507728) (lf 113263389507728)) (node (lf 2007157) (lf 1098966279539032078) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 1144021520621748288) (lf 2080563207) (lf 2080563207)) (node (lf 1107986675685277862) (lf 954876376337989672) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272217) (lf 1004403883113906214) (lf 15101272217) (lf 15101272217)) (node (lf 1153061709118619870) (lf 1062946279820984368) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1597587) (lf 3195187) (lf 1153049059365027882) (lf 1597587)) (node (lf 417827) (lf 7822230218754297856024) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 954865383100809274) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 134154579509310) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 123157516910646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 1044951121422778380) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 1153012773199069192) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 13087752250) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061900174174208146) (lf 9371783745845017919518) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206549) (lf 116010423418930) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705476960436) (lf 87970862841876) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10330573011789929414664) (lf 113259361976336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 918836590108311610) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 950357389318963242) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 127554087092286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 8707908134668730171440) (lf 13221568645)) (node (lf 1026915284114751620) (lf 102265185058846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 1004380791356112904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1099005866588143720) (lf 15638241445) (lf 15638241445))) (node (node (lf 42332338626571) (lf 3252619) (lf 42332338626571) (lf 42332338626571)) (node (lf 1062946280693858444) (lf 12885819456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738501) (lf 1004393985898496014) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 9003083039456151584776) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 900818886352863272) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 134155385176180) (lf 581655) (lf 581655)) (node (lf 1693418338862825528) (lf 1153055654958497812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119307817394313) (lf 7379508356586416799760) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341811) (lf 7527109350565335220276) (lf 4228341811) (lf 4228341811)) (node (lf 6241820749) (lf 140752455024682) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 140753461575790) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1153049060304551992) (lf 11208302727)) (node (lf 31338833174565) (lf 13825065000) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 1004403881100640264) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 720654014831771656) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 139651802185806) (lf 130853293572238) (lf 130853293572238)) (node (lf 16040714383) (lf 140751649488910) (lf 16040714383) (lf 16040714383)) (node (lf 62129856913457) (lf 8560090967907697573900) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 918841538447507508) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 102262098051112) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 1044957720103157796) (lf 2023575) (lf 2023575)) (node (lf 1144052310303654074) (lf 1044926383753330726) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 12550627467) (lf 7822320286348798918672) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244535) (lf 954862084565925940) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 140751649767472) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 9002812838871671652388) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3506473) (lf 1153022670817132582) (lf 1106053)) (node (lf 123705863905425) (lf 819738698689347608) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115221553312) (lf 7600923351756606799930) (lf 106115221553312) (lf 106115221553312)) (node (lf 106994141370981130044981282) (lf 1071979319209607224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3473755) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 950350790235832332) (lf 14564270217) (lf 14564270217)) (node (lf 15638233288) (lf 6789140484234552836104) (lf 15638233288) (lf 15638233288))) (node (node (lf 1187857) (lf 548904) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 1144008873956327454) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 1062972117538930708) (lf 696403) (lf 696403)) (node (lf 958549) (lf 1153018271159943182) (lf 958549) (lf 958549))) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 116555749425192) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 1044951123167608870) (lf 761883) (lf 761883)) (node (lf 141304358772929) (lf 828760198708920370) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 9002812845468741419056) (lf 1409359877)) (node (lf 1466531) (lf 7084387477402337886232) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7600977398250670227520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1044951125180874820) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885902347) (lf 3162479) (lf 2885902347) (lf 2885902347)) (node (lf 95119232770189) (lf 109963645616186) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1071972719187050508) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1153018270757289992) (lf 7315742797) (lf 7315742797))) (node (node (lf 97316510998665) (lf 13087801408) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 7822320294045380313118) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 122607895838776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974951) (lf 8560027921910960783380) (lf 974951) (lf 974951))) (node (node (lf 10330573028832560971784) (lf 139647641436176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94298575369917379513745432) (lf 109962706419784) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826971) (lf 122606955511850) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 17181179966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1153052358302613552) (lf 11074183301)) (node (lf 56628540153895) (lf 113260301500446) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 122606285029384) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1071986468652433516) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006482449645572) (lf 3449251) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879637135) (lf 116561655005256) (lf 11879637135) (lf 11879637135)) (node (lf 14832738445) (lf 950357387439915022) (lf 14832738445) (lf 14832738445)) (node (lf 62129856897103) (lf 1152999579327774732) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 107212987236382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 98963563118632) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 1004393987374891044) (lf 1827033) (lf 1827033)) (node (lf 1693417238545760312) (lf 828752502127525924) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7969822190145161576596) (lf 7084369458605781860368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8254873643) (lf 7600959377255090946100) (lf 8254873643) (lf 8254873643)) (node (lf 15101305037) (lf 1004403883784994864) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 6789149506826970382372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1153052358839484472) (lf 13355835527)) (node (lf 26940786663433) (lf 17046683688) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460469257547055112) (lf 1044951121154342920) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961376916589078724614) (lf 3473791) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62125695639569) (lf 15033303136) (lf 62125695639569) (lf 62125695639569)) (node (lf 13893214409) (lf 1004392886789505044) (lf 13893214409) (lf 13893214409)) (node (lf 1657386792662171696) (lf 8560172032700990390284) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117110136316053) (lf 107214464221236) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 927847081589604392) (lf 34638307680295) (lf 34638307680295)) (node (lf 729173) (lf 1071979317867429924) (lf 729173) (lf 729173)) (node (lf 893021) (lf 140748629737510) (lf 893021) (lf 893021))) (node (node (lf 10551960982613777399830) (lf 10200875032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 7084387493895012302902) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818524) (lf 122607492382770) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440927) (lf 9002839860469435924516) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1153049059096592422) (lf 1597573)) (node (lf 1008894837821472912) (lf 954846689523728408) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027619828400288) (lf 7822320309438543102010) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876163) (lf 116011630624830) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736881380117200906) (lf 12080513076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 1004399483322499084) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1153011673687425032) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175837705) (lf 12080021539) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 7084369466302363254814) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 116009483894820) (lf 1728707) (lf 1728707)) (node (lf 7852433461) (lf 1044913185855356942) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 9664004112) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 837768498280611892) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 1071972720931880998) (lf 679963) (lf 679963)) (node (lf 141304291655872) (lf 1098976176351641650) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 8707691961886615994416) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 7822320290746845429784) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840344261) (lf 954868681635692608) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1098994320709419076) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 123157785346106) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 140751649472524) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429734148749317144652) (lf 1044909887320473608) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 97317584773257) (lf 13826023502) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852171315) (lf 9371873817837565493278) (lf 7852171315) (lf 7852171315)) (node (lf 974937) (lf 122608701145156) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 8560081965106489327636) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929289) (lf 837748699420753936) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288703129) (lf 1144030865128407124) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 1044957720505810986) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 1062977066146562152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342661) (lf 8707908135768241799218) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 139648580960286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181639) (lf 1004393985495842824) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 140753327874156) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419495) (lf 113263388508236) (lf 16040419495) (lf 16040419495)) (node (lf 8707854107422429315212) (lf 122605076463630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182222) (lf 828750301762093068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46730922074117) (lf 112163272884264) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702591025317) (lf 927841584031383592) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 950357388916310052) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 1062939682751217700) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 7600896307069098344464) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 7600977391653600460852) (lf 137451504287898) (lf 137451504287898)) (node (lf 794719) (lf 1044931877553201200) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 1153012775078117412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3490127) (lf 140753461166142) (lf 1122313)) (node (lf 57727112241161) (lf 12886310976) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123517960) (lf 1071972718918615048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161895) (lf 792721504474628104) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660448272) (lf 819741997224230942) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 13893181585) (lf 1004396185324437524) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 1153049057351761932) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813074) (lf 878307492936286266) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957927) (lf 918844280247222312) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 140752454975524) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529118) (lf 93469226287146) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191075032088930599054) (lf 102264782405656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 9371783759039157452854) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345474209) (lf 1062965522482430002) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178789) (lf 8707908128071660404772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 9002812842170206535722) (lf 1597575)) (node (lf 1008911880453030032) (lf 1008900884732313624) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 8265069188806141919290) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 129756532932670) (lf 1892547) (lf 1892547))) (node (node (lf 900803497552822404) (lf 3539297) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102815948431499) (lf 109963377180726) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302214667) (lf 116007872479244) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 747672309095251976) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225005488064790536) (lf 12215148598) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 133603213631667) (lf 819742001116659742) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 116009886548010) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 738678309751390228) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 102264245534736) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 98967590142004) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 140751649685542) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 1062950677867495480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 140749300023344) (lf 4630814725)) (node (lf 125906229502117) (lf 10603528222) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 9371954912317672259668) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 1062977070374420584) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 112163071557696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980293) (lf 122606285078542) (lf 13758980293) (lf 13758980293)) (node (lf 130307833233580) (lf 9003056017858387312648) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6493974569610265067656) (lf 14228676692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852204085) (lf 1008893185466564638) (lf 7852204085) (lf 7852204085)) (node (lf 679959) (lf 129757338665068) (lf 679959) (lf 679959)) (node (lf 1144050111280365750) (lf 9003056024455457079316) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715631349909) (lf 79172353720336) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717040857240) (lf 7822239241346715402292) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810525) (lf 1071979318270083114) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 1071986464424575084) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 1098979471933292600) (lf 2617368583)) (node (lf 15503515783) (lf 12482723880) (lf 15503515783) (lf 15503515783)) (node (lf 13893165191) (lf 1004399483054063624) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 140753864745076) (lf 7449927719) (lf 7449927719))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130853696258214) (lf 139651667968076) (lf 130853696258214) (lf 130853696258214)) (node (lf 12322920488879339946054) (lf 1062972117136277518) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718415) (lf 8560036924712169029644) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 878301994975412276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296319140) (lf 900822184887795752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023647) (lf 116009483092004) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 792724804620124198) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 9371783738148436525072) (lf 10671579283) (lf 10671579283)) (node (lf 532539) (lf 7822347327737772490804) (lf 532539) (lf 532539)) (node (lf 1843423) (lf 1062972119417978928) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 8560081973902582349860) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 1153051262549065832) (lf 40134926016521)) (node (lf 31338833158153) (lf 14228488276) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012103) (lf 140751649439752) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 1044923083607834632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 918841536031588368) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460881) (lf 918821190502776862) (lf 12953460881) (lf 12953460881)) (node (lf 15101173905) (lf 950360686377500692) (lf 15101173905) (lf 15101173905)) (node (lf 16443662515) (lf 87970460188686) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 927853678659469352) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1004399485067329574) (lf 15101272277) (lf 15101272277)) (node (lf 141304358985975) (lf 828759099197292592) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 999886538786652302) (lf 113259898847256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592313) (lf 9371810780636921724982) (lf 4362592313) (lf 4362592313)) (node (lf 17248821409) (lf 116010825269304) (lf 17248821409) (lf 17248821409)) (node (lf 3309861) (lf 1153051257985663012) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ba8fbc8cb0e9147d636c91f0a22f445c41751f3a31e2322441c8e91106152a8f8c7350e7218ba8f7d195080947b62ce918aa3d71c1c3a4484b909a212a8f4c8ef10eb22fc43a51e780fa06b21eac5dd07f20f528f2c391081d478e3888748860f1cc41c98306a3c3175c398875b07ea477e3bc91910bd9474e2f2876103c6474c0fd90afa15e46d2297c16f0a5d47762bc867b0e99476e2a28474a3b31d4c8c551d780fa069a8eac5e523aa018c0fe51d58bca466c8b381df00510f563a983d5212d17ae2b985eaa3a7157c2b3909ea3a303f410f51cf8d8e0b8a8d3c843109223a444e87eb1136469c0f751478a2a451a8e6c5e90302227c0f787f5909a1fd28e5c3431fd120c64678830a393225c8e3c8cf0fc5471635a908687ab0f548c551c3860a0f5a8e0c843109223a444e87eb113607bc2c785eca2df45bc47351bf8bca427a8dec5e522d146ee2f181f90b761e1a8ced19d0fd546e63af875d0c5d46de28c875d0e0946d62f187610f1946ce28a85d10a5d46c628a852ea35f10d429551ad9f36100c7c051ab892e135a8d4c5150a5542a644e889a814742a40d440a18142003c05151a78a7217b28d2c6d90db618ba8d1c2d707a5468618983d2a33f0c4c1eb517b8bb645ea8cec8e91125466e2f29199833207e28bdc5ed112623a43f588e722f5465e0f080f503ed45f62b8850f22f9465644d889d1091464e3a9909923164646449918f91d2239a8c6c5db0e660fbc3bc518b8bb61ccc1fc8778a313066484f518784ba0e3a8c2c8df11b9460e2ee83e903ba07ba8c0c87d10bb237c42e517f8a1e15ac29190bd213145f629181a910fa237c3f0517b83de15243bc51798322073a8bbc0e902391fce44e87f2a2eb1d248b9c89b113a234a8b8c7eb22df23a4421516d832245ae39d8388a2d3063484f516783c207e211bc03f046d45962e884350a59458e1d5857d03594586338866f0ad1457e3b0915d8e761e1a039c22b0ce201ca8adc6e708020bd28acc29d0c5d455e4699155913a1f9a8a9c8250fed454632785290e4d094e321868681cb0db432f825281c3038400880e4a26708bc38083832266098a872c22f21c9453e327871e90271a5c8a5480380be088440182550c06182411a91452295200e1108803100a235c46c87f7102608d4302914aa29b01ac2b4483b916620ea872c14906a643928a5c0ad052945263ec88b30ff9451e2e6852e84a708841338252a28b20443fb5143845e0d3437f832490ab224442a51418c921c7a89fca8907be2a2a89ec1bf078544ee0a4804902e544e622d8028a26f106428f8430a26b19048855129815a44a2899c01b0651424634b9090a26305240bd512f844218f41a18234a25b029c08980c88ff71fec463912b90720f92894c2210521449e2c08568a24b1904343512388f61a22039c07304c51a8e02886a2a2431ba417a511f83ce0794014511d844a0f2420090f2a237015c014511988060bd23ddc8d90f75445e47488c88f3b1e74006511582260bca889c1e507ad444640188d7103a0bca269c64d0d7d113620f84d5089910ce20c863b0a3e10ca262c4d3098a16f2412c8d710491fa60d687b38f661fa2887cbd3221b1a045a7510b8cce1a1a884c06f0ad1441e20f844ca20b01cc2b4510385f21eec46c881e914b235c40148078452014c32982488f5f198434347a38f46201a335c60f0f5e2292275c42100de13ac3358462a2031a5414950ff8d7a1a6c34e85bca1fb200c46b881c84c318bc01482610c5e00a439e819b071943ee37f871ea1f302ac14850f7900a43d646c88128f3f1e7c412482b82860c323cfc79f106e0f923d3c7a7105543be11490eea1e702ac1f28291102220da878c229048d43be0258246a1db20443dc50eb883e014c3298448a1d3107c029865308951f6e111825282bf057c3d5c7ab0fb5204646b8810904f201446c8826848708a412147c191221f02873c7bd10a3231c42850e58dfe0c9a871c22900a6194c12350e1918e1fea450c639007608ea362c7a31142183a361c6c30c261b1286fc22500be095286ec8e90fd5436e1d483990756283a515c39d075a28aa86cc71117993cbe1a183451e5d435e02d865b04a943563878b8e818303042de50d38dfe190c38e50d18e5a1d34598c40515fb233446788448d1f1a3c57e867d1661433e2a381aaa19b2344865c8bf10c11a3e340867b160d1a3634786110d1943262ef85150afe15a2244c27104ca3a4a23dc48908f615a26eacdd51ba615a264fcc9f194215a2863c7650ec618ba862d0a303fe430e0f080288d47107c294864f08991a8635186a10b7943062c481d0a17f16240e950bd912a42ee46f887c90ef1ad460544b5893212d2253c4a709d91ec63d88876a173084452450b782de07422a1c5490a861de285ac29907b142ce3b08788a163178c39d87610f1a42be16c83d8a15b1d843818326a1573a6c75582751d5942a63f588e90fbd429e2ee81dd0eb607c4852c77907ab1fcc44e88f083ab1a9c2de41cb83aa15540e543d387aa16ec1e950a38326077c0ff50a18c861a1284fc1e303f10c1e1838370a13b15f41cf8748a1370fb484b50998bae15ac2e085eca12f06240f750958bae15dc2f850938bae17a62bb85e8817302d405c85bca12308941e48292a11f0524192508d844208da845c04901bd) (ReplayFast.packedGroup 6 0x43e244ec2252201224611088a0911f081485c41f18bba07c2128c22304a117c62eb85f0861f089c1874311844e0c42186c22706190956111825484b3088c12c4295844a0a52148c22505210a4e1128292852f089414b442f883210ba218c419086108d611082348477088411d44e18bb21382291c50f0a45148628785208bdf175c2f747798bb61de20fac5dd03e907b62ee81ec83e717740f9477b8bb61dea3bbc5db0eed13962ec84e489bf176426f44e38bb2138a11cc221047108ce11082328f5b22743d647d1913a1f42431c89d10c51e8646387a08faf231c3eb47b5918e1ed23fcc8d90ff11f3e45f87ce901b22fc406454b919e152a405c8cf1015223646788cc90b3237c42c486791be219a37cc8e90df1221647488849083210445a488b9082229a42bc84110ad115644884548f9322443e447b791221eda41ac8b310691f6645987d88f3b235c3ce488991ae22ba3e2c8d70f891be646286f88c1f228c307459f911e167a443c88d0b3d2216444859e90b3222c2cf454b910a152a3d6c8870a95115642c8454801b1eb400647a58f4a00323d0c7a1001948b6396875b03ba48b2958c65b04af088c12b45eb8bae17aa957c18903df17740f752ad869a1bfc0a58379064946be2c085d1235d1df62ed877ca13b1cc484e509b8bba426a93bc58924ed459e2f29166a26719bc8994433807a10ca409c225102542ce2f190b2894f178425350ad845e42b2125c229049509261148248888b107c222444b883e112a382c5190e09053e28d814e848b08a412242638456098a300c5df0c0114ce28a85328a5b145429645318a2a14c2254c4230951111e20f8446a55702d48454449883e1122231c42108c50a9e11682a689db1784276478d8bc61e323c2c5e30f091e262f18788864f08bc1934329845e0ca2192c22f06490c861178320864708bc191508f845e423a0fec5e503f907de2f281f683f317940fc41fb8bca07ea3c3c5e30f0d1e2e2f1878aa36f1cd48db50a38bca428a954c18b03994a9e0cc81ff8bca07fa952c1ed0b361382951c6b51f854a8624c84b2a53f060c94ec5770bd3175c0d691c90bd14a6e2bb90990fd31fa444f5299a3e61d2294bc04101314a562e287e2a52704e405052918c861c74947c61d0d0d4a260c183748a571a04295525f8bc2115c2b45251839e074c0b391faa32f17948cb48e38a3e378a44dc2ef0de1217e928885e90d7227443548819102238a42ec85d10cd218632386888fcf178c3b087868fc7175c2f4889b112e227446788d30fc6497a295c515010215f41d692890a9215140d687e50fce22fc44e886111a611cc3a784250e0e14aa07ac0f501f200a2946c313240d497e2be83ad01021a0492f45ed8bae17b2945c39d0e621d22917c181245d4a2628a857d075a1a04943874d0a8e234446988bf113a21843f38473034a10940a8852ca50f15f41d680810d024a160d691570e994a0e1029188a503438c1ae527f91961d12905c3b302de482a93ec5dd030207ba8b7d16f080949ee0a891b08fd714e43f55279919e217a92fd25f035949de0c68201012e073293ac74d1192239e47485db11ce1de2414c8c7105149ce8b9874ca4e31d6c2ed83f50e661de2937c73b24db178c363878ca4af01fc92b517b8aea1d6c1fb917aa4d70e74934c7310e9945762f2915ca4cf031425c52658bca16a40fc5263831a0804930c5e501fa07f2901c5dd24051fae2ee84051086211447488cf0fd623340f7925f8a921d3292ec2ed0cfa496e45b86f0a4b319f48255257a482047442f88cf0f992ebe33e8681175d49563799253919a494646788baa4670e541768404848f0d7c1238360a42b0fc439683a90bba06042be923324291ea600688910f5147362ee91cca49f1904317524d830206a2252c1e7094a16f2925c07b03594926189835ea12f17741fc9096a2bf178c8af524785163a5a123c04f048d49162b281cca47b432c3f24ea58e9a1b4474ad23d11a1220644e8880909b1a347de47d3909a1f4a437cebd1d2a09ac75241af91d221ba0d2c1af0a7206928b4c5df040a45a2921d18f116d46be28a91aea2cb14548b252418d0215e403f923f88a211d291ec6f1117b22fc45e520d8626483291dc199213f078c2f2909f23a207fa91cc82f112548de4218404a46b01141b250aba00e0a2c855523391d2210c46487df080a1d3414481aca463060c1b98277035948be3ac872d245948361d9916c8a5f145429748dda41a2372858c1e321624892916c3f7214b176c85252138afa484a915d1fd0e91486e0b7921aa4530c4c1e982d70709489e0b88169005148962f2819903c607fa911c07d244319ec23a521f8bc61e6c8af521d8b72135a90dc5150766160c1b290e30a6148661b2837706c5485e3a483450351477e2eb85c50ea6477a90ac7eb11ce07bc2ce877890fb172443e5213835248468ab8748a41f177c3c7915ea41b237c465438787a60b241c2c3850ace0e1a43ec7530e5a143c2b7870f10f9476e8ed8744a14b42940f7520b832248262c181cea40f169c2d483d6a40b143c3878522a31317948c4520383de45c420252018b0646ca8ccc5a90b4246628ffc097217d21f6291887d1102237c44e88cb11d6238c3a287770dc61dc28fed0bb119547ee048808b005147e63898748a22f445c1b8482f91d2)) (q (ReplayFast.packedGroup 6 0x30aa125c04f0ca2092aa0fc3f3168150562ba9414a83b0604051927ca8370144883541980fa4a72a0bc58d0bd950562b7857d1475504e2e38522a823123423f85688ccb19943318568a81f194439153ff90ce12e28e5c225046d417682e83372395417682e9000a7fb4ffc19b93fca81b193415d824aa7ff4ffc7cb540b8e5a4fda72fc56f0e26171c9a24e579cae1dac72f54098ade171c38987312689501e38892998ea64a643bc4c098e5a1cc46045405a70e1d22a01c57d111a471c3a68549035150060568290a7ff0ccc7ac53fd86863d329fdc58f0b1a429282ec33320b94fe614c82bca7ef15bc38785c926894fd60c19212a7e742749f8d1f324e14fbe1f08ab4a7db43d440f53eb8e624a649384efb9d96399c08b8efa834b239c449417d875a01ec0d2417782fa004c0bb53e98e1e1d2243ec5db10f90e1e1d88386a7cf012c06e53e5818200a29f1c0bd00514f861d8922527bf0c4c1c282d507a54f7635a84b889a71a7c269524b875a492a9edd1ed11254f661b8882f0fbd4f5e21185bc943b287454153d5854600a29a4c71126914f4e328871ca56f4adc8b99098a7a301fc08e4a1d94ee28744f88a7f0ae2082c52081810426266438793af14b14f3e38792fca79b042c53e53cb8dbe1e2a9e4c56703fd4f1e03e867b26154f1612d8028a7871984321862ea7830fcc0ee889321ba4aba9dfc3ad0cfa0bbc03d828ca77b20cc41887f3212f23b484b53bb8e5a1d229dcc649276f1a643174a1d943a29fa1c3c313070e10429dac60f10aa10ba9d9c31327631d841eb53af80f64eac1d688d322aa06b29d6c7530e5a1dc43a286e30eed4eae1d6867d0e9d4d56074935509c54ea615283d8a74b03a40f64a1d943a27c49d283ad14b14e965409099112e22349d24bb58d6a29ea50fc00f04c5287650f8a1d0aee2ed250fc5710ad6287a9d3c2ef14b14e9652c867d0e1e1d3a9d1c07b22954e8611d939f90ae20029ced35101ce07f29cdd0cd0e894e662318568a59b062496648db91b61dc29cbc0e925e121ae43588f0a72b14848fe8744a7271d644425383911a49e42a5874d08ea05fc1c89382a7231eb4469535da6ba07b29c7c51f08ed4e3632190a12717187438f53898fea23529c3c8d3215217b237ec6fd0e3d4e161c98748a70701dc0e953818322074a9bfc67d07461d3a9bec88d24f24aca999c6b5266612ca9bdd0a90bdd4de624c8884a6ef154c2b381cca6eb013422353738ace073a9b8c64f08954dbe228922ea6db07fc081c103020e00a29b5c68124d5476e03f868123b54da618f8704a6cf1ccc96b52eda4f222349765365894213b29b1c653220d434e1ae90d306c94d862b381d2a6bf21d444c535d8a8e13829adc3f326b3077495753578da21394271854726ab166c0f6535388ae14229a8d18f035e4d3e3a986d10eee1514272534d884a1c1c8d4534b8ac613b29a4c3a50e914d1e43a88ef0ef94d169158522a6871b1c3bb5341809a112299fc703211d22064408770a67b137c8f48776a677471c97f48e58f66239299cc56703f14cde22880e925fe49e423a533589724cce2cc8770a2d706648b553318b6e135a997c73b0f1947ae8f591b0a59b0774966532d8ea64c76396931ca6570604994c0e9214d4c9e00d8172a64b21d43f852e78ea64b9a991c7530eed4c861d281a9263f15243a4531d8da21dda91ac04324694c6e39b83170e094c662cc8776a62f16743bc531585460f628f6d0dd231e425e8f69096a62721d427153118ea64c3e3968776a61b462c8f9909ca6174bd48ab9268a613078c0ff5307804205ca982c61d0e394c0e23b9301a3021482968c19525a14bfe3f78873214d4bf697a915721391ac63588770a5cf0fe4973918aa5f71d6c97cc72d0ef149ee383927a89d31a8427484a8a4d30e7c93452f7884e42f297ac183073e06b2979c72d23bd4bc622884e0a5df011c22352ed8e1e19ec8ed52eb8a8a1d12974c6490d7d43160cd90c4a5cf23c43f981f2a5cb437444985eca17b17043879099217a1482971d0dd03d94b868c885eca5bf137c37587b18f62230242ec46d10ba12ca96ec45124414b6e0c98028a5b31cb496bc7530ef14b562dc84eca5a71ad437752d1862a053a967c64f08911c9e8fe85208e431c9c30a8720a3ef15c438785c90a4645f485d854923ed4b363ad83f321494b2e39885710a1e1c3c2e4909d1192232c44190bb08d21482964c59b09c14b1e0ed87a0a58b170438785ed217a148a961c193029d4b063d4860ea57f1cec3c352bd8c8a1122959d2b30e894aee35a86eaa463223491892a5084a1c1c299479d8f3a1f5295cc6a5054d4ade387909ca56b06b48e3929ea567151423652a58cf61d3a94fc8970be1494686e88930be148c693c888d0cf611b42a2874ca45f126426f51e186260e128eac1af09bd47060288448a34f03f491244c1898216f28bfc6d109bd45ee3d087bca2970e6c94f51018086011c29650f9833643ce0348568a1af1c1c0a88530a18b065401450b9873648c2853c5d9254928ae2c1925091d306648ea48df8bae470246cc5d7234d235e11290f2919f179486248cd83ba48ba463c1dd22f523161769258917f17048bf48b58aea4782459c3f7214d08de31f8236915f088c8a548a7875228aa244c26f091120ae113882a914709dc86b48a1844a) (q (ReplayFast.packedGroup 6 0x6941f883f907b22d744aa8b5307620e241c6831504b600a406a8508834b06942a481f321ba224ca8e551f86260f6aa8ec5370be106962e28753034a17baa87c5e5147d36ee5c48d470bca36ec096950f147e17840748a66aa37177c2f2821aaa3317842f28af901d22d82a89c0e916ad543e15d85df0bca544c10d4dbb971202b415d8dbb07fa546408793ed05e61a5440e88112a1e0a42a8ccb891b760ff405682bb047e544c08a8c750d2a0a54408881d05ea1b943748c790f5e31c2a89c3fd015a16bc2d693ed216a1a544db950f879238826ddc5e30bbe1e5453084011c592e2615d8d470bbe1794a898b891b7604cc10d4dbb9b7615842a783b72a1e07425c4d513047a17842f2812d038a2e2406a95192a2a332aa8cc5e10bca265ca8c8a66971304b406f94a30032332c04e85e5092236dc5c49519132d2e266d585e10abe178c2ef85610bca2e2c5808b890e864f6c6e18b5706a20e22a8cc0e9147d545e4458808aa2b018c08655138bbe1794a88c133042d543e1ad876b1b8554362ae855f0ac2153c64f4d159a2a1dac687550b815a4fb69f682f29a8f08fc64582af05760ad46908d3f1a4a542c69784031a8e350ca8686e90f5e34eaa86cd251a5e100c34a950c9a8f1a5437282f5103a204414983cb1a520d446a3550d85ea20744088293079234caa85cd3f06ae351e3b58d46aa1300dc1195505aa0a381c6e7827d1ab9541e2c38600aa0b54146ed82811aa9541613c82871acd540ea81828104fe3adaa81cff305163a42a80c27d05063aaaa7fc35f0a520d72a7ec031211953ee32c863528d200dc84654f9890e43aa9f6d3ed052943f602f865b05ee43f412a525181d249440f854f78b0e08440e75439840e50e2a7ac10b244953ce17f820d081d53c637f8324a947010409094a2a9df1a6435e41b380ca06cca6654ed89161914023844aa9d7051c05d8028a9d315cc2f854e78332081c0fe54e58af219ec9be54e38da2538c3bb85370a8a17b49af84dea9c723bc47888752152137c29a85eca68f1b448bf8733268d53862c1809102da07327dfc0470c8a122c22446c18d3e193415886c09f733efc7c486e91f71038e157804b01c5537e4a4867b126553761d18393074a283aa3bc72d28ed536e1948362a9b353647f58fd304e63a4aa6cd4d904ce09fc75054d99d6209a480654d7917a2262a6ac4650d09534e569867d14c552e6536867b14c52d1e5a7867b168d3a6e74d827d04e20a247444e9ba9720a0c1358e9aa97352e474654d19dce423c76854cf9cfe3d9c1348f54975f2ebc52c54cd8086027aa65c36502920ca2a64d4b714b1531e2ba9404a98b07a42de54c3837a0262a60c01d003e47c2a5fc64d21e13f7613582711fb9408e1e59022a97b080c0fc54bb873a52da122c651048952e613b8fcca96f15d433e94b5a4e617b2a59c26514b1037605c946f01b952c68d4817aa95f01240bd54ad8b9a15fc30046638cc61cfaa55c15128e552a63c4878b0e7246e2a53c5c30bd9529602694a38166037aa50c0b701bd527e2bb807d0be2472497a549d8cea518aa4dc04f00a614b29fdc619002a18ac0b9871f23614f6e0c487310aea0fe49fd93db0bd91e76017927d03e6165c0ed81d900b2152c0b0841b0f394fd60998ee4a4f722348e3927aa2cb16048d791650e0e05449fa54998446089c1b953ffa7fe2252a4bc59309bd524e3f888750fde1774a4954958afa19ec03e81ad247a11daa49c0e908a2152c2c984e0a9231b7c859548f8afa06a2a46c57d278d49ee2be927b2139521e2e59486a917166426f548983fa16e42b284eca4f749ec0d454878ea61ad42bf85cd09324cb44758867230a12cc9a6877090d7126436884b910d61ddaa40c57f0b9a51fc37f908f29014fd639893f4a90b1bfc8a054838afe1734a3ed1a928fa46c2a40c71f0c9e14b2a3fd1b123520524a3ec05102e547ae2d385a907b1028e398857d26b607743f780a3111a05448f5547b85320afaa3cc75328ef1d248f98776a8eb142c28494738b024592a38c6f5062151be024804d0a5951b607d813e81eb515c07a533f87b24cfc1e940f581ea430ea2b81fd03f6065c861546ba3e21e2aa06c0f701f600a28fac04b2819183e8dc849b8f0e47d43c4405d8b26126424d88830c1e017422a43238c2a0c8aa34c68311162002930c20724c1519e7be83cb1ee151960f181faa8c715542b28494a8c3004c192545f82162b82a2ec2d903fd516e9388b3ca8b3467484952178bda225c44691c7242d515e0ef819303f1515638b88bea8a71ccc1b8539fa73e10ba961c1df258551461f98189060e077441987f303e9513e0c991bea89b0cdc1b8544b89ce1422a24c49909c5511e3839212a2fb05648be54458532075c1ec544385320f4aa20c5b70f1150fe368877ca87b0794192543b8e060c9296dc19725b545fe24c845122fd50e607e81faa86f15bc2bc8a36a86b1e3c8dd54338306060452253398e621cb455551bba67218042a9855523754e469c8874ca67316a42d393390f0d48ae387922aa8632fb433d8bd4a85f19ec7de542d911a1d32a15c10b03f548ae9158520860f062418354298f1e3f22957c4a90b790c1e1f98306a2fb17248be40a38312028c95754278e624fdaa12c75f0f19508e87087bca843171445a541f8e221c3c5f24c2ba83e) (ReplayFast.packedGroup 6 0x18d411a87f7114a17562ea82d71921175632d825500be0b646414529800a06941748c9b02460cac16385d50ff2207c1958529021e0bdc2ea87f7114a0f3c63c8605825a350a294c32b0bc2177c29482f50baa1fdc45283cf18f2393c3748e450922142a1e7c5e10bc61a9416b86e105b2195c33080af0dd2337ca928d94815f3644a928cda800b0cac64d81a51726333400282b3015e18141e782f50a530ff420084030a510f3e37283cf18e91816087813105ee1b9463a45298bbe17946998c6b0a5238022eac221046e08cc11a912f007618d431c8c868a53071410e43cf8bc2177c37286e70a16124471f40af865600c411987ff0f6e215405b82b3199a02bc23283cf0a52043c09282f7010e1b9402c8cde8a5317842ef8508879f00c42f085e50956036426583cf05ee021c372805700b214a21e7c0310bc2177c2f28115079e086c10b83fd033e0bd404486e500ae14a60868cde879f34fc69b8639085d02be2f085df079e036428540058656326c0d28b93199a0ba409182bf000a1fdc3ff881110aa1edc2948605007e02bc62585d49a0f1a5c14a4c4b8bc2177c23284d10a12043c0998125010e016465f40af8c0a00fc31f86ab0baa11946e180ae8bab13441e7c5e10bbe140a058c1212a2902be3028465086210bc28785c70baa312c34b8293052a02c405784b910ca0f3c4424c4b98b612446db4529800a0cac02684d50c9611242328d071b8614a2002c32b0466001411a45298c96013426a84491a1e1a5c226832b0bbe17943fb87fd10221f6414a80a5000614a4625816f01be043c17983fd0432121469d4d07865611946e18d0f0d2e00c468391450465370e31a86e70cb251a411a4d0788ca0cac01882330ffe20043db888b1a0e18d46d9c6e70cb21a0a683cd071a1f12146db4d0788ca013414a80a5000e021c67bc10f01bd18166d990911c3114a602684d5089a112428e852918b6122c6db4529852a002c0b040058c7a18d431f86070c0a18c4195802b00060014018803b0a520a5440a882919ee341c71c83531be60f2c1884cf789aa112462586a31c923efc63e4c4b9896122c6854ccd8442208440e90e1102208dc1198235000600c401d86310c0a18d431e8639190e0acc14a85299b6633dc6e184d50a52506a643cd0f1c7d06962ae855f0ac2153c0d28ccd190e0aac64f4c878656326c6668c870fee20440d295191b5e37844018cd705a638926f0cde1015a0a5434a950d05723882a8ccc870fee204445295270d2e204c14a80071a8e378666b82cf1b1533360d28dd0994b017c6a3483580ce00a20d2c5af0b5a42d464d832b194a06941558c870fee229466682c905963244641805f04a106966528c9b0656325c1598ddf0c7208d43fb88a5034a35fc41a8ccd86ce2da459bc5e30bca0fd41f98b08906b1f6c128865f00be378416c8ccc875f17842f185e5166d069619582b31bbe18e411a87f70ffa20d444480b7045a0b5c16a8de1199a06941d74b37aa322cdc1fa8b18aa3317842f183f707e630125f8c5e10bc6308c1fc8bf0875f548c1d79519136e04cc69243af86ce0cac2f085e3078e372c1bb83151b9e0ffc1d7819f2a520fdc5c5895901d200a406b89c0aa53177c2f28afb129e103c01480d7042d548e34985e504c62da432b86671bb61b8c36983f519730fdc57b41a59bbe006c12d8b69078e372c19486ff03492da62f185e515f232e45b44ca59936048c195952d192e0afc6d283c9194a1fdc45288112122378414982910c12001c0568255199a0b6c6bf4ca5844215742af85610a9e08dc119912f1baa00ec6f284d50d4633ea643c221046e08cc11a8031007618d431e86392a46343c15c8ca51886321ca948cb4aa5b178c2f282fb2a4e0f24a95cb5d15f20fc45b44d0f98ea343c7298e332a5314a4a76552785f6178c2ef87971b8d549602f8254aa4738fc15c8ca8aa1f19842f085e321eb1a643704dbb8766074a6a3c65f04a932b635c862e9937048c64d4ca180be196c12a4c9b9aee2c062f185df0f2122ce1d8838c8247048c15782b1195a2c0465083c71166326a580c123055e0ac414c8b010bc62da42f28af90abe158465083f107f22d745a983b1071132e61fc8b528247048c5c9c5e30bbe1e4465c4b8983a20862580ccad11670d443b58cb4824716bc2d685df05760ad45c488b302462c041ed8dcb07962d92091c2bb056a22cc5c48d4702462c042d785ad07b6372c1e595192a592c066ef8351034b1dac6f2412385760ad44598ddf1712351c2f085e5199a048c059810d00ae01b46bf950f160254745c981a506ce094440290f51b7622725c9c5e317262da2a8ec5af0b5a42d2580c5e10bca2c0408d87cb0f9e06bc44c85ef0be2162ca9441a58b5e16b40d283c907f20f645a9550f856a333409195252a4e543c9ed9522aa1f547c4db8dbb87ee3742459cd471b76543ca8e95252a4e54aca91872d1166547ca96c133136d547e2d785ad2a3d54aea9393db2a4954a629a84e0aa4f178c09989c0aa4b179409989b0aa4704cc4da551d8bbe29aaa87cdbb1712543ca8e8b930e5a22ca5c9c1dd1726224c86e83c903e12e4e2f185df172654862ba85f0aa3b16bc2d685e32a3a0f645b4551d8b5e16b42ef951d16ca0f6c1898b5925cf0624973551d821e08f411485e10b5e16b42af85df0ac2)))) (q (q (ReplayFast.packedGroup 6 0x235c64551938bbe15842f2854f1726086c0e881272a1925c62f185df0bca25c44c389811306464c4a94e079bc216b42d7829907b60d3c69b85df0ac217942a78e071726086c09681d09c0f378411f86871a6e00143338e071a49378669b8de0aa4b313c13d8d18aa47187c12f8028aa33355462f82831bb55436a8793ed05c251a63338262a843177c2f187951bd1326e13182e0990f177c2f28d37190e086464d53ed80ce018c1704c879a6e16b42d7829907b60c64117951f0bc2178c2ef85610bca153c6f0834f039e074410d8c87024e2dd430f862504c61b841704de185320014a8282bf226a353a69bc5af0b5a0a641ed951f000a178c2ef834907821e546f48d4b1aee071413d8c80989716bc2d690b50bbe179469b93ed1bc20ecc10c8c4aa78b0a6c9e253ed8bca29249f69420a84716bc2d585df0ac217942a7821904362dd40e8816b00520a6c07b80d301852dd62d785ab16e950862f18ac896eb04b45ba53ed87ee2ab2979c0e9197d34de2f185e51a6e4bcc294812382462cb2979cd370bc6179458b8bff1b0f0fdc5f748139026451411d4d4f9a9e373c6aa82671afd353e9798d4f04f2361a979c26d04ca3572966cd8b18d64a16333919f80ce098a8a9c7951a9544a60c092849f7f0a246294e49a2a608ea712c03704753886692840b1bd120f63e0883c9c0f34741368d2e9167157c2b088b29bbf1dac6ef4daf9a760a1c6974cd79b5e335c6384def98d60a2470e4daf85120a147034d9d98ae35fc62f82691aa9315e62b826504de314a62bcc5704f6353a6cace2d081a34ca6c8c6d11cb610346a14cd7850e0a246334b938bbe179410c4b378b5e16b48cf49b1808602724accc8104fe35da4aac0351725200e6ca876b1b39181671f876b1c9117561e588d684c309842ea8d4f04fa36422eac27104ca359a130cd551bb609ac6bf40058baa0ff4002832b05f609843028dd11b4a0f2446b4605800a03142ea82fb0b5a16bc85a8261057a0b0c401823f047a08a41fe855f0ac21814179881d1022256459b89b101ee03ec4aa861b0c4a1a6401482df04c60c541c44b3785e620744088daf1c0202ac9f688a10d2e0f2c7128def2a1e0d4457cce1d0e8638a24acc959069236bc6f783cb1141200e2f085e305ba200c1714605800a03142ea82fb04c20af411f823d04520b0c2d685af216a16ac087811315f218140618cd705c61a644aa46058baa16b42d790b504c2043c57c85e30bca18146d78a5f14de0fdc51f4af98bbe17941db8959042e34ca302c005022e043c06285d505f6098415e823d07fa0cac2f085e30bbe17942078af918d6018ca61947511ae29bc5358a3f0c0a29a257cc32b2239098659b829b0baa0bec1fe8005065609846e88af905620d5c7df8e2084c32cdc14d85d505f600141308dd107fa0cac57cc5e10bca3584a8487f9103e44541798cd7021e045c086806318d5098659b829b053a16b42d790b5047a08fc1588e2104c22be41a88fbf8ed638a257cc5e314de157c2b083890bbe29744a793db16c9253e39992cc84c308b42f185df0bca2c145848af9129e0984a108af69c9f42a4a904b698b42153c1a78351236109862af856104c12cde2ea82fb0b5a16bc85a8959141f2c042084959876e283a4aac55f0bc615842f2895512b22c244a783f504c22bda4acc55f0bc615841f983f712b209845ad49558abe15845b4895504c30e2418a831704c1283e2f185e507622da459b8b5b141e233457b49b18bc617944d889c107ee26da6f9c6e705e9140e23285028bab16bc2d68df3216a17526f9c3cf1c59378620083ff1b9d351e3688e5a9a6f179469b8d3f87e20fbc1f58b149a6f178c2f28d3717ee0fa45904d378bc617941f383ed164d343ea1180c899bf38542018de899b70fc4658c57525e5326e69284031a5d321e2ef85610bca153c10c821b01160742625cd25080234ca623c01f0c5d2e4e3e080c896eb049c8fd829b01852c8e2e288c68c0b170446345d58bc61794a9585e30bca175457d83f716e917562f185e507d20fac584452987f20fd459142f78bbe179417e821a834b016c6a3412387e63052057c0ad0529001664d81230656069417480050a5200c411987f70ff22294408881f015e0bdc1638cb12a1e175465442f78246326c0d280050a520cac01882330fee229440887f9103e02bc15982f6879f178c2ef879885ef178c2ef860505e60bdc1fe83cf0f32396a302c1150c0a0b645808e5a8c0b178c2ef8ce3079e0bd41fe879919d102be1748221057e0af43028b93188e321c34c950f0bc2178c2ef86e10cae02bc45184d11a3a04cc2844c479b32016c12a860919b60a4a5c9c5e10bca2e4c059806d021a043c16d82f3080238925c9cc4b19be338a401c699172518166df950f1b6e228c6bd82db1b5e332c200811505e514a600281a505d2326c091832b0a520afc15e8c471b7e31e430280b119c6200c6cc8041199a391431a82350fee204466fd12919b70f247124ccd80ce320e248809c816317842f280b0988f17842f2950f188e36dc6388c830162336a641d50f1006312c6c84c478c6a08d43fb88111906316c6438c4722520f246354c878bbe1344092944a816302cc0584c838bc2177c26881310a11312e34c85e10bc62e4e33686e08a53001464d832b0a520acc658950f1952) (q (ReplayFast.packedGroup 6 0x31e46b787051c8926d62f08ce91b4238545149513136928a6139826704ea28a259ac5e10bca2cd45928b18966b17945928d91163d2c964f58b0b163b1034697836d1a392c2e70a836d1b4127ae20489db880e352a4e8c2ff138617842d785ad0bbe17944ed8b3707b20b3416582c913d6274459f8b35163a1b446cc836d1c1e102472d49d18bc2177c1fc8c0b1806274436880e919c527ae2f085e30bbe17945a089eb187a30340748cc706da334c2038cbe93b70bfc2f085e30bbe17944ed8b4113d630ac61e8c0d01d222cc16782c91995276e2f085df0bca276c5928b3f166a0fd43688b1d11660b441648dbe93b70bfc2f085df07ee0fe44ed8c29183e2fcc36880e911660b441678ce2938716bc2d6828f07b231c417f83c91616001463e840d13852ea61fc82d3059e22cc5f88d4717e9270e2f085e313862eac5d68ba901d21b4467482d31cb531f62d785ad051e0f6463882ff07922c2c00285e10bc6270c5d68ba901d20fe465f8ba3059e22ca585c0050bca2c2a63accb916a531c6123800514ed31ae164867298c708bc11683da98bf1aa431748a38446228a62bc0670131314e13d8c4e962b2c546924c4798a654625c4c5af0b5a0f5a5bacda11bd209941378271145335dc64087051c99260e02594be92ef1a5c14949598dee0c42123c3fd0bc6177c3ca82468c0b09f452c455d806e254a17bc5e30bca29d45208a8504c3253c5394247848e0bdc1fe85df0bca086471680050bca0ecc2ae424785ee0984123800514b1091e1fe800519be546c09b860512b208a41ad834f048e191c70a8c81051639324acc9591c2925460ee927c8e0b191c2ea46058bbe15842f2854f1711175602290f08abb29041f68a72879f290490a8a8485ef352c130c3fd079d050631e8e24800b00140a08d4a800b001417d83ce8283001417d82f6800b00142ae8977028209841ab8a292a4a102c640827b1aed09860a0855d07fa001419582611bca17544c18dd1056225446d245d598be3554a8c82691afe44d44c1426182820014635826118ae0b1a130c5af18d625dc1aa85610692053c2af85ad0e0a08fc11e8229046205042ae83b70762001419585df0bca175440182c3188e199c130952301ee181410b8b74988f098c00f806d0c5e1a641714803853a0a6ca918c468bab0ff42ea82b1100631c22eacc7504de310c62d85d518c531d66bd8c910baa360a635cc6b18e9200e137880298eb2c0472b4c47988e098a638cc7d0ed631d2635c141000a0aec62bcc57226a314e6298c7104f6359a629c27d1f7d2dd61448c4e82830504514c55d1c4225da3a5c29b005116ae5528ab507ea2bb20a0c74b0aba25dc1d8800502824a145808e5718a61fea130c22b0b5e16ac2b0823d06920aec0a780c32a450506635874b0aba25dc1db83b1000a16bc2b0860504e205046b08d8b045208f41a4835500ce053c1318b750536548a0a0cc6b0e9615744bb83b1028202c413082dd05c6019c4b8c66d04c5098615782b31ae61dac6b54141800a1d2c635860504e215744bb83b107fa322c116829b12e20984646806705aa0b5c1318cc31ade187c08986e705f2208440f88290f7605041a58a29192f00d489641419ae60cac1b18d5900861bdc1e3802902820c424b8c29b045a1d2c4bb85af0ac216842a7823d06920d5415891b1029e200c4b88834991715744bb83b707620cac2d78561057a08a411e834906aa053c5ba8c91223a35ea5bac06704c60264336952301ee0b8a302c32b1ace387430282b105762dd2635c0050aba25dc1d88231162a102c3fd474b960225dc1ab855d076200143fd874a962b3464132827d1a3a4a1469d4a2999de099413e8cf3250a342a3fdcd7704ca09f46d092851c991d2e4bb83590b5e0d341ab87070aba0edc1d883910b5a42d41fe832b1b9633ec6e880770bc617941e387fb0cea4a146bf836f14522fdc58a872d0afa06040d691570e951fee6aa803b1bb618d43fd823a96eb2dd46db4c678bc2177c24881290a15314e158950f05bd312e24c875329c52e4e5c98c4b1aaa09fc62f4c4b850a09e46294b939b9e357413d8c6696eb44746544a0f89161a324c3c7910821260e6ef8de492ef283c2ae49719a2a16842d5841f09ae25c47298cb51c7212c449a4971883e1dac719851f127d25461e488d7192e0aec6ef455d8aba177c2f191528abb312c6e8855d189600144a88b93038a37bc635866704f6358411f868692a7343c11d49518aba312c0028d8b04de31ac0e28b928abb2e4c002855d0752312c700455d800a312c64389770aba15842f2854f12e225444a9898303a2546c0b2942304b603ec03a49838bca254c4a885af037a4b445ba4977930637424b8c005189625c46438c8b12ee260e700826d050a4b324bbc0050abe15844bb822f062a38041c68279050a096c6b08c6b16d20d441a7942329da26047148d030a3e38624bbc55f0ac2153c1c5822b04b625dc0e88165125e508a4bbc5610abe0e2c12d822b0b5e178c2ef85a10a9e06f4968942312ee261c4c188c7083e170429689809917312c6e84c879ba238041438e1c92e300142d785ad0532547c1ed822f0632321c69b8de116d2322ca108cd71b5e2e4c4b88b7596ea546a6d7cdaf0009322e2d685af05320f6c6f0834f1a6e321ca8f83c50656381c16191931a42) (ReplayFast.packedGroup 6 0x3a40f68de5a64a13826f0d2550e99372e6e5904c9bb70bb452c4dc383021cb46e18dbfa1ba463c6df4c7987da06041d58c79213a232446a90dd1096376a6efc181075620cc41791550fe6210c8b18ddb83e604542024dd1a0a217fc7c54dcf83ba0fa49014dcb8bfe3e1a6d5cdab1f3d371e39e845d2191370e1d5857d11921f7c3a4834510bd239e39683f1080a480c421859d11cd36fe1f88dbba5f2167493e4db787d645bc5d94daf8bfe40ea6d5c5ff20d936962be83ab0e9936862be91289b333e6c1e48f749b2b15e42e384270e264e526c8c74511bb23743b84d8b8932114466b4d838e221c3c5e54d7f8842145c2b44d7ba9a61a04a5c4d7781a6035c0144d738b06059c95447278ade1c9a6b7c2d10f19353e07d825b1a9d359e18c8d669ad715342ad81cc9acf062c0a74d618aa64dca6aec18f00e93566117822b071535562a892449a9f116c03a4af9812e2c9457c4b2187d22c826a3c79b0fcd350e2b791f899a7334c66885689a77143c2e388589a6f24ec49f80289a5f248c48f80289a431b4468a86f10a6a475445b4d1da8921ec43784d158e5a3a92687d30108d9342e0c88dba8d671acc21484b28e8f1d1c29b874e9a071b443be91e9289133ce2e3856f19e533ee389856f05da19f474a937e99e719ec21387278e4e1d3a677c1dd272533a62b7870f0a421d3c212949c962b15bc58a4ce386ca0d7437f832899bf063c04781cc99af1cb43ad86d12679332e39d87350649331e35a867b0932114496f4cc38b96109c9154cbf87d60f9c5554cb9833207f265ad1b10b421c1c212874f219a11b2654c5db231e220c2ca92f8942b19f433d8a1496430f9c1f58b20992309f46e14c8d84e243f2645c7312975321e396947899031c5c8be4c7d8afa492a63cc57d25f931c62b992f698cf15f49d54c5b8afa4c2a629c573254914a61f78528989f190c3d74c3d8086530a615c2812a01307e13d94fc981b15ac85e4c058afa49a237cc57d25e9115628886f88837106c22a4c038ea646325f8c66122492ee60c694bc81c702dc07142378afa50da110c221046d2dd60c68b748b4315fc2d04bb7841650d2125c35b04952ece3ad83eb25f12eb618d91b697570ed40c894f697531b44a45877a974b17ac5c9c899117a1bca5bac203237d2da628a912689d316f405f84e896af01a423e8462936726cc1b24b4389324bc25a0d1ad07fe10047bf4b3f81021fea59bc2ff081d2cd659a833f06863fb259ad06b06763ff24b5c7110e1e25aa592c61f0c2e1a1a58fc8eb163b46143b84b0b8afe17348d4486f961621bc13b82831fa92c6620f86290c2e160c29691a902de1c7a58ac70f0b5d2c2e75e901304d23fe24e2c5c3298d122674d89c509123f4c13d8ea095f3107c2108589092928a6a3190be94170bec20849eb87ee277e3bc854903dd276e2f185170842270e39d89c2938b3a6c7568fdf04d2401a4e1c1910ad122060cc838c90bf0eaca4747fba47e1e1642f86f28d3753bc35e869b0f0916be2e488810a4516862e6852c875f0a6411f82bc85ef15d496242618ff60ebc002855f0ac2153c4ef85a113d6098459b8389069e29640e887051386321c1fb8a7484c30bdc63883af0b42103c4f5820d13be1fec00285af0b5a178c2b0854f04c229d41eb8351069e074438289db138a2a124edc00514e527161fc8af91c01098613081dd0bc2178c2ef8bb917662e945db89c507e6276a17bc5a10ff600142d785ad0abe15845b483d707120bda4f5c3af18e2168420789df0ff6091c00285af0b5a157c2b08a1d16d20f5c1c48a7504c2270e2f18a8481470fcc1cf80a28b43277c3fd8c71048e00142d785ad0bc616842a783b1076e0d241aa835707ae46c450e8d331a52270c1e38bac93bf00142f28a408ff700143fd8a5893b715ac92849d58b1a16748e649d3a3221dea4e8c57d27e249a24e6c57d0e62060c934839f119220bc1b949c387f20fdc5d149b586ca19244d9c35d0dfe1c723fdcc71075e1fec6a78d9d076226cc2058b14936700141d78b750ff726cc1d787fb18e22e4c20589b493670ebc3fd89b2936b34646298d24936735dc640827b1bd11fee63889b307620ebc58a840b0ff637a24d9c06718e20ebca828667081e12448508365037a5332226c04d0c961132459c70f16e10ebe002824714ee3654123800514ee270c00282ff13a60ebc4ea88b313660fdc1fc8bf1139a276c203840d175226d24d9c9d5116600142f085e513660b345928af716322c7c4e886d1081236645148e0e93a317842f28b191a8e2c7a1d7c9d313a2270c1d789d5859226ce690840d1b8d0ebe17f85e3116626cc1d789d513b6101c4ef840d1669277e2f182cb1b5635ec1b68b5b04e609d462d8c671b6d27564ef83f313a9276e97982cb1a410ebe2f085e3075e308a4d9c8b30bc617945848b4313662c844f58b0b076e282c33e857500f64c2a4e9c5e30bca274c52b8b1d13a616bc2d683d905920b2c59b82ff0bc6276c20692f313d627524edc5af0b5a0f6416482cb166e0bfc4ed8b35800a2c2c4da4b1d93a616bc2d683d905922cdc2f085e3164a30124f5c4091639274e2d785ad07b20b2416582cd166e0bfc00285e1166a0fe44f589b5081a350c4e98b571a5e3474139826704ea313c68c87051a75274e97986d113a528a6139826704ea))) (q (ReplayFast.packedGroup 6 0x50d26c3c3f91b0d558e33e867b16d53486176867d1a41556e213955a97f32fe41ce8b6aaac32ff41ce8b729d4b30b47528b72a4ab0bb433e9254aabf171c213867b2565557633e8fba96bf2d7c33e8c18aab715bc2e38520a4ab49543a75559818216f2aabcee51d5e04447874de581d212646f255558f363972aa9c73b23691fae176867d07521faa222c64b08894ace2bc92b2a84b20bc4648d42a72f126497a5395818a0af29a6c56f27294cd63d187bca4cf0afc15e86ab24cd37966f281f2a567148443f90bb2196232c9594b318cfa1d1a353cb310e9103063b080c107b21a9c25452d9a2a61d24963c59d1192437484d514787e24b6289cc67b1f6d1e7624c939688370eac3ce841a9c2b19ec6024ddfa5964f3a1bcc3790ad1316e2bf9146883731e41d581810afa177439883ed222e1abc6ef87ef06ea0dc484d81f300be1bdc2cb81d901d20454188916318b620b43ef865b0836220a5fac23f057d2d8608682dc92fb108489c497ba22e425a4bcc867230a4cd2458cfa10bfe41c208dc7cb0235221644692790e9e4d3423646af87560604aa9465d98fa19f4a12445387560f7c22986b50cba1abc9718b608d5f0f7c4db465d85da19f492a8c6688a70cac4bc83ab07be172c0c0857d184e27744be897b1842143c8fb8c7901d24b8c0a9815717ea1abc2298873238e3852229c4990bba1384a2485450cba114c36387490da64cbc46488b10ea24b1c44255538e620fb488b88450809554603e933b81d2114499d9162a2af455c8b1497987be1de4a7b870f12f153de1d5857d0e5a0fc4a7b554d8bba5532aa7c5bb24d9553624c80e91bd207b429d88590fd95256a4a87a52a971094aa4c70716154b8e2e581810afa03a4aa4854522a61d242ce92e31191552607484990b9637a4270859d163a21c23d2c57d00fa19ec0d691570e8d076e3c994ac80c301840ec81db0f4a1f640ad55478e620e643a4548f85e2480a9ecc845222f0eac44691c71062301484e885f22c60dc41ba86f702860c4441388a29b770c4ca2147878f361e1a3cec3ed0e6206043ce8345066e4f64a47479d8e62060484e911725f91de61d581810afa177439683f10ea61de46dd88ed11e223243ef87f30e92458c0d4870f0f3936ee86e918f1b755516398857d10862114417888d238e0dc484e83390351550e42a8430a85b1bac96f88bb0a8a50b2aa0c74724a61baaa9fc499035e221429d922eaa7b1864315871eaa7702040d65539809643f29c5c611271554de1a08feeaa6b185c314871eaa6716c42765531a2c2098a9a9c61126a554be30f86290e7e35faa96c6170c3e1a12a95ce3709623942a94c6190c421a1aa93c61128354d162b79344aa4b162404e552383220e32a8fc5dd03ba1d642565519855a1b0a88bc335222d53fe1c683850e6e0c9a50bc22929fd264650b807f132127a64e0951913d1546e33e8fbca6c7014c9b149c193822df403e8e86aa331a040408ec0aa2711442a58886aa1f1a04396875b07ee49d2a86c3552a0b013c12455018cfa37829ded3bd07f20dc2a7bc749119243748c7931724f9368603d8da0a9c7124434654cba9960d7aa69c67d1f39530e30986150ecd52760a48326a42315f4908949ca97f11fc34654bd8df61c7c308873ea9774af49c68b0aa97315fc8a392cf0b4141ae2439101089140e683590390dd24192a4ec57d030206aa5b4c45b16d112f6114822d057912de25b858b09794e2684e938926b538ce3c78e330c0151e63c78412a86f01ec33e8c5aa86b19f45bd51f3a3e647725a3c67d168d4af624292bca84b1bcc45e87e4a847044c0f6542182920d2c192540782920f5aa02c56f24094fc60a48388a78b22346334b15962a301a9d5c64d04914e4e36f91b4a70b00fc31f843110aa1ffc110537f8d3e1af29b9c64327161a1a9a9c61b0d794c2e3b5907ea6030e7c90952fd8302484a97bc6130c461c7a97ac0e909c14b368be9140a553018c04c51d58ea647527e0c6b51f814a963c792bea4d31cc43968b5aa1df184c311871c9fdb194415a90ee9d67418c7f682831d65494613c9046a0d3096c1c65037a06e418c3739068a49745f485e524583024e9290ac73b0f15236e3ac8cef11b547e681d906f0dce419a8eacb1f25b1153e2a785bca35b1bfc71251938c92192c299517d8c2a188c35e517585f6103a677c5dd19dd43461c990d0a2a723743a451298e225012893c29f07b143f63288248a1a31cb4a0350bd8c921c7284bc7ef212d404e1cf8731111a20c484e83710e0e0c141b04ff988be13b27eac14306213efe14c82e29d7b0a6416f4ea58d02171c21387269d3704240144e958d8e321a72dc7110e5a45d272bc70f0e222efa729c3f725f5393617293c505c539162ba85ed112e22348e393209c734d4c24a4e338aa61f9a716c64b283534ee3989384895b461485d85cb0ade1c3c29084ad1a7538a639694049c4b194438f4e2187a60ddc16f4e1d8c923866a7794250d7903062f1876101820f6270acc7d16cd2f9e387871117cd12b625687709c1f08a41ae4e07a49a47248494d3fa2020732679c8bd108d2fde3878cf2964f0fb41f48bf6964334fc5908b269c030fc43a992d911d623bc4799185117a212c3b886f30e8610126f7c5ff1f35239e1f888e70a7243423f5c1dd07d21fac6e74de98932) (q (ReplayFast.packedGroup 6 0x27ec4c680e908a20bc433d958b0f6227d436395529363079c88f9227088644044e541ef83de2b7c0f783fd0f2652b432ecaf315da114e35a870f1f86492c7e4441b87d23eba0f7c1ef0bba27f40c0857d08a62b64387841b15424f3c63c92cb134a1404565445387560f7c5588761030215fc2e6841b154249ec3f78bc314f5106e1ef8ab1029a0c4ca218a7a83df07bc1d583df08362ae435a845315362f3c55a870f17ee31e45578501133d114e1d583df15721ad40a6865d156a1c3c5fb8aaf0a0213d4229465d957215f40c083ab029a26c44cf82f10cba297a4d8c5cd0afe249449384f90a022acc557849908a219ec4428cb5285a22ec97f816902e21b1c37980e705d2393453a441b83de0eac1ef857d0b96271c4e48bbb0d6a2f842328bdb18721cc420d89a90e1e26c484e4c398d6a0eac552899d0e1e4b8c27a8aa297b72f6c0f74be187560ff434683c11af63e725edc9c713922eec3b0850107560f7c0c0814d06562f6c14c83d903ae2f8484d873107da445c3f74be1aae62a925edc6b50d862f7a5ddc57d07562bac554870f0e6231e466189ad0a022b4a4e4c9c70756053439d8313236a2eec35a83d313920c4c280944317b52f7e3468d7b1f6d2f6e53f8bf714f12eee0a683131707510c54149c78302053412389c717061ad45e78bbb133a0bc432e8a5c97b351bc06f4bcf8b9a15fc0c083ab0b9649ec3f7886911c2426c2cd859d0966552c3b84bbb8b9a15fc3b0857d03020eac0a68bbb07da49ec7d487ef0d862f0ea22909a9777140427c85cd0afe29cc5518a9f05fa0a64228867b16820f4c1a58cb4970717342bf85150ec206041d585cb15520fb493d87ef108a21a484d81f3080a075c2cd85bd018213e44d6958518f1271e0a6873b062646d41e995810d6a271c4e449d5887a4404a3789cba93601524e4c6df05320b644cc8a7d0d8603a478249c78a021a346bd8fb705321b0a0f7c1ef12db0f7c4fb41ef83de0ea44f741ef940a1ad42e5814d13e236ec4fa873107da06244b6898d03de28042b7870f25b126c6963915292db1d84abe41ef8b9a15fc2ee850109f227ec4ff85790cf6221422887ef2722165c0f74969a34a4cba4aec31327660f4c116911e8ef315d41f8872d030236fc4ea88932b1e42920a6c3e3136205348a388f12152548454a414d93620f8c4ae814d07fa1de454785cf12d91de61f1895d07fa076c3bc870f29ee27ca3bcc9690ef2289a4d8c95d07c62a624b7c6810e8d25b63c9950692cb1c3c2e484510af225943a38391039e074c0a88077280a460423a49658b9215e446588d12176432ca02923f02a201dc0e6496381d64b024b0c5790cf61144287939092bf257c61c86811705257e33e867b16ed25761ef957912ba257c1fe879b1f5d257eaca895f0e1e25741f18a930e0e2c2c264876b1f51257e4b1895d07c63eb4a9a938b25ee565427d84ff09e242847d3896512c22f4c4af91b51f5647c437186491f51259633d8bc317c2562c4e5496392c625747d6938b0e7646d41f186df2b2a13ec27f90a11f4e257c33d910c92bf2f4c5e789c705e203a47c082d31dfd25763b083e3029a0ff41f6896512da1c1c90f8bbb1cae257c4ae85d11a8e154c8d484410f36126a4b6c96507da0f8c1fe896d178215d42f88d47112e1ca444683ff0e9125b6aba896587da0f8c54389b112c71d84383873b26d246d438783e30bc6053436d86df12ca13ec4b1896d0cf613fc4b785870322276c3468d390ad2118c275801d1e0646944b38bdf01d227224b7c4fb12c61b7c4b78a2717be55444e4496f8b9e15fc585841f0882469401293fa92db1c1c4b7896d17b22f9a4b1c96112c62f445ecd1a512cf110458549658e7646d43b0870726d21c3c5ed896512ce2f648d28b0b0876191432590d90cf62d263b58fb693630fb41f18a872b2e0f8c0a6873b236a2d24acd839107520eac39d8465141a161c27f819103a6073c1c6825b1361566e39d91b50d8e565c1f18a970cf656643a34b498d8e2f6c33d95990e8e0ea45a4559991a222f420086f0ab2f0f8caca84fb151956561f1814d151d20ce39881891065564615286a890670dc441990a90fe65642ac9d5471192234c86e90a92b23426cac7c58f0bd956362e294c68f631bc43d884e4ab1703a42bc873107da0624a4981f2aaa30604aa8558982b247da640c18119014cee0c08add15a626b4278807d26762b9298fc539263d561e36f932e829b0f8c0a6956f87be2a228a7c52d229e46c20a6c14d07fa55bc0ed83e30b962a542ba85ed1126463c8a38a98ab0b1dac08984b8829b0f8c0a6957507fa1e6c54386ef87da3eba0a6c76107c62a5c35a8a71029a266c3778a8707320fb40c4957da88a523a377c3e3152e1ad4538814d13360bc439d91b50d8e1bbc45b81af2b0a13d4abe8a90ab0b12ac887c6df0a0d05363b084f90a022a44546849908a219ec96f86c7265e0a648da83d307b21cd40a68324968f2d1c88755839f1a3a1c13d8f5aab030a64541557f89d615a2442c67b0af22234442854523b955f60749448aaf70f7cabcc3e3151155de2b38d46aaeb0ff490f5573953e2fdc554556faade0f8c54955718d6a2bbaab7c3e30e1e15bc52d8a9707521ad492a556d853247aaab5c3a905d61012ab4c3a31661559e35a8de0aacb38ec9c854358cf6) (ReplayFast.packedGroup 6 0x20bc86e873107320762234c46903de0ff4357865d08d215d42f88897111a07bc1fe8d470e521d243878aa48cbb11a40f783fd0cba1abe1c88d611a8d1976234814d06560f7c2ba85f1113e212c44b888d112620bc86e865d0e6207661f681891066564c84d83750e9a10140f9870903b2017c32d82710622209c12a465d829a160c0f783fd14e610b66a3956d1ac210b4a21446987be11a41cc8a9a88d315d42f8889f1096225c4468893105e2a6c39883ed03120dd43a6840504e2297a0aec24703de05341fe836724160f7c234920d06261e547cc85750be2225485d85c5033e0cac0ae940515d905764158143105a1eac0ae815b007a3032234c24708d20ea43a746078e761e1a234c14d07be482c2ba85f1112e223444a90bb0b8a2ad438794050e8e05442348589155e1a0452f442d869a46c220dc3df03de2ada123c1ef07fa1e6c357865d07fa07bc3cd814d06560d9c123851d0e1e3f2420d83ab07be47dc7d18157069a0d5c9488f991eb63ef4303882a848f1abc12381ef08361bbc1d583df0afa1d5c55b8a5f0b8a17c43f1867d112e10b4557441b8d5e0ff40f7879b083627da357c3fd03de1e6c3d683fd0d5d1eb61e2824707fa07bc3cd814d06560d9c189915f1f321eb428e870f1f92281c1d591f71f46055c4158357104a4a447ad87f71f7a1ece31a823a8f5b457c5798a0707561eb457647b182a2500a3d6c57d15e229bc2e285f10fc619f444b8ad5085b52aca014247885a091c1fe81ef0f36197632e896c848f10b412383df1561091e1fe81ef0f3610b437786b51f864d4c123873b0d3619047de867d0e9f0f7c52f46ef87be2ae2216c3fd03de1e6c21686af8d5e19761d5865c8d5f1bbc4fa465d87823e8a216d15f15e610b47e184678d6a2b7a216d15f15e64d4c123d1252a3629ba0f7c247228e23b444688eb21761cb43b981ef0b0e05341fe8793295a541c2df85cf085a15bc38794052a8e1d240a883a908d22972216d14711e6212c1f8842d0722101457582ed14d110b67d18aeb15b21ad42018e00848f091c0f7819f029a0cac21680610e9e161c0c883df1572119c55884fb155e19ec27889651565119e38783df0ade1ad43578a5e885b0f7c23381ef09e213ec0a682470cba10b454d8ab3133e562c557446787be091c0a681ef0cba2a6c1f6839915722ac452f86b508cd1d5e1ef8ab4885b14041ef8ab509fe161c0cf832b0b9a05bca5c91b10026526c38c832908591d3e1ef8a9a8cbb482c1d98ab507d229a41d48f9a848f053419581ef033e091c030858707fa197427d85cf09fe541c3c984f1241a1d845518aa9153e267433d896508a20bc4074856724da1ec232ec14d065607bc0cf824700c214741fe874f0cb9018638785c90ade143c2ee873107320fb40c4954724564fdc4648419007a43744178883213607cca4c80608e9f07bc0a6870f241a2a8455486b5029a4834554856f14ba1abe1d492548cbb1e4c32e8ade8c0f18d47244469876645e2123c14d03de091c576920d154a11a427d84ff159e26a4278958b15c111a60a681ef241a2a941f68ad915d61ad49068aa5073229a4233c2ed0cfa101467986f2848f05340f78587048e0ff428a94ad0b9a05bc905846709f61e4c58c85a123621d8426584bf099216f40f28469039e063c4d8822f142d11a60cf832b22860d5c3468d7b17be3e4c7948f55028622448a4815c88cf07bc0a683fd295a173458c87930656067c1e2816f0b9a161c2d091b10c9e41ac0e5920b1ae6450c0e6818f02fe0d5c1c88515048e1d842168501087a119c2348b83291e075c63193e507b511a647a8999223e00a414f83da88cf0fb4a218a72885b52e43468d7b00563e4c7948f5502c6050c3ea87d9104a1ff418886070475057e0af882c83df07bc1f8877307fa1e4c7d741ef83de13ec1fe842d0f2613fc23380a10d1a3a1c4e0807b13d1119e51e8a390cf62132216c4fb0d5e08dc23484ff134e0f7c23387b3075647dc0a981570e1e172428783df0302177427887e10cf61e94959874f11f623f44eb842d1196234c4468451230a1eb497f872f0e5603b407592c10eae1ab43b847e189f62aba3d9c4fb182e27244ec446787560f7c0c084fb1832309c4ee807d0b921c3c8b187df0fc21ecc86e81af21762354290874f08ce4cac2788c20934f25b4234c4fb0d5e08dc23489cb09fe269c5dd870f030217745e1899d1bbe268a5e1c18107561e9463c8a9e97772b3c4d493c71549269e4e58181075613ec39d91b50d8e13c45dd870f178619ec3d2874f134e232422890dd035e566426f859b24f92f0e0c089a3275e298a5ddcacf135255445704acb8c7e08ea4e5c18109f62bac3878ad3075635ec536874f0102455a234c4ff140a11a427884fb13f627d44c6958b13fd11a627d82370e7628044fd898d236a1724387867b05e21b1c95986f1116e22ec86e81af111a4bb43a284690a924ca427889fe939355442788c1c938f0c4c8da91a3071d1abe27d84ab09fe271c1ef86af03020eac99d8aaf292a267a357c181075613c427f857f0b9e13ec255814d06564cec4e489cb05e252543578a9e939715f40c083ab0bba26744d189a70e6249ec33d84510fde4e442cb909a939313ec27f84ab029a4cec1fe83130d1a35eca2183031bb63e124e3c4f109fe13ec4b689ff140a))))) (q (q (q (ReplayFast.packedGroup 6 0x25a295ad06108d6419a959c3a914b14a2e0c09216a4eb1c3c92a526d87320fb4202526b8a2e4f5a92ac3a9166148f69e9835c9c1f096c8f04c53845e383a42fc1a318a520ce0c0885e83b320cc0ec51e38742478a90bc3a50e5a15d42e29216a46306bc86e859d0b324d72913c07d256948160749356a407028434684889d3751cc8d78151288d1ec62ba867b0be2225c3d89230820b041474d51fd81d245fa8e6c3ad296d460638692c0a2ff4d542a384e4a2f303a49ae51578b6e13b28a9c713213245cc4b74ba58cf62e926aec25b1ab9453617e947aa2931a041d1874ca21b199434345218aea17043898520a1b317b4852d1732ad142862a9936082bb447c0ae50978cfa49aa7ccc18b02ca07327b7c6d115813a961cf927b212d395e8bf86d109321144439933d0b2a152a727d1b10a6616048754e498b8205643898e44968b192c8834a25968a284c1d18a24968b0e941d68b449c0f013c0bd4ddb9bb63e8a700c0d92681377e55284271541376e2018f8c908321044044dbf8a5a4b3c8d84d918e5a359c3a6858d270d359e39692749a9f0fa41f88aba941b0e841d483ab1419351e7438f5b04d23dba216c165085902fe05f813e9a770fb41f88aaa99e71c4c52d465d8aea1972674c2fd05320b72661c18907da07ca65ac39907422a1a63cc2fd27f128d60a38149146919764218849231e42a432e4c71845e08ac1c743078e6250941834c39827e039c2704c2785a64cba593c3f1164d3086176867d11cd3076a6b86f098331c1c62d4c1782a250725fec23d05792fde13781a490670e842ba83ed2b260cdc4194be18cfa0bb43784b73811a066c6a74b6b953205645764a339f5e10047c64a318dbe2b8250bc22f045a0f4a4f4c46d139343348ee487f82a2072a290d56923fa4812229c9c90f19076e0ed84fd09fe1e6c03089e90d1a30b4a8d8b6a83b7018455f845300c21484518870f0ade14040ed955f17fa1cc4ab08cc283b728c40ed8061185a1ad4616870f0d1a2dac33e8fbb24963eda290c45317c2161c2e58061032228cc232857914621c3caaf842716e63a942908681072221fc0e990cb00ee285a519c45317c20184518856f0e1e161c0c885cb157a025c8ff81cd0722054490290bb119628cc3a34a358e7646d41c782d707b928ce563867d14c128c60ed80611585285e2bc934d0a8a11ca4eec6450d0d076e0308abf08a6140403081db0af22af24e4c6c72a81076e03081db08a627e428084f90b962b1c55e8ac10d6a19ec24c845110ba109458585a102da05bca5d92cd1f6d114e4ee8061157e076c4e4845300c217142ba8ac3142e025c2c485ed05ee225444b8151217622340e681cb072233a2229c79b00c228c451a845314652f860ed806113f12f7e1718bdb80da098a5e7c731073a49ca5e1c64b0c9246a25ddc7111a7527260ed806113ba27e455f85c50f362b1c35a8fc313922a2c96687111f9127269058a6119162a720d5c1ab247a48fa43cc8790fea07b247dc077247d1ace17e813e88571d4c3968d9083b723ec27f88fb00c22b1c0ed8ac30e1e2afc28089c883b7018447d86b3155a2b1c0ed850109f21d8455f81810bba1ad455e8ac10cf6126422892df0d8e4cbc54e839f1706165c2ca842a8d67018456388fb0a021acc561870f157e2726aaf8abc8d6723ec27c85010eb207740308ac713922afc215c5cd0afe15f40c085dd0b961ad44968929157a2b0433d888509321144a16886925fe221c35986cf0d9612cc07580ed0a22144c21592c091f723ec4ee4b838afa0e7c3989390947351cc1ac91ae93bb018456248fb80c2179c0cf88fb0b8a067c4ee84fd157927661cf8b5491f701844fc88fb00c21e6c7d189c9875a298247dc9c9072217142ba8061157e27e48498895112e223447d8ac30e1e4adca8f8749153a2ab4396921f159123ee2ba839100c227e40c085c52126225c8e381ad00ee23d40a8858111f62ab44ec8a9d24f655b453b49d9955a0e442e28a610f362b1c8af94b70e5a2b2247dc5810b8a01844fc9093112a219c44990dd030207744ec922d03da2b2453b80e70c0e0bf427b85a7027e2b0429680c511f5285e5618c71157927a634689cb1f79272603089c893bb29843f189f893930e444e48abc93b307744fc8a9d13af0fcc4b249c99392272e3408a60939315d42e285ed112e49e4446874d0a8a11d4530808113f1270672788d2934f1c442e289a6936322343a2496f874625ba4d3c7310726531a037c06f229925b638c931a92cb17148e648fd8762103a47dc425096923d62e28e06909b018c01448278ade4fa23f0c70f2abd1eb61d4839914b91eae2e593328f0f15e4661474f8af24daa345c56f0d151abe387928a8d171c3caa3465da82e4be2216c1e51acd106e32386670d15091e265937483df0fb40c4920282bb4c54014414d8b76181a030c3fd03de01843b983f10f2a3eba030c1ef02ba2bc420d815d048e067c0f7814d065610b40b78ae900c22a9a216c41b02ba091c0cf81ef029a0cac553806115d205340f7824702ba11a42c183fd085a2a0220dc15d03de2bc4123814d241a057420d446987be2ada0aec247029a0cac0ae81d908d22aaa0afc82b0286057a234c14d065607642ba85f1112a42ec2e2846902a205bca028aa483b30f7c2ba85f1113e212c44b888d1126) (ReplayFast.packedGroup 6 0x5431584fd0b121c840f492770b2235540e6818b064213743578807288e09042e9946316d219d42908661283e1d1c46490dd10ee294c5828b0317d6302a582cbc103ea2f22581cb03160a09bc19a900a960b3b1c3728ec296070cd481748779e6a39bc1378f388d5f1abc244826305aa4d4c16046af890a148402a93e3058113763578b0483d353cc0da92610a020094529862b012e0834180850129e60edc012941f027e10543c881510e42039c1da84fd0b121abc07d81e91606013c43b93150ac611fc16c878d0ea213745f5867d1d7e412413790149607122457fc521058d21de027944683d3098ca9385d2828f051c0f446af96b22d34a288b6489bb300443b8b14804b083404b84fd0c56005457c8025031e062c6bb86af09ee064426e4af594d2425c55246af8b82170c56c44dd8aea17b444b888d0aea13745548aeb0d5e29b226ec897111a224c0d7830109ba29745518aa1154a19f424c870f25d630e226ec897111a1cc484b8a6923ca209a012c20d012e0c042c481cd004a035c02782c7012e162410681cd004a01448ff83b5001e174c027830109fa18ac0a884dc8ba701cc1318667092913761c883b7076a13742448521a6a6449226eca5d14b629a4a048a64817b02f498a4025804a184c106809709fa162431584f7039a05448ff83b5076e05ec010851b028e4984254839109fa2bfc2e9877315ea13745438a5d0a422a9257aca51149a171c57a44dd89ba2b64a2a8a8e89bb0fe40c4872d0aea1dcc2e194a7178a224c33e918f1952299c68184dd0ef9174e57f85e70ba62e042f185bd0ec20bdc9f78a9295ff0e4454b8aa915ba50245754af595ea2f1433e8c0895eb49a45818aff1cbe2bd2604cb3b28aa2c4a5e2d48f178a523ca2a8c08970329bc57685211531009610691ff076a0edc1c880970b120734315830109fa506c124802508b2125433a86671ae619942f18d9d185217042e18b809ae7146c0bd4c29a4d2523a012c20d23fe0edc04b8589039a18ac0bd83b50036098c124802494530f845494025841a025c18091ff076a0edc1c8868709124ffc52e40158c56083404b84fd0b1218643108015004a441c51483b716d205ec0e64b69812e1a1ca314a29812e1a1c514462b841a025c5b48c29039605bc3154c29841a2da41db862b923218ac1148619045e1c7c9fe4b6995f2025c1068d73185235dc0c791ff076a0e442c8816f0a0213f486c8a9507c22adc10680971ae630a46bb818f01ae1404180940d05325474171841516d21e043c850d98aea51ec2e193ff14ba2a1c554871121b1523e2ba94b4a8f72a3c55093878e221cc4ac653738b964e1a614c20d012e35cc180813f18520edc9b9940ca8bb4d4c8928494a88f201c124864709294ffe2ba87310b8a56342f68711112e2a5c52d888d212d4dce04b8589087a53840b6853126e6518a614c097041a0c0409f8d73039605b4a064beb97d651446144d0394de0fe45338a6d1a0629929c3c4990d6a4ffc2f74f539ea64e1aa22c1e30fce42cc2b3945c978b1cb43988bc4a85b15d433d85eb22e61d12a12c1d3039e018c02194eaa82f0114a02c64704914fee16784169a7f160c0b68d3e83eb07740c483f303e94fe61ad9504a7d3071404c50af83c61d842f195588a7314e42a38474a0a7078c3b090ae8a5f160c29749d58b0227527f7c3f51acd3f9e1088a1c865b0cb47f3833b20a50cb619683331fdd4f96a9093d7a3222eca9e9d20d0429138e0d7918f09c54f4638794f69833054460c53cf8762104a9e3c78f29594ece01a80c8a75f0d5c87e53919fb63fac1388fcea70f3d2c7a782871ea93d4e7a9827d04f23e727a9cf8505023dfa78fcf591e3e147c7a95383a2c24e621bac73306e94df60d790dd22f14dd62e185ee89bf22dc46081af215217bc2f8858b0a6a137a9b5c5d90b864de298cc14702e514ee1fe81da89b714ec26d885889c71394271854526314d361da91fea58f47f4449934d258d4da60c6820503f94d86009800f064a18741314f2d9e7a0d0c796519da6b64674a90523da47a0d829a5c20303220ed485f809511d14cf699e85938b264d2a084c109259130d68dc89689847308c1fb83e91869308e60783f11845305660a86d1182547f60d790dd23f94d7617593d0a6ab21d429a84e4a58f17bc2f8858b26a945fe07490dd035e45fc3c54b2787e207c6963889303e12c865938b2099bf1cdc9b445918b12337a02ec59100b94d2e2bc9382900708ac401527b873e49ea06ec51501b94d0e2be93aea3b715e48ed52ed8ada4bb2990c57d264145961cf9164a65715e49be53038ada4c0a992d34b0f151aa625186a8a5eb113c2a2934309d927ae0ee918f21ba1d6c4f541f181d24cac2f8858f0b1614d40f8932525e94d5629c8878a69b163c2f7487981d221e4271533b81d217bc449878d21ba06bc8bfc6c722fd4cce8f68b7aa65717bc96388928dbb1b74276454387e2210c42488df231e42a4a0b8542a62b0b0c9d582bca5f301fc33f8ec096f7224c2f749bd937a01f45bd52e38c921c9296fc29905fa0b0a96cc33f0ee14b3e28d851906494b2e1ca840497531df42a28ba8a59312847fc439b80f60e6a93ed0a90fe6424c2c7927c91eb15dc47a514b8102452a1cdc39b03594b1e0d790dd01d207ce0f981f10a8e4b22638c73b18e2)) (q (ReplayFast.packedGroup 6 0x56e6398839d291d56de82c906706d6405aadad09714b1402e368900aab67082486755b18cf6359a4bdc73107da06246e1894f12f548de17883ef175248da9c1c39f03061cc41f78db727052bf6398839905e2477457e926ca9171144368948b261d14e603e867b23ba234446990cb22aa14e28f9c267206930661d68eb48e9315f49268c190e911df639683ab23e61df2ad7c52b14b120ce0a88832829b06640a68c24aaef078cabb8c24a387470c1b855ad8e620dc2ad5c16f0a614a061da858306264a340b792810a5956a61da94f2ab4f225c446874f14b156961da9380ab47322c52c55a1aaa60c4c1d891a323c13a960c08ea49753463c0d786d11751524eab58a58a7b30f7c53a47f18fe229e29c1d3d90809414e82981faa6af042ca3247f1950613ec3f885010d8629dc53d899905e21ad4989c3031b951fc653c84fb14f62a0c3f88bb7150a1cb435a87530b9613d42808a7d13324a8e99684990da221ac80a88ef02264c4a3f8ca4109f629ec3f8850113311fc6951878f15062a1427a8a7d01d24cb43f888ef10ea4d5a951c4fb0d864a8c5414f3987623ce22cbd4930a96165c9d251d78af6475a99bc57b00fa4cda687d10527050f762b6842708a2343a0eac1d507b9174e37f85d2ab3f08344cc559da01a09f4802559b89d607faacccf4904fa3d9aacbc27b1e91564eac98a70873715dc0c1839a836b070c0da8568ab2b082c8c4559382b229faa8bc56906fe54c286fc65b0d06545c86f558f8b0646a289bc03d226d562e03281bb013156161b4882aab031194265934092b3050c4ac557d83820f0aabccfbd0e863e8aaa2c71113354b2e17592caa7b355149ec5575841e076a5a6c2092ab114e629c8b4caa8b060caa255738206233a9a7d0e30a6149ee0b78c5a8feb060c93d47f18fea23cc3f8887501d24d3a0f9c8710fda07caab0d19b0b764cbaaacc0fd1971554610f94510435552e96d8568aa870ed439d838caa6f114427252998ade1c3c39692989afb37346e4836b1af9549ea758ddcaa0b1b943748e42a9d71dac6f154e78432076aa5dc207219d52d607e80f528de440409f44e9a37e1d842b384e903f552961808207081d51062dd81faa64b510499249d582e22752a4cc01901bd5256175811ca8f716042985451831a4c22a04c16b03a14ffe1088587076e05bc69881caa3f70f4c1ec81e529e12c560c68201232e2c548fd53fd85324ef2763c18d040a3b1a9fcc6df0f114fbe4468826a19f03f4a3250718e4241c2237d0cf08dd4f8e26594a4a1f719441e9835121f53b0e0c68ec2a21b191c88653c98ca24fe21c2c22f04560e129dec1e30ec20f623bec72d0ef94ed632086bca743042c3c685b70b7613b42b281fea64310441689214a62f52b40df8c5aa6170af453b4f398626478479c83d2913719f444d52eb8e224c8293bc509235e142a932c0b501bd47fe34a80ab019e43b414a50cda19a49028f3ced5022239da8f2d0e7019d270e2f189c2a3a318e44a950efa1de4ba2231c48100d2118a8dec22b045a0b826d0c67d075a368223dc47b0d19464e07f94e683ef07840fb5131a616420a893c03f274210ba796cf2d068a54da7f2c3431fc9441e19b832ca1b3023c04a90bf8052447c8935085840246f2817c20b03f51d062bc9279238e48fc3a08b4ca02b1b443a992d3116e402e0d7918f245e15143bb4fe98aee477a79dc2cb081d3ce6164840e9e6b0e7c8ee4f338332080c5dc840f03fa50941678553071930861d48c209d8f4994a8344e989d21e32761c2050b0e4da4a1281f891b30b6c91245438aea4b845d945379086150c46c918f0a6e4c5a75fc5731cdf1bcc4608e5fa15217c26dfc18f011e42fa6cec183073e06a26b9d3c90f1935563d488189a6744046df4d318b9a4404a5c4d03847e1aec1608c5f81aa036c0144c3983323092614d4a726d6224a612c1f923a207fa51bc4192769279e8c98533236213542c09340937b145c28c85b10b66317a4c8c991137a020403d89e69323264451b40af8d2a02ba605c81111392f163468643255a0d3437f86870cca160439143478c7200ec5e28346981350443464c018aaa0df40384bf39a6634c42b44beb878e0f2c7bb4bc98d2a0a5a038c07304c601c42b44bc58ffe147caa14347868e22425e0c48d0d192e06008829b21e108e631a823896d3099c11c48099012206c12a800705292d960cc932f16b316ec0ff4b4d8af6479a58ac129160b077c0fb411b81d247f408d4b038422541a07cc18f040203e40fb4af9a0d6072a43bc7332779056e0a1815a8d5f09a413d90088c5718ac79983351fd118ae1a083331e75174e1a9908e89bb1b9c3749084817b2d1424a4025802202f200ac01528860092183c7610f2107a6007801b02f6164200ac02529e62be41da83b7002a18ac10680970b1207a418381cd03160c9430a861d16d2201c63c4307841a18ac00a94f3076e2be40f48025029205ec0278c7883d3035c89884dc804b53cc1db8307004a0834315801503d22be426e81510a022f941da8bc10e620e449fb43078a02009427e8adb041a07a4a79862b002a2be426e8151004a0ed418344dd812e16242c881cd031635da183c3910a02035c07a830717e650246124307954e294c1838ae883d3025c10683010a0204fc07394f315f20ed41db8391004a) (q (ReplayFast.packedGroup 6 0x2424439841f02fe565491285f7034215fc2d08b0b13160d4c1ac83d305aa47822fbc199231217943b0873b22ba17f46bf41a18c52185c38e89370c4a187c3708793129a252400b802702ea107c3688989127d05fe49b81a1121221cc4ad85f70aaa078c0bf8bb7205e25cc654496b929a24cc368896a995325244818017004e008c00f8d2f0afa005c0138023003e0e7c4a68d370da22dee3878c8692e7107c5858ca9131505fe4978973034221cc4ad817f16f52626844898920f53cee2d08359161525ce0d0890910e6256c2fb856703c6414a2fbc56702fe25cc5bd87610fce17dc9354b7b9206253400b80270046007c697872d07c60fbc601911711d9256e484895b0ec246fc984926b0bee57bc8594973841624ba4adc9090bca54bc2fd895a92d7114498888ef10ea13924add1bf121121ce48485e5031a241c43985bf0b0e4a0ca9745bf8b7e251a439c909120e16fc8b4942912b51a2e43988ed291516fe48481a10d1616fc5ba89268b7f06842df8926920b46a41ad852c8b7f52ec2df85e70a1516fe48381e3287224142df896b0b02262a2dfc903120a1c1c4838575083e005c0138023003e4f844b98581235216fc2f68897111a471c86b8d2e92e7241c4818017004e008c00f8d3711ee4f842e0892327462442482c907083e25cc2c0898b16f64f84482956d2352510cab685d30a5932a620f8027195214b41a983591e760f4a654d1eb240e0b2c8a1840e96f716040f18575083e005c0138023003e4f846548f4516f614b27a2c15106a60f5c3b0892325722532654c5810aea107c00b80270046007c8d48b7b8b7e17b444b888d213a34ba4c5c41f002e009c0b995350a6125ce4838903127e392484c891b112e4f84446909d12451a2e484868b120f0684493468b925e1a2c4a68f450d1615d42f28937120e16044b9818d163254bc2df85ed112e223439691e32bd925ce4b988932a4125ce8c78973234e1d4c996898a92e7463c2f3821f2312005c0138023003e300c69749078bce1a2c7a287950aea005c00f8b7b11ee17c4449918f1952087c04d91891d0e300c483807d12e532a62ba89370be2224c0d785e5031a160caee952f244a039c4998b4312692dee7a2868b0bca2dec0c6858304024624a974b7b926624dca74889308a215d42f3918f0e5a078c2ec91a7184a05fc4418ca90b2a0fbc5bd87769e8b3d14497893f2b8b171439685750bda32c444b83ff27dd3d16345894c97770ecc8f049898a3e3d12345c76124d616fc2ba841f0bda224c44b81af111a471caf8868b131224bc49190d71776551c48195c512351a2e3b0926b0b7e15d42f695f1112e223400b80270046007c49789230d1634daaf8c7610bce181a86bd09d21ae36724c4c76124d617440f185530aaa16048da81ff0d8e039c4c455ef85b24ef24c4c9372892139422889889e370c4c1d8923c9e0b3c6c2ff8f04abdb24546dd891aa6df0e5c91b4b7b8da22aa2271c4e316f5258e07689629d1b0a1c1408e8c9fcb15cc9b781af1fc95546aa894649897170c625498b9552262c8c68984abd71b443998776abcf19fc91f55df8ec2178c21185172ada16f2ae8c3b729e552560f1902ea8ef01eca4a54298ec255b493549db842652b20d0d5df126e005c31480270046185c00f81a10bce15d44a485c50bda224c44b918f111a3f144a6942928ee576c4ed8d370e3a1624387952d29be3eec106850aa8ef15d42e285ed1292225c4468017004e008c00f890328ee34dc387947b98ce2442a3bc9030aea17142f68949112e2234a3b8911083e319c3f1870728f624caa3bc9030aea25242e285ed112e0544488867d075a500aa14c017004e008c00f95e71a5d3f163ad931c9e8f550c43ed56105b607f20d0c9471292577c49b8017004e008c00f81a110fa240c2be8d370eb23d1c5db878f278e574448495e1042624d447b85cb2a993d1e20f8b0b0e0e2534396932d11da2234a438745126a13eca6f487dab8e24fa0d0d4291206147431486170e3a1c3c3ac8017004e50a40ba856f2bbe24dc312861f10fa3d1c3c786e1129a1b44a3b81a1245a57ac7e24f478c4a185caf089350d7a471243ec70f10fa3d1c3c7894cabc3240c00b801f09f654b449994df09fe578447b54298a3a18a430b95df0e3a1c3ca14870f042224dc312861f0dc225343688fc4a8530844a1455eb84162422af4c2f10809579e84b8910abcb16244e155e38e1e420c2ff8fba9707060c5c155e1813601f476055df87be24baaeec5d11631576e28b84210b06270a92bc2ef24ad57662f38218a4ff461493f4b59a2ba06645ac55d789be1bc2aeac2db03fd574e5f58f90a48b07749224fe59126529a196c32d1fca0cfc19655d183ba2422aa6c1812a99573e49a84ff11ed57361f5875b0da21deaae5c76b096557262c1852ca4d717940f1926aa58b15d40a892c4ab8f173458c55c58e0e56ae2c195aaab87081caac45ad8b6616b42b455c18ae648fa50cc3a3074a286299bc181266d56fe324862eab7b17342c287f4a603044c730520982de482295cc1830e664c02335c2230cbe19aa1bac6811acd0c8e1918248854f20c41ba41e1840e179407e90cf2872498417f92b90b6a07842aa856700e2186c33682a705c54ae610380fd219e50e417f82dd05ca078495c55bb85fe08b411580fd05b9) (ReplayFast.packedGroup 6 0x121c0154c23982a31644f28da31b6a08c46d88c23057a1812611c041025a329467a8c2308ca13448178dc4984727946d18279067618d411a87ff10aa00046bc822b0a32145c6488f1d1b7a370433693b8982b36d44f28da304f208c428a8a59220e0af4235844d1b612cb609e8d1e965317fc3cc49e593ca41ec68f49e5800235e46d683ff0b6a16cc1ec855b059e07fc66485570b620b442768dbd0ab235bc60a89e516522cb43688b2a93cb308c1fb8d1f01d204f44f24c15982a303a88bc04102620262123c46508d6091c6d8510780620cec13c82330ffe1edc0008d79192243dc6de82db199143de02c8115010d00ae0238515005542ae16d8dbc84af095c6da5089825a347a5b4c1bd1a3d180e15e8a58865f1dac6dc42578e863702015c74326e23702000c267049a0e4428a85590ab60e341978001100a1fe4015863f0c7236c46dc844d2a12324a015c001100a1fe42ac83910ab609341c6832f16d200ac018803b18b233d411ccca51a3d00062ac83910ab609341c6832f1b5a0db41338515211220943fb80012562095c6da860316d200fc0188db129da3162000c2670a2a000402d8b690472316431f8db529da36c2197c32b065e4b3c6d350899b5a0db42ac83910ab609341c682670b6a16cc28c851b06760f641948da70fb60f1c305830ea0f710346e2484d8082145c28d80b31099329628a851b037a05d2420ccf9034631722a7c54d0a9d1b5632f8ca510821b52829d0eb279246a22d7c5710b5d2bde1d4839915ed0cb6883832ca05f17fc2864f318c861c8a796cf2d067a0cec19f8f30a02713c410d500d84a243dc44e50078d2e069487b829488c705240ba445988b2118a802c1e327613f4e2e2857525c24c427e7d191262114de1f885369803159c6004541806e474226dc54109b53f3610380f49f8f00d40b04025816600926c8c5751b213f062bd92269d5717247554989807e26226cec57d1b39171e0f595d887bb171c1ee4fbf8b864e8a7dcc1912a8534c62bf8d3092b304dc9f444d38562134a19cc33912b13ece09293e29e8b0d044484f1d8c7644da783c4f90135260e02293ae85770aec4c1441d89e2026a02ec41d00b939368de8e4c9caf060c8094a358bb6395a2d2c145146906ae2bd81aa818316940604f058bb254fa755c56f24553a862bc91489c8315f49a449c78e76271a43bc18910ed289639e9186941b28345124d8787e2361a3bbc77723d254da6bfc2f103de10142c7937b109134be12e838c99bf0634a7080f499531d8c66f4c45815647924c4c63f273e0882121c04f06aa090a4b9c5870f3525ae7f582771f9d256e7e389379f861b8c7de4907920e24dc8558287050a3a8249bc9071d3a4014144900c920f241c49b826f04e23ac249bc9071d5609dc81a490784da09d41398eac9207241c481939104da09d47ef4907920e567413c8281200d241e7e78fcd050e3f4a481c26504d647ca43fceb504d23fc23f9c63929f91e767dc879d0dca1b9c7db479d9f0e1b8c7c2477f81de1f143dc4749833253fa3a0c615251d17de8df8567236916fe36f93a08a971b7c085932527421dfc6b943538dbe063408593a103fe0c1e2b192d483430edc00b86290c2e4a341898b190e3a0d7c6dd90f08137107c183894701361c1c3878b0b127d026e2df85f7126606841838947126a107c00b8629004e008c30b801f0136084c17f835316163ecc2138d3686a71c7438f85a102ff0d64207409b8b7e068449b85f7126611440bf8307128e0d4c48181810afa07ac2ec80170046007c08688f7013603a403e92ff0e8231142a545f7860e251c0d0893502fe07ac49b86250046185c00f89490d7a140435a810d11ee03a47824353926a189431486170422571c2fe871d12921af47e043078aea24dc2df81a1126a529c44981af0b9605fc18389030bfa17dc1a989330f3a53cc47b43538b7e068449a85cb060e240c2fe85f70aea529c44a90bb0bce241c00b80270046007c3a48d3706a6504c106809710fd1d2658c85a70b5242d448a45fd883e1c1c388870f123656ac49f4307926e16fc0d08907126a1d244998575294e225c8e3888d1292312c4a6947b083e005c0138023003e1c44387891b127e160486b95a11a5d0686483817f03d624dc21185170046007c0d089470bfa240ca908181112643743f9810d11ee085c1a980e9274a4bcc78485d103ae0c1c2de48738e1e1d1a3f9c1a1128e17f43f984fd12651fce48187498b8a1f8c48845fd8b7e06844a385c5002e009c011801f2bba34dc387835329e617de1c883b5298e1cc449143538b7e007c0118027002e34dc38786290c2e1c744a3890702fe07ac49b810d11ee03a49638f071e3a1b1c2068fbf1229068625585bf120e05fc49b85cf1292068410895cf09f638cc074896a834316fc4a4817f126e189430f89032bc215f40c0878f129a1b843a9931d034223bc478850110ea1fcc1a945bf925e16fc0bf89470bfa2534396914711da17dc1d489108bfb05fc48385bf128e245403085fd0bfe457a2fec9230e620e642fb87ef2136075caef45f7911a471c413893f2b8e1d2448145bf920e05fc00b80270046007c2f38575125e07642f88d2f1126463c8a3921f12990d4e4a4920511ed0686a9685d929be25244a689330da21cb4228868b1c82152a0bfc9070b7e)))) (q (q (ReplayFast.packedGroup 6 0x5e628a851f04862ad2018c0011aa208740188da3034a36a40bc823f048e08e41368d790cce12443444239843a145412394ed1b6206940008d510b6a16cc11c8cf514d2147c1258dc0847300046a8821d008a08e2123c0311b4636a46da8287034a00046a885b50b66091c125c3511b4e0f6c203424784ae36a210ecc9318b200c46d18117043a0ff40d280011aa2092c16184451b5226241ad8dc1048e00c46d182850002354411f87b6931331640188da31b520a142ad854d19ea20060e881a313dd1ede0188da317e2442c6de8d7922222fda222c0011aa206940188da319260874125823f0586045c1fe84451b6a2fc48858dbd1af21dd65fb826f222111160008d51034a16cc2da834907b6369c0188da30512101e1218a5e849700c46d180011aa22964144826f050a36d46bc8da90c8e199c1d88a1f21e108760188da3034a00046a8821d047a29dc2008dac843b145428d821d02ea092a181c26d06d62d52093c1272551092e10e80311b4600046a882290b6a16c428b851b19ea092c6d4840313f2068c5308c591a3e09b46bc80670052026409380c2849733d42da81a5000235442d9851506920d5c1ed8dc1058236c487484870a2a00046a88cf50b6a324c0d283491b4e16cc1ed83571b820b046d8936309561bdc0a180350062368c1958c59022e03443de882904950b0628f8ab5048b0f7c561421d9926069419580011aa2067c10e8cf5006a09141a483571b4e37040a1815b0dee1f54412824b84860c42122c0311b4606940008d511b52100c53b823f14c20a1c1368db5221635e210ecb69000235440d280311b460d546d4840318b20a1453041a58b6616d41ec851b0002354428a8e070a32146c1938da71b5a0f1c67a83351511022628a851b1c0d00c60008d510b6a16cc28c851b006202241a483d9064d022601880011aa2022415b8db9034a0d5c10e41a5800235440448da7034a16cc2da83db056e36e415a8c930b62168c4038db109ae12c45e38243878e36b20d2c0011aa20cd419b8cf527923702018c0011aa2022415b8db90062087209bc2d1137900c66d4803118b200046a88089056a324c016855b0a9a4f2467a81d1067a068c4f989ef06a209cc6d38d7902b60b3c3ec8cc90f7e04440d24089806231640008d510ab61534044824b19ea09141ab8da903a2068c4f840899b8202240008d51009e370412190f11b52191c12340898002354428a8cf521c636c428f8a7e806300046a880891b5204dc04480011aa201146d68da90b6a16cc2ac855b07b200c487e83511b4e0e241b483c7153500c600080311aa1091e3a18db4843b1dac6e041798002354409bc5d50e0a194412b40898002354402293af1b8202242ea864d065d02260008d51008a4ebc018cdc1056e0cba015c0450a2a146c1aa81c102f10006000824719e9000668f82c1005600c409b80011b52071420385b50ab607fc798821c805700046d48031038a0b04664803b011236d401582311b460af413e8041025a33343fb88a51942315c6bc42c1806200ac0008da90462018c68f81c50582445c15e42c1800236a42d98559080e0b4c3c687931b89091e0188043047102260448031000236a42488b970141069605393b28113022468f8231005600c409b82bc81134224018408788ca0282018c0871b4631640188089059e35e413481a48113021c6d180011b52305462c8cc900b20c0c01885b50ab611141608d1f199a1ffc3db808908ca143428581ff2025022601885b50ab602240cf8246888b021c5968da2858331641348d79010e368c18185b30ab235bc3cc8dc4848f07fc10e41a5999a1fdc45281a4810f3164174808708ca091c3468db4810f3164018827b199a1ffc3db82e9005608c487b8cc90eea324c1608117010e016c6bc8445226a36d23bacc5904f600c466687ff0f6e43dc66487f7114a0c0c09288011b6a26246d9944b1b6a3164018827b199a1fdc4528303000216cc28a8dbd17ee35e40369469171e4cbc5c88b950b8236b43ba948e9b67512c6de8bf70dca35e489a8db8900309ec0188ccd0ffe1edc87b8cc91002222c3fb88a50c6a36cc6de82db114635e2222cda319260b6c6de86e729f5091e0158231048e111416049898956132c4c48db09e6317fc6e244458a2a11942358db109921112181c3031b89333684682330c7a18d41958dc1173a36d20d2c2d3059e36f40d28d789847198466643038bfe347a015c02b18463cc452c902f18b20a0c6da868d0a020c0a817cc23005604ec18142478a2a091a798cc230f363712611c02b000236a460ac4071a3d2e7628c85151e612e5e0e28d1e805700ac6d149e586ce0942199c70f173900ae01586051b6900ae01594b31af100ae0008da90b6a16cc52c827b18b24a141bb8dad07b2369c2008333078e29dc1d88b96800300046bc89e51b46100c13c802b182a1fe440f8c2305e5333628c85170c824eda652c2bd1439308e68f8da3194a33246118dc4994b043c0898115192631640208ccc9847199c11585b30a32145c2ac8c230c8218bc34c878d192317fc3c84c239b46100c17a8db90dca42aa60ac9e51b4609e419d8233046a305431c8db8805727946d1827908060cec6da8635046a1fe440f802b224236e2015c02b1a3d305628a803f006e36c42268c928057305462c8db51846) (q (ReplayFast.packedGroup 6 0x43841b482d71a9a15046c94369845a308c1b486890cda353413e8d8e86d30cac40b836886df00dc015821d001200041958141225a1ef4870950906d30b5c6a6414185ae331201bc02b043a002400086a5045a0cac0a0826504661ffc3e0912d06d2308c01b8cdd0ed633921b4c02b043a0024000822d0d4a0504132832b04661ffc3e0912d018a0ba428c851519b218141638a690e1e42f46724141998244b43de87a302823594125c2711941050661180371ad21dac6b8402b80560d240048001045a1a94125832b0ab2156c16c82d7071e05046c48cf11b0233142008035078e1e7c89641418b6616d41eb81410c160da467e82b1078e0dbc5d1414199aa386c0a08271266a3282305c60b199e0f1c1b78a9a8c17100401a912d0f7e1f0441d882307ca44541e382711be900ae0158dff0012000417485150802182c16c8a7719a2103c089959f1439182e11686a50496381428c8517056208fc705862f0dd219b46c2827114d9092e28c85170cc2191c317402b8012000416b802b00120004352822d0a32145c125862f047e191c1b68a588497092c330836d14b2002414c800086d332ec684860b1a19092e004800105b2198432b802b072215642ad838d06da00240008a59047a0da452c822d0a2e146c125829b22350da628c851b0ab20e442ad838d065236046c48369078e2d4a1b6c26d050e363a125c255100a1eec1b681419a02325c66a402b8722002400086a5045a0ba4062851b02820d9416380370d1219b4481824b0056338a125c39106ba0cac1e283130f4e092c6a68d5f06db0db452e47a78ffa20ec20183e4805715642ad802a8c17044c3748c8c846334342588d0482830e4400480010d4a08b4174836505ae069401bc5190a2e4f0a015c2d70719002600482e9018a0a3c15e814115050026015860b0cda00dc004822f051e0ba4062832b0a32145c1a887b70461182e0628141006e0024117802b051e0ba419587dd06a208c41618c230c160a1c536460b9b1e09b45364231845e182c61182310f4e344a305c2310c151f760628037072200ac14782e906ca0af462781a5920629620a0c037001208bc0158141034a0d44689860b18461e9e3a18d088c17344c123c76b1a19069601b8391005602ac14782e9018a0cac6768365057a092c3fb88110f4e06946864141806e0cac123814104961ffc3e0860a8f4f1a64974460b85d2031414782bd006a02ac88e80cf09561ad43618e1e848f031401b8009045e00ac14782e90656146428b851506a2091c11f82c30d32308c317866d223a182c7238d8f04da29a428f8e2f09924d8a305c7431c4d091e0048351065608c628a911d14fe389c28f90e31c2d00de004803706561e9c1958349028100de004802b01560cac01b82470c1608c467f834d274e344c31e8952846300dc11780ab06561f741a6823118464e9c9d987bd21c2224411d863d1ca108c61a6803704620cac40b87ff0f821814055828f05d203147258d392766102c178930a902f1ecc11d863d1c8d1f7619587a7a23a37fa305c231051e0ba49ca424784620a3c17480c5057a2a0a10ec037006a33b20d2c60b17910026004832b223a37b2015c02b051e0ba416f4141a23a357a015c0090056100c20081411bda100471180350802100c055828f05d20cac28a8d07102a206487087c12766033c08b82eb095654246af834906a24d8c6328e111c0601140d24141801202ac1958cfd1a2233fc6838349069a20546768d1321c20502015c009065600ac10e83c511ad0876195911d1bda0cac88e80ab0a32146c19483771bfe388c683881910221f0440e93b3048e045c70d94e318d100ae10e802b0c170f24680421d851e16d42d983d88057002467e832b0a32146c1948377043a33fa004c5190a2a0c1491e83cb0b6a03142d9828f060a0f6c30582e90a32145c28a800919e208ac675802b0cda1e9c3ee83b7143a1edc15e47dd8a32145c53b930b0f6f08fc9db82c28f4f0f2c2da85b3051e0c141ed860b0f6d00ae1e585b50b660a3c18283db0c1600ac65d81130156002467882911022207468887b70f4d00ae1e585b50b660a3c18283db0c1602ac0048cf1052233ac408881d00da0b6c688802b0f6f1004680402b851e0ba406285150f4e043c08b8c490056071465247a785f21b9c3728d09226a3432305c32b0c16297a3cfc83d07c9182e055829111ae20641758954801316cc2da828f060a0f6c1e580ab06560a4440c87c10012235c9d982eb14bd002619583cb01560a4440a88290f4600241b78d0080130c3418780090c160962344c5190a2e4ee2222c7d702b5101e32f87da865f09c46b2425786721e9c40b8290849700dc13c8232848f0a1c6f9421d8806235a09bc667026d069628f8039000202ac0d288571e3a119410e93b30f7a1ee43eb881102c6341c0cf92931a81087608793ed0139069605587c30fba206c89681631a0e35046708127833e049a0bcc0390156479421940318ab2156c1c49284805701149f44001800235440d2802b00620d6c0bc4031800235440d2821d06a23704015800100623542121c369078e08e63cf882a843b08740d285190a2a48f210ec02b034a00046a8835702f33704018c2bb065d00ae0d280011aa216d42d98515043a00c4015834906ae33d46d383db1b8205e46d8848721d1) (ReplayFast.packedGroup 6 0xf847248ab48e0b0e940ac87131e791b4e3ae876103220ed48b6840f215a5274180801b0026073ca9281ca8d131e3c58146578c8a190c8d4463f833257541c7460b8c2216cc2d3947d2352006c0a2843b2731150610681912699145e2c0914e88670814a8343cf8ec255ea1b7c70f15250d8e34986d2856315fc8a74243832252740df83888477160c8a74233831a08140fc421d8a020852072c3ef22de4d9a065c3e314e100de6cf8d7504d231fa015c3b303a100261b780e5065600dc065821d047608cc3fc881f005616cc2ab85590ab615343c680091c46386c37382f507fa2ca45f940098012000401b80cb005615642d9878d079e090c15883670c22146428d832f06c6101c19442b194b209742da855b05aa2d6c0ff829918e9090e06582b1079e0024000869f045a146428b862f0c9248641214407853229621e7c36f065600dc065821d047608cc3fc881f0056155c2ac8673079e365c8ad8d8e879f0dbc19580370196087411d82330fee229401583cf080e1f6c32d8e42879f0d9c121c0090002031401b80cb05d2090c52c436f8056002400082b101ca1a7c2d98559276a1a343c684fb0f210cbe28c85150e390ac601b80cb05d203141638a5881cb00ac19580370196087411d8009000208cc3fc881f0ffe1f043fb88a51cb244b467382b105aa0bd41798d9f1c561b9c087811701ca392c63f8d491c2612440e280a085631004715423b819600ac6b6823b1aca1b9c01b8a6c848f121c977423b85d2032c11d802b1ada35a437280c5058e2a0a11dc0cb005600dc00480010b66146428a851b0c82296414c8a5f14da08ec537932f06521c741b1423b9ada16c42ab86d114ce13b40858a3f07ee357a065c0370012000452c82b1047e032c28a8a690a321c743878e50819700dc065802b2a0a29b211cc7311d55049e0938e3c84633434728851f1c6105061d583991435049e72887431c15032e11c8541006e00ac065823114da050471881270a2a156c2a68c7314d2147c72883571002382a0a0c4b10dca38d2093c51514d2109c2488a62819703142d182390b62150426b8a65006f00ac00480010a2a155c2ac80cb024e09bc0a0803706de0ac43398705189243bc1238c7a806f049c01b826504de538c6284141824e09bc13282e9018a16c428a85a3028200dc6288d6929da135c6b184b1058e29ea0a0c12704e209bc136802b0012000411685170a3608ec67f8e0d1c1631947028035008a1c142a08e030c6e0504456829b0f8200a4896806319a108ee093827104de0d5c1b494e318e6089e3b58c7a824f089c0658515024e43a42a08d8f090e0a2462a4127819608ec6c9822719e200d40158d97018a0cac2d885a31b1a135c31b84b1028222ac45688510fae1f042198d9b06a244b40688a7b1b02331408b823d02b631540938d1a8477089c11cc00909a60002113c0cb1a9a09f413d8d8f29c631520a0c6e50d2612c435b40cb8282032c015800900020cac11386110cce0cbc01a85b30ab208e416a878d047635b46b28cc11abe1b9c089912d0802440a11dc55b05aa16d40ff85190a3609f466c8e1b225a0d743de880321c2011c11d863f1c5d08e61b383cf1aca0a1c6ad83771aae08e46af43cf86ce09e413e8e0506ee37d470d8239878e100411c432f865e09f413d8c6e865f31441448d64844f05042da80c50056002400082e90b6615642ad82d50f1a07fc113826300ce0cbc1ae82438a32146c14c824329b50d765398a8507f22902197cd5f04f631a2113c55b0012000416a85b503fe00ac2ac85b30f1a03140a082e92432090c113835d062629d45428a4107ee357c13c8dfe844f0314174824307660ec41134243845a146428b829d2b7e0b1a113c9f1079e29da0a0c00900020504065822d0656089c197835106ae19445c0860b18c23194201824318d10cbe1b7822d0a32145c197862f1702182c63d829d048d182e28b851b008a20d2197c5a3018a16c428a8653047e135c53f8a7b2a56147c30542c18ed6391a113c36f045a146428b82850512089c160862f0c8e0da2113c03506a20d5c6f58e05044e050c16a854119a20cbc70142c1806a0b047088e4706920b542a08dfb19ca38dc1138143065f029c02c912d083245ea160c32f05aa1504160876b1c150b0608b807705d2031428a860b0a3e26a453f876b027e0a8472a840b0581182e3b58e308a83145424290e886df08b428c85170d3e193431741418196002400085150cce050414282891c0a0d5c72383690562438c53f851f1c5d0da6723832f8ed638f20a0c66701960024000814118de0a1c632835718f6091c158876b18e5091e28a90e314fe147c63641418c220024000822d0a2e146c12340cb80120004116832b0a2e146c06581410c22199c68482891892091e02280670e9643c20a0c32b00120004065802b045a146428b814118920a141448cff1a120d5c3238d130c5e1a7c1234141845a03142da85b30b62145c28d85590ab6168c022806700520b54151829b17021e340ff8d0121c6193411884d7174e2c341fb8bb0819708b428c85170a2a0874676827d04f6342462482d50cce53b465d8d05014e044c31f823b0ffe1f0406582310d3e493a015c00900020b64015403784ca0cba015c009000200dc1b781410056087400480010656029c089912d0f7a))) (q (ReplayFast.packedGroup 6 0x732373c92507be24aa35fc04b28090cce38883328d2716a41ed4659a0a2400413d8ec88c6b1cc4a47460b8b06070469946098df61cfa302c97105b916963338bda89170c6488943dd95422a7c55183dd1549101e13d904a82f7006c007817a86c7040c86143478216026a17ac04302e50bce2ad855907110a8e308930484ab182c98c92ae846b1a1c3d78738844308843498f810db61d841e28b031eca08ac11a8fa70d1a1a1c8928b2508ca191c32286431f523d443028fa51f5a26fc13d83471eee39f479382a3250a019c04985a5005108d636d86931f022c0c7b2828705123e6c73e806704c6554c1bb91a284431a4c7c086db07fa1dcc1e282351f4a101c7d382551eee0a6415283631f52134c7a882210fee1fe4452881f05e60bd43738faa86c71ba417a8821103a1e8c44482f31f5619641b142f385ae0b647b28ca11dfd095631983fd04aa1fdc40e884f23960bcc17a8f51021e1b9c3748faf1f563ea43c786d90dbe193435e850b0956134423287df1db1101e11a8fa50db60f142038f7704aa1fdc8e587db1ea108d636d89dd0d263e041fe83c51f4e101c7bb8255103a0bcc17a810f0dce1ba43028fab1f52194c26494ee844308847d2848b1f4e18d411a908d065600ec7939151225e3eb2245c2211f4a191434286bf1f52122c3f98e7c84ab2294408829128020a4c0038eff0c121a5c12a8fab05b63d92302cf510d263e0436d8761078a18147bb89bf1f4e09f431a8a59216a0af415f91eb13b2279c8e5912f046a3e947d6832b09aa4b324f3c7f710220a4c34884d10d79276652c864b0c921aec7d28fad25563c9c4f3851f21aa19ec9c249bf8d0e44943188fa9113a20548708c1f29c639f2302c6931f021b6c14c86051f4e1a1c89286430dab3ea43b58fac8d271b6c1748faf05fe0bec4ec878f08120b3416582c91f3617dc7d58eff1eca1a4c7a8826714b11a4e3ed84d31f4e3ea413a86e30d261b544df8b9103e22c1a4ecc6db1f020bec7d784091f361d845868f5121f61f6c4ec4b0d94b2099c140827f1eca3e9c73e82d1265e4a12581c26504e23d443ed8fa68db71b6c39cc7392369287e45e889a943739c41358e7290fb1cec0cc887d0719276e3ae86fb0f1927667cd8fa70e863eb24ebc82311d926ee4df86b5137526261e9943b07b125565c286b51729254e19d8efc9237246c1a1833f1e9d246e7d0833b1eb1245e24a850691af013ca4e88bf8c2a0922456d5d317d60f247b94891876e028241ec83d04fe0a147ef483da06a09ec7f5483b947e20ec52f43738672228c1b9483b94d6467452e40bb8b6a051c05c80bb027d20d699192430dd5208e8e38e5702a23672231c17708c60d7a40bc19926d9201658591c118b520061a890fc8ffb18dc3efc039085d1f763ee90db14251f7686d89d88fb7191c343460f8136183c37047b78e3646c23d3cb0b12ce10ec283472b8eba1d7c8d2946a8da7003c993460b80224c1a1e7d161071d090e3b0860b04862a2455b83cf0a2f269c54d43cf8da61d841218a89079e145c4fb8ab90e2216ec5dc8a470eba16cc2d3873b03220ed48b690ad293a006c010823b0e421cac55785890a82497c4cf8ab3021a297c07483a31e251cae388867b20ca0cf479f46d38ec2090c54483cf0a2e27dc3058ab7124e24943ae89a715360ed47dc916d0cce52748dc86470c863cb2121c3e1152e182c54a85750b8a145c4f98243079e296c3958a8d0bd6225c446909714e21b4c543472b8c162a542e283cf0a2e27cc2c4872b19162a1a395c75d0ec206441da916d293a073a121c3cf0f4e08341f0899b0c162a5448d8919122e1edc3ae875f0ec2169c2ba95211126225444b889921ba223493c88bd26b62a1c39d8fb90486097411d8a5b152e18bc549867d05de18c43878c0d117e547c3a286f30de2476c01e872f0e561a4c51b47b78b760f3c3d38bb907c2290a3d3c5170f3f0f844f9460b879e1e3c2d38b030a2e27cc3b083e113ed0f3e1e7879f1515145e1e787a71516145c54a878f0f6e485439d8bb71486060448d89190ec22a240cf875d0b4e178c54b93cb234a1f6c2bf82b113b6182c4cd87072686296a3edca970e422a4c3878a5b0cfa319c84188cb0d1a547c27d8a8e8f6f1d843d38a89079e2a2c28b8a95176e290c0ee878f0afa067c1df8a87073e0fcc3db8a930e1e41c23dbc75d0b4e305c15847a78a2e1d843d387b7176e1f6a3dbc5170ec21edc3edc3e1156d1ede3b087b707c22ad452383a519011ede3b087b707c2291a3dbc5a70eba0ac40a883a50f4e15f492687df03021c443c789db0ec2484c394878b07c2267c8bf87b18dbe2aca3d3c3cf0f3f1d843a5c3e11559145e1e787610a2e2ab41f08a8a8a2f1d742d3874b0f6e1e9c5218a970f3e1ec447a8a8d02a2145a3d3c7a70f6e1d2c2e2875d0ec216ec2d3863f293a453c2c08a8d0fc6296a31fc19923361cec31f8389081648523d3c7b70ec22a243a585c50b4e2a1c0c1839f0f7e290c3d382072a42266c44b94190fea160454647bf83ba275a3d3c7b7150e0e7c3988183033e1d2c3ae85bb0b4e1e9c0fc87070aaa453c0a892128f6f1c443a585c50eba1d842d383e11c8a05448a78581155e4a5452f47a78b76169c0fc94570aaa51f23a5c74b15261c3ca908897111a296c6338a968f3f0eb452d474b8ec2) (q (ReplayFast.packedGroup 6 0x9349df8a6888cf2bac57684a9154a49c4476888d0aea119a254c4a915da4f9456144a9946212a450083b5127e24ec79944a994622bb45758577095226a484a8893112e463c93c875b1f8a2b84250810b09de4bd49118ace895312a42bb8aed0eb62bac5818ac307d62c1c3bd8e5f11e12c1e36884f315c12c0eae18a30895315dc5768aeb154a49c425488ec94632bb45918a5094430f545764a198402466c2dd879b22b9279ea2b810303f9255612d873b265e35bc63882d71a051cfe12186068dfb1cb48e643878bce2ad437e8aa5070e2b0c2ba8aeb0be2224c8c7921f15da451c9968a5129ea2b821c3c73f156a1bf455285e716ea29444f389a90aea17c444b8899111a22f41c38aed0b8a25521c3caeb0ee61cb43f987450f221c441c38a9293cf1bf4ad48aa493b3171430549c98e660fbc5d4943f0da2224c47793550be126fe100918892bf45ccaa349558ec21cecaa9933b0d8e1b7c5c3889b1875241619e8345277523a6276809a910b0bec4c348358c5e1aec5fa47f981b62ff239fc5e70e7e2ad43fc923b14022b0c2f3821914a21de40ed8aed1352554c402c6c7258e28c23fcca010c7f15dc3fc81e30be2225c446883515da18fc1898804906b1cb472093e115251fe650085770be2225c44687f915da5684402caeb15261c446338a688ff328042f38a5103021dcc90b8a930f220e1a3f9c67d14d11f7e63e854923991d9e35c829d05851cfe55286fd8b8a195e575860b991629a2304c4cb058d180e27b8ae089532234233d09714d109561da8f32836717c48ca95e8833b08142c395a511d2010c5d5417fa31a0e5c8b740f5875a2724410409f8a0215fc2e684ff013e1f7c3fc409f85fe027a05dc26b1d39027e10985010b9a1a34305846709f24f1c27f857f0a2a177c04f80bb001e004c880946f027e05fc07a80bf03661bf430483b122c203f40ce40bf858e02fc15e41b38d1a29645d7883d1d5a3ac413c8e9282ff17342bf80bb220251bc280868d09fe122407ac60314b20b1c05fcbc326fd02ee28084ff2972027c30585cd09f214542ef80bb017e4bdc32b40bf8426140427f94b902fe027a05dc21309f24f1c2e68613013e1c6c32486150a0213fca5c860b08ce06ca04fc5cd04264f1c78384f909fe15fc28085150bbe316c8d4880500a2184c30c809f04aa1cfc79c94c301ea02ec2de84a9017202fa39fcc5b04aa05a42bf821309f24f1c2e684ff0a02201430886130dc2186430a91a900a23c1c28a85df0e7e01c4a0682e484ab15fc2e684ff042614044028bc30c2a184c8d48c5b00a2182c23384f9278e06ce28a85df04aa1d9c8a686fc813f084c27c93c70b9a13fc28088050c22184c2bf86190c2a46a462d80510c163c1c2ef81b3013e2d5c864801900361cfc25488e928fa145479c94c329891f7e87589048dfb2e645cf8ba1290e2e6a32bc6fd04a9182e109857f295a17349e38f070a0213fc9ff87f319be195c3ef846709f21fe441a839108120ed4305888517ba2fb435a8b02910b195c2e687df12aa15fc2e687f912be521c9968bcd110a23b24afcb4b17ae1ad44f34955969e2c4c5e98aa90d021d4c2bc83f91acd20d610985010afe173427f93ff0ff2195c2338835169e0bfc7a948358426140427f93c70b9a13e423393ff0fbe195c2bf87f9106a176c4aa895f179a2f5c396875313631a2c368845126792556109850109fe4f1c2e684f908ce4ffc3ef86570afe1fe441a8b47290e2d2c35a9063073a2ef435a95a51fee04ec928483597c650c45ee8bd517da2d4435a857920c63fdc13c827f0ff5119e2338213278e2bcc27c846715ca14042338ad3106a084c280857f09fe173427c93c706561fe439686570a2a177c2bc84511d421a0446890cb247e11b403b842516164e2c17f8609881e12246008d0f06fe182241aca6d08cf13e427f850108ce1d4c388872d12aa26fc1d188350b96521c3b88b7911c215e433d89b0906b1cb44af8b7f0da220d24dfc50109fe2554233871109f226fc4af95410da22b5a4dfc7110ea617342bf85cb290e1dc4470888d110a55a45bc495588ce140427f84f90d6a1cb4388895f12aa0e8c5bf8b770af226c434549558d6a1c443a987471192463c98e8ad688cf13fc10993c708ce084c280857f0b9a52b427f93c706561f7c32b8955137e1c443f98f0709f214542ef87f913b234c4098910111d2286451083a314dd288681c903725ee4e2c3704a1982a201dc1c883b5299a0b1c87c8a21161e1ca490849d9842614042bf85cd09fe0cac3fc94ad278e1f7c32b8955137e279c89c8b7c937f102409d83012b4a28645d7906292ab1c44109850109fe173419586570fbe13e49e3857f0a2a177c3fc89bf160e255409d830113b23acc52c4b0784264f1c4df85010afe173427f832b0ff2195c3f987df1e0e13e4a568409077e337c3058b030d6a276415f83e10532306a581c9e716fa2e2c9348b5b161215e433d84510bb20624ab249e78cfa411c75d827b1fed276635a8bb092ab26fc4aa9038937f0e8c1c98b5a92ab0cac97b938b297a1b84038890312aa2d6c1c990368caf17342bf938d0cae2012452c7530e6606241fc918b11d623b48c288310ee24b64a2648218af60204af347f9a936414c87e8e4e8fe71864a9e88048fbf15fc9668bc310091ce62c38205031a) (ReplayFast.packedGroup 6 0x2bac0d5842914a22dd455a819d154a08dc3f98ae8846f08dc56c86b50b9606ac2148a5116ea24ec49f8bb715da16ac8ea871108ce2a4a0cecaeb046e2b6435a85cb035610a45288b75156a080c49d893f033a4d2c5748acf174a0f8417488fd152510a611b8ad915d61ad42e581ab0eee10a41c883b5076e2a9454987210e621c4445289c515da2ba41088e330f1e47ac20a9519210d10a62148aa50c162bb41fc873722ea29fa39bc1ab042232c4574460b88522a94575823715b2172c42d860b15d110a63bb8737135206ac4028a7f22ea10a45054805a41e554c4028ae88eef06ac55a8777076e28a23bbcab503ba2bac39b89a90eee2a948ce8ae91442216e0d5821128f11dde11b8ad90d6a06ac53f877715da2c8c574821122e91dde0d581910e760e3411b8ad926421e3c5348ae90cfa0bbc5c993748e6f53cc0d5468f8e6e0e2232bd4a1057d119e1db8ec2885308443c84417876a45b20d5c4670356105c11b820b219e26c453f4417956a119c0d58bb715da2bac11b8ad9082e26a432b84288b271cb435a87530b964a8a214c46703562edc5768aeb0416280411b8ad9159e1a3c6c5945f1971105e23381ab176e2bb411b8ad909f22d345708aa50b5614049a38ace8357105c0d58ab5085226a45758467046e2b642c98aed0caf29a427a82ef202a2b822c9c467046e195c53f442994a2105c4d48aeb03562ad4500846708521ddc4eb8aec88532644567441794a20bfc23384170a022b3a20bca01030208dc56c8aeb140215ec2338213129e2bb43968a35082d06ae0d58aeb05fe10a20d5c1ab15d610a652889a903ba1d6411b8ad90b962804aa68ae108ce10a427a8ace885310a450084670f1e164a214ca5103ba1d6411b8ad90b962804aa68ae1119a52345768387154906ae2338a510a022bac5678467042606ac20bc4f915c106ae233823715b206ac20b878f1b162bb20d5c451046e2b6424c8a010af61ad40ee87590b96060449e8939072229a404088210cfe216c0d5885d035e33bc782803d08524bc428885130d961b3c4b149d9801e52624d8c20b237e15942aa94572b2a52540f1942b053245d417d83d313120d2428382bd057e3ecca51945c929f1e3c20a47778f1e524232bc29907a60bec50b87610f1e483c3f390b30db6195ca488a0b216a0efc2a985630db20d2430782bd057e192c93286410082125232bc78f221e42ca31fc07b14d1119e574823715b2170c32b8467140218fc57446578cae2a92301cfbf14b1176e12192be8953042c65c4467956a28a455a8a010bb62ba42548aa50e620e7c11b8ad90b96119c57544a98762280411b8ad9282a1e44575873b294e225c4058a7f0c0606643bb838d095226a2301d415046e2b6453f83b10eb228042e58a5103ba45d410b8a69239a1f8c29e8acf1852180a3bbc301040e23f22edcae9282a2ad45148aeb046e2b64a538897111a29fc57a82458762282a11bc94f0b9e08dc1228e3309f61ddc504858716ea2cec59e8b2f09e219ec2ed872d0ea626c45994777929e091427d82370b9e38cc27f89a909e22bac5768acf15c227643a9872d01d21dda504c94f048a13ec11b85cf1c6628045758aed159e19ec39689d9262223b44468e41180a2a4c79c8aa493b31b442788ae08b6f16dc2dc90b4848b253c10989a9042209145008aeb154a50dc5344245929e084c4d48211046e12ac122920f14022bb45818aeb13af1cb46d08a68846f2ad411b8aea932319ec513419d876a0e140ce4237846e29fa448c6d10eed164e5848aec870f1cec9e54237846e253c2e7858704221a2427d84f115da2b3c57085db0e5a19ec34584510b26335a11bc23713ae253c3c784fb070e0efc4ec84ff1122264474349d98d1a0efc1098891132250d476049d7846e12ac12283870762090c9528ae8870f08dc4a7878f070d253e255824515d108de11b8aec90470fcc9ad841390461fba11bcb070956091451d84fb08260e44347875b145a285411b8fee8d1f2a94567867b13a1104e255824513b22c1c51d9175161a082c4a78413081613ec44889910d1a3b0475c83f70d1d253e504894f1459104e4668b1b08260fd44eb4a3b9476301c4e8867d17192c361098207147630fc4668b38960f2c1c4ec83b122e92c1e5768b0704162804584c8cd14a12c1e4ec83b11109289e5008a51159e4cdc57049d993b20f84255824517ca2efc5f48a2724e21ccc476888d09f63cd45e849d993b20f845f48a272b86233458849d993520f844ec4b0395d2082c52849d9895609145f28be9144e2334588820b09f62f443968539072245d2209d45b16350e1e1fe8a0b143a104a122cad9048a0e1a0d9c57503650916575824513b22a92518d3c10be11fce49d893f031a080c5dc81fd0b8a1cc41f08a93076e50942c48acf0cf6523c1ce8a6888cf1fcca474245848a119c4d48a31041a0f8453f8a93060223f2518c467135217145008a690fc613f4567446795d6119c2e2893b127e17bc44c88bd14fe0bec5188a01076a3ee48b6825b04ba29a41f0867d05de226c54986f30d8e0c54355932f237208fc68182c70536036c69b4a31946229442e285ef112643740c0924515c213bc5678a69075a5062518c19924c2066423389a9146228041018f4694632bac0cc84670e76425444b880b07c22a4c1d8838d0953)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323202ec05d0965332636385fa9987529c4fe453787e214da4efc57d075a54ea2c7c3fd198516362d4921c8a6f210c29b90dd231e163c2c689de998b19f44e84b138b5215545894ae98a2a160c0b78ae91a1d330e2e3806090b3143c2e4885899832b140308a52997f07aca734b0f8e0e1c3c5874cbb840621f2587cb0f033932b6143826d1ecd32960b88ae98b022ba251dc5811475328636f810b2649325e39885d983121762649ca8f151a1f8454b4951940a254455c4c8d876606440b5809503a1320e7da84b11f85320690a82db16b124e6912893898eb31040048c5c97af00bc5eb4113822639925d3c26b1d4d2c8603e811e946b0774556459788a215e42ee81890e62165c97f41239642048a3e8cba7158d01a63e8811e80cb019403490c88c0b28d4302802895f315e491047b78b0e17340b787b715f131c67c587431f092ffe4cd83e1133d14a673b8f8505063d2a091c52902462ffa294cd870a5125862bc95b08bb317644b04c6f85de3e2a1b1d45706c52c5e98886c7170514a62948b1698d31b6c49e4c59a1da0a4262bc0fd0d6628d406b90c298a31cc4944470582ee2a5c502870515d5313e383870f18b62baa624c6d113fd30fe1f883ef148930ee178899898530bb417889968d6703f43594c2591761bca60fc3f921a111ae73b8f8308d63e1260dd26d22e2330a582c0611481222e1be888a8327064c582432180260c8220dc4910835305e2489292982b019c0dd83b5039254c2603c0b7055e4f9a286c4650a19300608a950a97fb01948794bc7808a43f2430c04510c21244285809d178e4b223c1c5a726611a860c681fe8cd31a8433487830dc1108e33387da884318a4211860b08412fde0558bcc97eb12c45e64bed940e01f456a41c7838e06dc2b44beb8c8e1eba5f4c5e52a952f9696d81fe87a30f44381832897c7011462b4bdf86ae3892068d0c507150336066800301a12f76086806b22112f6e387819c9793045c5e4406b80d60432404c067008204c440448e988ca141a210c42111d11126232844897af068c0ad48a38f46228a5e3c063178d2186248886097ab019c3414bd3890a43aa445c37f0ad12026ac5809d0902123ca8b4683808204c4641465b8cb61a0c445880897a3193415b85d4979b00e48f2842e979300e425887fd21ce03425e3c129013921863308860977f192c9a04bb5976a1ee25dec99713de01f453146638e02198a5dcc0a7022203225dac81111412ec612482be97472e8c5004ba980824aa25d3cf6f15912e965d28cbf15760fbc54d4ba5955a2b241fa8a9c97474a645034ba19a9e2ab41fb8ac8973f1c3c5614b9ba54a0ec41214b9989321fb25cbcbb515052e56ab88ada95f72bec1ce8b1690e31c3c60847ed8bba21643f6887122f12be62d0857f0b9a2be25c9c1732632501a5c8c26f1fad2e3610391888e7b1cf46974b8b9aee31e2302c29b0c0a0b8a11dc583047646c25abc6d128911d269fd87488f4b14e42a487a492df1fd44764891a19a25ba345c67b0af21cb4448868b08a22d5c93c811508e92e1e105841493cf06348cc8d3f13cd2e168a08776970750ac08594889703064c0ef8c2496ff1cc41cc874c96fb47f492d40e182ca0c5496140dd81c2174406e4b0f8ba214ba3afc75f0b4e576c2c1816f161d2de61cc81b296af19ec5ab4347a6d20d1c76146a78e620e643534b7782a24d121e7c2fd079d2da62e7879308652d6e1cc923693cf06344f34b578da21bc445b81af231e522a5aacdbb15512d460c889e688b3115c22c40c18b7203025a7c4090f352d2e2ad8c0091af0d3c46b47fd89621ff2197c649065d2d1e321832e967b0d448d64ac3833a2b0a59dc57d21ad2ce650b90d882bb285c0ae40c18b6203020f0d5c303c12cce2ef84fb09e2343a597cefb23ce04549804b2d8b9a15fc16382bf016e2f62594c02905360afa11dc6ff04750f3ea2182990632288417141d583c617342bf85df0a2a0c4c0cc8a1703aa1d8c4b641d583aa1cf41e74113822639aa015c19100552c8e38d896696370d3c62d44e983c613a2589c0fd146a52d2588c73b0b7d2c3e3db862e82bf00d40af472b8842108c474449b8e56126a512ca2503ab431c0ea862e961b0fb46bf493d853224f2584c2ed207d2c1e1e9943d07b12c0e99783850c152bd630591b482ff0fbc0bf4aed80f60e9c0d64ae9887a14c2534c515178643fa51dc43b0a6128d6115822d05b928b68c792d694530ecc7614a278bb24de2510c0fb281a35dc11e8c78942b16d40ff4187853208f415f4185830e06149604a09831a0e261c4838d062a096cab949d78b9e0b1426b84fb21d127160f190b49363042ca2847c98f9203ba4c8c3b3040221f24b1c67f08ed24fe35d8cac927b2f7c75e4939a1460c92440c73b1101229642d945701360d8a42dc5bf0216159c0fe478b8f361e2a402c7e70ace4c223f9cf5f1f0a09dc73b44c38986133c2de46bf857e1afc1614777857e54e41614737a822343a305c6df01364692275c2050b0e466cab093690a0216d427589c28bf71e6c90a45ab905e470a233c5d90e620e7c33d91dd08a223245c181af292d10a633e8c7d0a92369211bc57d00fa4b720d5c1990e76178c27d81ab233655840fe85b50b7613ac8ae85f90ad106ae0cc873b09f617fc2fd915d242a16ecacd85ac833b) (ReplayFast.packedGroup 6 0xa641c885b70692067415f85c911b90e6e2e9822107360a641e982fb16ea0e442e288770b6e0d240ce88dd057d21de1c883bf1c421b1c43b85771f9e17c21cdc1e328722dd45038a6f135e548444b888d238e31f41cd8549155639049f08a9897271cb472048778b8a27cc2ba8e5b0bdd174e110829905f6174c43b48dd8d561cb43a988dc90ef294c1e983051726280c578839110ee15f455383b11c422a543638bd897272bc41c883b510ee2a9a2e9c29907a60c1411083910ba629bc51f887714ba0ec41da8a5b251627ba2e9c22117260a641e982fb072217142e983b10b6e0d240ce82bf0d56321c3a9933911bb1c3c46e8826990f2aac95b8a068ba72e4c14c83d305f608841c883bf1c420c741bb831f0d8e0b742e98a57190e290a2e9c5c5142e174c64b8fcf2125325e4f98c878aea2f663888c868ba717144a68a0711ea174c0a88b6b177e1c7c11a4b9384420e441db83b517262f6452189a714892f662e2829907a60c1443b8a870aea4ce48944b939556269c54c43758af20dd22eac72d0ba9174e50385d3135d2d860218b928c1f008c30749cd84e239ca307c0190022008451d42218ec2271450b876105320bec36d90b507a6079411087890fce4fe420a86d91996183c1db9511075d10260ce85c107f735eca47422185320f4c3b090b503ca079c36d82fb0812067450b8391081608841db83b106360d341a58349127a182c15e82bf0dbe185c2268bf1127e09445df8ce9233e0fec5358f1f107f14a413e827b1cfd14b65538aef140619f44e643fb833a14b40ce8f1f0da609f4294425193b225c45b042218ec242d40f2829907a61b6c17d8409142e1c8466591b50dbe026c110825119520ddc61a8bbf05b909461108761216a079414c83d3199646d436f840907220efc00a819d04a22a9c5778a5315c6325c56842519af61b4a110c761216a079414c83d3199646d436f809b0d8e1024390840b03ce1b6c17d819d142e1dcc1e2839107fa35641b38ca906ee0b74110810d07f6003c02b883f262a037c3d1893f0d7e2f641288cf31ed92f665ec941f2aba2bba6acc721064a1d046ac887390e629aa6accbd9283e3e2c7dd828904e23a148cf8f6c9aaf2bbc4d5867d05de41225eccae50cfa1b4a572cae514aa4b1c4d64969954e2bbc5019437135521ce52d89a714b91b4e0ce9099112e2234439452d93de4adc52e44098ec2271450b87610a5a0ec41da915f2aa6102414c86df216a0f4c04d81e703ca0ddc18f82dd12d22efc08686d328e92efe07d940d171735dc1208c788ba701ec2f4454f8e224f1444b452d8ec2153c1db829905f613542e991eb002a14b4ac782bd177e0afa2dbc2fb0b6d153e5c582170a9e0efa5c5cd5b077d2c762e28c8a917f172c3b847778b962c722eac9c11c81174e14c90b507a607948a1453397b202fa296c583100e563c298920702da22fc84744d58b06547414c91eb07a614cc2e986ff29e238943bb852d03ca0af426a8a688a6747ac2c1958f2362201c028933f057a358c15f440da4ca29a211ac29923d608d21b0c6d31726013c5c542358a66201c6ac41a5876e05bc6298583034a094c38c871b15ea182c6b0840d2165069636d8ae9076e05bc6298583046a094c38c871b15ea159c0e885d5233e0692129c3651aae0d8211ac68d046a184412945b78532510cab6834d06960d248d88533057e0af42c08bbe8a9f16dc14c94432ada0bec1a6834b069214cc66691b1057a0afc02687610a9e358e26a92649abf3a143b58e809477285c85f4253846a094c51d4d5d942e1d84210848b02b917a62bb81810bd1356ea21956d069a0d2c1a48d598a6646c463c914d0c9616047004bad8e322eb2210c09b020210826abc34f269d34ce1218d33265d35468ab932e9a673ee439d85e3032215046994ae9a41608341db8fb903221a3c0b78c530b06178c28a91610ebe4cbc015873b21f2576c69886df0e3628ec574809c9a9b1c1c0a88d109a834aeca6b95209a671b7c6874b5f8d022d7a698c73d186934be16382c3047e456267ac56b23b61a0467a4c1d983a17b20d0ca17085a0edc8d081910d1e3c6c0d0816b1c1e4f52210c617084132361068f3896531a343439125191a08fc5944d1f8fb6434a68dc67d073a419a688c36506c208fc11e8315062e5034683c60b1431340ea6b86ea8d631c543584c2da77a1e6ca22496380fe258a515c18d07660c4c347923c81f3078c0c68201232e26fca708a2b01f200a421683ba94133234070818d1412040cab98563011e35724e5d563139630b267ac07f271d195e32b82c699e317ac33f8c1c99db1a342c4910c99cf4f24403804f29611d260fe94570f224f3c3a44ce38aa61cd48a74989853e2622670c67b291d1b3603d8e848d934c449d686cd0d921c3438486c499a30364668468f862e1a3a66fd1c707350dce41487a306e52c4e1039261162650e266ac2d705aa2d92628c71b19a92bee440887d081a320257bcaf715f52ee61d29588848f41ac1234ba9873e31425a5c02d177104860908ba88ac315845a54bbf89aa2efa504c3b314110e266ac838894331cac72644eb89d62862274c5e509d10ac62e682b08f4f1e9c93b41038216026c0814cdd847a0d9402482bc8ecb1d949d44cd7818a4dca66ac17106c9334649f82c6999b1e4420a4c8d8b12)) (q (ReplayFast.packedGroup 6 0x2a7c86e81ed09ee039c551840b0936184430a823f078e009466882631542006c51383291bf9102e1538301081613f409f8aa919ae2a824c9c5c507221efc39894b714a917564fa8731296e281226ac2a709aa0efcae184d5120217544c98a9515e2280c5298b9313d623224c9c5c507c22a644638a428bab008411084d5077e090c99786c712020a9c2ea85c507c227cc54b867d0fc635044c4ca8d09fa2a3a4a6c3e11532290ca878a8c89ab0ed448084d5120200841108657054e005439883910b8a0f845468681291d24060108ab714be240401083b1153617146458ab89203008455b80211512297c1c88711157221de4e08b30854f0a9c0108a5f10ee253452e4877854e24040108a5f132627bc1c88877176e29bc1fa927113a226244768d7b2b7a067243bc9ef0afa21dc51f4993876e17524a6c3b10ba9240601082a712020e444a683b1132e242c5358a6d14ba15f4a9085c503061cc495b8893112a531ca47929d291a0674433870d0e1219d46bd867700ee28e42c08e3900bb299421286b500b9253601082a70cad240632b83b713dd195e52f85d587c2296a294d02320a90dd64f689fb07ee0dd220ac5750cfa49cc2f842a785f610541d883b70baa00841538b870a520ec41db83910cae24044a6857d16d621de1f981dd27125074383870f02a2316c0ce4657a07e0f1c818834d0696414462d8bda8a5327dc4cf8a9b1572291c3988da0854f10541d883b70baa00841c8840b0f1e195c43b83b1076e0e4499c8529120225341fa9271030627444768271054d25364ce82ef155124064c682ef140914a61d883b70722253429483f524e24a64476819d111a20c42e68f3b0e9e107c480857d27e627445d49097189e0d547ee4901920227ec4ea83628a5327d4554857d0cfa34543a68aa30a5223224a6c3b11f02252e1fb83f5148921de4a589af155625345798a0713261cc433e857d1b42301452b88d106c6203411e93bf049a480c27d8c868caf27dc4cf8abb15362ae443b857d05de19f484b8d1511922acc294d18f162d105601085d50a522e1c20a83b50bb621dc51e865715fd2dae4ca82ef14a92bfe81f83e107ee290a43bc9f7133e2aec55c8a470e5a368220ac3bf04221052294c39100421754205878f0a520ed443b865710ee28f41f089f3152e23342be867d1486345465c810b152128f61f08a9890ef27dc4cf8abb15721cb42be82ef0cfa368468a8a4709522aca294c5d50f1e102c010839110ee14a432bc3e10cad264e4d782ef15e5195e4cd82ef152d14a62ea83bf0b0e1e3c01083910a520f8454b8a990cfa0fd481e8aff0d1a1d040ce84fb0562173432b816719cd21de55d8a9b15122ae433e87530e221d1c464918f2622476498e86598d8e291c5c18ab28bab175401086590762088232cc5d5004208841db89688bab008432c8877076a0ec401085d50b8a1e7c1f08a990dfa2a5a2eac9f7157617545444877876a0ec4121932f17fe1b1c2a786af8b8a15d41f08a9705de16da32cc0210cb20edc2e286af0d9a27d4554883fa12a47243ef46cd8b8a5484645889719be2812357c5c5133a322c4d646598722196429485c507c22a5c39894b68cb32a6c9c38a888b6f19f460e454f93ee2ae4544854f2a4114a654d84d587c22a1a128c3e11335088655b83e11529061e294883f1ce20a247aa417b86aa393a035cf2104e23ca2012cc7d17b21abc5c840218442285c14c82fb07a605ec128806b00420a641e9887714dd0086010825105320f4c17d822107220efcaca802480d70a641e982fb142e0884035817b8426253c783817b06320d2451083cf057e33a434c866d09f21b820bdc22105f60a6478383d3142e05ec710831d06ee0b7407d8bbf1aee4b7c27f94ee82f7088414c8213013e0f4c17d85df077e4b3c2c384ff182a049496f931522fa5182010cb75004101ae12882fb0532285c110806b2b2a2dd40f1820b292a0efc3b2944f2856040c0c387f926a61b8449e406b84a20a641e982fb04420e4401084d500d6102c010825105320f4c17d8221077e0d2415e82bf02f604842db82fb05320f4c1a4819d069a1962035c02104a20a641e982fb04420e4403584d587620096710837b06ee1b1c16e802509aa1b340ce84e716d647da366c19d140e139e2b78b7a89ab177c28a857f09ce2f72035c22105f60084128829907a60efc1a482bd057e01ac0bd81210b6e067414c83d3069a21dc38786cd135d05ee17182dd0cda1a644b886e109e22762035c3bf0b6e067414c83d3069a0bec43b870f132631bc51e402185320f4c17d82210bbe0edc10883b50b0e008496784d5182a01ac27884e7127a3af4308935326c22ec2035c10d00d654540bd81cc982b0ed41db82e305ba19b460a897100e205ec9bb4251853247ac17d8a1704422edc3b0878f0db64fe490786890fce1e2430783bf01361cd436c860b106a09441d74c878ba62bcc99c950098fb2f6474b82651d4d2f6675786af1fc51c0699c88268c13132430446598e1e196232bc7010a42004432b459781d2165a57fd2991531262694c8a6e91bb47c43f347018d1a13ec8458afe8043079c01045d395be1ad45794021804226221cdc70128410c9600d832484430e6c2e98b7504422bc414c83d305f60a6450183910afa21dc54a83bf0e223a54710487785f6) (q (ReplayFast.packedGroup 6 0x2cb420680be84a30d940a4835e848b09142b2845f119d091625384ed0b722f9202ec2e5048a082c1288a3f042227bc02e837514de233417d8a5f1b760a64a218a5b063e0c745dc8b8529060672122c25105ca0c5410189ef14d6548444b888d00ba0c5c53787911726091452d431784a20174010832114be0f8418b8a5a862b0a9c17d805d05ca085c7dc802122da09440c88a3f14d6548444a8911121a0c8c52f865715d21a3c18a819d1a621cf412d82f72a3e08fc0a88a65136a0fea191c3dd00bb0b94191840b04a229745368a6b132e548444b91c7111a225443388930b8a15dc0c1890b033e4adc1cf87310df2367484e949f180a06745de81510e0e1c3438486771d36160402e853088170944172840b042227ba205c25105ca27bc4cb8a5d14d6080c2e28a3f107654849998189112629bc86e82fb05321b6c3b083d9127a075c36f93a514cd1026640888086eb00841ba431785f6008418b4321864222021fdcc5f1a5d09461728251064700842ff8a0a84cf099c74b42a780422212128c2fb04a200844c3425180420dd415382e50042094410b8afb11020c84191831707f6088218bc88119aa2c4404d916b03320e1439d8317071234c411e87f919ba314492582be86472c4404d888104ba45ac0cc83850e7626ac4c689ad06461714a9083ad0cfa0c5c1c494b7112e500c698823d0a920544628929d1a3e20f21fdc2430a9e49bc357432191b2554a128c2e5054e080c1ee84091f72097412d802105f6105c1288ae9062e0c540ce8191070a1cec2f1832114a6242452a8b6b2a4234c4594867d112e08fc6ec883d25da3ab45258481038d0c860c8838506420bbc4a48ab915de34c4a9082f7047e22540a8951f136a2b7462f82c686431c3c0c883850616251c5778d31165219f411f8d570c92411c1638c5f17290c2e185932f0d8e1b7c1fd83208617548444b888d05ee49e467a8895230a303401e81510e1e17242b781910ee616cc3a8877106162b4caf2845921810c2e31b9521112e223444981af21ba19f418586ad0d6a1d1421785490a8a1cbc427932911121b5a128c243265e1b1c36f82db06420bbc1fd8a5304a22ada204cfb904b6064420b8021070a267c4ca88f713560c8c3ac81dd0bba1714a908ae9062e0c5444a819d230a12b43878c0d0ee2269421286ab12aa317c3c143dd9f72096c17d841700420e1439d87612aa60c7c18e82990dbe2bd404d8a3b04820af462f8508876f3fec833827f1d810c8e4d58575076d0a9e0108375054e25a41ee95210b8a1b3444b8aa9064627d2153c2e50406102401083dd054e2a9c5298aef156e0e7417783f305f640ca153c3dd054e548444990dd08162aa49ad8ab88817548444c88bd112e49e4446889321ba15d42e282ef0cfa322c3798a9b0d6a0f840ee8aa1150e2c3c3a291db0a922a7c9d284ef1545102617d83dd0db624f436386df06420bbc1fd8a5315c619f45be43fb8b8a15d42db43dd933a26ac58e89ac876f26ac4d6899b0be2551485243758f1e282a1b8c021081d0c8e8e387de86432b9457742518cfa0944177830b152a2b8c1d180e91e190c2e2ba85c518390b960109174854f294c2e28a55148a322c52941f584ea3d7a049c22107c2145a010c2a7012600842808a63013e067427f8a650fc229b2010c1f507620edc01082a701260e4418082e5049e027c0ce85c90e1e1d6438088cb230a1dc42808d7b09fe174c9f984f907b90b964fa8a05013e0674387856f27d62cc450388cb176e27b427f951f13f907d601082a7012607d41df879f1736027c0ce83910a0215bc172919312990b9617283e1152d0b963878c6711920f848c78a991f8a2a420fac021054e024c04f819d002a13fc1f08c9280430a9c049830100420e440fa83b70762027c0ce82130e1e2a6c4fb8ab918ce23248c7894f15761d4c273930d265a1962127c213129d07d61538093013e06740108391151207d41df89f717360564a058aba83eb0084153809f033a0ed400a84ff15362d7c5578ab10e62365207ac3210645024e15381f50126081c1808ccc812707d426a83b1076e0a9c1278301040e29ac4a38943154e280c5778fcd0e62216c62b8ae3012603d4568424f854e0c0426a81f5040e0ec41c885c5049e24444868a6d14ba3f343988ce114c6024c62b424f8b8a0a9c18084d503ea0ec41c8824f1246247c5548fcd0cfa08f406b82c70d562c4ca1c9261033a16ec2b3870f08a5093e1538301040e0e44398824f013656ec5898c571f9a024c204424f89ee0fea0fac4d507622404010883b03ea0ec41db824f154e2bc45018cc515dd093e1d885c5049e15f41728a45118e2aaa172c3b107221efc52b89d112964bec340929911e2292c0ce90a91472529c526424f8eb20ec41db8391140e27b41ba894b13d615d45d188931472330a0fac4d50762008441d8901054e0c042058a5315de0ec455383f3076e280c2be83910cfa425c46488cb21ba20bc0fa8ba901ce093412782e50d8e1b7c571830b0eda1dbcaa0430b876e280c1d88aa708ce2b440c1873107220fcc4178371061607744a08759093a067451c8f0515b512768c281dd0bba1cc43ac94271d56055ca8f88590d62127451b440b8eb20ec41db82a7060200841c885c50baa50cc4c98923123e29140ee90930bd21f8c4b2889300ee) (ReplayFast.packedGroup 6 0xf8c1cc8a710a5e2eb436d871b150618bc61d876503ae07ba12ac06103d60ff49e980ca846b451c1f888f31096524a110c19d14ed07b61f18a9683433b041349016832b07146a54169a0823cdc28f904880bb05a402e800507fa068453883b1032a0ec4a7941a1800a07b40b4805d000a0ff40d083b1191a06520d0c169000a01740ce8a71034239244f841a1800a150453c915314b1065650e8b3682d301740ce800507fa05a40cc8999032a29d454181a121320f84542889f14e21cec3e983b1071a088450e89f103fa558447e82d701ce0ba46cc811d03460bda110c3b11975068602e800502d224544898199033a0ff484c889304aa28740fe939d2799065600283fd23122dd450e41698b8a00140b4805d000a26645208195150a0ed40ce85e715062964177830a832b01740ce9099112e22342b585c5000a231c53a81a114e22414a2a41579efe0a2473d405d80ba06541d893e10332171400285e714b2055c43e874882af0014103820302ad06560028a71032a07b61f08a74832b017400285c5171a2dd40b4405d80ba00140ca83b10b8a29645418a4113e254841d687e3112e23d453c888d02a21604598870704a5065602e8005150629c44f895210e220e9444b888d166229620b8cd7b20cd05a652c81579506266441f89f080bb145400285e70b060174106854124161a345d78d330f223ef202ec5c5000a0174574873b04864cbc520899926761b7c53e405d8b8a00140ab928114ea017452041578b8a00145418a71150a1cb41af8a5882a70b34165872a81db15dc2b989fa80bb231c5424021a58a072a002c05d0042529400240eb810211d200ad00b0da222dc375400580ba0c0401080050426103a002c005054d00363ae896c800b0dd41728015000a2bbc5298a03030215f40b495a1156e1d640ee8a6b0cfa0034568928713be02042a287e5219611d2006c181004201741808aef14d606543f781ed01ce19f41d6873b0bba13dc57180eb01da054c006823f09fa386456d8b951c12126444341538b9613f456d400d88ca238445d894512822bbc02e8301004200340ce84fd172a1dc437587070d8e09446528a18801b2384287870f23ee1ac40a98727110e055c006849910ae10ba0b4c2e5000a280c529801500422a9c0b48823156d05a64a1894700ba0c043b0848b0532510c51082dd060a29ac126852c800b0b9400a805d060200842e2822111fa0e14a908893112e43744468235084200145028a55157229b44a883ad0bd223d40a88d110e0e1d1c1e3828305123f6c59e902a800b01740109521046a005444b8301000a065452f8a3f0eb2008402e83012a42225c0ca83850842226445e8895230a224c86e85c5030207740f680e7062a35ec5318317033a05c411f823d06c21c1c688834f02d246dc68343618eb217143b8942d29ca1aac35a853d084a299467780d90ba246aa0b8c38508420d843b886eb0e0e1b1c688825102e228621b0c6ab0d6a0b1c06c8a64862f548444b888d05ee1c3c42f92ec862b0604a90889321ba07b402e80210602225c0ca890f121613dc53380eb01da0c5427e8a64862b548444a918510ce224c2e286b526d612649b98f050ee2144428984b300721b3c3659180832b0e14210888d075a319c33e8d4d2805001602e8021070a15d42e29521046a108400a889724f2223418089ed13de27dc33e80050d1a27ec0ca8077107a241c11f825d186a46e4997931b0d8e1c1c678828516610656ae0847513fe113c36f81011aa100160ee875900ba00841c2842113de19f4a9088930e76001418084f713fe0c5c11f823d062a067428a84fd0b0227f470c86b526d6350471d86c7221a04ac0ca8a18862b0c5427e89fc862f01745b987592a4222548c288670b8a0c04010831709fa27f435a84990ee2499c383829b04a23294014431780ba0c04010819d062e0c5416380d913f90c5e0ce92c5136908d6ad0801484431714172805d044254844498897111a08d44fa8aa9148a2a6c0ee8759107647341d68c670fc619f429e86d30e0e2a7c8d784f715424dac55142358b8a20ec6458a0514aa1efc55c422180ba0c04010840f002a285c02e83012886108418d83cf0c1604cc1d7401580ba0c040108411002a0174109830106e1024e33e8a5a802b01740108791002a0e142108791002a0884049805d06020084207820d04864cbc3638a9714862a544f98a890b8a1d64a9081dd11261b7c5488f05151e296c2e283ad0cfa1f8c47a86d329562a32110c791002a024c110805d06020084207820d07c21c444fb8ab914be0e9443b40938486183c010838500ba42d4a2181e5063e2c0c5df8ce904b62e2c01440158f22005402e862d0841005611a80930442017454b8a43150e2a242e287310f7e27cc00a8a8d19c20e7441d4093846a024a172c05d041a0b9211ac791048608d414c91fa846b1e4411a8a95152e2a1c58e8a5a846b01740108301081e083450b8243216a0a640f28b070e820c5c1b08234862f06744398713062e1c1433e9064881718dc5fa43fb80f630621eec583100e526c87e958e8747526ca3782c686bf0e8ca5b4323a38e223497541598e2e05642d74113aaae044c08a81171d9d0c868078ea704fe3f5a18bc3ad29ba0e7451143158aea529ca8f889485f717342bf82fb002214ca17dc5cd0bbe)))) (q (q (ReplayFast.packedGroup 6 0x137c180409faab2028a02ec0a300ba0784520405d819627c406080a303d60174539835d05fe2a0c1cf8731049e2a042e294c880bb028c02e8a810426027c5428b9b28f1027e051805d1502084c3f88465013e032c4f880c107ee29d479c81772b261c84199868d175e3cfa065c0c10146032c06e8a7724c656a41ae40dd81962a1406080a307de0fc41f58a73148226fc53a40cb81820374520814114ee0fb41f48a7314ea06444e380ca8283050453a820314e61cc4051820d05fe574453887110726253cac68a80840701749078a808283037452080c101460fccad48a728183080c54180a302822a043f880c10fc213fc53d414184a60502101ca830282028c109820d040e2a044f8805d148215dc93e8a7311a656d20a0c1411502028c27f8a8302822a04060870f014629ecaaf850114f1069646f92328283080c53a85e714ee028c6588a85028229040ec8cbf07c629cc9068a708283028c84290b113e205040d292392a41080e1ef8a76834b42c48028a73060a060cad640dda4c6028e0518a81041608440d28a7300ba29dc10d80dd14fe170458894f5150a150c53a41a584aa29fc0518a81040629049ed8a850422085c10d85751462269c53a81a514e109560518a810aea0a9c84c42038422028c06e820307fa0c2a101c21101462a0406e8a7f0b82080c54288b514ea082c4d8821e8407028c108820b04060ff41a9821e8423084412a8a8504160b946508a4085cb0954542821104160b94a488a7485cb028c54082e5233a29ca172c255150a08441c3820a84ab028c540899904aa29049ed8a7300ba29dc1f885372925095639680a3150215d412a8a7300ba462453b8a7507d6477a12ac2110416042ca328a7507ea3eba108c0a31502095453b805d14e6084453d8575294e0a9e44b888d2b6a2a0a108c21104ab028c1fe879a8423084453c84ef041508460518a8114ee017453985752b4e17c2051c20b150608444cc80a3018209543f887e109e229ea12acfe714ed088642d85ff194108461fe8a831876082c27886c3172e4c4a105c20b14ee084452082a70182088454283f125664a62110c20b14ee0a9c1ef8a7504222904060870f0ade09545418a7318760fb43534211854e084410289f1041629dc4cc822114f213ec17242218756030438787a5150508461058a7704221e4c8e993d884230a9c8dd8a8515060a9c3a987f114fa1a2c4cc420b854e29f44cc8211176e082c18a421187fa0a9c53e8999148208443f88315278e51e41108391173629cc39885d915050c563f88a850ea61a2c541421193320ff4153821101462872153ca81054e29dc129c05d14e62a0c2e295a2840729dc10182528617080c50e42a794fa266454083fd054e29041858a852a42224c41781af231e0c548c6873324e20fbc2cc875114ea078caa880e709c2151c1cc91c2862b2a04a908893231e0c2c5428315176629d218aca7d06162a144cc8a81054e29045399521113e1f4c44b888d244a039c18a8a7926ba296218ac19907fa427c8c4891512262824538872d0742350c06e8a7e8617266453e8a81054e290418a830b14e50c5618a8a8113322de45414315933229f454082a714820ff418a8a7307ce29d4aa895ef150246d42fb87292a420e6406e889727de29fa18aca7d13322a041538a41061742c49ec430197c22962153d2c7164e07c43638a8507da0fa4539955314e9094e50e80dd8bca14545408999122a244c15380dd14ee087c0c6825324361c6c38c83df14ea078c18992071449094e54082a71332037410f9521112e2234449918f02de160c53b857514e6300caa38b7f07be2a14383867514ea4ef4aa895ab05aa296412990e3038a0b2c24440dd8406017406e89f114e6180c53d42a7950229c4180805d054d0c0653883e314ed0a9e4d38a7281bb080c02e89f114e6527c8b28a78818329fc05180c101ba08244cc40dd8b9a1454a5680dd09fe027c53b879309d24f6206ec0a31331030653f80a301822c1406e40c1948229fc05180c101bb29dc04f8998818329fc0518999041e27c40658a7f0afe173406095af14f1030606e871b0e0e0f7c53a8113150a2eb40518999122617344ea82a702a251cc361876101810a9e1d592fd0e522bd206ec3df14ea044c5428bad0ec2028c4cc89131616316c02882a701ba29e421d86c30183182c57a8d5d09f20304ac894c0854f028c27f89988227451ca7b88ed0e0e471c4198c5a8147028c5208113040a17340c68d3f1632244c1b14113854e044c172ca77021e2a0c3618b9705e24c4a089c11309f629e2153c1130fe2028c1058a40846b25bc601411393e203762bf85cd2b5d028e11a8a77021e028c06e878f254a176c5cd9215070a1d741c3860b0e361e9a06ec0a3046a29dc542872d01ba27c452c8da115050376396875317560844541816f0fe219ec53885790d161c4453e874509e2232c5cb877714f5028e11a8a770146037410887f108ca15e45398a851506307c3a9868b14e229f427893fe81bb028c2bf85cd14e627c47528a84814708d453b85cd0d1203742bf85cd14e627c40518a7481bb173453b878f0d121f9c85985df0afe043c3b080dd0b9a1cd450b8761021e524430587a70e3647ec67182cd05b22d84089423583d6043c2e683fd00c208d49ec8913042a2a1448a825514e6) (q (ReplayFast.packedGroup 6 0x4f412a82e2876f2b9c6018aa3234e0f7c55943218e660fbc7f440ed89fe00140768ac51fa62b22076c0fd022613fc114840f01b203b41db84fd15a20c843be8a028643080419084ba876f0fac1f783b7156d03b611483f5000a103c27e85c50ea603f408781eb095603640a080ed09765484449918f0ef6100475793f51e1e0164053877f019903b6190813901da433caac85ed174a274a207c3f5022603f408781eb095603640a0851108be103a288c2ed14dd13861ef8aba89b3302c3dc440f9dca413c78780cd014e1ee43e280f101de136402f86e10cda40221fac0050f250f3e56a86d115990ede9128aa687472bc43688ae2846b23b441883f4822706a45638af3046a26b41d18cb102250e8e1f583ef07e22ae455491a714a908d611a8af30bce0edc55481ed07460fac1f88ab914aa46840cc930905aa2eec84f43b795e60fbc11a83a38cba0eda11acaf315de0f3c2e68793046a10cc2078a54846b52b42e6857f021e281410a823515520f7c55c849d0ec60fdc12a820305620c74a3f817322822cf4a3780a280bb0e8c02e43b1876201721d7c3af00b91356304805c897b183c02e439f873e017225dc6b300b912d6634805c87270e4c02e44ad927a01721b9c37300b9129e4eb805c86c30d8402e449d938a017224dc6bf00b911d69fe805c88bf1d9c02e44598ff2017218ac31500b9114e63c805c884355b402e441f94320172180c30100b91076401805c882f1ae402e42b7856e017211ec23d00b90abe157805c856b0ad402e42b985720172159c2b300b9036e06d805c85530aa402e42ad855a0172155c2ab00b90a7614e805c85430a8402e429b8536017206ac0d500b90b1e163805c88231aec02e42418482017211fc23f00b90af615e805c81a7034c02e40d781ae017214fc29f00b90f3e5758aef15e610441f48a55082e0f3c502441780ba0f8c54b83df07562ae494c83ef16a91046579811307d2103e1f8840f155247b442192cb14d9103e1f1840f152d02fe05f805c881f01746dd86ee81b3036402e4017802e0172089c1a915de1e4c4d68af30226103c1078a04881f044c0ed8a051d8e2952089c72d0226140427f840f158e0eac56e878715a5103ea568aea822708242078aeb158e044c52a440f958e4f4452a440d875236da1fbcdbb00b90fd61f7945287d306a456343cfa2d21bba0fbc1f700510edeab58a6c876b1a9415f4017802e34ba082c0170209091600b82448763005c62f43af802e20d21d2c01711b90e8600b8c3481f3005c07c439f802e315a1b1c01706c50e4e00b8604871b005ca5440d1802e03421c4c01717d10e1e00b89e686eb005c5a84373802e0f3a0eac01703a90dc600b957286c3005c49f435f802e0e221aec01714510d4e00b88168667005c9b6432d802e126a190c01716290c5e00b92da862b005c59c415d802e0572185c01712b90c0600b8d7685ff005c86242fd802e447a17dc01723e10b9600b91b8858b005c86342c3802e233a15fc0170c5d00a600b802883c31e1423b4005800a0782153c2831e9d0a661db829905020a0c75a4299a48e3fc2133c6db04c5095614c805c84a70cac796832d029205cc79681b11235093e57a8796842f1e6c85942139ba6238c67c4211864221fc1398266841b0b5409f420ba586040a103c191071d080ea21805c834b1cec115822f03320e3a0a9c1a912560f8c48c40dd8f2a18aa04dc4bd00b9009e15f805c8047031425d401f83120fb42b581a4802f185c00b8023004e189435e81a90136252449a86b5003e13e43cd402389ee026a00fc61f0c2e1a14a6f907e802f185c01386250d7a06a400f8629002e571c4a3879b0046252449a85fd07be027c35a9087124e01744918dbb0e3d008e0d4892e802f185c01386250d7a007c20f8023002e15fc2d08b0b1316422c1ad805d01ba0bea00bc617004e189435e81a90f36009c0d4841f002e008c06f821f126a320c76e4027813613c40d4801f2bba026c30f861709de13cc3cd8685043e537c7de401f82a6026c27a893302a6107449a8017004e008c00f82071292557c69b41538352054c4c0870f040625fc31486170e3a189435e879b238a26120a9c94903521e6c30b82030c4a1af4314871d0136054c1039051210e0bc437486b5210623fc27b952c82a7017410181530c2e189435e86290e3a0bf459288f911fe26a433e86b50e1e41f20a9c15305d206a43cd86170406189435e89470b8a17bc44b889f113222343e988bd04161ad496983df0de640a436386970e560a4c16780e7102a4064451811c84172b6493a89568407080c103c017004e008c00f870f1a6d080e0d4879b0c52185c38e809b0c3e185c277868529be420a0d4c00500b905de2138fb10bfe41e20a0c2fd00b903760a980a281970b0c02e40c182463e02051c2c500b9027e2ba895f2a41017605180c10196017453b809f14820fc41f483ed150a29d4539915f197e17fc0ed409f8146017453b80c1013e29cc1f38a752b66032c4f880fd072e2a042bb818307de2a140f187611ae62a0c2f88897238e06b403b81a9111a22544338893035e20bc2a58a7d26121b1c398846716fe551c53c867506e6518c3de842509fa29ec2e19449169612d204fc0a3234e028c04f82091502017453b80c114ea0fac5428b1101fa29f45b286c71506) (ReplayFast.packedGroup 6 0x2241b481a902460e3c09c851502f20f0c5068e10871f34f43b58d44824706a42a68557092a191c28c85150e4602240918d6b078614541c780930c062f2a091c1a90a9a155c24a86470a3214543918089024617dc1c7c38f1a260cf4708438f867e0d1467f421d843a0862091c54d0aae1254001852102450da628a8cf90426378c1a28a92824715342ab8495173a040c0f484650a2a032ca9381230a2e31ec71b8cb317923942091c5190c8e0ed45ce83c30776048caa9820f0bfe044c614840a82472fac90f879b022639646f386e51ca9040e28a851b1c0e07a400182290b6a16cc28c851b0aae15642ad854d0206125432381a905520adc1248001001e00440f6813d06d22e741dc821b09ea17fc08683d9065a0c9c22c82d1071e048c68083a31c4d11664de866705cd102e28a8d831cb90ee62da855b0e72142408581fe86d306a409e85b50b66146428a8215093a1c941dc92a706d10ee628c85150e4a146c19385590ab60b3c1c783698772283467f83a31c2107b62328c891a7a34d40aec0ab0815040e0f48465008a2f440d482a9049204ec000863102064aa40ae8c891a7a34d40558bf482bb16d42ad81ff0429040e02285b5055216c40f482290a36023c01480c3059e0b4c2d981a90a3215642ad810302ba1e34193838f024634046f68335227d07a615a81a90096155c2a681e9288d05d671b8e510c6e05d20f4d417026247d4a9c83692a4e07a472886e903da2b1a0f4c51502f105d672886e902ea33920bccd8318522f9a0bac5b50b461334160827121bd000e0ba80890b62168c00184d70a2a14640ba92e30982134c00084ab191234d46a2817919d505d626085b10b46000c26b82b709a606a427d84fd08b207a428a851b0ab615340ba835503a621843cd8de71c26392c30fc2870a6d13062d885a30006135c15b81a909f613f410f861f098206fc3cd8de71c2614f463f461f89fa06a427d821b0b62168c00184d7056e16cc30f85f7093a0f8c3a5461f835207a63cd8de7001232da001c1a909f613f425584650452145428d855b00960aec1d8861f011e07a400190c1275e1e6c72e85918ed63952001c1a9055e000415a82bb0a2a146c2ab85590ab61534a57835b069e06fc21780031baa31b429e8e02800718dc001442f9bba382c29e8c7280071a542c888a911562044428842f000600cc14b83cb18c1164634a81a90d6e53ac61489a105de29820f4c5911b7e0d540f4461f857606a427d84fd08ca155c2a6821f0c3e34f424a876b168e351230fc21f1a6a12ac11485150a36011443081751a7233ac319803d085e213c408861f0576301c4268d3d000202bc65e461f9a6a12ac2d885a309ae32242698bf70001185e6248a068c1f0ddc8cf460d82de572212fc25f0ce518261458e8c8c0b0d9479685fc8c0734d4675851f1a8917f60d485f781262a2a2d5c4051cbe212229dc3f123da210c965436f872e47ba049c3fd227e0dbc4cd8a9705e2024c52185fd048614ec39d932f27261b1c54891fd24ba296a29dc093148617f41218a87196a0fb40c4873124da07bc42181d70b550dbe0498a430c062a5429d85fd04860dbc1dfc5ff257d0dbe0498a43150e0fb43018a950bfa090c2fb8cb5077e0f7c544825507a647eca40836f20bd180e2fe82430126290c1fe85e703b2181c543431d84aa0c722feca971532024c5218c2114b50c86387809e81272a5c3018a950bfa27cc0498a870c0a0c8454c46058bfa27cc3018a9501262a1c2bb85f1113e212c121849d15120f9c9198a5a8c07180c54884f913360bc42fe809313e62a1c9c182211531180e2fe89f301262a1c301899b26de2a64121849d2af5180ead9957a8bfb55bc0498a8707fa51444d8916901ce2a4454a89c91532137e9de82d9042d024e54b957b244a039c2fe8a99012627cc9418a952a42224c9a889b11521024e54b85fd153255ec26f899b05e20eac2be94f51522024c68a45fda16255ea26fd55909be2a648d38a890412080454a89f30aee4f5ca7494a71311137e54b8b4d09be0bb452d44df952a2a5c121932f0dbe2a4436384df01261bc2271c5c509c50e7e0a0839e89d7172435840f996ea03e21bac1a909d5066e0cd906886630cc45eb41a5834a0dd22fbc1a92ae917b601f8aca89c308ac27043b5845a0ed21cdc37b073517a662981528bb709c432d400d801a1d7a2ecc3a91a410dd6102837486bf06641af4427884e219443d95cb2ab517561fb8a9e8b6f0f7c55745af8b4e1a4a2b5c1a91591153e1358e9e8a830eb44fc453d850a14de2018a60870b095401340a189fe13ec050431d870a41a418e83d28a670f048d083c28a5b229c3ee44cd9b261dac6cd42c18b6616c416084cc8a4b3b243b58ec4847706fc62d834d0475145eabd8d828a2739cc73b82651ce114460d48214861f2044412830d061e002c306829689c302cc036802889b3310462185bc899b38fc71e85bc876b19841da44c1837a087a13cc2791d5912ee2928720896b045c0644401907a10041418fda88d31334260445f82da0152207c73b071d0b7e330866705bd1006144883c87eb0bec8da43ebaaa612d21e7c16700510ede26c80cc87470d1489f431d863a00a2076c4691589001608984ff000a03b436384f30fa20e8c2e284fd079e17ac449918f076e1b4427080fd219e))) (q (ReplayFast.packedGroup 6 0x16d414783db035214543d6887080af06a402b80c7014a0db429b40c78b6616d414783db0a2a37347088e051bd636141e582710e1e2d8a02bc28f0196308c2488056814b16cc2da828f07b637246be83cb1535015e02b8c9d1b9a36146328e0d015609bc80340578352029402b8c98814b16cc2da828f07b60f2c05284031afa2a6a052cb5d17de35f41b5828518a9015e6e48c611b0237e408b84030ee9002e044823f00120d3c1ad835508ca08a42da85b30ab2156c15a82a9056e00041ed800b026e0e2c02b8e0b1bee364c1e5836b16a609cc2488c7280af1dac71b815d1965002e044800906b60adc1548001056a0d54232800b00ae05746598c9d0e86329a02bce371c061d0c717400b811200241aa835b024d002604481a900160d5c2ad80d1218200241a8832b0b6a16cc05280e31fda00041ed8dcd19f2372462e8841079628bc508839500ae0cc2052c08900160d5c2ad80d12182002400180a50552134c6e68dd31bba325442084b113f902962d185b50112002c1ab855b01a243040048351065611942d985b100020f6c06f82b7018e326464e8c8509b20f2c01780a481bf37346e48841079627da068c0090112002c1ab8351065616d42d980d117a2373467c8dd31b9200f4269800107b6040a068c0090112002c1ab83510656000c23281a901a2000415480e31b9a33e46e98dc91bba325401a84b10ffa299455f8853074e1f640ad40d18112002c004835706a20cac2da85b3051e0f6c06f8fed1b9a33e46e980d11b91040e1e580a481bf16cc2da828f07b60cac23280c7193232746428ca301a30f2c01e80a583520292063c5b50b660a3c1ed81a9065602ac0638d051c62380c6f880350d2a0f2c14b8aad14be20541d38444818f16d42d9828f07b606a4195803902ba34347058df7079602965568a5f074e0e540ad8057861e1f52004c08900160d5c1a8832b08ca08a42da85b30a36015c052800107b600240818491057606a40638d0919fe33f41e580d0818f08a442680c701be37c46fa8df71b0218cc34a86e90bb5037e0d485570ab2156c2a683cb01be33640688cd281bf0f2c0d49401102a20a43d1882b01be03441258d8481bf38141b58d8e818f08a44268be3033e037c7178df519b200f41e580c681bf06a406f861f1bd5037e0d485570ab2156c2a683cb01a2380c669803d018d0346201828716b9031ea008445102900262d985b50112002c1a880a507b6000402b800906ae326464e83cb080606a45ae82f30251029602b80890012002c1ab80e3193a06a42018491194e0a1c53040578112002400583570b6a16cc2d8855b0b46430402b80e3193a321426c82850806068c0d48a1280af16cc2da808900160d441ed800106ae156c86080090b62168c02b8c99193a321426c83cb050a068c50840578112000411e81a90b6616d4005835107b60d5c2ad90c10a9a155c24a82290a36156415d80c7014a02cc270802901a2015c06f852d035236146f5826f079606744db40df98c231cc6328c55079609b41b5900c814b0224005854d0aae12541ab855b21820d4400082bb018e08f4001812303520ba406f821f043a02942ff81eb085e31fc0d485570ab2156c2a681150a7a334a08ac0af022a01643e48818824700042d985b507b632f46268d27022a0f2c4cf40c78452146c2ab855b0602049421180748017002c09180c702c604cc6a241638246031c00580e31bc6022415d8e51035238dc20c8d13007a012c001855b02c631ec0ba83492182384414281a30806284a0bac001035216d42d9851b07b637ec1e5814302ea33942708d9b04de26ec0cecb5d05e22d9a0bac225015a02bc02c8d5482c7048c0638e370016038c0008de30576394431b8d13007a1194114884d19ca02bc40a881110a2207421884911c8e1ba40ba8be302c638440e2860282c70a1c88c4123856a002a063c00b018e0aec3b58ddc818f002c15d81e9018d038e00180e2818f002c15d80c68207023418040c78352145406389a902661dac69e40c7818e0bac1778c36818f2dc41788b8e8017022400184650452155c2ac855b0a9a031c24a8103033a31d40f6800b190a328c0918f1d18461b044278caf000220448488c9e801707b41958515001200b467c8dd31e3a214c42b87d90f863f1c0b1800b0c7e4eca0f6ccb30012378a0cec1030a2a06742a68557018e12540018ad90c8e08a428c8559056e0aa400081ed158605e41ef8e55156a17fc12741238ed632aa081c4650112040c1098123056e07a63b582308247040c10982b7024608c2081c2e90205031e0448465018e2f440f482130207040c0048cb283d3145456187570a2a16d45618bd10b6607a40048403193a0d2426983da83d30f1428a8ac3065632546f18cf91ba63c7401a884f10a620943ec833902c637241a483131b9a0e5c552412980123274143826d194e4a1464741038426002408140c78112000c232851502522b645618179195638c4728800907be00e431d84311bba04ec42782a91352204400080c7052105e60bc84b10ed638da0bcc76b196504a6044823108ca1dac091ce37196600e43fe84b10012311410982a90001040e642851f1945030e2da85b10a36023409480c30051022628c8515281e048c02293ab03d2040c09180450452146c0658089011e0a6c01440898206) (q (ReplayFast.packedGroup 6 0x4e92198c33106d90dce1fb83e314b50db60d48a5d14da29841cc836914de300c3a983ef11e625844258a630a0230a42024369864a0da423a8a3e86d306a4530806107c6024c1ef803d14bd0cc60d48a6102c60fdc192c1a914be0f7c530431b80820114163431583520f0206ec1a901b9097e230825e86070ddc1928262860306a412a810285e706a408142df83520f8c4d042bf83520f8c55e42b385ae009a153c18f22090a961498a6b05da2bba14bccb114d50a4e66d806103521e640f5821b03b22aac149814102262c2453742938352044c5d0814104aa0fdc53788c505be449424d421da16608749de429183c60f62147cc3f1a76295a140c2bd09a2009a13bc1851535093e1d4854084971eb4079400b801626aa11dd1d300ad08c61f185f681bf45a406f4103a27e55ec3a540bb820602ea0f6c40103d902eea6c823101763a3a118c28312d5089e7ce82a71cf500b6055802d096902ce9af94e8811301040598088842b0854840907f0dca412a002c219000a087a10ec6a50749085626e904d0dc61ba482742138c32189c35e811a824f161c0e940f3824e2982078cac9153a0fe4524400781e2001c079420d9f16081e3b58f8682bb533c43786e302ba3d5a081d4d90502040a0f7c7812afd07b67588c2b1d1d07a6164820c834b06a455d8367174a32c20d1c0e705850616a908897111a2ae42ba909714bd05c633d857913d105b651a8a4882cf05b41e741538c8a448a0a3c39b26ed045617d878c810700b4041405d8332103a024c1a9077500563a986b50029010e0218359048612ec2f181530e421454293805d022a012405c93c907860eec01381bf02ce181cac381a5138625f409a8147132a01844d04147828e058e1f18092828f1c1c2fb8abd14c222445604115a792028a02ec35925ee054c32482fb290a010c12186bd022a134402e41159ade045202ed3c90579010e1ac913d00ba0acc1ac805d22821c8429391510976054c0a388a52936010c22f89db077a0b6465c414786b2090c02e864925ee1c8428a85e30536095435e814708d101761ac824302c60954872829b06b21c8429384bb02a60b3416b805d07760bfc2074163a65e0eea094ce1b1c461b8c70f411b845208b401340bd82c604a2034c069118101562e48726807b285c101831b03da182c11f803d0266114a01ec761007a1f9c0d4849d034500f60d48761093a086c10a858704060c6c50b81ed0c1608fc36c86df0d8e108412a83d90b72075c1fb848b0db6159c2b18729017a0e4411d81bf038a00f40c282e905a60b4403a82fd00aa141c1b083b1094d01560d4821b042a161c11f84fb087e125402a8675018a07a40f7811b135227842b795668237046c0b841ef986215bcab38c2e83d3278c619811b1655061615e8027075e2fc42268916807b00f461489ad05d629b201ec1a9042a086c0c2803d155207bc52a4185932a07bc4ce403d860a05c40f7891d154a248401e8aa282e307a451f8a1f11a102f63b0849d03521e042b1856704060c6c50b860b047e1b6436f86c704aa0fdc36d80bd0a0e1a341b083af05d206143d68170830b028c062868d030a272c8334185830a26e41ce89ce830b2bdc08d818517f502f62c383d9091613ec18a90c102d605bc95580a317e202f20f6c761093a06a450b90b306e6068e2ff821a830b0e7457b81a317f100f607485c90e1e4d144138eab007a232446590dd23fa4df49189185274a1b2c367849f08aa13ac0c241e9891647744138a4b14a20c540b7823b218104160828ff90051068e2cb8b6e833b08b415283f482f309dc7e5417582ea400c1348ea882eb0a0c1358e9882c7058c80882691d6d058e141854e82bb0a0c1358ea2825304a47f9413784ee3d22094cfd104ee3a42005c00b135d049e1ce8a9c824739c41458f54822f3fec7eb82771d2d04561dd82070785040e13a828b1d11038e52f807b13ed037e1ef899e81a31a9434c8026818f267c061c3df014b06a44d0408980c600a2005c3fd0bce002c10d805780c22652005c00b133a00c61f78cb0801717140058543133d002e912800b07c6024c8d082d51775002e1f183f7131d000e001851526c6132400181a90a2a4d8c32984fb0f36164428c85150e3a5552004c1a90f35000e044800906b6002c02b94eb011200241aa835b069e015c05286ab0b6a168c0018287050a09b416084cd0062089a001c057011206a4004834f06b6000c2da85b30a2a030c5b68179055e00041ed88b316ba0f2c6fd40c3811200241aa835b00ae100c052c76b1c21015e0448009069e0d54179800b011206a4004834f06b60d542da85b30a2a029400083db00ae0aec7288ddd1c1637dc20183cb10e102960058089047e06a4004834f06aa013c2698ddd1c1637dc20180a50606364a052c5190a36107202bc00b011200241a7835b06aa013c0018229051e032c02b80a50a42155c2a684950186019c61e8d2c814b08a4001808900120d541ad834f0016015c14780cb047e155c2a680a5018e12549a9919e818f16cc2da828f07b606a411485191846199c2d29285057e1a4420180d10796031c5ae828518f503466308ccf050a3002063c5b10aae13b41128293102a06a428a8403181e30445ae8c1312ea1c5438582850d8a1b3c63b40a58112002c004834f1b920f2c1ad8de30b66) (ReplayFast.packedGroup 6 0x426a016cbb50059093e39c8f9902d600a20d4c1a9049d00160d48004849706a4125416d835205b2078c1a901e103ce0d480f288ab06a43a540438352010a229c1a90a65085e0d4821681db06a407640c183520302226c1a9198111160d487d0887f06a45d2443383522e82217c1a9170110860d4909e883b06a43c5440f835217ea205c1a90dcd10160d4921e880706a44b944018352171a0a6c1a902990ff60d4957c87f306a461c43f58352181a10dc1a904350fc60d4892a843306a410c43bd83520ef21f7c1a915890f6e0d48a9c879f06a455f43c3835227e21e0c1a912590eee0d48928877306a43cc43b5835229221d8c489052d0ebe396870f0b921d4c58f9322826f533c1418136801706a400589a08007145400190e8812f025c018433b874a3e8c19d833f067a3d6c7e493c91e550e960d483c2874713ec018410383522da427d8102873f17fc760423783521cfa119d2cb052d0886177829683df240c14b41ab85d60a5a0b8c00d0485041e92b8296820706a40838ac7020600c42bc867b1256088456081ab031a08140f78233068e229454e85a9072234fc3988ac323ba05c49fb41ab8352041c081822115822b1c01889f9035626841048b4d01fa2a740fe81fb08ce159caa741ab8352041c4fc810304422b045638031021e08dc86588d11c2a2a740d58506873715fc2e683758a560a5a0f7c1990b0e081476381ef2ac1040e081810787be041a081c1a9052e040c0188a9d06ea0e2e2e286812b710dd60d48107078a03b21b9c1a90a59040e018810702060c8e3408296820706a41e280ed0ae6040c1ef85f1112e49e40ed821f247e0a5c9208081134226444fc41f99d6e0f2475441ef8bc607f40f781f8857f0bb414b421f83522b02083c1a908ea041c556417191a2054486588fb0e71041e23a821f156e0afc4cf85e30062041c0cc822115662ae40b889f7040a161c763823306464da20b8c67b05e215e403e83ab0f4a1dac3fd410788ea2a6c23a821f156e0e643988925006215e415f899f04422acc228837313ee0814119936928ae16a42dc81071572141c178867b1bc205c435584250762135a1b9d48d15710dbe03f8296857f06a415f90852b6655da198c23d058d0afe10f8031156e0afc183c1a915590afe27c8ab308a215e41048ab90cf60afcab08a9b16fe23448658af900ee0e7a15fc4f915661b1c66384ff1561087e0d480310bce15cc2e2821f04622ab455c85eb0cf6225c4468b7f15360dd40a642318352179c616421f8352179c2e283070352179c0188573155a267c55c867b05e209dc6648c1c83b7042c10f41b381960af40bec64d0d7900c60188ad281f30dbc84a403181f206cc56a817d0462292c0ed81a901f206cc56a8231149605f40188a9f057e0f9c557830789be554215fc1b30062268c0be8b7915a108c60d4817d006207ac10d8061036505f60d9817d00c20c1c118417d949603e40d98ad5044205f20edcb11066100c615f81a90062292c0ed8307836616dc07c803d15a90afe0d98231857e024a018c1eb01f206cc56a803101fe087e2df854b0dbe0c1a0bfc3f7012503e610f817f036603e40308a4b26ae05f210fc5b7036505fe0d9838b155e087c1188205041227ec4d182bf0ea6024c56983f705e205fc54f423187162abc525823113f606cc6e1897b06e508c60d48a4b043e0e2c557820f0462268c0d983f7153e0e3e29d829687170f7c0d9436998420a5a10fc0f9036706a455e40f9835224c40d98ad10b8a57146588543159e0fc45578a4b006203e4085955083670e2c0d4836915a22abc4fd89a3043e2b4c1d587790366292c1f79189153d0e2e0d4836915a22abc4fd8cbf0756292c0f18c39153e0fbc6bd8d9086d34f94568423598060e5c0c18234866306a45668ad306d2224c1988ad5113222f42fd86c717c20a5a1b4d52115a10cc68c793512b9a039c9128aae83ab15d42e283ff1c5100c60be8ad1149615d401889fb212a224c44b882f111a471c0ea8ad506622a7c1ef873116fe2abc802830521720a5a198c1a903aa053456a41d583522b444fd90951126463c2e2854318062abc91d8a9e80632b442e2818d03aa2b541f1809300622a7c1d98543155e4f7c984403183aa2b540188ad083ab2b440ea8acf06622a7c2c18931013e269c383809302de0f7c8d98aaf01f21412198c1a90b0614540c685e50e76343c44083b304630afc2fb41d583522b4428e870f07be2abc17b809f02a22a7c515823082fb2b340be8a4b03aa27ec8b485b6864755840f7c5b503dd075656783ab03aa2b5427386d115a505f60be85cd13f624c45258205031a10cc69f88a5043905f60be8a4a843b06a43c9417d835205f43c981d587be11d4557417d8afe1734566836902a205f410e87f506620c8c54f87070126259c0ea85b6843b2b4c49888ed265a0f7c1f18ad5155e024c591821c82fb0da42bf85cd0c0208244d1851502fa23b41ef8aaf215e2b543a983e3231a0dce2ea809282fb05448e3817d052d0da62bf85cd0c02082456685070b42316c327870712622b4c19888ed265a0f7c56a821d155d0cc62bf85cd0c0208244d183ab0afa067c44691c70fea4eec98f9163153e06ac5f643258352087a14bc32507160dcc1c5836914de0fbc198829686e70dcc52e438b835229821b6c18128b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe746f082ed060d00ce17983070116024449280f9041e05540c680fd0065055652380f9041e018207cc139052e03e4087c2ed07d103e60188a9b02760ecc14b83a91efd02be0a080ae813f0cf42b44031956e069455b809f13ee060c1cb80f91f82043c55a835b0aee0c9449285f1112e22348e38155114a00c459d410f813e27dc0c18397156e03e4071929a813f2adc0c283990e62027c0878ab4813f15d42c182f30be2076404f816f112a291c383876b240214c443381db156210942428ab2830b2adc07c8367087e2aec32e823281f32adc07c83211569043e387958c81f32adc08780f913ed055655b858f148d043e55b82f3021e0764523410f82de160c100818d039a025c1c5829681f3043c1f480f90aee179c0cf9095066e224c44a889700ee463c433888d238e300c55d8141030a2ac435a82bf018a05545598503090a4adc2128ab506b62cea15fc6b50b8a12e49b984591566076c523415583b604040aa4185a12a225c4468e150015043e1f483e70aee0e5c15f85aa81f30fa417880f907ce061204ec10f0139124e08788e88923043c2864481821e120204cc10f0131123e0878508821b043c0864087821e021a10dc10f04350c96087832488eb043c288400b88ea002a22ec45d00150236046800a812f025c00540d981b2002a0a0c1410015123627f800a891713cc005448789f2002a092c125001504ae095800a826704cc005413d827a002a09ac135001504e609c800a827704ec005412f825e002a098c13100150406080800a81fb03f400542098412002a07dc0fb001503fe07f800a81a7034c00540d781ae002a045c08b00150806100800a8123024400540f781ee002a213c5cb12f10b062e5842683ef45a40fb413780ee04da096c5a3058102b616480ac803b04b400e44858b864a820a3c147214111561f1845489070d6425d44658c8e543204ec46501391206232850a88971194225444788ca111a21ec4650d1900c621e803088ff13bc018447d890a00c223cc487006110d621a8030887310e4018447589fa00c222ec4f70061116e240803088af11f4018443b88f200c221bc43b0061105e21b8030880f124c01843ad891a00c21d0c47f00610de6248803086d7120c0184369891e00c2046c08d0061023e0478030812b0254018435b8b0200c219ec45b0061005e08d8016866f42542bb8183072e1fa20d0c45d0db9045e08b81a105062e9a193c14104350c362ab9532861300c4280800a85bf269c1ed42db859a0912118c5670aca08c213cc37b06f109662648b448477156c50a4231859a31aa112c41d0771085e9cd923e83d307a429c410781d2041a107c20f001507dea2893bd05b2085a0f6d437052d034614e80d083d30eb414b41138b1200c2068c2bd0226034409282e282270af40f689d9004e186c08980d103ee07a464d41f7857a07b44ec80270c36044c14b8263224a12220f6c417004d044e06882bd004e044c17181e9882e528a089c6230c36184c31383a1004e044c10e8297224a19f40c9cec1080e3fea0bfc29703da182441e82791d2505ee24a803082ab086402f413f86ae05ea06fc2c70c92031a057d46d0015017e09f805e815b07a416a805f965e002a00ec01d0bd2071494b404f87f20862019c19303ed004e0a082a9056a3b841188ecd015a0adc778817f100e3bbc31b84190d2a089400580af1dbe037c02f88af102a1e8c428823b1cc60c340198013009e1e847688155068a0cd42188ef51dce01fc4f294f084770ad40578edf01be05fc5e38ef5067e0d1477483fd1da108c615a82b71de20aa477080af1dbe0b7c11d82311cc508ee11d82b502fe201c1698ef305523b8415b8ef10d2a02bc76f8eef083218dc16f881b0cd61bd432f88150f46037c186805b0026096419383091dcd08ee15a82a9056e3bc43b5833682ff0ad40bf80af1dbd05fe19580df856a05fc1548ee1056e3bc406f82de82ff0ad415b8ef105523b8416f8815105208ec3b58ef5279205fc7688ee7028651c4712423b85520ad411d8ee082ff0aa440086ff002643ec19340af856a0aa477082b71de23bb41e480af1dce0b6c0bf823d0ed62a2419bd0fb1de90b6e773832b05b63bd419f83451dd23b441bb950d0c2a534216dc32b279220047689361067a0ddc77440af9de23b8477683c9060a02bc1e98a89066e0cd477a93c91da102be1e5832b015e2054414876b1dea0d5c1ad8ee92b0a3b42057c977015e3bcc16d8ecc82ff0ad415b8ef1100205fa186c2b5056e3bc487e817e85bf227411dc3c91dd908c606f8bc702ff1dac77a40df902a20a4195876b1dea0d441ab835b1dce3ba4768814307960dac18640c7858e4dfc15e40c389ea00c2052c4570061002e00580a481270ea414b40578cfa0a5a005c0c70016015c4d7899506d20fa2005c00b00ae037c23a898c80af015c1f1803d0125015e02b823b135d015e1f1809300ae030c4c640578016037c02b40c387ee267411a83050405002e06180a5135e26ac00590951126463c601899d05be05fc06340c3814a030c10d8056818726ac0618231133d11d64d78203060a08d44ce83f705be024a234c5850061119e0b7802a88c308bc1168a17115a24921f4c46114aa044c1f483df08ea2ae2230c3e902c60fa43778061007a044a22fc9d5006111662cd858b25ca) (q (ReplayFast.packedGroup 6 0x1220a5c76b06ae3e2a018c1571f0a04740c380311e463d2c1a0803b00ce348c692919f12e218747c4816503ea0ca40a5916103920c520facf4b078a09547b887b3228a25da0abc11d02ae061c0e08315023a055c018c3771efa00c407c41c3840600320abc15706ee05967be8f810063080c0184157aa1a18441aa880700e6467c1de846b038605ea08ecf5303ea055c7c28f7f051639dc022811d00ce08cc15d93ab1daa0cac2698f71015605944b88f890d2e0a5440c87c1276609d479141659ee202ac022836702ca20049e48f7d28ce3c8c18787b9276505966388f7e82af05947a98157050e0a1473f804527560cac15d8edb09a6093c7bc4275869e07a2127d11d1f4d055e7a98165057607d47ce8ed702ae0474269824f0cfa2d0417c424f9eea02ac40e881f10221eec45093b3078a07a446b8f2483eb07d46568f9d04e23d8a0facf8503ea3dfa08ec11d046f0bbc1f4411d9ea601140338099013a044c08e8f7f03d2200463841cf87be003208ecf5309a605947c2804500ce3e0408e819103160b541c9411d839e095400688d7023908ce7a981651f0a3dfc1458e77008a09d47af8067046e25c416b81e91f02032c13b8f7082cb08cc0b286e907d105967a9811b1f3a0a141368e7f1ece019c022824f04c60afc04c809d0322044c0e793c91f760cfc2fe83f7069e05940068f9300520f2c14d8f78857f011411b82d71f4e07a40658f7904ef0f241c1838101a60c74006424f8cda08de3ce83e884673e7c1438fb683db357c1448b491f7507a645681d987a600320d1c2d5001a068c7c9811d1f21068e0ec81a3052d07663338bd506f2106c0eac2c7034b1904a6a41a39efa39e402f827b055e3d3208ec8ad05920f1c7be88ad052e0a2413e82871cf23d347c7898309a63e5c3b58f94820f0f141ef83db087e0fcc3c69441076903e67d38f5104fa3e02019c37f06ee0df42d68bf30066222c2da8d2701c70f5c0184033971234a4018c3c70019005617880330cfa3092006c031002a2adc0069295052d00c600a8307001a067c018821901c605040048a3281c70fa407c8ab30062291c1838015156e003484a889f0fa6067c17880e322ed03e600a8ab7001a00c422e83070aee291c0c085f1112e471c5768296806300541838031153600340cf80f9156612a4192845c81f30054006819f060e00c454d83f90b6a06642f283e9156e4254449918f01f2041c2b4873b265a2aea083c3e9002a00340cf830700622a6c1fc85bb020e2adc84a8893035e113c91784e51562039c65c83250015041e00a830700622a6c36386d1265e2aea07cc015156e003484a8899117a0fa4183803115360d6c55a85c1052e20fc5f086fd01fa1b1c5b28aba802b03e455d80150612030c55983e90746164c5584015820e0fa433d80f9157612342438ab1002a2aca083c3e901f22aec39681e9001903e6083857f0b9a03e400683750611041e55a83e901f20c2424687e1156103e6006819f060e03e4523847500c103e607c830681f717cc2fa91ba81f30fa400680f903da2a6a07cc00d052e00cc3e688bb28ee226c07386c716c900ce44691c708510086033809c801b0fa44fb800d156e03e45588021157624940838a47023a2acc06187e1156a068c0198a9b0322371c0b8932e806727dc07d80328347047455980210dbe2aea08ec9f70066003455b8107148e03a407c8ab100422aec18382f100c217fc60d8a9b00ae48543638d1c820f27dc0068ab701f2008455d89250b0e06341028107114a459c0078095049e0bca083c9f70066076c24940f993ee003455b83a309e22acc07c8103148d03ee57e830681f327dc083803280430c1c4fb80f91566008454d803316b60fa207cc30713ee008454d803301f20e3c52340f9821627dc0069369156d0086010830681ef01fc1cf402193ee003455b89250042291c102829707d212a41ae838715662a2455a86d119f500864fb87730066353c14b872d2ad628b4421400d93ee0c1c2f380311536008455d800d01f5008600685e7006600840ed8307156600c4a908a9b112e49e414b873b031a08dc92083b306be044ca0440218bce03e401985e70436003411b81550766008455a400d924a179c13b80f7023a2ad40d18191070e0fd411b81c50e7a00320d1c11d156a03dc1838277124a2aec1c381c507c632c454481d501c21c1c29792350b520d4a0c2c08f06e1047601980f7060e426444f87d3112e49e44468277032201dc492870f052e0bac8ed811d011e02540d140f78bce00cc10d8a4700c20c1a045c02905fe4fc2019c08b006603e2048c29719160fa2019c08b156e548444b888d124a064418382f307660a5c019818507ea1cf40068ab48067022c55b8033060e050404880f700be08041498a46830b1c3c0c1d25507d1059e33e83e882ab160c23340f7860e03dc55d808b156e00cc0188a9b01f7064417995c507662ad42c190b681ef022c06c8ab1018a03ec39d80f681f7022c07cca9b00620c1a07bcab707d210749b987b08123022c55b80fd148e040455980fb01ee039c0198091060e00c454d80f9156a160c01582f281f32adc84c8893112e43740d7888d052e0ea441385490a8a429a048c92502a2059c17b8ab481170a5c184820f0d021234558803307d215e42c386b508aa2a246858a9b0e62) (ReplayFast.packedGroup 6 0x27c14b819f078a0cac32983e9007a02bc0de81c5012a019c507844b0cfe004c28e852f043a0d447a095b702be4162057c01f085a098403c8003094a0364057849d043608a402980290ca609ac0e9c44b0745027e00f822900a610b4001826100f2074c014818f01b2194c10380af052e0fa417784cb03ce0a8413a8271013e0bec676867d20960e8c1dc4275852e0fa4177822900a600a4329820704c2000c04a8bfd141e19fc17d8c912095079e26480ca83a7079c06a829f098a032a06cc65300a6081c1148029031e036404a844b04da482206cc1cd2a1a074a00fc01f01b202bc14b8271074609ce192802e84e30fa414b826985de01fc33f843d1d59007e06c80af00f20adc154829707d2468424e83d308ea0d4413484350746357c03d8a010786280c4fa801f13d909a603f8d5e81b302bc0438478815f036403c826100a6194c00182290016131c25f848d04d2112c2de81e305fa09ac10c80ae84df002421e8fbc84db4ebca8691b284d7014c3298207031e14bc0b7835703a109a614b8139027600ba03cc079086a194c11482c50ec2132423e83a307d20ee4151815b852e020633e913080f3194c029844b04d210f43b0829707d219fc135821d052e12ac1958ec120b201fc03c808101b23bdc06687bd0fae056c7a0950d02de06a4833426b8ec2169c1a48351069e0c4c2978c5b06e60ee421e906684d3194c029844b052e1d842d383e90cfe080c1a48351069e0c4c2978c5b141e0dcc1dc906684cb1ad41f4425781861112128c25100123ad2128c2511d69088611083e884a317fc73d424f86f6198a124c1d9049e14a2117c22f045a285c0068249049f0f241e39020849308bc1168a170a520032119d06d20ce1b8c837422388d215fc225420d958642641f742078226160c22541fd8382021a0c2c3250061025604a818483db0bec10e41d582820b1a0dfc3850019035e06b8330802f184430a8411002d061e01e800c830b023c014415784aa00320a5c73b033215a42d68c27047503de21e80f681f30b2c05140f5831a044c01580e1012a061204bc21b012d032614b8141005d027e0c7809e815b06fc192406f80de0432046c4c90891016e3208643023900d61e4800c80630a5c017c031006a07540468157019200bc24d814b1f0d00be06480ad001a00d401881d5011a1194791802f01ea3d7c02d822302ae3dc415d8bc11daa02ac07c8f7d0b5e0cd40a185fd047a0d5c7c591b1067209644168f8308321ea207cc031006a075404684651e46348c6928349178a17f41a28f8a815b055c05640c9806a07540ab80f504de3d740648f6905763b4c01683c91ec9032607a8031006a075404681570d56126c1ab876b1ed9023601a80f5011a09bc1428f62811b00d407a8f5f04e63dfa035c097011a101c310866500d60c5201ac031006a10f40c3403587d2055c07a80311cea07b473b8e7305de09b473d84651cda07f415d8e61015600d406487b9102203e445041fd9cee03d41f4803103da191c74086e50f5e3a0a0fad5530019055e07a815703da0abc02f81f51cee134c74082d903fa3a0a0fac15701ea07b4157805f03ea3d7c2698f6905b23dac0fec6e507d107d6139826f1efe055c01880f503da134c7c38f8d0e821dac0048bdf1ba107b628981d583aa09a41378f4a83ab03d4acb8f5e834702dc67b418786f200c20b2c66529a9055ea718030823b3f0c083c76b1f9103e61e48e7c81eb00c4211801a81830fdc00640ad82ca3dc2035c04103220bfc04c80d2803701ac0188f4b00363dfc13f8e770cce2f5407a401b80d600c4333856101f20b547c081fd015a0ddc16b8263095a006c89980c107a21e3207cc0f9006101ae018806b01f344d4013406b8062199c16a806b00be03d60ea837880d70fa417780d705ae095401882d500d6190c07a841f006203e412882f281f32f04a5f803281eb00c4333919f087a0c24004958280d7442c018c0310096041cacc8187023a01ac15e80f504fa346468b880881eb012c0c3811d0062041cacc82bd1ef23d5411581e901f2183c07a83c90cda3ca400682e30682022418c85fc820f09c41328f5481eb05240e0834b05e901ae035804b01f202b612a800d078e068a035c04b030e047430783770cde19b407c82d504aa041c006404b81ea012c26981e8809703d402582af03d1012e025811d00d603d4065898304aa00340d183c70da9012e0358031023a012c05680ca8097012c9d781ec80d7047401880f500d6081c4c1820d03e901ae103898303ea011415d864d27565434195806b09a6055c1388edb1ef23e4c05583cb04ad055e7b08ed31eba1bdc0a180ab07960c4441688250f8220dc9d982eb07c903d6018811d0692055c1038983008a07d49d580f483eb3db41388fba81eb04741a4803103ea032c106837704aa03d2106cb4904e21dac7b441f5823a0d24018804b049218440fa820d040f081c14489cc841b18543088302840f3d9c1378e7e83eb00c408e81f50c1e01ac1a285fc83eb070489d4031823a3e1401887f31ebe09ac7a58983008a3e2c0fa83492756081a0fac11d1f0a00c43f98f5f04d63d2c4c18f8b03ea134c08e80310fe63e147af826b1e96260c10641f59efa3dc4a3382070576193476a950d0156095c791416587923e02018c11d006205940abc3770692))) (q (ReplayFast.packedGroup 6 0xb2c023800300a6004419281bd038a1814327808d2b02028c05785e90436017e16d84808023017c008822d00a601f41b1844c80fb02341f4867b00fa15e4212870726564a7a02fc3e90cf6014c212805f099201f4383932b112e53a414b83ef0cf615e492a88d12196258c236848b08a22b8a03ec3e90cf6002421e913080bf013402980030922075400882ad00bd00462bc801101e6000c21280d3009a028c15e86ab07d20ba403e867b0e0e1bcc21e88c111763cbc431888d0bfa11b41b2854507224772069c08d004e028c09a84cb19ed017e023804d00a6000c26a805f0922040428140118006004404680d3002202340298003027e1242079c0f3000601440468105027f132c14d80a2820b03cc028808d00a6000c24880d381a60752079c051011a014c00180f3015e124426584bf014608b416482cb059a0a5c1f484810cfe1784082810903420c349b28145013a158c0a994ce815f000c26a80ae81e703cc09a803081e70144046800303a90236325808c81933bdc78c81111d81031e21983b4815f0b1c013804d03450196a2882f280a70fa4001842500a60ba403284c90996123427880a3045a031c3b5876f052e19fc03f82cd053a095498180af001a49e486583df1176234456186f10882110c222832d05f617fc3c6843d05ca319c598825f04620f0c1c8809d024d031e33d82e90de62304431836f015d0196029814100ca013402982e90006109414b867f00fe02bc93c88bb0de61aac35a80a301720f3a03ec67b29ca3092032c0030892192c03280a300fa02e61ef815680fb014c0a083cf0d6a000c224864b00ca028c32784470afe17348d892bd00a60ba421280b9166a17f40b783c30af601f433d81e0817315fc2e691b103fa02e41e1807d0cf63aea05cc5cd0a5e0c02032c4490c9e111c2bf85cd2362054428a864b257a014c17485df00061094062813519ee02e403283cf0d6a12dc4349279238e031c1c880c9078614bc98b8243043903262bd807d08dd031e35a84b710da1f4c59a85fd02de2c841e1406587be00343b0821d0cf644c2029c00309aa014c3258645058e009c02680b719ee00ac09883b105ae1e72029c449009a031a015c133027a0b1c32580c6803f15ac1e79487043d001616f83ee8007201c0029363003e00ac1548065000653e40b780f30395000e0029363003e0194001802b0552194c029844906b60324193816f031a0744079c3490491032600294f880cb0024001c02b055200149b1801f0ca6014c22480030b9a019409f82970f6e0324079811d043903ce3db816f18b61c1c1ad80f302aa115c0adc9c3043903ce07981d881934d8c2e6813f019253e41d4839d02aa0f6a015c00529f200aa079c88f052e0f6c079935b0fde025e446803d96620fa2015c00526c600ac00f85cd027e1edc14b865302aa09ac01e8bd3120d00f6a34826312e2186c2ff83e90d7a0852015c01f005608a4002865300a611249b1816f031a0d6ca7c81d1069204fc10585a90d4100ae018800526c6007c32980530892025c0aa829702ce0a5c08383a902b6294c1ef800d007a09541dc82a5005640ea0adc5752a42225c446874d2672047601e81ce820f0fbc1ed8575179e5482015c3490b5e04fa00fc00526c6007c14b81a900560c942e6813f0bfe03265e9807987d219f4833402b852e06a4002801f00a600ac13982b700123e8c7e193af020d00ae14b93630b9a04fc5e994d307d1007e00293630ca6014c2248229003e00ac03c80090ca6014c0028449061101e6184800d052e03b41ef83c300f20cb42b540798b8a013e37e83e880570a5c0d4802b061200247d1402b8056013c10c406586a22c6a027c255040643ec58d402b84120fdc0a0842101fa10bc0cb8392803f0a5c00293630ca6014c9d7950d18b6007c01782b70012047200fc00526c604fc2d48053275e194ca868c5b009e0c52002c005086a0fa4015801f001a109414b81a90cfa0f7c02acac3173e0152002c65300a6112c00282230b9e057a002c02b00ca032410c80fd00f200ac0648219000a0a5c0c281a90d02056c0e3831500122d620adc5550aa609840ad41c78012419a0c2c65300a601e422585d102bf00ac14b801f001a14ac1ef83c281930194064415b800611ea033c06707d10196015801f001a01941548297064a06a40f483491b3101960c2802b8056019423c40d98552409a057c4710a6a11da032c4c70ca6014c225852f0e0e081c136816f00ca00ac03b801f001a09840018425052e1a0405780d902b60a5c340826e82b71a042bc8077038e113c23992792196225c46895210e8e0ea41f740d98af21ca46b087450402232446888d321ba432c85484732a42151c1f7918314a502be14b865300a61a042bc820704c2000c04e8bfd0e521d1446990a929d203b2032c02b00ee131c3298053003e003424683e9052e02bc225809d0cfe14bc03284f10e0e1ca42bc821707be087a057c4790055027e823876b209100ae04f8297091a194c0298207015e00ac1d1844b00fe09b412883a901e502be04f865300a605bc0e9409f813e01e600f8435084a01e204fc3e90ca6014c103801f001a112c0aa826d001210f414b8d1b07be0f6a03cc00d01da0f7c6068ac280cf00240ad401f813e0aa48f5801f085a098403c8003094a036411480530052) (q (ReplayFast.packedGroup 6 0x218c041d2ed24822b82023c0450142011c03b829707460fa433f86ab00160bbc37988bb111a230443185f909e208742bc8af92482425c22789c31545011e02286ab00ee0fa427883a30016145419785790cf60a5ca7182ef1c8e1fec3878ae0808b002c2ef83a30b9e000426b85b10142020c2c384a30b1a1e0c022809b063607b45fe809c808b0114631840a808b07b45fe809d008a028c16680468107002c1f4829705de0e8c33f80a10b0e173c00084d70b62177c2559507037a07140db95c902ca412c83c8ef720fe44c401c872123fe03644d9407d87460022016c5590abe130a005c02d00fa002c24683e9001250ba016c00b07d219ec056800102661234245800b005a134c3c1808307d20a5c12a82ed001a03b410f94e90b8a224c44b90dd24f220841e18201076a231c9ad856b07ea0f6a041c48d00fa04f4041402d8956002c246807d027a00b4041c009209500b6099812b0272020c7348ecd1e1600b41e48f16810704cc04180091ded020e09e813301961aac0958139019a1ef43dc87b51022020c75481f92801020e3e280a707d2016407781eb0432067c04182ed07de53a444c88bd239e1baa056c48d00160fa403e8139027a0a0424583b105ae04cc163867b08221aac04d8255015a00241c640ad801a0fa407683df29d21114681407d887a002a029c30b00190146402800c808f045410e403588c6181200dc063013900469de821a801f0f842fe4001852e0144008847d08f2000c000800f001a006c015c2d10565006e24480bd059a0f24015400f8002004400d80530bfe014423e84790006095401382d1008d0006008801b07d2014c2ff805108fa11e4001815d003601440088309015e014400883e908fa0b2400785b30b6a04a400083d90069003e00d80530006003c00885df08fa10ec23c836b015a540c03e8dee816b02d467b40ad80a60b2410e80030456006c02985ff001e004423e843b08f20dac056955304ba4cbc39d800d05ca16b41e483c707be193c21b8381173e407a056c31506e6089a029c00f0022006c23e843b08f20dac0018053052e045c2ef829900fb222c18a4053852e168c008836b0036180400783e9061211f423c800305de014c23a808d006d01ee1ec800c80a30144008801b07d211f423c800300f617fc02b8d3880f731fc6ba8e4b05060a5a038c3cf043e40542b5406d87be1112028c00f0022006c1f483090bbe11f421d847906d6000c14b806d035219f4006805104aa114a036c297035219f4028831504f2222c05e83b107920f1c156901c80a305fc05d825105720b3c77481111e21003e00d829700220fa41d1847d08f20dac001800f00da014414b85df01764e0409381cb214201c4308807a80a3006c00883e9001e0a5c1d1847906d610941c88051039a01f438392ad1662232c433918504061eac00683df079d01f6007801108f20dac02881cd0322006c39c839107d20a5c2128c5b0cfa01540308a4504722942028c391003600441f4847908fa0e8c14b800f00da177c21d836b0006109402886a3036a1ca40a3867d1d5601f42fe927b00aa24ec030836314a101f6195905d02b60122036c5150b6a35ac3518e2d0cfa04b2007c01100360a5c23e85ff001e059c725400f803617fc00883e906120e8c2ef847d087611e41b58003052e045c14c888b037254c4007801900da33dc33e80c880f701440d886a328361edc12985fc80eb4624006405f869a0122019d07320ee1b8c83a401b80360a5a015c1751d1605e47ec401b8066004423e8479000600ac00d821b008d00ce001801b002211f423c802b0912045c03d805f059a01d4019848e80f70b2c085848f00eb132426580a280bf004423e8479000600ac00d811708760b9c851822d053600cc247843900520c5c03a403383b60ee2015c01b002210ec1b5822b00be0b3c16882c900fa00ac0198325009b17940c694510ad244cc0048248806710ec0fd83630b7210e4276848e8057017c001801106d611e421d847d00360fa416482d1059e013410d802b00f602b473f827f006502b633c80ac80f7086c0918e710067089c03d803313da280c1e18b0d13e902b61418e6d1cce3a0c73a803b0682204a015c3e926ee00aa03ec05f002211e400d804d00fa35ac10d808d859e08ea03ec01b002211f423c8003064a34e462682831a2d017e001801b01a21354057864b0d79014e6ec8d5305063172026c0510036004423e843b08f20dac001804d064a086c05681b10bca02ec0bf829904560b4416782c9048a08ec0ff848f0ad216ec26484170d5207b2026c0510036004423e843b08f20dac0018047009a09cc057817f188e096428a816f11160122026c47908fa014402382d1059207a40a4804d02e60d2c0d48226809b0fa40a3802b844a546a00dc01b002211e423e802b00060a5c023d4cf026e286a00dc141052e00ac001801a8057000c015401180060044023802b827a135401540478022014c001821b00fa011c0468447089602bc265861900be028a023c0470022014c10d8003009a034c26484bf09aa028c16583e909020a5c0ed81a10cfe27741dc80c881a7014c248407d80a601f4221849080fb014c248808d015e0044029821b0006132c051822d00bf0b2c02f40478022014c1928003008e06f40e2808d015e181432795810146) (ReplayFast.packedGroup 6 0xf0c03089ec8023086c226400b852e006c0088017052e031406d80d50002002c17482ab003a177c27883a307d2161c0198021013a013401b822b0052146c0c58b332a620dfc093404d802e036c005801d0746000400882e9055613c41f480d5018a00cc01081030219008614b867f00fe031401080e702321f343e9888d24f2230c0264021831e0a5c33f807f018a00840938391006e0934146880f1016203443188bb11a20136379876b23b5008614b80c5004200de33f807f023e1f4c46186f10d8e0b9a019c29700fe17fc08f80870f9a06f493c85a1010500761f48037002e036c005801d013a01dc1748297018a19fc24081090d8e01a4378401d806e005c00884d1099e036c000800b07d211fc1bc807705d2031400e8461023e0d8c3e587cf11320024a90893715c647f4529401d818a01dc1bc808f05d2086c4ac81bd036e047c00e95c90f9e0b0c44c82d3001208340198232806f005c15a82ab00220a5c06d80d50002002c07983e908fe044c0048073074201341088391006e044c124822f1a8e086c1c48729049e003420a80e0809b199c124808b04c6063c026821b1a96051c6a48736809b0b3c046804c811708ac0c8838306ee096c04581d080e70a6408b817b00e60ddc12440f3852e0fa40048087887a4be2008c017052e1344000800b0956006c15a801107460c940048f5b1f863ed431c912706560cea008c017052e006c15583e9001601fc04382970cfe06a421e825103f203ca006c0110019031e1e280c6823707dc006411587d60032085c3c502d9041e0ce800c820b0f1422a40f9a3a6003207ad249001903ce229800c81df24e400640ed893a0032070c3c501d903669ab800c81a7099c00640cfa4520032066d3930019032e25e800c81931d9400640bd878a10fa05dcb07001902e6274800c8163514400640af8db60032056c405001902ae1e294ca814f4ef400640a1a15e003204dd4f50019020617e800c80fb4894006406da36a0032032d15f0019018e0f2800c80971d84006404583c60032016c31f0019006e00d8017001600b413984d1099e00041f482ef001219f4018904b0c861d04948860d0e3d00c6826876b20a100b600583a304d20fa200dc001001612ac00d828104aa00b41d1837907d20bbc004904b208a3f8c33c8455224d00b600d828104aa005c03b80db0016021c010843d001a005c267800103de0bcc1ef8391076618345cf8ac307b615e434085c90c6a1cc41f7821709e2087a00dc01b002e036c00582af005a008416e402d80160e8c1bc83e905de002492c401b802e134408d80db099e035400580890162048442680630316027434183a308fe0da422d83e9021a15a40ef802d001219a410a4017808a000401884110b1a1e0c1f4804b0822002c00d82cb04aa005c179401b8146191c120829707b201fc33f800d003607e2025c07d009500ce1ff803280970fa4022803108220a5c02586470ca20202025c0f9058d0116000803108221e0c0058045058e028c02583e900ca0e8c27885ff052e01fc33f8255059a1e24006809b0c8601b4840409b8caa149460b81bd038a1812032c04b00621044000858d0142002a025c04b07d200c4208804501460b1c03282cd0012256a032c00900b5012e0188411008a028c000858d0016173c27884d7092e012c3218b0b0172087c561850f0b9209540fd800d02da0ed43ac87ec809713c41d18031082200042c6800b0096087c1f482970cfe3c0c0fd80e90769012e0188411008a02e40514045808a00c411f82970ca2191c20883e900ca0aa402583a30bfe19fc898404b800200c420887830016012c10d4065801600c414b80650822191c000858d01360e8c050c3250d42086a04dc3e905de120433f85ff2095019601882970ca2191c208800b08fe0fa4177867f013e002c278821b006208fc00084110f060aa4025c29105e50116018800108220a5c323804b055208fc2c6878307b20bca018c065008a0004255803101360b2c0048fb51dba3ebc7bd8039079202ac057409b852e0fa4032804501420ee404d847f0942068433f94d51f79026e02280a107720a5c1f480650002002c2558481015a026c7da8edd1e120f1412a8039014e3dec057cc59019d02b61dc9465197210fc7d740a1808a0024050409b80ca0114005800d01360de41d682f301da0f7c2e283b5043e05b41b681f107860fcc68583da81370034005804500ca000425580ed07be54841da821f02da224c074937d1e023c0c765849f0cf22f32018c03100cb002c022821b0136028419280ad0bfa02bc03280e707c60fbc2b5844509c6087a057c00b04360c944d882f2815b026c000800b008a086c05083e9064a02b424089b102161a842c686ab052e0bbc33f8ebf01d902b614b800b064a086c11783e908fe02b405d8057015d02ee0c6800101ea0384347873d02d60d842c68332815f002c1f482ef015e0fbc22295d7043d02be00582ef0002086c0579521113222f437986ab0f0612740e740af95c62bc45538395246d02b6192839107660a5c99c867d082a041c5718af1246e2a9a050c22f0659026e004804587460fa414b867f001601fc022843d25f217fc73f4047843e15acaf583da808b0fa427883a30b9e00040058077008a1aac0238297010e19fc1779507037a1bccae488c11176)))) (q (q (ReplayFast.packedGroup 6 0xaec15c864b002d002e00c800b0c861c1c1c8843d25221a1c14b805d0a2a4e2c333826106ae037c03580250612002200cc707072201740a0401781a203ca005c00b0e0e0e4414b805d02ce006400b80270bfa00dc00c800b052e0e44383805d002e009c02481910e42160c10785cd0c020734021821c804f1c1c1c881670e8e232c8c2835906ae0d3408b84890012087401d820f009607649bb82cd0f19005e00c8041004e0ecc00b811f0e42090c00485cd265e0f7401540278082178c00c870707220a5c0b387471196461402e800b00920d641ab834d0052009c0048403041e4ddc153803b01a5010614b81670016087400b804906ae0d34013c0830325005e14b816700320ecc08f85fd002e41fa00cc00b052e0c541d28357069a1c1c1c881670e8e234445e88cb230a009c10e801909120ba401d81f50d8e027201dc75907be02cc13288be8033002c14b8167062a0e941ab834d0032009c10e83590e0e0e4402e815f028200ac99780df01ae16ec09292d1083d00a62d985b51bea038c70d40278326020c08b401986fe1cec10e811680171c1c1c88983004e002c0208053052e059c3a388d32152017402f832b00320c541b3873b0052087401d405f80821bec39080490bfa0ac439d80dc80bb0a5c11b808680a70d641fe404186f6017a013c9830722072424183a5062a0cac1a683670e0e0a5c0b3874711a642a4014857f023a17e47a08ffb00824162005c00b04c22c040ca83a48017002c013831506ce0e941a683590656260c03b870707220a5c0b38747119623444699185101a42a48aa80290076087402e82650b961dc40af8e3d20ae2ff41e6805302760c6a02ec16701660394087857d051a093402e808d030206b201dc34d06b20cac4c18f411ff6416401d8041a0fe3d1413287f7016620941ef882a8077192408e8f3b0b9a048a014c16700123d047fd90590076050c014907f0c920474079851d0d3e058481387d507960c3a014d5210345009e14b80199306071400c814101bd0066097802e80171c1c1c8809b014601044c1800b023e0262005c1b7003206ec0e080a30082260c1a683b3015a2ff4a98800b029e022401480b7004e192408682e0815b145408e8099804e02dc0e340198146010404c8019038d028e4c187070722037c04dc2e9010f0a5c00a81670e8e0994929809081070b241244073801a050200bc3e304ca02ca00ac00d0165004682785ff1f11003614b83a902ce005400681ab002255ac4228847111a22f40c180910e0e1c4438782650bfa49ec077401580ae005c0398015052d01ce1d5876b0e8e2354425801102b5005e07283df0356099404888b7231e005c5038c0313ea00861f18082802f0f7c02580ed08ea005a008c011010e003414b816700423ef404d8061000217cc10e83e307be070c2fe811b069a1834af18a5080430a5c0b3800d07c60f7c00d85fd0182070c0ab821d062a00841a4858701ee000403940878022021c04dc315074a0f7c0604087801a026c76380a3027e021a051c01103720a5c04d800d1d8e02b409f80a2815b059c0d5808d11ce04d41f6808f00ca022a051c5df04ca0f7c72a81c30036093c604408780c2021c7e1409b801a10f4234952900220a5c0b385df043a04fc00d802f00c2538c06183a101360d8c39c814b02d6012204dc1ab011a293c13285cb07be126404880af02ae22e43ed80a310ce03140ea4011852e059c0068011013617fc7ce409b843a04fc1ef801b1b56018407c808784ca0232008c00d052e059c7d19067087a538c06183fb002227fc072849902fe006c5034011840a0f8c1ef801b0bfa0304147400d8356003414b809302ce548444c88bd112e22342ba81b1013a1d3436387290e5a10740c7400d802206ac0438aa70732072c0ed8a530312373c006408787be02b2008c00d03560784578400d833a06ac0068af1010e05d45538ae301360042006c157014e003422641e1881a0a5a023c04707d1077e59f83e8816b3afc1f4400b801602d2038c3e9001601c200fc00b003e0fa20ead3dd07d1005600a83e883a7002c24841d18016140a0e7c00b0925015e02b83e88397002c24741c7801633da06fc00b01bd06ce00581b2837b002c6ef417d801605f20dbc00b042506d630b83e8836339bc1f441a380162e520d0caf907d106760058ada832f33141f4418f8016174a0c6c6c907d1062e80583e8830b2d5c1f440b9801602e20bfc5d907d105e60058a6882eb164c1f44173a86e0fa20b6c82107d102fe00580be82cb4aec1f4415f801638720aecc4b07d1056eaf483e882ab14e41f44153998e0fa20a4c7e107d1051e70a83e88143002c0504145a4660fa209fc00b0a4104de84b83e8826b1fac1f4412d80164d4a094d56907d1049e0058e188247002c1234121801645f208fc00b25990476005924a823347e41f4411380161a6a086c00b29dd042643583e8820752341f440f5918a0fa2079c00b0d7903be0058ad881cb002c4fe40db80162b5a06ac6ed07d102ce00583ce813b1bc41f440918de60fa2047c00b15bd02360058a4c8117002c550408787320392041c0c10bf901fe1d980f480d302cc5a1404d87b6170c0484033838603b43818032806f1c441f1874713820fba019c0fd01de070a010c1c5062900760c385fc80370f8c08e85fc802f) (q (ReplayFast.packedGroup 6 0xf6c8a5875308ba011a00ec00701ce03fc0c2821e80371a040754017800e1dcc00b844504ca007c1d78ac2802f121c061819f0e5a05540d482968013001c0048773002e0f6c07882650b961d4c9b388eb11da463c4339185238e1dc400387070b96099400a8009076a06041ea92e70b3612e4259842516162b0c2b8851f0582069c0888308802f00241da8181245a005400483b50ee61d4c06085fd000e172c132818102b200045618b0b0b42007c38381510186121c3b888e523ad005600180068013001c00483ef0aee529c449918f0ea600540c5821e802b12a406c927107b500263b98009002a12a41ed80bd0e664b5c476888d028e030a00ac0090eb61dcc222821f002a0f6c0038cb901ce061443a88ef261d00560048197052d00263b98009018a011406c8157019201c417481b28013001c03a83db0e661d4c06c821f04ca172c084400781660f7c059802101660024046800701160fb400d808f23da210c0a2829680130024059800d000e08040e180ed00660304182804b0052022a004c3df0165001e059800d028202cc0058b40800b08fc15b810d027e0462001c00b0012000c132906d027e01e414b400381260fbc00283df000a1d64003800b0012172c13285ef1126225486e918f230a547c72987710e0e07ac0078ac30ad64d6c00183db04321cec7e1957900b6044a002c00703d6002c00485cb04ca00542f785751126225444b918f230a223401184010436067c0028133027204ac0008eeb1d6a3c548308039169601643de87b5010a10f495a400584ca002400580150b9615d42f78893231e22548c28897111a008c1e083bb002e15ac03280050039005e2e585ef112e223444a91851126463c2ba8265002d008e1e083bb00123e8c00b856b00ca092a00bc753031a4b648954015800e01841f1801d0525001e2e582650bde22548c280150046001c3b8875101d9001e00a8023008a0024003800d02ae05040648a33026606ca003c7110bfa1c1c0118015001600245cf80070006005a003c3c10776172c2f78897111a22548c28893231e15d407e8051016201f42b5837302ba063478a87c7000d008e00a85cb0bde22548c2800b04ca1d641f083df0ee21c1c2fe8b9f00060f0c0018897111a15d401183db026e0a5a011c14d0ad6013c14b4017864a3e8c0e584a906e5000ead5816f0006181200ac01507be0ed200ac015001a0ed200ac3b50b9617bc449918f001600241f185fd028203046ed8a45030e300c52b40138d8e01b2005c00b002a004c00b85fd005602cc1328025002e00ac0598265001e17f40098023052e0ba433a8049043a07d438881290d8e234445e80d4805701cc0114017804601cc011800b0056005c5a7402b80460ba40098675002a002c0598265210e172c04888c1000200aa012d08706860d147ff84651e85008e0098675002a002c1c88023001200c401380b307de172c2f78635291e22641ed872d117a15ac0b286c7081d008e011800d002610f41844023802619d400a800b072202cc13285cb004a17f40078711210e1d1c10e88cb10ce42ec8c287710b32008c561856f0a460d047fe864717d6041c24d4023961615fc2e684250006008c05f40258016005e00b80011615005e1958015016609942e580130cea002c1c88ac3173e01542b78747119642ec8c2852300761dc41f287551072438441485ed1faa3ff41a4905a8027000400a801300160a5c00b851d016609945cf816720f9005e00a80130016005c56140138026003400a83df004900a60728235011d00960a081be802f2c2c0334013804a005c006801500160a5c087870f02ce41f40b483df04ca0aa400983b72049009600a800b001a0a5c0b3810f013e44c41548009043a2c2c1ef80a714a204f4030401786aa058a00ac025001a0054326810d00060adc269813f002e1aac00587110bfa0d2414b8167021e03d4820901b205a0244004821d079622ec585830903ea22343a781bc804b005c5cf801502fa1a74001864d001600941aa80290bf90096585810d0a6215441ad81d303a2040427640158002005402b813f052e00dc0218025001204c40c9402580860af40ab81050eb2010c14b8037002e04fc02b8041002a1aac3b683df01c202cc2eb803d004a225c93c8053007e002483c405380ae04fc0048ffa807f0a5c1c8827b0bda00fc3ff88550e1e523c21885450341009601280b2807b375c8208fdf1dc6024401e855c808700540a040418c7a18ec7fa4037802e002c5858b9f07c6005c09f8057002a002c5858b9f021e1aac04888bb111a0c2424380370e1e17f450083df00fe1d3c552403781222304431803702da2b8201bc56d03be05dc06d401580ae005c355800b002a00342e58297046e00dc048403d917a12bc054859e806f2304015d0a9003100a6388801680332e7c2f78b0b07dd005e14b800b002e02cc087813f0032015c8244019802a050200bc13f0b96005c355839100320ba408780290ad61d4c3b8809711c100a601e88cb230a00ec0ab81150d3206ca00cc00b072201740b381412091005e1c8801711960062012c297021e4dd41f74019807a0a5a00bc0c50d56109c15c812d0016005c19181a50166009c82440178016006405983e305760ae400b8631004a009e0878296804b3f848939042802f0aec15c80168033) (ReplayFast.packedGroup 5 0x4c004856b002a002c00284750bfe1022009c007014a087c227801504ca223c1079397035e015c45b8297046e0242007c1db043d001600383db001215ac00d8731001e00142bc832302922b0c28a85cd002602e400b80012a91005e93f803a8027001400d800f07b60814104810307850016004856b001e076c003800b04ca006c23480090ad6003c1f8801306e6005c2ac873501f602841f085fd1b5603ec1b9800b08d2006445285ff000a0cb43248bc30069006611e845f023a02aa00bc00f001215ac1ed801b0e6203ec00c815f002e00048d4889727de2b0a00cc007001609946d54017800e002c2e583db001215ac398815f024e00048d4864d00322b0c5bb86048027002c00d800f07e20d1a007c01707de003c2b183b507b600242b58013043e4674066401387de113c2b183b5000e00242b59375233a224c0d78013245d005e00783db076a06242ee8731002e007c10f801d0611005e00385cb04ca1cc422783b50312177400b821f014a15e4191810302920f0c56185cd004a008200bc007076a00242b58de903ae042c015400f800e0f6c1da81890bba006c39885cb0052087c24c800f0b0e007418480e9002e0fcc08587591bca07cc26d8878802f00242b5804b0056032c0eb8063002d0076003814900462b0a00bc00709321cc40c483f10b2e37a49be80950a6a23244498017000219d400e8744801f00a41da801b07b60f0c0078173052d003e00380090ad60f6c1e1800b06e6003c1328dab024215f410f85cb0e6206242ee80310ed222c418480230239003e00583f326b2104c0074031800e1264025802b02ae075c05d81871a56544c184402b8096055c03d40298036007e24380070036007c2e683b50b9609941ed87310312030c2bc832302060f0c01287451192232c46890dd230a109c45e877101221674a1140258e0e1c4429785fc803f001c5618b9f0292007c22e4023800e12642e582650af20c8c228885d084a2c2c38380218e8a23244658883230a16543b8401f8496017200dc007009a0fba004c007003609942e5877300120f0c001801f040a223c06389eb23aa224c000801c8037006c00a801f800e09943b9821d295a2b0c0a48257075d006e003801b00120f0c00a820f04ca172c0ba821f00ae000400e842b0af2030a00ec0070b961c1c00c401b8ea600241e18015111e224c8f683db112a461406085fd000e09942e587110ee1005e000817a8013001c004819f002e0c941f782190aee529c4498897035e463c93c801d052e007c03e875b0316087c1fc85b908ba4bd400d401f800e002400b819f064a0fbc2bb94a71126463c14b85c30ee6))) (q (ReplayFast.packedGroup 4 0x340078009000e1b1c36f815315c100360018015001a0c22007c149000d002687a8005801a121a001c0070006001c0078005001215ac00986c70dbe087c00581530b96005c3ac887d076a0c24003849903ba2e6429f8878802f001c00986c7000a00242b586df043e054c234800b001e1cec2f183f101f2012c067819b076a17f40e180cb005600b42da808116060c2412080e900de254c77c4013800e00242b5800f000a55840fa83b50026087c24c8017000e172c1328ac3173e143c46d4017800e4cbc12185bb0b4e07d413280010b96002c2f1857f161605e490582970e0e06a470488da802700242b58005001e002c00980c32b0e0c8c1218297087a482c0d48f9c8027001c56181490185003e0038013002e0f0c00783ef02920e6c561400f800e005c0098005001215ac2f38219064a00645b286c71fca003a00cc00701ce03fc034821e802f005c1078014802f001c13282210026005c1f783230169005e0038013000a00242b583f1002e052456180192b0e001c00280090ad6087c93781528033002c39d81710ce2548a00bc007000a064400980090ad61cec86481491585004e004856b000a1cec00a84690026005c0c885ad077d005e009801508d200242b580050e76005c23a81990b5a17fc8ae401786120052009c0150612) (q (ReplayFast.packedGroup 1 0x141ef8003039e05040008015022a0a5c0878011005e000c087800b002a083c6d783a7036900160018005002900060018001025a005408686491616) (ReplayFast.packedGroup 0 0xc0008073000e000c1328015004e372a000c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38194 : (runProg 6 (evenMask 217) (s38194,get4 s38194 0) p38194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h104 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R Z7488 u64 64),(R u1 Z3 1)⟩,⟨Z808,(R (R Z4915 u14 14) u78 78),Z808,Z808⟩,⟨(R u30 Z1627 30),Z5682,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2484,(R Z6540 u95 95),Z2484,Z2484⟩⟩,⟨⟨Z161,Z3713,(R Z7847 u64 64),Z161⟩,⟨Z1004,(R (R (R Z5097 u14 14) u22 22) u78 78),Z1004,Z1004⟩,⟨(R u104 Z1870 104),(R Z6028 u64 64),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u60 Z2648 60),(R Z6775 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4050 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1241,(R Z5201 u84 84),Z1241,Z1241⟩,⟨(R u104 Z2093 104),(R Z6202 u95 95),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u113 Z2934 113),(R Z7061 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4568,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1400,(R Z5391 u84 84),Z1400,Z1400⟩,⟨(R u107 Z2270 107),Z6358,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3242,(R (R Z7335 u16 16) u95 95),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4965 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5734 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6616 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3769,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1077,(R (R Z5130 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u109 Z1918 109),(R Z6072 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z6801,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,(R (R Z4143 u14 14) u78 78),Z380,Z380⟩,⟨Z1301,Z5257,Z1301,Z1301⟩,⟨Z2176,(R Z6244 u16 16),Z2176,Z2176⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7174 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z568,(R (R Z4758 u14 14) u78 78),Z568,Z568⟩,⟨(R u60 Z1426 60),(R Z5442 u22 22),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R Z7360 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7668,(R u65 Z62 65)⟩,⟨Z928,(R (R (R Z5058 u14 14) u22 22) u78 78),Z928,Z928⟩,⟨Z1774,Z5954,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z6677,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,(R (R Z5150 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u104 Z1972 104),Z6110,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R Z2783 u120 120),(R Z6877 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4169 u14 14) u78 78),Z406,Z406⟩,⟨(R u30 Z1324 30),Z5306,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2219 43),(R Z6282 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u60 Z3061 60),(R Z7286 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z605,(R Z4798 u84 84),Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),Z5593,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,(R Z7393 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z982,(R (R (R Z5078 u14 14) u78 78) u84 84),Z982,Z982⟩,⟨(R u107 Z1830 107),Z5986,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z6715 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1197 87),(R (R Z5172 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2018 u40 40),Z6158,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2834 u120 120),Z6966,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),Z4434,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1356 u94 94),(R Z5366 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6320 u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3147 109),(R Z7309 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z5634 u120 120),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6484,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3433,Z7432,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7511 u64 64),(R u1 Z9 1)⟩,⟨Z812,Z4931,Z812,Z812⟩,⟨Z1669,Z5697,Z1669,Z1669⟩,⟨(R u49 Z2495 49),Z6553,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z165,Z3733,(R Z7852 u64 64),Z165⟩,⟨Z1008,(R (R Z5116 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1877,(R Z6038 u16 16),Z1877,Z1877⟩,⟨(R (R Z2677 u84 84) u120 120),Z6779,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4124 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1258,(R Z5207 u84 84),Z1258,Z1258⟩,⟨(R (R u104 Z2099 104) u120 120),Z6214,(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7067 u16 16) u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u43 Z531 43),Z4592,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1409 u95 95),(R Z5398 u84 84),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2277 107),(R Z6370 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3261 u95 95),(R Z7340 u16 16),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R Z7629 u64 64),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1743,(R Z5743 u120 120),Z1743,Z1743⟩,⟨(R u113 Z2518 113),(R Z6624 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1122,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1939,Z6084,Z1939,Z1939⟩,⟨Z2731,Z6813,Z2731,Z2731⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4149 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1306,Z5270,Z1306,Z1306⟩,⟨Z2201,(R Z6252 u16 16),Z2201,Z2201⟩,⟨Z2999,(R Z7183 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4762 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),(R Z5457 u22 22),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R (R Z7373 u16 16) u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7680,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),(R (R Z5063 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1780,Z5962,Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3858,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1175 87),(R (R Z5156 u14 14) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 Z1981 104),Z6118,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2789,(R Z6883 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z5344 u84 84),Z1335,Z1335⟩,⟨(R u43 Z2224 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7293 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,Z4832,Z611,Z611⟩,⟨(R u30 Z1468 30),Z5603,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6450,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3388,(R (R Z7397 u16 16) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,Z7763,(R u65 Z118 65)⟩,⟨Z992,(R (R (R Z5082 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨Z1841,(R Z5998 u95 95),Z1841,Z1841⟩,⟨(R u113 Z2612 113),Z6743,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨Z1201,(R (R Z5178 u14 14) u78 78),Z1201,Z1201⟩,⟨Z2038,(R Z6168 u64 64),Z2038,Z2038⟩,⟨Z2853,Z6996,Z2853,Z2853⟩⟩,⟨⟨Z495,Z4445,Z495,Z495⟩,⟨Z1361,(R Z5372 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z6334,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R Z7316 u16 16),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨(R Z665 u78 78),Z4875,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1575,Z5642,Z1575,Z1575⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6492 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3439,(R Z7443 u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7541 u95 95),(R u65 Z20 65)⟩,⟨Z822,(R Z4941 u84 84),Z822,Z822⟩,⟨(R (R Z1673 u94 94) u95 95),Z5711,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5120 u14 14) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z1882 104),Z6048,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2681,(R Z6785 u95 95),Z2681,Z2681⟩⟩,⟨⟨Z354,(R (R (R Z4128 u14 14) u78 78) u84 84),Z354,Z354⟩,⟨Z1279,Z5241,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6222,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7132,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4745,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1413,(R (R Z5408 u84 84) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z7345 u16 16) u95 95),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7642 u64 64),(R u1 Z38 1)⟩,⟨Z883,Z5013,Z883,Z883⟩,⟨Z1755,Z5768,Z1755,Z1755⟩,⟨Z2522,Z6638,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3821,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1128,(R (R Z5140 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1962,Z6092,Z1962,Z1962⟩,⟨(R u62 Z2745 62),Z6843,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4154 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1310,(R Z5281 u120 120),Z1310,Z1310⟩,⟨Z2205,(R (R Z6262 u16 16) u95 95),Z2205,Z2205⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7200,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z592,(R Z4768 u84 84),Z592,Z592⟩,⟨Z1440,(R Z5487 u22 22),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6422,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7378 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7687 u64 64),(R u65 Z70 65)⟩,⟨(R Z957 u23 23),(R (R Z5067 u14 14) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),Z5970,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z6694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3862,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u87 Z1181 87),(R (R Z5160 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u104 Z1985 104),Z6130,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2795,Z6912,Z2795,Z2795⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨Z1342,(R Z5351 u84 84),Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6298,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R (R Z7299 u16 16) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z615,Z4844,Z615,Z615⟩,⟨Z1510,Z5619,Z1510,Z1510⟩,⟨(R u109 Z2360 109),(R Z6464 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3397,(R Z7403 u95 95),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z7768 u64 64),(R u65 Z128 65)⟩,⟨Z996,(R (R (R Z5089 u14 14) u22 22) u78 78),Z996,Z996⟩,⟨(R Z1860 u40 40),Z6012,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u113 Z2617 113),(R Z6764 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3885,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1221,(R (R Z5186 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u104 Z2077 104),Z6178,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7027,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z505,Z4476,Z505,Z505⟩,⟨Z1383,(R Z5376 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z6342,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7320 u16 16),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,Z5656,Z1582,Z1582⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6506,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3464,(R Z7452 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7563 u64 64),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),(R Z4951 u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5721 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6604 u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1070 87),(R (R Z5126 u14 14) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1892 45),Z6058,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6793,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4138 u14 14) u78 78),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1286,Z5251,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2982,(R Z7166 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1420 60),(R Z5435 u22 22),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2309 45),Z6392,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7352 u16 16) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,Z7650,(R u1 Z42 1)⟩,⟨Z907,Z5028,Z907,Z907⟩,⟨Z1770,(R Z5792 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6648,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1137,Z1137⟩,⟨(R Z1967 u40 40),(R Z6100 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2770,(R (R Z6862 u64 64) u95 95),Z2770,Z2770⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4165 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z6274 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7236,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z597,(R Z4789 u84 84),Z597,Z597⟩,⟨(R Z1460 u84 84),(R Z5502 u22 22),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7389 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7726 u64 64),(R u1 Z89 1)⟩,⟨(R Z962 u23 23),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1818 107),Z5978,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6706 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R u87 Z1190 87),(R (R Z5166 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,Z6150,Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R (R Z6924 u16 16) u95 95),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z475,(R Z4312 u84 84),Z475,Z475⟩,⟨Z1349,(R Z5358 u84 84),Z1349,Z1349⟩,⟨(R u107 Z2233 107),Z6308,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7305 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4853,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5626,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6474,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3417,Z7418,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z157,Z3688,(R Z7826 u64 64),Z157⟩,⟨Z1000,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1000,Z1000⟩,⟨(R u104 Z1864 104),Z6020,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2641,(R Z6768 u16 16),Z2641,Z2641⟩⟩,⟨⟨Z331,(R Z3988 u84 84),Z331,Z331⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5197 u84 84),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u104 Z2084 104),Z6186,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2916,(R Z7053 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z509,Z4529,Z509,Z509⟩,⟨Z1389,(R Z5383 u84 84),Z1389,Z1389⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6350,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3234 u64 64),(R Z7327 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z773 u95 95),(R (R Z4911 u14 14) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1591,Z5663,Z1591,Z1591⟩,⟨(R u104 Z2478 104),Z6522,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3489,Z7480,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7496,(R u1 Z4 1)⟩,⟨Z809,(R (R Z4916 u14 14) u78 78),Z809,Z809⟩,⟨(R u30 Z1636 30),Z5688,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2490 49),Z6542,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z162,Z3716,(R Z7848 u64 64),Z162⟩,⟨Z1005,(R (R (R (R Z5098 u14 14) u22 22) u78 78) u120 120),Z1005,Z1005⟩,⟨(R u104 Z1874 104),Z6032,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2651,(R Z6776 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4052 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5202 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R u104 Z2096 104) u120 120),(R Z6204 u95 95),(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,⟨(R u113 Z2937 113),(R Z7063 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4572,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1401,(R (R Z5393 u84 84) u120 120),Z1401,Z1401⟩,⟨(R u107 Z2272 107),Z6360,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3248,(R Z7336 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7611 u64 64) u95 95),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5737,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6618 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3773,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1082 87),(R (R Z5131 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1924 109),Z6074,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),Z6802,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z381,(R (R Z4144 u14 14) u78 78),Z381,Z381⟩,⟨Z1302,Z5258,Z1302,Z1302⟩,⟨Z2178,(R Z6246 u16 16),Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R Z7176 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z579,(R (R Z4759 u14 14) u78 78),Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z5443 u22 22),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),Z6402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,(R (R Z7361 u16 16) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7671,(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R (R Z5060 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1775,Z5956,Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z6678,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3832,Z244,Z244⟩,⟨(R Z1145 u94 94),(R (R Z5151 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z1973 104),Z6112,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6879,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4170 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1325 30),(R Z5309 u120 120),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2221 43),(R Z6284 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u60 Z3067 60),(R Z7289 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z607,(R Z4802 u22 22),Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5594 u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3380,(R (R Z7394 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,Z7759,(R u65 Z115 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5173 u14 14) u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R Z2020 u40 40),Z6160,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2841,Z6977,Z2841,Z2841⟩⟩,⟨⟨(R Z485 u14 14),Z4436,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1358 u94 94),(R Z5367 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),Z6322,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R Z7310 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4864 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5637,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6486,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3434,(R Z7433 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,Z7520,(R u1 Z12 1)⟩,⟨Z813,Z4936,Z813,Z813⟩,⟨Z1670,(R Z5698 u120 120),Z1670,Z1670⟩,⟨(R u49 Z2496 49),Z6554,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z172,Z3735,Z172,Z172⟩,⟨Z1009,(R (R Z5117 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1879,(R Z6040 u16 16),Z1879,Z1879⟩,⟨(R (R Z2678 u84 84) u124 124),Z6780,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1267,(R Z5211 u22 22),Z1267,Z1267⟩,⟨(R (R u104 Z2100 104) u120 120),Z6216,(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,⟨(R u62 Z2952 62),Z7102,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4720 u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1410,(R Z5402 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6372 u95 95),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3262 u95 95),(R Z7341 u16 16),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z7633,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1744,Z5746,Z1744,Z1744⟩,⟨(R u113 Z2519 113),(R (R Z6626 u64 64) u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,(R (R Z5137 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1943,Z6086,Z1943,Z1943⟩,⟨Z2734,Z6819,Z2734,Z2734⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4150 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1307,(R Z5273 u120 120),Z1307,Z1307⟩,⟨Z2202,(R Z6253 u16 16),Z2202,Z2202⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7187 u16 16) u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z589,(R (R Z4763 u14 14) u78 78),Z589,Z589⟩,⟨(R u60 Z1432 60),(R (R Z5460 u22 22) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,(R (R Z7374 u16 16) u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7681 u64 64),(R u65 Z67 65)⟩,⟨Z934,(R (R Z5064 u14 14) u78 78),Z934,Z934⟩,⟨Z1781,Z5964,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6686 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3859,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1177 87),(R (R Z5157 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z1982 104),Z6120,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2790,(R Z6885 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4186 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R Z5345 u84 84),Z1336,Z1336⟩,⟨(R u43 Z2225 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3076 60),(R Z7295 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z612,(R Z4834 u120 120),Z612,Z612⟩,⟨(R u30 Z1471 30),Z5611,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6452,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3392,Z7398,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,Z7764,(R u65 Z125 65)⟩,⟨Z993,(R (R (R Z5083 u14 14) u78 78) u84 84),Z993,Z993⟩,⟨Z1853,(R Z6000 u95 95),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z6747 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z3882,Z315,Z315⟩,⟨Z1218,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1218,Z1218⟩,⟨Z2041,(R Z6170 u16 16),Z2041,Z2041⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7000 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z499,Z4448,Z499,Z499⟩,⟨Z1362,(R Z5373 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2243 43),Z6336,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7317 u16 16),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z724,Z4897,Z724,Z724⟩,⟨Z1576,(R Z5643 u120 120),Z1576,Z1576⟩,⟨(R (R Z2457 u16 16) u40 40),Z6494,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3460,Z7448,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7558,(R u65 Z21 65)⟩,⟨Z823,(R Z4942 u84 84),Z823,Z823⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5713 u120 120),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2507 113),(R Z6566 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5121 u14 14) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1883,Z6050,Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z6788,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R (R (R Z4130 u14 14) u22 22) u78 78),Z356,Z356⟩,⟨Z1281,(R Z5243 u120 120),Z1281,Z1281⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6226,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2962 60),Z7135,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4750,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1417 60),(R Z5411 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7348 u16 16),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7644 u95 95),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),Z5015,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1756,(R Z5770 u120 120),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6640,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,(R (R Z5141 u14 14) u78 78),Z1131,Z1131⟩,⟨(R Z1964 u40 40),Z6094,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2746,Z6844,Z2746,Z2746⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4156 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u30 Z1312 30),Z5292,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2206,(R (R Z6264 u16 16) u95 95),Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R Z7201 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨Z1442,(R Z5493 u22 22),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z6424,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,(R Z7381 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7695,(R u65 Z71 65)⟩,⟨(R Z958 u23 23),(R (R Z5068 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1802 43),Z5972,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),Z6696,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3863,Z276,Z276⟩,⟨(R u87 Z1184 87),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1986,Z6132,Z1986,Z1986⟩,⟨(R Z2809 u23 23),(R Z6918 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z463,Z4216,Z463,Z463⟩,⟨Z1343,(R Z5352 u84 84),Z1343,Z1343⟩,⟨(R u107 Z2229 107),Z6302,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7300 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z616,(R Z4845 u120 120),Z616,Z616⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5621 u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6466,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3399,Z7406,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R (R Z7811 u64 64) u95 95),(R u65 Z130 65)⟩,⟨Z997,(R (R (R Z5090 u14 14) u22 22) u78 78),Z997,Z997⟩,⟨Z1861,Z6014,Z1861,Z1861⟩,⟨Z2626,(R Z6765 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z325 u23 23),Z3886,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z5189 u14 14) u78 78) u120 120),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u104 Z2079 104),Z6180,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7028,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4480,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1384,(R (R Z5378 u84 84) u120 120),Z1384,Z1384⟩,⟨(R u43 Z2247 43),Z6344,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R Z7321 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4908 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z5658,Z1584,Z1584⟩,⟨(R u104 Z2475 104),Z6508,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3465,(R Z7463 u95 95),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,Z7573,(R u65 Z25 65)⟩,⟨(R Z827 u78 78),(R Z4954 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5731,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6610 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3762,Z189,Z189⟩,⟨(R u87 Z1071 87),(R (R Z5127 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1898 45),Z6060,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),Z6794,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4140 u14 14) u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1287,Z5252,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2992,(R Z7169 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4755 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,(R Z5436 u22 22),Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z6394,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7354 u16 16) u95 95),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R Z7651 u64 64),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),Z5042,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1771,(R Z5839 u120 120),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6673,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R (R Z5147 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1968,Z6102,Z1968,Z1968⟩,⟨Z2779,Z6874,Z2779,Z2779⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4166 u14 14) u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u30 Z1318 30),(R Z5299 u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2216 43),(R Z6276 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R Z7247 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z599,(R Z4791 u84 84),Z599,Z599⟩,⟨(R (R Z1461 u84 84) u124 124),Z5590,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2327 109),Z6436,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3373,(R Z7390 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,Z7728,(R u1 Z91 1)⟩,⟨(R u87 Z979 87),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1819 107),Z5980,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6708 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨(R u87 Z1193 87),(R (R Z5167 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2008,Z6152,Z2008,Z2008⟩,⟨(R u87 Z2831 87),(R Z6927 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4352 u22 22),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1353,(R Z5362 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6310,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R (R Z7306 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z633 45),Z4854,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1517 u94 94),(R Z5628 u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3418,Z7424,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3707,(R Z7831 u64 64),Z158⟩,⟨Z1001,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1001,Z1001⟩,⟨Z1866,Z6022,Z1866,Z1866⟩,⟨(R u60 Z2645 60),(R Z6769 u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u87 Z332 87),Z4005,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1229 87),(R Z5198 u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u104 Z2086 104),Z6188,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u113 Z2921 113),(R Z7056 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4537 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1390,(R Z5384 u84 84),Z1390,Z1390⟩,⟨(R u43 Z2251 43),Z6352,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3235 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z774 u95 95),(R (R Z4912 u14 14) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1594 u23 23),Z5665,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u104 Z2479 104),Z6526,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3491,(R Z7482 u64 64),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7502,(R u1 Z5 1)⟩,⟨Z810,(R (R (R Z4917 u14 14) u78 78) u120 120),Z810,Z810⟩,⟨(R (R Z1650 u16 16) u64 64),Z5692,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6550,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z163,Z3719,(R Z7850 u64 64),Z163⟩,⟨Z1006,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1006,Z1006⟩,⟨(R u104 Z1875 104),Z6034,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6777 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4064 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1254,(R Z5203 u84 84),Z1254,Z1254⟩,⟨(R u104 Z2097 104),Z6206,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2942,(R Z7064 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z525 43),(R Z4576 u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1407 u95 95),(R Z5396 u84 84),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2273 107),Z6362,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3258,(R Z7338 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,Z7625,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5738,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z6620 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R u87 Z1083 87),(R (R Z5132 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1925 109),Z6076,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4146 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1304,Z5263,Z1304,Z1304⟩,⟨Z2197,(R Z6248 u16 16),Z2197,Z2197⟩,⟨(R Z2997 u126 126),(R Z7178 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4760 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5453 u22 22),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z6404,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,(R (R Z7370 u16 16) u95 95),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R Z7672 u64 64),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),(R (R Z5061 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1778,Z5957,Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R Z1146 u94 94),(R (R Z5152 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6880 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4171 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1326 30),(R Z5342 u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2222 43),(R Z6286 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z608,(R Z4812 u22 22),Z608,Z608⟩,⟨Z1466,Z5597,Z1466,Z1466⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6446 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3382,(R Z7395 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7761,(R u65 Z116 65)⟩,⟨Z990,(R (R (R Z5080 u14 14) u78 78) u84 84),Z990,Z990⟩,⟨Z1837,Z5990,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6730 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3879,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R (R Z5174 u14 14) u78 78) u120 120),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R Z2021 u40 40),Z6162,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2844,(R Z6981 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z488,Z4438,Z488,Z488⟩,⟨(R Z1359 u94 94),(R Z5368 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2239 107),Z6330,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),(R (R Z7312 u16 16) u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4867,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z5638,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6488,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3436,Z7434,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7526,(R u1 Z18 1)⟩,⟨Z820,(R Z4939 u84 84),Z820,Z820⟩,⟨Z1671,Z5701,Z1671,Z1671⟩,⟨(R u49 Z2499 49),Z6558,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3737,Z174,Z174⟩,⟨Z1014,(R (R Z5118 u14 14) u78 78),Z1014,Z1014⟩,⟨(R u104 Z1880 104),Z6044,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6781,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z348,(R (R (R Z4126 u14 14) u78 78) u84 84),Z348,Z348⟩,⟨Z1275,(R Z5214 u22 22),Z1275,Z1275⟩,⟨(R (R u104 Z2101 104) u120 120),Z6218,(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7108,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4733 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u95 95),(R Z5403 u84 84),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2300 45),Z6374,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3263 u95 95),(R (R Z7342 u16 16) u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,Z7638,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1745,(R Z5757 u120 120),Z1745,Z1745⟩,⟨(R u113 Z2520 113),(R (R Z6628 u64 64) u95 95),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R (R Z5138 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1949,Z6088,Z1949,Z1949⟩,⟨(R u62 Z2736 62),Z6824,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z390,(R (R Z4151 u14 14) u78 78),Z390,Z390⟩,⟨(R u30 Z1308 30),Z5276,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2203,(R Z6254 u16 16),Z2203,Z2203⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7192,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1433 60),(R Z5463 u22 22),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),(R Z6418 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R (R Z7375 u16 16) u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7684 u64 64),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5065 u14 14) u78 78),Z936,Z936⟩,⟨Z1782,(R Z5966 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6688 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3860,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1178 87),(R (R Z5158 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 Z1983 104),Z6124,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2792,Z6896,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4188 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R Z5347 u84 84),Z1337,Z1337⟩,⟨(R u107 Z2226 107),Z6294,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7296 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z613,Z4838,Z613,Z613⟩,⟨(R u30 Z1473 30),Z5617,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2356 109),Z6454,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,Z7399,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R Z7765 u64 64),(R u65 Z126 65)⟩,⟨Z994,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z994,Z994⟩,⟨(R Z1858 u40 40),Z6002,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6748 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,⟨Z1219,(R (R Z5182 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2048,Z6174,Z2048,Z2048⟩,⟨(R Z2862 u64 64),(R Z7011 u95 95),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z500,(R Z4454 u120 120),Z500,Z500⟩,⟨Z1365,(R Z5374 u84 84),Z1365,Z1365⟩,⟨(R u43 Z2244 43),Z6338,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u30 Z3177 30) 62),(R Z7318 u16 16),(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4904 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,(R Z5649 u120 120),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6502 u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,Z7449,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7559,(R u65 Z22 65)⟩,⟨(R Z824 u78 78),(R Z4943 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1675 u94 94) u95 95),Z5716,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3759,Z182,Z182⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5122 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1887,Z6054,Z1887,Z1887⟩,⟨(R u49 Z2688 49),Z6790,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,(R (R (R Z4132 u14 14) u22 22) u78 78),Z359,Z359⟩,⟨Z1283,Z5247,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6228,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u62 Z2963 62),(R Z7136 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4751 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,(R (R Z5414 u84 84) u120 120),Z1418,Z1418⟩,⟨(R u45 Z2307 45),Z6388,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7349 u16 16),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7647,(R u1 Z40 1)⟩,⟨(R Z905 u22 22),(R Z5017 u120 120),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1768,Z5773,Z1768,Z1768⟩,⟨(R u49 Z2526 49),Z6642,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3825,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,(R (R Z5142 u14 14) u78 78),Z1133,Z1133⟩,⟨(R Z1965 u40 40),Z6096,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u62 Z2748 62),(R Z6847 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4160 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u30 Z1313 30),Z5293,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2212 43),(R Z6266 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7213,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z594,(R Z4787 u84 84),Z594,Z594⟩,⟨Z1445,(R Z5494 u22 22),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R (R Z7382 u16 16) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3639,(R (R Z7711 u64 64) u95 95),Z87⟩,⟨(R Z959 u23 23),(R (R (R Z5069 u14 14) u78 78) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1807,Z5974,Z1807,Z1807⟩,⟨Z2574,(R Z6698 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R u87 Z1186 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1988,(R Z6138 u95 95),Z1988,Z1988⟩,⟨(R Z2810 u23 23),(R Z6920 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z469,(R Z4272 u84 84),Z469,Z469⟩,⟨Z1347,(R Z5353 u84 84),Z1347,Z1347⟩,⟨(R u107 Z2230 107),Z6304,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7302 u16 16),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z617,Z4848,Z617,Z617⟩,⟨(R (R Z1514 u94 94) u95 95),Z5624,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2382,Z6468,Z2382,Z2382⟩,⟨Z3412,Z7408,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R Z7814 u64 64) u95 95),Z139⟩,⟨Z998,(R (R (R Z5091 u14 14) u22 22) u78 78),Z998,Z998⟩,⟨(R Z1862 u40 40),Z6016,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2628,(R Z6766 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z328,(R (R Z3978 u14 14) u78 78),Z328,Z328⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5195 u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u104 Z2080 104),Z6182,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2893,Z7029,Z2893,Z2893⟩⟩,⟨⟨(R Z507 u78 78),Z4515,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R Z5381 u84 84),Z1385,Z1385⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6346 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3229,(R Z7322 u16 16),Z3229,Z3229⟩⟩,⟨⟨Z750,(R (R Z4909 u14 14) u78 78),Z750,Z750⟩,⟨Z1585,(R Z5659 u120 120),Z1585,Z1585⟩,⟨(R u104 Z2476 104),Z6514,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3467,Z7469,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,Z7583,(R u65 Z26 65)⟩,⟨Z828,(R Z4960 u22 22),Z828,Z828⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5732,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6612 u95 95),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3763,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1072 87),(R (R Z5128 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1904 45),Z6062,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),Z6796,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4141 u14 14) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1292,Z5253,Z1292,Z1292⟩,⟨Z2155,(R Z6240 u16 16),Z2155,Z2155⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7172 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z559,(R (R Z4756 u14 14) u78 78),Z559,Z559⟩,⟨(R u60 Z1422 60),(R Z5437 u22 22),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2311 45),Z6396,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R Z7357 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R Z7662 u95 95),(R u1 Z44 1)⟩,⟨Z926,(R Z5053 u120 120),Z926,Z926⟩,⟨Z1772,Z5846,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6674,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),(R (R Z5148 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1969 u40 40),(R Z6106 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6875,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4167 u14 14) u78 78),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u30 Z1319 30),Z5302,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2217 43),(R Z6278 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),Z7255,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z602,(R Z4793 u84 84),Z602,Z602⟩,⟨(R Z1462 u124 124),Z5591,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),Z6438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,(R (R Z7391 u16 16) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R Z7732 u64 64),(R u1 Z92 1)⟩,⟨(R u87 Z980 87),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1827 107),Z5982,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2587 49),(R Z6710 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3874,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (R Z5168 u14 14) u78 78) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2015,Z6154,Z2015,Z2015⟩,⟨(R u87 Z2832 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z482 u14 14),Z4422,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1354 u94 94),(R Z5363 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2235 107),Z6312,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z7307 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4855 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1518 u95 95),Z5631,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6478,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3420,(R Z7426 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3708,Z7844,Z159⟩,⟨Z1002,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1002,Z1002⟩,⟨Z1867,Z6024,Z1867,Z1867⟩,⟨(R u60 Z2646 60),(R (R Z6771 u16 16) u95 95),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u87 Z334 87),Z4007,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1230 87),(R Z5199 u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u104 Z2088 104),Z6190,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u113 Z2924 113),(R Z7058 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4539 u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1394,(R Z5389 u84 84),Z1394,Z1394⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6354,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3236 u64 64),(R Z7332 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z4913 u14 14) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1625,(R Z5668 u120 120),Z1625,Z1625⟩,⟨Z2480,(R Z6529 u64 64),Z2480,Z2480⟩,⟨Z3493,Z7484,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7507,(R u1 Z8 1)⟩,⟨Z811,(R (R Z4920 u14 14) u78 78),Z811,Z811⟩,⟨Z1668,Z5693,Z1668,Z1668⟩,⟨(R u49 Z2492 49),Z6552,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z164,Z3722,(R Z7851 u64 64),Z164⟩,⟨Z1007,(R (R Z5115 u14 14) u78 78),Z1007,Z1007⟩,⟨(R u104 Z1876 104),Z6036,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6778 u16 16) u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4076,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1255,(R (R Z5204 u84 84) u120 120),Z1255,Z1255⟩,⟨(R (R u104 Z2098 104) u120 120),Z6208,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨Z2946,(R Z7066 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z530 43),Z4588,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1408 u95 95),(R Z5397 u84 84),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2275 107),Z6364,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3260 u95 95),(R Z7339 u16 16),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R Z7626 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z5739 u120 120),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z6622 u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,(R (R Z5133 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u109 Z1931 109),Z6082,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6805 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,(R (R Z4148 u14 14) u78 78),Z384,Z384⟩,⟨Z1305,Z5267,Z1305,Z1305⟩,⟨Z2200,(R Z6250 u16 16),Z2200,Z2200⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7180 u16 16) u95 95),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4761 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,(R Z5456 u22 22),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,(R (R Z7372 u16 16) u95 95),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z7678,(R u65 Z65 65)⟩,⟨(R Z932 u84 84),(R (R Z5062 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1779,Z5960,Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨(R Z1147 u94 94),(R (R (R Z5153 u14 14) u78 78) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1980 104),Z6116,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2787,Z6881,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4172 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,(R Z5343 u84 84),Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z6288 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7292 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z609,Z4829,Z609,Z609⟩,⟨(R u30 Z1467 30),Z5600,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2334 45),(R Z6448 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R (R Z7396 u16 16) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7762 u64 64),(R u65 Z117 65)⟩,⟨Z991,(R (R (R Z5081 u14 14) u78 78) u84 84),Z991,Z991⟩,⟨Z1840,Z5992,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z6732 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5177 u14 14) u78 78),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u104 Z2032 104),(R Z6166 u64 64),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2847,Z6987,Z2847,Z2847⟩⟩,⟨⟨Z489,Z4440,Z489,Z489⟩,⟨Z1360,(R (R Z5369 u84 84) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6332,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3153 u126 126),(R Z7315 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4870,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1573,(R Z5639 u120 120),Z1573,Z1573⟩,⟨Z2435,(R Z6490 u64 64),Z2435,Z2435⟩,⟨Z3437,Z7442,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R Z7530 u64 64),(R u65 Z19 65)⟩,⟨Z821,(R Z4940 u84 84),Z821,Z821⟩,⟨(R (R Z1672 u94 94) u95 95),Z5710,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3738,Z176,Z176⟩,⟨Z1042,(R (R Z5119 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u104 Z1881 104),Z6046,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6783,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z353,(R (R (R Z4127 u14 14) u78 78) u84 84),Z353,Z353⟩,⟨Z1276,(R Z5221 u22 22),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6220,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7117 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4738,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1412 u95 95),(R (R Z5404 u84 84) u120 120),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2301 45),Z6382,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3300,(R Z7343 u16 16),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7641,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5002,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5761,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6634,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3818,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1127,(R (R Z5139 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1950,Z6090,Z1950,Z1950⟩,⟨(R u62 Z2742 62),(R Z6828 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z391,(R (R Z4152 u14 14) u78 78),Z391,Z391⟩,⟨Z1309,Z5279,Z1309,Z1309⟩,⟨Z2204,(R Z6256 u16 16),Z2204,Z2204⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7197,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4767 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1434,(R (R Z5477 u22 22) u120 120),Z1434,Z1434⟩,⟨(R u109 Z2321 109),(R Z6420 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R (R (R Z7376 u16 16) u64 64) u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7686 u64 64),(R u65 Z69 65)⟩,⟨Z945,(R (R Z5066 u14 14) u78 78),Z945,Z945⟩,⟨Z1784,(R Z5968 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3861,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1180 87),(R (R Z5159 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u104 Z1984 104),Z6126,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2793,(R Z6900 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z455,(R Z4192 u84 84),Z455,Z455⟩,⟨Z1341,(R (R Z5348 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2227 107),Z6296,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7297 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z614,Z4839,Z614,Z614⟩,⟨(R u30 Z1475 30),Z5618,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2357 109),Z6456,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,Z7401,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7767 u64 64),(R u65 Z127 65)⟩,⟨Z995,(R (R (R Z5087 u14 14) u78 78) u84 84),Z995,Z995⟩,⟨(R Z1859 u40 40),Z6010,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2616 113),Z6762,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3884,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1220,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1220,Z1220⟩,⟨(R u104 Z2076 104),Z6176,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7017,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z501,(R Z4456 u120 120),Z501,Z501⟩,⟨Z1371,(R Z5375 u84 84),Z1371,Z1371⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6340,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u62 (R u30 Z3178 30) 62),(R (R Z7319 u16 16) u64 64),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4905 u14 14) u78 78) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,Z5653,Z1579,Z1579⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6504 u95 95),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3463,Z7451,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R Z7560 u64 64),(R u65 Z23 65)⟩,⟨(R Z825 u78 78),(R Z4946 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1676 u95 95),Z5719,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2509 113),(R Z6602 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3760,Z185,Z185⟩,⟨(R Z1068 u23 23),(R (R (R Z5123 u14 14) u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1890,Z6056,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z6792 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z365,(R (R Z4137 u14 14) u78 78),Z365,Z365⟩,⟨Z1284,Z5248,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 Z2965 62),(R Z7147 u95 95),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R Z5432 u22 22),Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6390,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7351 u16 16),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,Z7648,(R u1 Z41 1)⟩,⟨(R Z906 u22 22),Z5023,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1769,(R Z5775 u120 120),Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z6646,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,(R (R Z5143 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1966 u40 40),(R Z6098 u64 64),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2757 u22 22),(R Z6858 u95 95),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z396,(R (R Z4164 u14 14) u78 78),Z396,Z396⟩,⟨(R u30 Z1314 30),Z5297,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2213 43),(R Z6268 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),Z7233,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z596,(R Z4788 u84 84),Z596,Z596⟩,⟨Z1451,(R Z5498 u22 22),Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R Z7388 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7723,Z88⟩,⟨Z960,(R (R Z5072 u14 14) u78 78),Z960,Z960⟩,⟨(R u107 Z1815 107),Z5976,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u87 Z1187 87),(R (R Z5165 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1994,(R Z6140 u95 95),Z1994,Z1994⟩,⟨(R Z2813 u23 23),(R Z6922 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z474,(R Z4284 u84 84),Z474,Z474⟩,⟨Z1348,(R Z5356 u84 84),Z1348,Z1348⟩,⟨(R u107 Z2232 107),Z6306,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7303 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z618,Z4852,Z618,Z618⟩,⟨(R (R Z1515 u94 94) u95 95),Z5625,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6473,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3415,(R Z7410 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R (R Z7816 u64 64) u95 95),Z141⟩,⟨Z999,(R (R (R Z5092 u14 14) u22 22) u78 78),Z999,Z999⟩,⟨(R Z1863 u40 40),Z6018,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u60 Z2633 60),(R Z6767 u16 16),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z3980 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5196 u84 84),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u104 Z2082 104),Z6184,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u49 Z2902 49),(R Z7030 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4516,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1388,(R Z5382 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2249 43),(R Z6348 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3232 u64 64),(R (R Z7324 u16 16) u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4910 u14 14) u78 78),Z772,Z772⟩,⟨Z1588,Z5662,Z1588,Z1588⟩,⟨Z2477,Z6518,Z2477,Z2477⟩,⟨Z3488,Z7479,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z7586,(R u65 Z27 65)⟩,⟨(R Z829 u78 78),(R Z4961 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5733,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6614 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3764,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1076,(R (R Z5129 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u45 Z1905 45),(R Z6070 u95 95),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R Z6798 u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4142 u14 14) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1293,(R Z5254 u120 120),Z1293,Z1293⟩,⟨Z2175,(R Z6242 u16 16),Z2175,Z2175⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7173 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z565,(R (R Z4757 u14 14) u78 78),Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z5439 u22 22) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),(R Z6398 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z7358 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R (R Z7666 u64 64) u95 95),(R u1 Z45 1)⟩,⟨Z927,(R (R (R Z5057 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨Z1773,Z5856,Z1773,Z1773⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R (R Z5149 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1970 104),(R Z6108 u16 16),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6876,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z400,(R (R Z4168 u14 14) u78 78),Z400,Z400⟩,⟨(R u30 Z1320 30),(R Z5303 u120 120),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2218 43),(R Z6280 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3047 u124 124),Z7285,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z603,(R (R Z4795 u84 84) u120 120),Z603,Z603⟩,⟨(R (R Z1463 u84 84) u124 124),Z5592,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2329,Z6440,Z2329,Z2329⟩,⟨Z3376,(R Z7392 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R Z7746 u95 95),(R u1 Z100 1)⟩,⟨(R u87 Z981 87),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1828 107),Z5984,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6712 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3875,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5171 u14 14) u78 78),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R Z2017 u40 40),Z6156,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2833 87),Z6954,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z483,Z4424,Z483,Z483⟩,⟨(R Z1355 u94 94),(R Z5364 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6318 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R Z7308 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4858,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5632,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6480,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3432,Z7429,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3712,(R Z7845 u64 64),Z160⟩,⟨Z1003,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1003,Z1003⟩,⟨(R u104 Z1869 104),(R Z6026 u64 64),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2647,(R Z6774 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,⟨(R u87 Z1235 87),(R Z5200 u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u104 Z2090 104),Z6194,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u113 Z2928 113),(R (R Z7060 u16 16) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨Z1395,(R Z5390 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2269 107),Z6356,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3238,(R Z7333 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4914 u14 14) u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u30 Z1626 30),Z5671,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u104 Z2481 104),(R Z6538 u95 95),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3495,(R Z7485 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38194 ok38194)
