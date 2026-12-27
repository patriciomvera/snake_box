import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107213658325020) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 9297969747952281223198) (lf 130303739125901) (lf 130303739125901)) (node (lf 729171) (lf 9372062987713613070400) (lf 729171) (lf 729171)) (node (lf 16175177961) (lf 1310776) (lf 16175177961) (lf 16175177961))) (node (node (lf 1006739467) (lf 14227767331) (lf 1006739467) (lf 1006739467)) (node (lf 1414197357364789290) (lf 123156577386536) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1663131) (lf 122608164110348) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 11140530214) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509573) (lf 1117015865977405536) (lf 46731190509573) (lf 46731190509573)) (node (lf 6912811079) (lf 8265096202707324796972) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 15839232108) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 927847081589604380) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 131954818023496) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 8560226076996030562318) (lf 15906726059) (lf 15906726059)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 138551552344092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1360147564766478350) (lf 8265006123018195828766) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1777815) (lf 9298113886230101524552) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 1099005863165591656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887652997285959254020) (lf 17046986878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8523358271) (lf 8265042157312772997160) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 950357388916310052) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 1044938479052324906) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237127) (lf 918821190502694940) (lf 1237127) (lf 1237127)) (node (lf 99135754527527676485861384) (lf 136351522422836) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 846754804666581004) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 8707908152260916215888) (lf 3522847) (lf 3522847))) (node (node (lf 8412526037914533249156) (lf 954875276826345500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412365) (lf 139651802185806) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 801722101290909716) (lf 132507057873101) (lf 132507057873101)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (node (lf 133052920774802) (lf 8855364983772758523934) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120967257) (lf 9298239989218691383372) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 7674647265562168016932) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9961593097067773902854) (lf 1116999922857476160) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 175926223028280) (lf 9372026945722454507560) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 130856045215854) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1071960077353467954) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 237595) (lf 1134999473395925020) (lf 237595) (lf 237595)) (node (lf 5302231115) (lf 8855355988668131672116) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 9395699724) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 57728185999397) (lf 1144030862041055260) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027448521) (lf 7527172407557188288576) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007367613317292) (lf 134150351650836) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 1080971124496269356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 9372080983420424912926) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 9150666041026793046100) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 12617809956) (lf 17114783987) (lf 17114783987))) (node (node (lf 1319053) (lf 1008918479804039244) (lf 1319053) (lf 1319053)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 16375513144) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104910) (lf 1080962874132037660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130305886871749) (lf 9298276004821570879540) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803241) (lf 130851279847436) (lf 136905372803241) (lf 136905372803241)) (lf 3375433)) (node (node (lf 1053936882281627786) (lf 6641602572536254922782) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 8265069192104676802624) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 801734202898137130) (lf 1974385) (lf 1974385)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 105564055535644) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 112160789856286) (lf 15906218125) (lf 15906218125)) (node (lf 680007) (lf 8855355999663247949896) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 134153036365940) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 15033172003) (lf 11476770955) (lf 11476770955)) (node (lf 106115557138605) (lf 139649252048936) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321749) (lf 14161117196) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 12617826342) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 1144037459110920259) (lf 14295408787) (lf 14295408787)) (node (lf 15503843527) (lf 9150593961442522431532) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 9127264264) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 8707800055974254477374) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1116998268757737500) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 113263388508236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 765699907515662356) (lf 16846250155) (lf 16846250155)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 16174817453) (lf 9371810767442782191646) (lf 16174817453) (lf 16174817453)) (node (lf 1827015) (lf 9150666034429723279432) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 15973220462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136196747268) (lf 918839888039215168) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516127) (lf 8265060171711282511912) (lf 516127) (lf 516127)) (node (lf 794719) (lf 116011094556710) (lf 794719) (lf 794719)) (node (lf 1711436585663037532) (lf 12617859114) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10134659209) (lf 1080950779503951900) (lf 10134659209) (lf 10134659209)) (node (lf 128107132035269) (lf 7527136372163099492404) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 103364831576076) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 129756331606096) (lf 3309861) (lf 3309861))) (node (node (lf 92370185240710) (lf 1135019264605519900) (lf 92370185240710) (lf 92370185240710)) (node (lf 62128917192783) (lf 138552693194836) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 97866467393556) (lf 139104396091621) (lf 139104396091621)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1080971124227833896) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 8855392005370522796062) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885013) (lf 9372081008709192351820) (lf 16711885013) (lf 16711885013)) (node (lf 139104664330421) (lf 936838887815708708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13892706439) (lf 918844288233209928) (lf 13892706439) (lf 13892706439)) (node (lf 21475369016) (lf 7379508371979579588652) (lf 21475369016) (lf 21475369016)) (node (lf 8302034753247350751392) (lf 1827004) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 115457101795695841518534718) (lf 129754318340146) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86871821664394) (lf 918828887084204060) (lf 86871821664394) (lf 86871821664394)) (node (lf 13758980235) (lf 8855364995867386429492) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1062952875548573708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193)) (node (node (lf 11342766217) (lf 1144037459110920220) (lf 11342766217) (lf 11342766217)) (node (lf 123709085556937) (lf 8855337980866691924032) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 103365100175396) (lf 7584211023) (lf 7584211023)) (lf 3178869))) (node (node (node (lf 9740205152082650513412) (lf 13087703092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 7379508369780556333096) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 9372062998708729348180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 114360215797796) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1712265) (lf 1135019269370642508) (lf 1712265) (lf 1712265)) (node (lf 117111747322053) (lf 139649520484396) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1062937482117349384) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 936856487249707076) (lf 3326211) (lf 3326211))) (node (node (lf 15100813471) (lf 12885426204) (lf 15100813471) (lf 15100813471)) (node (lf 114912724033677) (lf 112163071557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 846767998940528654) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244363)) (node (node (lf 59926403964965) (lf 8264916051025648255006) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1044928582776586282) (lf 62129722695761) (lf 62129722695761)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 116559171977244) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 131951999451166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974919) (lf 7822347338732888768584) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 936856485370658884) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (node (lf 105565801316524) (lf 7822284270745919422504) (lf 105565801316524) (lf 105565801316524)) (node (lf 6241820749) (lf 1062965520469164052) (lf 6241820749) (lf 6241820749)) (node (lf 17114833147) (lf 8781695105466144456742) (lf 17114833147) (lf 17114833147))) (node (node (lf 14295670933) (lf 1144046259834699888) (lf 14295670933) (lf 14295670933)) (node (lf 57729796874309) (lf 9372062976718496792620) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1071960074534895624) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 134153170223166) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414891845003001860) (lf 927851479636181020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532684431) (lf 136353133035596) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 10738630676) (lf 68727060930667) (lf 68727060930667)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 954870333990141982) (lf 4630618117) (lf 4630618117)) (node (lf 1974465) (lf 9150485867354883948574) (lf 1974465) (lf 1974465)) (node (lf 1630359) (lf 9372081006510169096264) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 7674593222366639472676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11610988677) (lf 954870336271843392) (lf 11610988677) (lf 11610988677)) (node (lf 140200686117023) (lf 8265069178910537269288) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843423) (lf 950367285460631602) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 114360618450986) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87970997764232) (lf 11274616860) (lf 87970997764232) (lf 87970997764232)) (node (lf 128107132035209) (lf 8855301945472603127860) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 10738565132) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 130857453863016) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 1080977167783411740) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 138553498501216) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 9932570644) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 11543085091) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 8855446048566051340318) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843417) (lf 8855446074954330406990) (lf 1843417) (lf 1843417)) (node (lf 9150688575524852891828) (lf 11006312484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1171597) (lf 1080973874818842696) (lf 1171597) (lf 1171597)) (node (lf 106115624304800) (lf 8855247897879028072492) (lf 106115624304800) (lf 106115624304800)) (node (lf 843877) (lf 14161576004) (lf 843877) (lf 843877)) (node (lf 1148555360443678942) (lf 134153036005432) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164980977407000588) (lf 1116987273641295900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928820162629) (lf 8855392017465150701620) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 8707745985290935238668) (lf 136904835915977) (lf 136904835915977)) (lf 3522881)) (node (node (lf 128104447385737) (lf 1135043453861691420) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101206733) (lf 7600977398250670227520) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735759) (lf 1098968479770247204) (lf 140203907735759) (lf 140203907735759)) (lf 3408249))) (node (node (node (lf 1122437) (lf 1080971125033140276) (lf 1122437) (lf 1122437)) (node (lf 1098977826827436180) (lf 9150395800859894513704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 9372081019704308629600) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 130852890460196) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3422724115) (lf 1008922877850550356) (lf 3422724115) (lf 3422724115)) (node (lf 117111747289221) (lf 8855337969871575646252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 7010501413119470108680) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1062963873886077008) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 14227767324) (lf 1581217) (lf 1581217)) (node (lf 130305886822541) (lf 131954281152576) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 103363622928398) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457357)) (node (node (lf 11611234469) (lf 98966650126366) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138960) (lf 103366039699506) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 131952334995484) (lf 1335435) (lf 1335435)) (node (lf 7449436175) (lf 7379562407478526738462) (lf 7449436175) (lf 7449436175)) (node (lf 1777875) (lf 9371873840927309676616) (lf 1777875) (lf 1777875)) (node (lf 66528306159669) (lf 1062963872007028816) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 24740957888523) (lf 16644333688) (lf 24740957888523) (lf 24740957888523)) (node (lf 1135012671898681516) (lf 9298023796645367906344) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241755165) (lf 104464342736958) (lf 6241755165) (lf 6241755165)) (node (lf 17114816747) (lf 11408965674) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080563219) (lf 810734797835190300) (lf 2080563219) (lf 2080563219)) (node (lf 99135754527527676485877828) (lf 113261777895476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 1117002666804314140) (lf 125906229502117) (lf 125906229502117)) (node (lf 8781650092566125265038) (lf 123159127523406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 7674584206371291693076) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1116999920575774750) (lf 10000343173) (lf 10000343173)) (node (lf 98968060313746) (lf 8855355976573503766558) (lf 98968060313746) (lf 98968060313746)) (node (lf 6510288981) (lf 9150539935839179931724) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 846770199440212004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 1080971125838446656) (lf 1171471) (lf 1171471)) (node (lf 139650863194270) (lf 9150593959243499175976) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843297) (lf 116011631607876) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 936846584397103154) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118757994446984) (lf 927833887449874460) (lf 118757994446984) (lf 118757994446984)) (node (lf 8560262138234951729288) (lf 8855337974269622157364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243913) (lf 846767998806310924) (lf 62129454243913) (lf 62129454243913)) (lf 3309875)) (node (node (lf 31338833174537) (lf 1008922871206674460) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595533) (lf 139654083887216) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167084) (lf 12617678868) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244397))) (node (node (node (lf 11208351879) (lf 954857689941966892) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741415444) (lf 9150666011339979096094) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 761931) (lf 8855446078252865290324) (lf 761931) (lf 761931)) (node (lf 8523817079) (lf 1044938478649671716) (lf 8523817079) (lf 8523817079))) (node (node (lf 1712271) (lf 1135017070347386952) (lf 1712271) (lf 1712271)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 16376291444) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 936856480001851448) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 900818886352863260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947140) (lf 9371954894725486215220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 114358605185036) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 352267) (lf 7379454321087469649950) (lf 352267) (lf 352267)) (node (lf 16174948553) (lf 9150503900445091135552) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374758) (lf 103365234393126) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506553))) (node (node (node (lf 1646729) (lf 13087801408) (lf 1646729) (lf 1646729)) (node (lf 66524279119913) (lf 109962437656616) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728715) (lf 116011094310920) (lf 1728715) (lf 1728715)) (node (lf 136905708437720) (lf 846774597621006374) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 1144030864524427348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670170696942895236) (lf 9150503889449974857772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 90169080578056) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1071984267280367720) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 16912449564) (lf 303139) (lf 303139)) (node (lf 8707800064226900869260) (lf 112163608428616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 1062952875682791438) (lf 7315742763) (lf 7315742763)) (lf 3440975)) (node (node (lf 103915460059301) (lf 7600869293167915466782) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406084) (lf 9150666030031676768320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194349) (lf 104464342564920) (lf 16175194349) (lf 16175194349)) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213926793244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 9371756724247253647390) (lf 12684992677) (lf 12684992677)) (node (lf 729159) (lf 9372081002112122585152) (lf 729159) (lf 729159)) (node (lf 16175177937) (lf 104466222415934) (lf 16175177937) (lf 16175177937))) (node (node (lf 2885787659) (lf 14228414548) (lf 2885787659) (lf 2885787659)) (node (lf 1414197357364789274) (lf 131952670539816) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 2056347) (lf 950363984375562252) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 855787294433984550) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801187861) (lf 1135030264486920288) (lf 46732801187861) (lf 46732801187861)) (node (lf 13893181639) (lf 8855392013067104190508) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 846770197561163784) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 15973449838) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 954868679756480540) (lf 1368227) (lf 1368227)) (node (lf 61028331806735) (lf 136352864600136) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 114358739402766) (lf 16846282987) (lf 16846282987)) (lf 3375445))) (node (node (node (lf 1089541) (lf 139648916504604) (lf 1089541) (lf 1089541)) (node (lf 12953428137) (lf 8855301933377975222302) (lf 12953428137) (lf 12953428137)) (node (lf 1728711) (lf 9371900862525073948744) (lf 1728711) (lf 1728711)) (node (lf 66528306044981) (lf 15570567272) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887797112474035109892) (lf 17047249022) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362592287) (lf 8855337967672552390696) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 116009483042852) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065756252) (lf 1062952877561839658) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10671546515) (lf 927828389891653660) (lf 10671546515) (lf 10671546515)) (node (lf 114912455614661) (lf 138550545711156) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118569510) (lf 81373255860236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178789) (lf 8781695128555888640080) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 1008918473160097820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62127843434573) (lf 123159530176596) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639757) (lf 846774596413046804) (lf 139104127639757) (lf 139104127639757)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 9150512888952648220702) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 9372026965513663807564) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 9002812838871671652388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671480971) (lf 1135012670153392192) (lf 10671480971) (lf 10671480971)) (node (lf 175926223028280) (lf 9298275998224501112872) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 134154580099188) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 1098981675117740082) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253979) (lf 1144006672784883740) (lf 253979) (lf 253979)) (node (lf 99740291179273090748661770) (lf 9150503893848021368884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 882808890453426188) (lf 62129453998121) (lf 62129453998121)) (lf 3522875)) (node (node (lf 57727112224777) (lf 1080987063388209180) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353743) (lf 7600959383852160712768) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 1122313) (lf 1116999921515298860) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 94569274638376) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007691) (lf 9298239993616737894484) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 8560145024297365651492) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071629) (lf 1080976073842098252) (lf 14027071629) (lf 14027071629)) (node (lf 97926681079912863791333380) (lf 131952938975276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 765699906710355976) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 936853188714823742) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843072142) (lf 1116991671687872540) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713566560397) (lf 9372062981116543303732) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 10738581518) (lf 132506789159081) (lf 132506789159081)) (lf 3408201)) (node (node (lf 128654337392778) (lf 94568603549726) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 93469226237994) (lf 62129856946281) (lf 62129856946281)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 107215269134364) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 113260301500446) (lf 103915460010125) (lf 103915460010125)) (node (lf 974931) (lf 9150503904843137646664) (lf 974931) (lf 974931)) (node (lf 16846332147) (lf 1540256) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (node (lf 139101174472885) (lf 7379562412976084877352) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321741) (lf 950349691261059092) (lf 6510321741) (lf 6510321741)) (node (lf 8523833451) (lf 8560226090190170095654) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136283283) (lf 1144037463741677664) (lf 117110136283283) (lf 117110136283283)) (node (lf 13893165191) (lf 9371954890327439704108) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 882808890184990728) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 8781587032269226901566) (lf 3293461) (lf 3293461))) (node (node (lf 29140078370853) (lf 1135012667535654940) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929432590) (lf 116561923440716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 87970862792724) (lf 15772246187) (lf 15772246187)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 1974445) (lf 7600959365160463040542) (lf 1974445) (lf 1974445)) (node (lf 2023647) (lf 9298239987019668127816) (lf 2023647) (lf 2023647)) (node (lf 112434528969722038816768052) (lf 16375873652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887797121271134789636) (lf 918841539252813888) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1040447) (lf 8855355982071061905448) (lf 1040447) (lf 1040447)) (node (lf 778319) (lf 122608164356138) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 7674728333653995716650) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805764233) (lf 1116979577059786780) (lf 10805764233) (lf 10805764233)) (node (lf 128107668906181) (lf 7600923348458071916596) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 882793497290637324) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 130855843250256) (lf 3326245) (lf 3326245))) (node (node (lf 126455112851618) (lf 1144026463994478620) (lf 126455112851618) (lf 126455112851618)) (node (lf 53331750395977) (lf 139652204838996) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 103364025581588) (lf 139104396091597) (lf 139104396091597)) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 1116999921246863400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 9150539910550412492830) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 8855392031758801862734) (lf 1777877) (lf 1777877)) (node (lf 9298276040563618513108) (lf 1044925280483213348) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892837519) (lf 927851487487967304) (lf 13892837519) (lf 13892837519)) (node (lf 12953575613) (lf 7527082324569524437036) (lf 12953575613) (lf 12953575613)) (node (lf 1013431976714764448) (lf 1062972120357503038) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204578889967) (lf 134152364916786) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10478164980977407000588) (lf 954857684640038940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893197963) (lf 9150512901047276126260) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 1071960074803331084) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440961)) (node (node (lf 15637749927) (lf 1117024657037197340) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 9150485886046581620800) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735119) (lf 855774099891798052) (lf 8523735119) (lf 8523735119)) (lf 3277173))) (node (node (node (lf 1122439) (lf 864790095440904244) (lf 1122439) (lf 1122439)) (node (lf 846776247694688404) (lf 7822230227550390878248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 9372081013107238862932) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 8781695104366632828964) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1712289) (lf 1144026468625399884) (lf 1712289) (lf 1712289)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1044942878306795588) (lf 3350935) (lf 3350935))) (node (node (lf 12953329823) (lf 13422362652) (lf 12953329823) (lf 12953329823)) (node (lf 130306155323533) (lf 113262583201856) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 846770197963816974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342667)) (node (node (lf 59926403964941) (lf 8855211861385427648542) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1062942981286101034) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 116561319460892) (lf 1335431) (lf 1335431)) (node (lf 4228210727) (lf 136350046027806) (lf 4228210727) (lf 4228210727)) (node (lf 581655) (lf 8265069196502723313736) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 1062957274937262148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (node (lf 138551351550132) (lf 8265006128515753967656) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389369941) (lf 14161182740) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 129753513033766) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136283269) (lf 1135043458626453624) (lf 117110136283269) (lf 117110136283269)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 12617580552) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 8560226106682844512324) (lf 3473693) (lf 3473693))) (node (node (lf 99517413531813) (lf 954873077803057180) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297862) (lf 138552156323916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 6567779561946705330196) (lf 68727060930637) (lf 68727060930637)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1008895937332641822) (lf 4630683653) (lf 4630683653)) (node (lf 131954281644200) (lf 9298059819944828796958) (lf 131954281644200) (lf 131954281644200)) (node (lf 2023575) (lf 8265069198701746569292) (lf 2023575) (lf 2023575)) (node (lf 136905641320629) (lf 8560036937906308562980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13758472325) (lf 1008911880586788928) (lf 13758472325) (lf 13758472325)) (node (lf 12886466718) (lf 8855392010868080934952) (lf 12886466718) (lf 12886466718)) (node (lf 1827023) (lf 1062965522482430002) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 127554758180906) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972865490509791368) (lf 864783491727163420) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8560262142083443769540) (lf 9150449850652492824628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 846766899294666764) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 134155988795496) (lf 3522863) (lf 3522863))) (node (node (lf 31338833174565) (lf 1117005965339246620) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716465226540220488) (lf 139653010145376) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 130307497500845) (lf 855787293226024980) (lf 130307497500845) (lf 130307497500845)) (lf 3211625))) (node (node (node (lf 2617368583) (lf 11544059948) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 9150593953745941037086) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885001) (lf 9150593980134220103758) (lf 16711885001) (lf 16711885001)) (node (lf 9298262528114529304756) (lf 855787294299766820) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171593) (lf 1117002669690388552) (lf 1171593) (lf 1171593)) (node (lf 1597507) (lf 9150395803058917769260) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 13959323728) (lf 942183) (lf 942183)) (node (lf 1148555360443547838) (lf 1540152) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302559) (lf 1144008871808172060) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 9298113875234985246772) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 107761535320076) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)) (node (node (lf 15637749897) (lf 1144050653250650140) (lf 15637749897) (lf 15637749897)) (node (lf 16174948557) (lf 7822338327135587500096) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 11007164452) (lf 140203773485263) (lf 140203773485263)) (lf 3424633))) (node (node (node (lf 11342520453) (lf 1116999922052169780) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319459988) (lf 9297969753449839362088) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827019) (lf 9298276037806919712880) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 134151425392676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403094675) (lf 1080980471888609364) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172896167502018) (lf 9150485875051465343020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 1071971073140834384) (lf 3227913) (lf 3227913))) (node (node (lf 1843361) (lf 15033171996) (lf 1843361) (lf 1843361)) (node (lf 130306960629901) (lf 136352327729216) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 855787292823371790) (lf 1925227) (lf 1925227)) (lf 3490125)) (node (node (lf 12684992683) (lf 7084360459103108497438) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726246480931749908) (lf 8855446067257749012544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792527921232) (lf 855781796473192498) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 131954482479132) (lf 1597579) (lf 1597579)) (node (lf 7449403407) (lf 7527136360068471586846) (lf 7449403407) (lf 7449403407)) (node (lf 1827033) (lf 8265096218100487585864) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 13959954512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42333143932939) (lf 16644595832) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564735) (lf 7527172394363048755240) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 127554087092307) (lf 8389369885) (lf 8389369885)) (node (lf 1144052860663513322) (lf 855787294702420010) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 2080563207) (lf 10603446300) (lf 2080563207) (lf 2080563207)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159))) (node (node (lf 6641602578041397330052) (lf 1135017065582231580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 9002749779680795328532) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1134996726899245086) (lf 11074084997) (lf 11074084997)) (node (lf 133052988022946) (lf 9150503881753393463326) (lf 133052988022946) (lf 133052988022946)) (node (lf 5973385289) (lf 8855446073854818779212) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 93469494558756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080497675) (lf 1116998268757737507) (lf 2080497675) (lf 2080497675)) (node (lf 17047216286) (lf 9298167911833444024360) (lf 17047216286) (lf 17047216286)) (node (lf 12986944728738600517712) (lf 116012436914256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1098976173398360114) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118757994430600) (lf 1008898681950502940) (lf 118757994430600) (lf 118757994430600)) (node (lf 8560262142083443769480) (lf 9150485879449511854132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755017) (lf 846770197829599244) (lf 66527500755017) (lf 66527500755017)) (lf 3522869)) (node (node (lf 57728185999399) (lf 1080980466318344220) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448525) (lf 138555109113976) (lf 14027448525) (lf 14027448525)) (node (lf 8855504637150434525356) (lf 8707800032884510294036) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 954870334929666092) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995749) (lf 9298239963929923944478) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 1062952877159186468) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805682313) (lf 1144024269602144328) (lf 10805682313) (lf 10805682313)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 720652915320127496) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 13153894456) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 918833285130780700) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344237589254090412032012) (lf 9150666023434607001652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 8707908114877520871436) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)) (node (node (lf 94569476931722) (lf 8855193846986918133790) (lf 94569476931722) (lf 94569476931722)) (node (lf 16175079633) (lf 9298077853035035983936) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796814) (lf 1044926383753330726) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3187075))) (node (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (node (lf 66524816023593) (lf 112161460944936) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 950340894631034892) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 103365233541158) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 8412670172895966150788) (lf 9371864818334892130348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 747672308692598792) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 15570796648) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 17046683676) (lf 319523) (lf 319523)) (node (lf 8707854109071898132620) (lf 113263120072776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1071960074937548814) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 95119232770189) (lf 7822230222052832739358) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117540287063797563540) (lf 9298239982621621616704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 127554087092280) (lf 132507192074449) (lf 132507192074449)) (lf 136352529055779))))) (node (node (node (node (node (lf 1106053) (lf 1335324) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 105563719991326) (lf 11611185293) (lf 11611185293)) (node (lf 974937) (lf 7600977402648716738632) (lf 974937) (lf 974937)) (node (lf 16175145169) (lf 127555966599272) (lf 16175145169) (lf 16175145169))) (node (node (lf 5033271307) (lf 14227767363) (lf 5033271307) (lf 5033271307)) (node (lf 1414197357364723738) (lf 136350717116456) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 9224371956932425629850) (lf 1004407179904008204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615731) (lf 1044938478783889446) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981059645083369476) (lf 1144037459110920227) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15503794375) (lf 9150539918246993887276) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1044909887320424456) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 16376103028) (lf 3211535) (lf 3211535))) (node (node (lf 1400995) (lf 1008911876090232860) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 138551887888456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 129751902421006) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 872488965) (lf 139651063988252) (lf 872488965) (lf 872488965)) (node (lf 1417385) (lf 9150449838557864919070) (lf 1417385) (lf 1417385)) (node (lf 2023635) (lf 8855446071655795523656) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 1099008062188847212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887797121270128132100) (lf 900825489529700416) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523358271) (lf 9298059825442386935848) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 122608164306980) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690716) (lf 1071960076816597034) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671546503) (lf 954849988058529820) (lf 10671546503) (lf 10671546503)) (node (lf 128106595147973) (lf 139650057355316) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 747685508469276684) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 127557308317776) (lf 3195173) (lf 3195173))) (node (node (lf 6912548903) (lf 1080976068271767580) (lf 6912548903) (lf 6912548903)) (node (lf 53331750412361) (lf 131955623329876) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 7674647256766074994708) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 900827139132686376) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 9371873817837565493278) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272277) (lf 9298276018015710412876) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 97867541135396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706443) (lf 1135014321366990912) (lf 13892706443) (lf 13892706443)) (node (lf 21475369022) (lf 9372080988917983051816) (lf 21475369022) (lf 21475369022)) (node (lf 123709622460577) (lf 1540179) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 12617924658) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579283) (lf 810742494416699420) (lf 10671579283) (lf 10671579283)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 936852085981970444) (lf 66527500509225) (lf 66527500509225)) (lf 3350935)) (node (node (lf 57728185999369) (lf 1117015860944044060) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206735) (lf 7822320312737077985344) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574799) (lf 765702107344224292) (lf 69826572574799) (lf 69826572574799)) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 1135014320024813612) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702859460773) (lf 9150359772062875484200) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 9372026969911710318676) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 104464611000356) (lf 2039929) (lf 2039929))) (node (node (lf 1712269) (lf 1117004870861127756) (lf 1712269) (lf 1712269)) (node (lf 97926681115941660810297348) (lf 136350985551916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 103364831543304) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1071961177536184382) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 1135006070465789980) (lf 1319071) (lf 1319071)) (node (lf 130305886871693) (lf 9372080995515052818484) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 846766899428884494) (lf 136904835670185) (lf 136904835670185)) (lf 3424585)) (node (node (lf 1417261) (lf 7527046288075924013086) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 9150512907644345892928) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 103365502828586) (lf 62129856946257) (lf 62129856946257)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 109964249595932) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 679959) (lf 9298077857433082495048) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 1071961175657136190) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403045515) (lf 15033172035) (lf 10403045515) (lf 10403045515)) (node (lf 139101174472877) (lf 7527136365566029725736) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389402717) (lf 116011094409236) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 8781587019075087368230) (lf 1040507) (lf 1040507))) (node (node (lf 12147925125) (lf 1117024662070427760) (lf 12147925125) (lf 12147925125)) (node (lf 8486430125394151096454) (lf 9150666019036560490540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 936852085713534984) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 114361960628286) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044227608610) (lf 1144019866924613660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 131405666967751) (lf 123158993305676) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 103364831641620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 878307491057238046) (lf 1409392645) (lf 1409392645)) (node (lf 1581225) (lf 7822320294045380313118) (lf 1581225) (lf 1581225)) (node (lf 1826967) (lf 9298276015816687157320) (lf 1826967) (lf 1826967)) (node (lf 112434676557187076642734132) (lf 747687701855387684) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11610988683) (lf 927847087293972544) (lf 11610988683) (lf 11610988683)) (node (lf 8523341855) (lf 9150503887250951602216) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 14161362986) (lf 1040479) (lf 1040479)) (node (lf 139105067245757) (lf 8707800044979138199594) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805747849) (lf 1134993975837704220) (lf 10805747849) (lf 10805747849)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1044923083876270092) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 134154378182736) (lf 3162407) (lf 3162407))) (node (node (lf 1035920284480454790) (lf 954876376337989660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418185) (lf 131956428636256) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 936830091722686484) (lf 132507057627309) (lf 132507057627309)) (lf 3309923))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 9298113863140357341214) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272265) (lf 9150539936938691559502) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513076) (lf 1071946878650089508) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722761) (lf 954873085252239432) (lf 9597722761) (lf 9597722761)) (node (lf 12953575585) (lf 7822230229749414133804) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976714698912) (lf 1098994320709419076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204578824383) (lf 104466221613112) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1279072873654468628) (lf 1008900880973791260) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1679437) (lf 9298086853637220974644) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 1098981672567603212) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473729)) (node (node (lf 11342749833) (lf 1135039055815114780) (lf 11342749833) (lf 11342749833)) (node (lf 14027432137) (lf 9298059838636526469184) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735787) (lf 1044925284241702948) (lf 140203907735787) (lf 140203907735787)) (lf 3252619))) (node (node (node (lf 11342520455) (lf 954870335466537012) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675319574692) (lf 8264952085320225423400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 9150666047623862812768) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 127554355527716) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 936836692953890952) (lf 1008919579315667022) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 738665109437841416) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 13154877508) (lf 3514795) (lf 3514795))) (node (node (lf 15100813471) (lf 13690830876) (lf 15100813471) (lf 15100813471)) (node (lf 130306960629957) (lf 116561118134336) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 93468018163726) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437)) (node (node (lf 59926403915789) (lf 9150359766565317345310) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171752) (lf 1098971778305130538) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 123156241842204) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 138549069316126) (lf 2886000655) (lf 2886000655)) (node (lf 974871) (lf 8855365006862502707272) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 13154648132) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138551351550124) (lf 8855301938875533361192) (lf 138551351550124) (lf 138551351550124)) (node (lf 6241820701) (lf 14161510560) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 97867943788586) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087049461892) (lf 1144050657881211000) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 8560145008904202862600) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 8707800059272789360708) (lf 3490077) (lf 3490077))) (node (node (lf 99517145063557) (lf 1008916274136809500) (lf 99517145063557) (lf 99517145063557)) (node (lf 8191291231262545068174) (lf 139651667968076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 738671706507608084) (lf 68727060930605) (lf 68727060930605)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 1080953531370700830) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 9371846796239801221150) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 8855365009061525962828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 8781397866791225835556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13758734477) (lf 1008913531800387648) (lf 13758734477) (lf 13758734477)) (node (lf 17047224511) (lf 9371900844932887904296) (lf 17047224511) (lf 17047224511)) (node (lf 2089183) (lf 14161510456) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703804) (lf 129753781469226) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118757994446996) (lf 900812289282998300) (lf 118757994446996) (lf 118757994446996)) (node (lf 7969930299079227113608) (lf 9298023803242437673012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 7231862344203410636812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 130857722298476) (lf 3162419) (lf 3162419))) (node (node (lf 22542605918217) (lf 1135020364117164060) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 136355548954736) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127393965) (lf 1062952876085444628) (lf 139104127393965) (lf 139104127393965)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 9298167906335885885470) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777865) (lf 9298276019115222040654) (lf 1777865) (lf 1777865)) (node (lf 9298276040562678857908) (lf 882808892064038948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14026924169) (lf 1117002671837872200) (lf 14026924169) (lf 14026924169)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1099008065611399276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 936853181466918968) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 12080021532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 59928820162573) (lf 9371900851529957670964) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 8560226075896518934540) (lf 128108608430249) (lf 128108608430249)) (lf 3178821)) (node (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 8265060184905422045248) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 765703206855852070) (lf 140203773452495) (lf 140203773452495)) (lf 3449251))) (node (node (node (lf 13490004101) (lf 1135014320561684532) (lf 13490004101) (lf 13490004101)) (node (lf 35737953542185) (lf 9371756729744811786280) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 9372081028500401651824) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933528) (lf 846770199574429734) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 1117009268907638868) (lf 12013707411) (lf 12013707411)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 13960183888) (lf 3293449) (lf 3293449))) (node (node (lf 15101075617) (lf 16107044892) (lf 15101075617) (lf 15101075617)) (node (lf 8707854109071898132676) (lf 138551351017536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 882808890587643918) (lf 7449976939) (lf 7449976939)) (lf 3359055)) (node (node (lf 11611234445) (lf 7379508364282998194206) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206549) (lf 9298167925027583557696) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 11946688562) (lf 132507192107241) (lf 132507192107241)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 136352529055772) (lf 1335443) (lf 1335443)) (node (lf 7449600015) (lf 7600923336363444011038) (lf 7449600015) (lf 7449600015)) (node (lf 1777863) (lf 8855392028460266979400) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 1062977066146562152) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740957888517) (lf 16912769148) (lf 24740957888517) (lf 24740957888517)) (node (lf 532543) (lf 7600959370658021179432) (lf 532543) (lf 532543)) (node (lf 15101305045) (lf 130852622024787) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 882808892466692138) (lf 2072701) (lf 2072701))) (node (node (lf 1237139) (lf 864777994168942620) (lf 1237139) (lf 1237139)) (node (lf 99135754527523827993837576) (lf 123157382692916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 130855037943876) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113757855906) (lf 1144024264971190300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 136353267253326) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 90169885884436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1144003926154002462) (lf 13221568645) (lf 13221568645)) (node (lf 1089970077883973778) (lf 9298077834343338311710) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901717) (lf 9298167931624653324364) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028021) (lf 801730897383931940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080497671) (lf 1116998271643877440) (lf 2080497671) (lf 2080497671)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 127557510332520) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139544861982818492) (lf 11945836594) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1269787) (lf 1080956277062172700) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443753096) (lf 9298059832039456702516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227529) (lf 7674611223571009454092) (lf 62129454227529) (lf 62129454227529)) (lf 3359035)) (node (node (lf 57727112241161) (lf 1117009263874179100) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573321) (lf 139654620758136) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 127553281785876) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342701))) (node (node (node (lf 11208417415) (lf 1008900885470511148) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 9372026940224896368670) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 9298167936022699835476) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 1071960076413943844) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155209) (lf 927853686511222860) (lf 1155209) (lf 1155209)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 846753704886501384) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 15570108472) (lf 3227907) (lf 3227907))) (node (node (lf 8191075032088930599054) (lf 927840484519739420) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827939109294114947084) (lf 9298239976024551850036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 127552744914956) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)) (node (node (lf 128654404575394) (lf 9150341752166807830558) (lf 128654404575394) (lf 128654404575394)) (node (lf 8855446076609906966728) (lf 9371864829330008408128) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374734) (lf 1062940782262845478) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3219847))) (node (node (node (lf 13490266249) (lf 13691805772) (lf 13490266249) (lf 13490266249)) (node (lf 4228276267) (lf 113260972589096) (lf 4228276267) (lf 4228276267)) (node (lf 1728667) (lf 950357387305697292) (lf 1728667) (lf 1728667)) (node (lf 136905708339416) (lf 1044926379994841126) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46731190509587) (lf 1080987066810892384) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630279) (lf 8265069181109560524844) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 1071986466303623276) (lf 3244301) (lf 3244301))) (node (node (lf 352291) (lf 900825483422728220) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 116561655005256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 1098981672701820942) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 103915460059277) (lf 8855247890182446678046) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002018649834406036) (lf 9372026958916594040896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194345) (lf 129753110380600) (lf 16175194345) (lf 16175194345)) (lf 89620801110044))))) (node (node (node (node (node (lf 1138821) (lf 1597468) (lf 1138821) (lf 1138821)) (node (lf 15906218149) (lf 109961766567966) (lf 15906218149) (lf 15906218149)) (node (lf 729111) (lf 8265060189303468556360) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 129754989854828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532353863706) (lf 138549740404776) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810525) (lf 1098994316951322636) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 1071960076548161574) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147925139) (lf 1144037461594194016) (lf 12147925139) (lf 12147925139)) (node (lf 13490512007) (lf 8855446056262632734764) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1071931485487300616) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 107764890763326) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 1080969471201902620) (lf 1466531) (lf 1466531)) (node (lf 100948774286038799349235726) (lf 139651399532616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 738678309751390228) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 1581229) (lf 9298023791147809767454) (lf 1581229) (lf 1581229)) (node (lf 1728663) (lf 9150593976835685220424) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 15839002732) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9887797121271134789642) (lf 900827140743299136) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 69823350956063) (lf 9371846801737359360040) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 1004407181514620964) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1098981674580869162) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805764245) (lf 1008893184392282140) (lf 10805764245) (lf 10805764245)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 765699906978791436) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 9003074071839315427408) (lf 3227941) (lf 3227941))) (node (node (lf 10847144904496058220550) (lf 1117004865827602460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434569) (lf 136353669906516) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 9002812830075578630164) (lf 130307900154029) (lf 130307900154029)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1008898686447255592) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 8265096195010743402526) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368585) (lf 9372062994310682837068) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 103365099323428) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480967) (lf 1144021520621748288) (lf 10671480967) (lf 10671480967)) (node (lf 175926223028280) (lf 98967589650476) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 1728700) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884494345342271550) (lf 104465550524466) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579275) (lf 11543085084) (lf 10671579275) (lf 10671579275)) (node (lf 15772262603) (lf 9371864822732938641460) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 1044938477039058956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375425)) (node (node (lf 11342766245) (lf 1135030259721961500) (lf 11342766245) (lf 11342766245)) (node (lf 16174948559) (lf 8265042170506912530496) (lf 16174948559) (lf 16174948559)) (node (lf 8523751535) (lf 90170691354660) (lf 8523751535) (lf 8523751535)) (lf 3506545))) (node (node (node (lf 9740205152082650513412) (lf 12080930868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460757) (lf 98967321215016) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007643) (lf 9298276022413756923988) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 8560226089090658467876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319049) (lf 1135019267223158860) (lf 1319049) (lf 1319049)) (node (lf 97926681115943859833552900) (lf 138550008840236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1044923083607834632) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 12752224318) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 1144013269854748700) (lf 12953329823) (lf 12953329823)) (node (lf 130306155323589) (lf 109964048269376) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 90169483231246) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457353)) (node (node (lf 24741897609229) (lf 7822194193255813709854) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 9371873836529263165504) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 882798996190953514) (lf 62129856913489) (lf 62129856913489)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 112163272884252) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 778263) (lf 9371864833728054919240) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 12751994942) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 139100905971885) (lf 7600923341861002149928) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321693) (lf 950367283447365652) (lf 6510321693) (lf 6510321693)) (node (lf 1007731) (lf 114360350015526) (lf 1007731) (lf 1007731))) (node (node (lf 14295408773) (lf 1135039060579942512) (lf 14295408773) (lf 14295408773)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1044938476770623496) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 130854635290686) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 918844280247222300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967695) (lf 131955086458956) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1098966279941685268) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 900827138461597726) (lf 2483134469) (lf 2483134469)) (node (lf 1974441) (lf 8855337962174994251806) (lf 1974441) (lf 1974441)) (node (lf 2023623) (lf 9372062992111659581512) (lf 2023623) (lf 2023623)) (node (lf 139104933028083) (lf 846768000416923684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472331) (lf 954868685058244672) (lf 13758472331) (lf 13758472331)) (node (lf 8523341855) (lf 9298077839840896450600) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 116011094655026) (lf 778271) (lf 778271)) (node (lf 139104664527037) (lf 8781587021274110623786) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14563942537) (lf 1144001175226662940) (lf 14563942537) (lf 14563942537)) (node (lf 128107668971721) (lf 8265006135112823734324) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1062937482385784844) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 129757942218856) (lf 3457325) (lf 3457325))) (node (node (lf 126455045701766) (lf 1008919572671741980) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192781) (lf 136354475212896) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 1098959680723943444) (lf 139104127590605) (lf 139104127590605)) (lf 3539303))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 9371900839435329765406) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950553) (lf 9371900865823608832078) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618382004) (lf 1098968476816965668) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10805698701) (lf 1008916280780783688) (lf 10805698701) (lf 10805698701)) (node (lf 12953559201) (lf 8264952087519248678956) (lf 12953559201) (lf 12953559201)) (node (lf 1013431976446263456) (lf 13154017348) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204310388927) (lf 130854501072952) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279072873654468620) (lf 1080958476085461020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 59928551710733) (lf 8265096207105371308084) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803303) (lf 12617613324) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 15637749925) (lf 1144046255204073500) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1062939682751217700) (lf 140203907735783) (lf 140203907735783)) (lf 3375481))) (node (node (node (lf 13490004103) (lf 1008913530995081268) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675319574676) (lf 8855247895680004816936) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 9298240000213807661152) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 129753378816036) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1543675923) (lf 1135020366734786638) (lf 1543675923) (lf 1543675923)) (node (lf 125908377247941) (lf 8265042159511796252716) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 846766899026231304) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1044949475376562256) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 13825064988) (lf 123708011454623) (lf 123708011454623)) (node (lf 121509793800333) (lf 123158187999296) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 846774596010393614) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391821)) (node (node (lf 1351139264859291660) (lf 9371720695450234617886) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171728) (lf 11409817642) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 123158389325852) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 139648580960286) (lf 7449436199) (lf 7449436199)) (node (lf 103367511432038938879508502) (lf 9298086864632337252424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867123) (lf 1044949473497514064) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (node (lf 138551150149804) (lf 9150449844055423057960) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 14966816928) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 103365501976618) (lf 17114816755) (lf 17114816755))) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 114362363281476) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 1080973869248479260) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092566125297806) (lf 116562057658446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 846766899831537684) (lf 62129722466349) (lf 62129722466349)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 1080971123556745246) (lf 9463472261) (lf 9463472261)) (node (lf 11289920812058490978322) (lf 8265060166213724373022) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777753) (lf 9150512914241415659596) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 91270471270436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891447050372) (lf 1080969474624847936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 139650863194270) (lf 8855446054063609479208) (lf 139650863194270) (lf 139650863194270)) (node (lf 1826975) (lf 1728568) (lf 1826975) (lf 1826975)) (node (lf 1139548161054572732) (lf 130853293113386) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118757323341960) (lf 918826688060915740) (lf 118757323341960) (lf 118757323341960)) (node (lf 8560226109437932765320) (lf 9371810779537410097204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 134156257230956) (lf 3227955) (lf 3227955))) (node (node (lf 57727112241189) (lf 1144027563506122780) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573325) (lf 138554572243056) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167116) (lf 1098981673104474132) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 918841537910636588) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040025) (lf 9372081009808703979598) (lf 2040025) (lf 2040025)) (node (lf 2023543) (lf 936852087592583204) (lf 2023543) (lf 2023543))) (node (node (lf 1319055) (lf 1135017068199903304) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 15839420524) (lf 1892581) (lf 1892581)) (node (lf 1148553160883421374) (lf 12751192120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613777399830) (lf 864790088797028380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551661581) (lf 8855446060660679245876) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 8707800028486463782924) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 368683) (lf 92369580261406) (lf 368683) (lf 368683)) (node (lf 15101206729) (lf 8855355995265201438784) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017742) (lf 91270202982438) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473785))) (node (node (node (lf 1384585) (lf 12886237248) (lf 1384585) (lf 1384585)) (node (lf 66524816023605) (lf 105564391079976) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 9372081032898448162936) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 93469628776486) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013723795) (lf 1135023667417153620) (lf 12013723795) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1062977068025610344) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 16643981340) (lf 15101075617) (lf 15101075617)) (node (lf 8117504253868195217548) (lf 139650862661696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 1044938477173276686) (lf 7315742795) (lf 7315742795)) (lf 3408207)) (node (node (lf 15906218155) (lf 7527082316872943042590) (lf 15906218155) (lf 15906218155)) (node (lf 134704470204565) (lf 9371954901322555981888) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 12617777208) (lf 132507192107217) (lf 132507192107217)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 138549404860444) (lf 1597587) (lf 1597587)) (node (lf 1360147564766511118) (lf 7822284265248361283614) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 2023641) (lf 9150539933640156676168) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 1071984265401319528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217805837) (lf 16913031292) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 1310803) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 936852087995236394) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302679) (lf 900806791724777500) (lf 1302679) (lf 1302679)) (node (lf 99135754527527676485877768) (lf 131953475846196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 130851011411976) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 134153572876356) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 927853678659469340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523156041) (lf 138552290541646) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 846770198366470164) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 1144021518340046878) (lf 10000375941) (lf 10000375941)) (node (lf 1089970077883973778) (lf 7822347315643144585246) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288969) (lf 9150666036628746534988) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 846774597486788644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301854223) (lf 1116998268757762112) (lf 5301854223) (lf 5301854223)) (node (lf 175926223028280) (lf 9298239969427482083368) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 129757338894444) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 855787295239290930) (lf 2089087) (lf 2089087))) (node (node (lf 2080612379) (lf 1116985074618007580) (lf 2080612379) (lf 2080612379)) (node (lf 1663051) (lf 9371846808334429126708) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 93467883945996) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 31338833158153) (lf 1135023662652096540) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178595529) (lf 139654889193596) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 129752305074196) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 1008913530458210348) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 9298275992726942973982) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 9371954912317672259668) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 1098981674178215972) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026907785) (lf 954875284275494988) (lf 14026907785) (lf 14026907785)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 15838576696) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 1008905279020367900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114897932) (lf 9372026952319524274228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 129751768203276) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 1053936882281627786) (lf 9297915704756752678942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 696403) (lf 7822347334334842257472) (lf 696403) (lf 696403)) (node (lf 1144046262788341966) (lf 11141382182) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3375485))) (node (node (node (lf 1138699) (lf 13826023502) (lf 1138699) (lf 1138699)) (node (lf 1414164371210584090) (lf 116559507521576) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 2056395) (lf 116011094343692) (lf 2056395) (lf 2056395)) (node (lf 136905574121688) (lf 1071947978161717286) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 29139004465157) (lf 1080987068958376032) (lf 29139004465157) (lf 29139004465157)) (node (lf 5302198343) (lf 9150512896649229615148) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 8781397851398063046664) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 1099008064067895404) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 918839882200645660) (lf 417827) (lf 417827)) (node (lf 8707854109071898083468) (lf 123158724870216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 12617629710) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 130304812884139) (lf 9150395795362336374814) (lf 130304812884139) (lf 130304812884139)) (node (lf 9002984002601856041108) (lf 9298276011418640646208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194321) (lf 134151156957240) (lf 16175194321) (lf 16175194321)) (lf 107212987154460))))))
set_option maxRecDepth 524288 in
private def p30326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421e32484a50d6d4216310866ca107110424784bea103164c29f8f2ea0ff1b0c80384bea0fb0f6c266507b82220ff283cc4430a7e19ba83bc4ad055e3fea25dc43f076212ea83ac52b0ad541ce1e38398a0e3104418f43cf893e0f3c263506f8aae13cc2cf86950d6541b6288819c9f6b3ed43f6506b8fda1fbc386814ca0d312941fe50258e8e1d3c3f787a50e321e8c8128156a0cf041c0104f9987c23e62832c2a120c51c863a98720a0c71e8c3d2874f058941866fb8e0904a6372282fc49f07a2132282ec0790ad5416e24186b6a0b3164c79b50578cbe196c27950559f82055a829c7e30fc21a92828c7470e9e1fbc3d287190f46055c22e84be9f7f3efc3f6504f8cba413622b8678a09717441c95049896a0ac40af84830da5404e8098718871f0e3c2ed50478d321a5c279504587ca1a5c309504381960e52820c3e109460ff281fc3e107f90fe617483f8a07b0eec1a28376a0771d3c38f8158a0730cfc1be5037812e053a81ac3e107f140ce3d287a2a06315ec2fa81fca05f03d411c502d82820532815c2bd052a382a7e7c5571f9d40a638c87ef204f1d1c162467f8a4a142c33f5025880e12fa811cec51cc2091476950218a1a19f280cc6330c8213ca31cc65d096a18bc31c86912031407e25782a902ad3f5e1ef8fd6a03b1e743f187e120371a2435150198da2405e2e685cf09e5405622b81349fb712b47ed50138fde1e6a7edc4bf0f361fbc38c87ed1fb53fe62568ff89fbb126c7ee4fff89623ffa808c14701860572807c08b201b0b0c805c7a30f4a1d3a804c4530abe19f27efcfdf0f09401e3cd90058fde1fb2801c4a70b561ae2800c79b01153f761538fdc9fff112424e84ca9ffb1b0c3f687ef0e8e0b0a7fdc5c70d893fe62468fbb1fc61f8420287e30f3a12fa7fbc4b11fb13fd63be86a29fe71f8c3f04ff1895e0a7c0a181569fdf1f943c383f09fdb1e740454feb8f161e943f486a29fd30c847f3c7850ec71f8c3b14fd588ae3f523c3c7d50f0d3f9614a863d05213f8e25686831f761b0c7f0c7e11fbf1f8c3f84fdd895a1a0c7dd87e10fc61c6c3f88fdb82ae10543614fd9889e3f227ebc3f10f0e1f54388814c9fab059c08f81349fa714943684fd18d4612fc3bec77d0fc13f3e32e84b50a9e13cc34c85cd0da116161f0863f0b0a13ca7e6c62f0c7213ca38fc7a50e3d3f2e3f1870e9f9312842654fc788ae04d47e2c4330cf13f0e3d187a50fb13f0616187191f7f1fbc3a34fbd896a19743694fbb8d061a8a7dcc14d1f6f1c647dac7ef0e19170625885c09f67197432184490cf13ec60a3815e831f00d40c7453389460ba41fd45318a6614c421a4faf8b0e17627d6c4ed09c2015c0d64fab807e02da7d4c43106693e9e28585689f4b14342b441fd8a1616ea0f0c185011207f40f042018b02022410081e09f471abc28985be9f430244242437f8a5e161c1bf81ae9f3f16040ee4261830e09827cec5190c993e6e29581cb1ee9131620e841f0989098607a8261047d3e6624e83fc8ebb023c0ef42e785aa0d5c17343738f321d721b2c36506e612127cbc5790b393e560fa81e09f270c1c0104f91810602a27c7c2d507d60b927c6c08101413e2e286856a9f13011c1fb81148cff17d42b546778cee107c33f4f878af616e237dc7dd0df53e1625386b69f0713a42ec46db8db6000a7c0c7cd0f710bee16c837105f53dfe0c0804504c6068a7bec36d06c2121239ac7db0e691af623f837a8d6b1ad423786bc9ef70b6417d4f7980be10d27bbc5250ad51f2e29285688eb71d6c3df87ca8dc703c43ad86e30e1204127bac05903591ef60d481ab001e13840f146eb8dd61ef2396c7db0e590e460c080490a3a068202dc2db00b60e44296830c9ee715f42bf84849ee315ec2ec4f6b838e06047b8819f09ae13647b54f71800a001c0d684e103bd3dbe2c081de9edb0b64024851d05ed1c2e16c80490a3a0be2373c1050dce1c2a7b5c1ad06ff003c0ef437986fe11b41bc4f6986920dea7b3c7bb0dff1e6437f4f658dfa3d8e3e687588f570604024851d033d1c9e3dc858b8f9a1c9a049c58b0126078211fc60d047d1b7e36f87ab09a93d862c381de8b83127422284c88b7b16f426c85c09ebf1fbc38c4f5d8a1e159a7adc5150d653d66306825f0ca13c861d6853f1e412996532854315e53d5e047858103c5276632c866f058e1f4c3ea874a898b12c426286d108fe0e4a2b8c57113b228c42a08a2e93bb1f5c3b3c7c50ecd276e258844d07ae13222b8c57113ba14fc4ed45718a86151452c456f8ae2135c2b74f478962113c2654c8589663d1a195c32b064a10d2641cc83190a10d27aac58903bd0cf60a38020866f0cf420e83368b0b16142c184849ea7115409b4f5188aa04e22a6c79d0a971f8c3c244d18a9a13442a54f4f82963d363c387d50e213d2e387877d8fc61e721adc34106b51bb6376877c881f105420786c29e9312cc1818345076a0e527a3c30307313d1625883c9093e131a2efc58703c517762ef84e10bb93d0e22b81389e831b0c38f87a50fed04ee0a08282826304ec21081309e7f02440f04f3d8a1a159a79dc277058516c62d185af09e516962d285b109e53ce62f385e51ded022e2548439091212fa043c0870116121269ac0f5047933ce0bc818e99bf33cc017802919bd33ce69a802519e5) (ReplayFast.packedGroup 6 0x406a7c0c079026112fe24d84a90e1e12fa3accf810eb11c3e3ce87e30e1e450e24d902ca11f18a484751418fd21dce3d287729fdf0f7c24d8feea27b1e2c3f443cf89620f3a83dc4b120f51d8e3b1876ea27314442b54fef8d46040c7f751238cba19e433e86331f9d446e7f38318a227030c0638020a1bb0cdc19a850d0a5215a2847c49b21fd41ee1ed84cea0db12a425f50658c3e40ee3448fd09fcb05a409a4afd8fc61f843514af58fa219a2577c3a522112bb60c0906c886f10dc1194ac98a821c624f4c29d0589217e07d813490bb151433748598872419234ac6950d2613ca427c3bb06e910de21b8457109d1d963ea8764909f10dc4f4885f0abe423c32e86750c7618f47f286150d223ef4159885d02821a4432e84b50da2123c57782db22462164427843921fd217e21b8ac913d1217642e885f22452b26348865d096a1b447de8ac915da0acc577c11f086a11ac2fc86b895db1a4432e84b50da217442e782db061a004c8914ac99fca19e24f4cac9211e10dc2af8ad922422bb44f48ae095db298c13a8ac695932b645318ac922862b82564c9e904ea2b248328ae8959310e421f8aed20f62b224f4caef13d22ba2577c2a115d127a634687a3a0ca101408944378f4611545318ad90f4627a457a8691083e106c36885d10b8610dc228844b15de2c2442e885f16022bf42a284ab05fe40ec57b839f06820b841c29113063140ee34884a7228d27a622a89e896171e9c81687178ea61c5a4f4c43708a227a4254913895eb1a44871913d15e527a68a08aee8f472b645318af5161643743d1908f028227a413d8b0893d3423c4f4829f0d2212d481d911aa1bb43ac5708ad914c61e8e3d18ae4a19f047c0b2807902651e8e25490830f461e943a7829d219d2c2e5318b0b211f12848474b0b96162c24588868d05424194202843902262c1413a907b15a52c2e13d90e3215a2c2a57acaf5096a43740b98fc8a1bb298c56c90dd15c140ee25785d115fa02fc81d514984ce04d28a3c5ab20061acc14891458c6e191c80b4af594c62b6486e914515e62bd413d90ad895a42b28a2ca6315b245048a1c4b109420f6c26350ad8d1a42b28a0cb0916161514221827b0cb21a34150913f8cde1f3c3f6c7ef095a1fb4361513b89623f2286ec4a922761a4489e90dd15e544f6254843f227a195c572827b2106151489b513d896a1b4c368829b0ba244f43d187a50e9e433a89ec43f091e12a484184bd074a2bfa867d0cf15c944ee89d8af315ea1104832513b895210fc89cd0651622437613d90dca0cb123c2549065097d1cde3e68736a26f3f0c33751358f3644ce3f787ed22631a34895512f8b561ad2896c63d0cf144ae1558ffb895a3fea894c48f0d1a449e0a082ad1fb73f6c892c407080a3d027ecc4b102e63f62891c4570cba18e433c51218c7a19da83ec4b102da41f281cc5eb070a163c81c511f8962128422881730995447625a85d122370acc36a5043896e0c0c1e09042a2331e743f1870f029d445e225907aa22b12dc2e880cb0da210bc83951138eea1d82862c68d095a4312888c0b300410fbe1ef83ee8e3312bc16387470e961fbc3ea87190fa6055c20a866ea21f0534886cfcb0e912bc62a0854515e1442e1708f18a07740ec15f510985fe0c7a883c17313b541a62249068a20b12547eb5103830209b2880c67d0a5210d287fc1031fad43f632e8678a1f70b8418c50f382060532137c26d21e609ba87cc24f02991b9600187990dc941ee324907a9ec306147b043fd87c212941fe50cd8546433287bc1c519f143d61ef80fb07e143ce022819ea0970c0c82550f1886204ca86dc66f0b8a436c3eb478b8f4a1e2a877c56f1c4543b668d8cf7036e33fa3bac7ef0ee943a6256865921d13dbe0c28f6ea1d71284854c4b102d242a2874c5c70be21b1c80287c0a1cf19d48228fcea1cb119c22d814ca0d30f8483450e384f6437a870c3df087a040c312849507e10fe61f083f88a670f84299500b8952420c8058f3aa1bf12a486ed0830f461e943a782c8a1b717c43e1c7c50f853f162108fc4a1b3129c2d586b2a1af197c2a78674a1ab129c35950cd89524332834c63b20d141ee1f084a520f5434608f84b702ca057409c813501864342869c4a70d71434608390968e671d4c39950cf84f60b1a866d00d21051cc63fa87c50e6141562579054a1970f8483d50bda17a1f82864cff30e913ff61568f41895a3d02089c4ad1ff9042e089810b0041431e3108fd0a18b0aac36150c3868a1212860c29d20c541fe254848d0d0641fa3c2c4930f0942fe08184950c4a3f5a85ec7e30fa142ee38a87a50fd11e16341865907be10f430f8784a1731a2485bc6210d453d067a08156a16b15bc70250b3889604d2844c4b5211142c607d814ca15f0f7c30f83f0a15b19641508ffca15712c4854c45109953efe7df82c4a14f12a4841879d0fc61c3c24780fb205942962259040a14701c409850a18c3e406a84fc2a30585427603c8f50a13712c483e478587e21e143c587e30f4a1f443f887e90cd21b042f1869ea133152c3e8509780e201ac01050958cb23f8a7e8c4a9088212347e8473f8fc61cfa849c3df05c20fb2848c6610cc613ca1fec44b07f9423e25883d5089a131a3a8c7530ea142363fa877b8f8a1dea845c5ab07a60dea844c6910da5)) (q (ReplayFast.packedGroup 6 0xb7c8b4522b88c60d72914c13f0299489e3f49225a0661302911c5d10da1167e2d4859ea4430d043a2521f80860bd290ec4330269486e240837aa0df115c837521985fe453a90bc4570ac219f28c7c48908720eac170918ea42b03240105199a3320fc2909c2f90a2a0dea908c6671bf915de2bb8744a41f197433e520da02612f2905c0770261482634892078cba1b42902c0630261480e07d9142a403047c8ffc07702711ba620e8431026d000e3748002a3fb156c27951fb822e05528fcc457026d195617f8654a3ef14747bd51f580fa3d4a8f9c433027147c63bd87a0a3df047c09c51ed8742453a8f5c57b0b751fbe22287eea3d311341ea84cea3cf0b7c30a9034a3cb127c7a351e3885e0e6a7f4c2e109223fa41f751e180860bda8efd13d0d3d47761c2908d0d81476e219815ea3b3158433b51d788fe0df28eac09706f9474e34191c98cb247228e8c3e905c246ac78d51cf8ef61c728e6c695090943d630a90f4a397105433651c98b8a1b028e3c4a1098d47162d8834706e9470e1c284630d81470623386c2a37f1a0c8dec6590d8146ee2868f3d2373138c3254fe79fce0fb28dbc3eb0cd146d634691b38cb21b0a8d8c303072946be1a48376a35b196483f51ab807a0bd28d4c5130b71469e22784c6a34b107426351a39ebe1e6c83651a18912187c045919f8a9a0fb28cec79b1ebe05528cdd00720d946662a5879d20d9465e8468384a32b0b841f7835923271dc43c45177891218948bb519187164234362518f87de152c3ce84bca2371244170911b07dd46363c787f68bd70e142f586ed8dda1f1a3b1c3190ec60d628c5c0f302b946260918020a30f19648c2c6830d851f362e487cca307018c18d51818a320bda8bfc345072545f625084cc8cab17241c5464f8caa136c327517b889e133a8bcc341070d45de25e854d07e145d609180f8a2e71a4436a47918dca1e428b8c5c70d8d45be22684c6a2d345a4334516d893a1114263516b809214740d1516988220c628b3c5d122cb1a443685155a2aa1b428a7c3410709448e3ba8384a23b19ec16f8537063144561ac84630d4943fe217867ca107011c17b50778b8e1b0236ec6dd014941ce1a28394a0730ba481c5051893e131a825c5c5070940e62b28336a04b1a0c83b4f9f8a1e0bca36ec6dd0df93e5639486ff01551fbe24e84ca8fc703ec82047dd807200f41fd42ef85de40d23edc0fb07fd1f561d185930fa70d641c287750ed91f3625590388b0b18c42c247c58896453a3dfc45722451ef688a911c8f6f125487f47af895241423d6c4a920491b8e12486e2877f0efc82547a9896641ca0c7c509031d1e9624d8fba8f3312a4841479783063e7a3cac1850f791d4e0c28f9e898706147ca42e78a020b9a1bfc18506fd0566257815885c712a4261423782fe08da16ac2d505c50b9616a82e4831b05e40c6438789560e1a1f8c3df07e10fb61ef83ec87e70f7c1f944c189521302361c4ad0d85056e257815a82ab12bc0aa46c5895a1b12360c4ad0d811b2625686c8871712ac1c5438589560e121c4c4ab071106460bc81908e871d4c3a1473b8ea61cea3c7c7a50f1d1c563d287148dbb1f3436e46f38f9a1bca3abc7dd0ead1c963ee87248ee31f143b8472f8f8a1cba20bc7d5082d1dbe3ea87d28ed31f8c3b4476b8fc61dba3a2c7ef0ed51cf63f7873c8dd31d1437447938e8a1eda3afc7450ebd1bd63cc86f48e131efc38444d58fb6135236dc7db0db51c0e3ed87028a471ebc29144d58f5213523c8c7ad09a911a63cb84688f1f1e54234476b8f2211a23b4c79308d1105e3c7841686871da41a146e98ed60d0a001c6e900051b8637080028dbb1b740014ffd8cb2069e34681431ff905ee0bd81a6897712a425d4157895e055a25ec4a909790fe622384a307f1458e08f815e8d8f12b43634fd3896a3f4a82fc4b120bd433e22a90ce9f6312dc7d8502f830e40ba7e4c4b51f911d760c2875c9eeb060c7ba4f57830a3d5a7acc51b1eb108fe0c3823e9eab06147aa45df830a177a0d1c181034506860c081a085e70b6417942f985b20be2309c3e50c253cfe0c28f3e81f30f9c07c419d830206720cfc181033d066e0c0819a835f060c0d741db830a076a266c4b10999132e25884ca899312c426444c78962131a0d6c183035906ae0c181aa8353060c0d443fb87c20fea1ffc3e107fd0bd616c82f485ef0b6417b439589660e52267c4b1099d0c3616d830c83c706140f141dd830a07720efc18503bd0e5e2598396872712cc1c9439989660e621cdc4b307351b6625a86d88da312d436846d5896a1b52120c187048108f60c3823c8473061c11c423b830e08ea69ac1871a69058e25b816282bb12dc0ae415f896e057a0b0c4b702c11b4e25a86d28daf12d436b514d889a45327dec6911f7941163309044840306141004f9b83063e6a049c18501253dae0f88f6a9e8b11347a250d7823a04ca837c6790cee435c32d906ea2c30ebc2c98f28a2bf0c0c1e0833aa2bb164c8adc34106b145661a2837aa2af157c33a4fd38cc63f4a8aac6450c6a405a2cfc59f2121454e25983030869391e12a82571c8d454639f871aa29f04d409c8109212d404625b90109faf126c7eb4fef8c523fba8a5c17322954536258849f079213228a5c4b108a60f5426747e18f3a1f8c3f091478936) (ReplayFast.packedGroup 6 0x3a42674dad88a236960b9905e9b33172c3624c359b3236b4724824b1d71305660a8c09074a30d26cccd991b4a09447204d99848a091c6cc4c05875e3012603c3a3074e301a602c3a90762301260ac3a1075630529a0c57b0b6d36466c88dd304a2380299fc449094a18ec81a533d85c20eb478a51cd894e473299dc32d0a1e00f417c435f88760d7a99cc50b0a2619d299bc43f074a12f2046c0f3011a008299ac43f25e94cce21f82e2a663100c20984bd2026055a997c7f50fee1dec8198385080612f2996c44b00e2043c099532b891e40348365329887e0ec49524e7d8cf604dc719c03d0a1e0cb417b4d0583f6010405b4cfd903614fc4064cf599fa392c71981b919e933f668281b3037e33f2682cd05036a39f2993c7c30f414c9625284a71ef54c8e1878566a643145428c86b4a63f265c2a0893499cf24f429f893494d329bc29f8a6895e3339c6ed81b51b9929965318af114ca2c32978d2f11cc14c7672b81e71a89396e1398d3b81ea090239dc73b1a6705c41684ac79cb62b1c69d81e91a652b1e0f58ac69cb7352472d81e71d454c6e6a28e9f03d63bc298cc0d101ca0e5298bc5f51f4d4c5600d800d016d4c4e480853f119d4c1e28b9307033d4c4628b819e91db23b498888d1075e2322988c3b10756238a476c8ff119e0e9c476530f82ce057a978cd4f03ce3aa294ec175227544de28d819c84b3189412c4f5ba4ea15a2563c1ed1c71191625286451eb640d239dc171158d096687081030f1a1cec12c508984fa37ba563cac7051a1a4436a8df903ae37ba79fc2451ba53aee74c82451c75390e04985871e7e121271ed29d0cdd37e62c381dc958f37e41469089083e44ec34886d505162b8422089470282123c4298855158e198432b822d14c609e471e8ae3202e16a485f8ade9c7b11042a0913720d937e61468fbd15ca3ef4145908908660a349788df916423ec40ed81d71bc6091412482471b8a37b49588d889bf33ef414592f121120a345098433083e04e409a80391642369c1548dcb9bf209146e54da7839a066a6d0c0170229364e6d08da71c8609546c94da784a609446d34da19d76368412b8e3ca61b10f485f52f185164bc46fa530b8a2e0672984c03f02294c1e005800d21214c1624c809f02a14c0e220906ca603075c75445a9894a16a432286b288b30e2422c84bca5ff122c25e52fd85620cf297dc48b075e12f297cc04500920fea97bc4e509d6176a56ac4d90bb5167e35c859f0d6d2b2e56a85950b262b2a56acb450b2e2b5297ac48d09794bce23183848b4b169435c52f18476184430786d2824b10c4092839525df0d2c0104533888e14ca976c4470675465e2708566a2ab00fc02183faa227172c17f8341232e1b2219ed2df0679167e348859f22a90cf68898073a5be058c0b08125067901b6039806d00414bae0eb8ea6a5d31a3495252e7811e177a972c42108620ce2971c3cd066d032618580c907294b862748650a2a3454414152df828a048c0af51998912466296ec79f20d9495e92b82d4a2eb05148ba52db894e4b662da86b8a5af151c96ac06725a71bd43da52d1828a1212967c34107114b3623f86d4a31304948c4504b875a0d0417f904aa58b127c96252cb878a13328edc5c9189d132e8ed84cb083e108482451db88e211bc15891db25930ac436952c7889a0f5c26752c587a21332961c5930d121a92960c2e11c294afe27485baa4e302fc938815a86bf1244170835ea57b188481d52bb8f1e1fa22f5c593068217aa95cc4930c3e3fae7f583f0a56f162c37e52b58b321a92959c4e30ca14ac602292af8a36068a874c53f21d14ab60eb8ad0a00f116c836432fa00e12f2193c32f064e10d2955c5290a4e10d2954d09907e149d62869274a54f3c14762824d1cc14a9694384bca54712dc25a82ba87df0b841f752a1a27a3eea94fd03309794a767e184bca537001c0ef52998fca1a9a94bc5991dfd4a561709248a5270f0c26652919642187c591528f8282126c0a75229891e48a293bc48f24ee1e62946c141029d4a2e32c92898d060ab48a38fe10d854a1e3f6879aa50b1c543a0454d8a9a43827f6cfcb1fd94a0e25385ab06e94a0624a8b0b011549fe8f8838aa4fb1e6c80290c4a4f7114c2af83328e1f1c3c0455279892a022c93bc79d1f9648a28cacff30e351b7e21d919486871b7c1a152758a161ad2939c6831fdd49c68e7838aa4df0b74242526d8c3e3f42935c489097949a62e88392a4cf18a480d512b8d0644aa932c525208d498e0a182a902b149860a182ad24bf1a347ed525d8082068a2aec5550aba13ca92dc5650cf941de34190769293164c4a45259833e00140d652578ebe1caa2eac5d50ba613ca92ac51505ed494e081911aa4a314fc2218659095a0d0417f85c5070a1de43bd84170fea1184360524f827e055a926c30d0869492e1708f1aa3271f7c34f435f87da464c1af524989220d6c8c983eca48f426433452458e8a1db2919c6890e89470e3bc87f32385105e3b28417063e045c91952438c52040c6db4f3d8a1a3cf4920c4e30c9948fe28c82f2a47b1d0c3f54fd7887a187c7eb523ba4523d2e7a5906ca47340cc836460b8c161932837c4a50c7641ba336c76f0cd948de03b8136a46b10bc19d523380c604e2918c303072548be80887c4a45b128c82083fb0c2a))) (q (q (ReplayFast.packedGroup 6 0x1a34156913e9eb73f4c7ad4287808a06820bfc5970be505f60be817f050d396e72d826ca877137c27685baa87315bc6fd5437835206ac02e8530a86b11147cc918123f94afe26d92be953f150454f54338bc215045345431887a42ba8efc68923bd15fe28a857f0b6d50be28b81a0a85b16f4713542b89c216da587c599161d1a7e341869e9907146c1028c82a853081c2de5419a84e50628c9c6892466464a34fc69f230d106e20d8484a84f136c27485b6a46712bc9195425887a110c60d542387424bfaa10c517034548560629214a83f1664350541d8a360682a0dc3c7072d5066289864aa82f11042458625233d505630f8621163548f6a0981d72479504e34492b4a47b48f41425411855a46d2a07c3a117c5503632c8bb8a8170c0c9c1519f87560b848cf84bca813187c3108b50a54b0eac95252e189b24b82a03c1d705094ba615692e8a80b1f7409950bda17a19aaa01c29d0b920b042f887c30e99500629f8416a7ff0b0c82a874908ce4ff67f990b6a7f7172496753f9892e4fde96193f5a1920b124ecc2a7058e101c4ec4f27a39e0e1a6ddcf271b760fac78a53f38d4a48ae22d922a858f196415382c720aa1d1c23387eca7e3164c35053ef82860a7c97753eda7da188430f8b2ca7db2cd43128beea7d70b6c1f18434a63f165c2f74ce7a63e151467353e9891612ea86bc44b0212435a9f3cfa70a164d829cdc11d01f1487620f921ca1e31074878456d80f215b49cd53e5853e4f2a9f1c33b066a4f862878f7aa7bf0f7c2488768a7bb20444098020a247201c4028020a1b7171486d85f10806448c3e053dba59e1bb42f850db8cb2436a7f3cfe706314f66088920a8cd719ac2028670a7af40149e1508d8b8a1b1c84692cea467050c91951df887a477a9eac27304d6183412053d3904e20a4010406f824201bc09951b1878246c24f5c5930b3227aa9e8d03f23fa185416f867113ba0c629e7c3c5099210742108395279b12040ae43ef89220fba9e5c2a1142d1c9e0f68726a793125c9615177888245da7f4c43b1fd1446e21d911aa71316049c44c15980a3052603c3a9180d345612a8d14a34310e48d04fdd827e3f729d5c4b52755219614588648503146414053178a4a4c5a987c11f261d34160448d049b4f00ec6d353c7811e076a1dfc44f21f9063e25a83be82f305e40c7479783ee1e5a9e2c1f70ea50b9e01882e68f0b12b43c251fd888a47f294ec4512539132e0b784caa56309a495851a78942469a9e1c68d054246ca9e0c43d277149e60819278a5df40a40ac430b87320e5c18592eea77f12ec1d887a1277b1f0c2f953bb82ea1fba331c6630cc2411c80b86d4870b0e9417f83848fa70d043e947d58682125c3ea53b9a11e119c7f753b782ca047c09c9011212d4eae1f182db08ae197421a487585b20b6c27284dd088e4eaa432c63d0d69215e42b886511d2165c487486da76e21b430f88748adb139426e856d273a15a29dbc6250c4223da9dac0770ad53fae3148feaa57344f41f8529fa53e1fa2430c4392571215e42b85930b32218242bc8e30b2a215a34fc7f11fe61a7a9d9c7f11fe63eea9d8c445093a40d29d0c2dd09d60b6c27283c527414ebe16c82dd093e0f441ba53ad85b20b6c27284dd089a0f5c9d5c333066a01ec2b450ed8c3e3cca68dcd1b21da06f40e18e34a753197473153a7879a4e529d2c2d909de137422583fb206a044432653a3a27a1a8234dc69b0909477e30f91dea74317641c94daf9b2636bc1228d9aa73f17641cd4e91839a067a735c4830d71346e68d8e91036a39aa989d31311fd4e761ec9394a7370b6416d845506714b969728f50a63b4c7474f5399855a1b0c9cbc41502ad4a0e1e9928291bb0e7493d9283119723741d083ab1195237646e83a511914a0e16c82dd25054e5616c82db272701e422a8334a7230f1c16e82db24d149ee16c82db24f54e3e244911924d54e360e7826e994f073c653538b88920fea9c4c1f70b754e1e31e904ea70b23ac46d82e111f5130e04484c2a70703141a58394a7034d042db857d0da1477e24991df07e147f624e83fa85030fdc17c427f8502119c13f46a98aa647f2350c6a108b61aa29bfc5950bdd4df62288fc8a6f713048098158a6f30be41ba42fb8086145417d537585524dd292cc52b038e144492c5377839e067a9bac4b5096e0aac50b536f83b60774003936e997f32fc6405373830a077c2758020a6e3002c05b531180824c429b7c4d9033d332e04481da994f1444641c041033d10b66538429085610b420d8ccb19054db629581aaa6d314449b4536b8df602929b4c1d126cf00ec0cf4cbf994a07b465f53658e521bd403253638dea1ca29b0c4e10b75332e0f68ccaa6bf14bc0d5405980b206a29aec5750b35015e02b81a8a6b7015c9acc52b03594d269a48a88a65f4cbc3625357887e2f129aad2b701414d4e05f8158a6a30a7c346848d1fb5449e24d8689224d28a615482ab14514d3e0e48057269b14bc0d6417b80a205ea9a5c51f0a8d4d2615689d68b4f169c279414b827e123c0a5526b887249aa9a3c52f1ee9398e22b867c9a2b094472f4cf199e207040df8d1499e3398c0e28cf0a68b00c416a8f6501454d0e0148cf2a0bf017c02c83948e4f140c75c87270b350e3e2bd852f0bee0e3a75cc02f19e539263af86f69c83) (ReplayFast.packedGroup 6 0x52c23e6c2ff06320b7c3e654c7855e0562a0cc44129064e8e3ce91df9f9648a21a7c0ef16d203bc1a794c90c3e477c9d187d116e1477e03c8b710b26477c09853a3a99210f430f834f092e531c0778bc90b26506490580fb274642baa0ccbc90c3e19942b78a8b0a823884a0c8e1ca993531c0778b6ca7c74f8c84e434fa0f60d3a18dc2ff073e0c6aa63c7ef069d51161a09444a3f703bc22094830f361e743cf8f5f1f961dbc11791faa97f03ec91451fb893604fca638079213a47eca5f54c79626188453b948f16cd0d3ea6180ef16de03bc1a78b68a98b1e747e5879b1ebe126c09f8079297e04cc8fdc0b923f5530e0778968a89b0bfc05f944ca98314542dc544f893653022b1c42f083e158ca2754c18b32521485d86a4a0e70eec8395089a11237d2a5fc3d9206e03b21a7c4412906327c3ce8fcb027e12bc344834f251d52f61128ad8a97719942b78e23297314fc2a28a94a96f09e45404c1d89c216e2608cc1107620e946254c11983a0ea460853e388624f8aa47c279291d52ae26f818109e252aaa5acacb1c4d3fae2498feaa96713b42dc54b1879a0ba41bb54af8fd240cc25d54ad8c3e1f42a55c64b04e152a61cb8b9ea94f0b14886814e9f6b3ed481654a580520642a18c9bf13360b844d440efa86203bc07f8451053e050c16287470e923d7c7e58ff1022e04d44bc80fb0222053424a8ba8a94709ec5435213a4260ddaa4cc3d10b81521624c809f029d50c6a1880ef176150c622080ef28621f7493b827b01f6482c543543181de25e2864c29f28cd1a3e39c868f046d3f5e05780ec8fbb0a7c99540efa8621f7407f94a3027e03bc07d81111fae2e8a373c3d306f103be07f82430fba50c4a51829f01de09ec0988077150103be09f86891e765214077849b029e00b4a4c90c90e72187c37354a3a8621f744b9549b9ece166a3c8c0f1293514ee29d8790a94313740105499827e1a2479d948501de126c84f90c90e8e185c39e8237050503be07780f1293150d611a8270a863110483c9482a5870a7ca444b0f868a0eec1bd434f8f361e747f9834e90bf164c58747dda0f611443ee861f0926406c3ef87e91ebe1e2c7f8885f28611f76a1a80ff0fba17044b847dd87ae36b43ee92c3293f125c5c55435a0f650d279dcfcb1e7541ee228907aa86b36b409f9435087a187c88280fb2416527c9fc849b2941527e24d949f1505528653d949f84f64322a1ac0ff09364b0c2e08b8b27f22e92961c3d70fba2e2c5d292c316f91f76228849d022250d43ee8130a93b09ec84f549b8dce1ce2850c493214151362e49480a32b406c8ca8158a7e71654350515585c2513490c404b85da1f748aa92f9009540a68148156898b13142e883c308da11bc1c9842f0da11c4e38987170ee21fac9f95219873e4862a4cd1511fe1525e15180bf25dd52562209482a90b04fca425493892650c2a48c64f16aa38aaa47c5450cd54b8e174807925c552361d385f0981352346048545155552362a0853f1535522e07d9276a9131eb416254878d124fd4351485f822e217a305c47f08de0fe4174860b0a260dd2a42c49b0299520e246906ca90317c4376838aa7ff0a8c82a53d18546472e310827705861d2c3b7911527fe117482a5115880e472a83cc7a7058f1d44163434f892e1d141a786a49f3b0fec7ce903e9e771d24163471185460562345c497222919c6221849d088a19c49e887112161188e0a7910d0591186629f84430ede19c42089078858f0a7c16241a781f604ca07fc2bd0526382a04dc499027e09dc32c82a7034e0b1c79d81130c32188c08c811b0e8e1d243a5868b200a3f2c3b786c7029a053c337851f01fe026a3e8c3ad0fa1026e04d87908f6f10f4312813f0f6d51fe14f8f3aa2f30e848bc547d84f2517a9dec27b14fd4b0e2c9853f2585436e1a090daa5874ef49614a9f8a7e2a7aa3dcb2704f22a2aa3bc5410a7e2a2aa26d44d28ed51e61709476a3bf03ec8ef47d189220b8429f87d0a8ef10f424883eca8eb104c0ab547384f62a02a38cf1328df145417947d188861f42a36c69128d70acc3695469a40a0c72a33c2b71c1d519624b901a8e631cc410f54638886124417083ed0cce0c62a2ec27702860a7ca2e840720a9517614f814304ee3cec82a945d0e9551867e98566a23709dc8564fc185fe446a336cfc102b1069e32c93c3034e1fcc203866ca2d3165c78d47d187da1e242a587670fa245a2a2fc5410cd5432614f901b21920b0aa2ec76f23954fe614f93f8a88b0bfc3b153bd875a4ef43f3540989ae176a7ccc4451f314ff6a22940916b94a4e2268303077a0cd27c9c2db1f252d563108b54a3cf1bec37846718ede1d9433891e70631131e9fe87d0898b17441e19293098a131aa2dd0170da1464e1a09192a8b30d049ef5413892e504aa2bc2a71765515630f86a2a30f0abc8c3523d8d12125c91e545387823212a28c53f075a17c28e7c3a3017e4fea0adc3a3017e056c8e793faa89f01ec19d544d8ef61e22204c3410eea1d14204914ea897137ca24c4f10c99511e020941ca483135c9205445a8121894631542b89ae50aa34dc4ef09d60b7434d544389ba13942b34b558c3e2d529cfc4e505b613ac16e939ea883137c273856899070734641543f8a82388a8fbc04923ed44fe2a2913ea87b4c84179513f8cb2)) (q (ReplayFast.packedGroup 6 0x26c85a8bdd026244a45e250b58886122c1d584bd0f3a3f2c1a79117013604c407d8bc50296027c1158ad88ce3026c3388b6ea03f107c8f946718ce2123c0bf844320da1e7c3b2834f222e026c5b68b69231e0b841d580fb241629dc2a2920506411d86247844320da1e747e594bf026119c60bf834f0136445c5e2813100c648749058443061e19c44c38a9d0a7e25fc97f879f0eca0c8417089828ce31a4422187bd0da2170c4c083a505fe19c418f8545126519c61d287610eca1dd43cf92190ce12f1607d897f231e260a0bfc09b228a05fc5b78a8ba2522dda0bfd14502fe026c5458b6e978304740838132951704fc247844120da1e6c7af909d022e407a0bfc09b178e2f041a79145027e445c5e2808b0f363d7c9f78bc90f3a3f2c33290b5151615040bf50b5a97e482a0bfcbc9075e2f1404587a10f8605fc56c828f21694fbe3de8bc305524d4a8e2c5c51301451604d8968a1bf19bc33490cd84aa0532801c691200542b634890d9228a1b423dec6910f7941e604380b68b531a442d486629ef70c3ca5d455d894e0f3403d83f905d218d419b8555238a1572331c6630da52ac61a280c8953b0ec41d78bc093b31cfc1424895874a2f8a448c5151ef519c69358bd2834f07a46f2409b93b2026c29f8ab120f204fc54e8443069e22440d384a11b5a1144264839d078a19c4153871904ee2c5c9288b188ce304fc5928b95174209dc3db849905fe19c45d54891a0f2276404d853f15622a7409f8443069e4df485693ee81372ac483c8a9d13b2110c1a790cd034e36b484d8b8f17722c7c44888950135069e03b813f215a437c82a82c3022e10543a790330f3251745d9844b034e51d286fd0df28ad51d6089947f058549de0228114a19b41e45588a9d069e4df4856822f219a2eb2856c2772416522c58e4ab195620d3c9be9079153a482c07d9117027e49dc5d184951e76053283cc34f13b242b483c897528ea53242508dad08a213241ce83c512f625b4928896ea99341e44b95475a6fa25ca83cc9d928ea110c83c90c8a8eb42b44ba4281808e0a02559c3b115654f5e170896ca1930ec417150ad845e2a727fec41d07292b069eb879a95671e6c9994ab182a6432254ec9d9156251d454e834f299242b4a6694cf04ee0c3c29f8a6915822adc88b93c31ffa12846d6845109922acc3f887f3082630241ce854b0eca518aa67c30f0cca43baa66c277061e19942b7937d156e29b429f8e0529970a3c11950ada9964df414f813f08861c6429f90ad1581532e09f8443156e14fc9f7c29f0e312ac61a7909b153a532414f8ab1157a3efc9e14ab1a1361a443de8ab1017e4fbaa64d47520f21e62a62c3ab28c551d654e8930a1b70bfc999879b0eea47b260dd2390e9d2a9e25380b50b6a2c3a551c04503352a7613d8e0093b30d3c60d845126fa12844ed89d900ee04e408b8ffd170d276660d834f0942114426483c5073a276c84d937d1b5a436c09f8a9d04f636b49be909b0942276c22884c9073a0f1486d813f153a12844ed909b26fa276254ecaa7153a2a6c5518659054e171436387f50fee1dec38f9475229d27665c389d91701436e4ce8935132e339c4c7899104f6436aa2ecba30f6e2c7288ad055175a2a042038ac880971154087804a9f7342c481f4c1b983651740a18079069e25cc88a9449213a04c488b811701f62e8c7f884951f71445614f814308aa415416181170e921d2c0998fcb0ede03ec8169115092a126430a8ba307f22e32a3fc7491f964392a2ecc1b069e050c14f94c529925174a3f900b0c2a18943d6897109160fe44b654c9a992123c4aa54c9853e050ca4454c5a22e427408b8ff11ebe1e6c3cc94c3811625c2a58c7ad0585404e8098798a89309dc58e49d98a82276260dcc1b289209dc58a544996fe11043ee896a98370d3c88b8e0104f6512414f899518362a8424a920b01f640b4a34cfcb0e920b12a24c29f028625ac2479488a87f4c9c2f8509b8942426a9c1c28f1c1546867af8ff0a1b31a4486c50af878a4e0a1a7c0ef069e2dd281bc46f0da5182e20a901e869f03bc1a78dad0c162dba548c5dd1c51182e1a78a91298604fc305843d0c3e124c077808b23421e7416f8fcb0a963fcc81b90af01f6482c350858f06f20f34a1f4a91a9860d3c6d6860b01de2dbc1e9813f0c3e124c548808a95fb1a242498afc952346843ce82df1f963fcc81b83790b1e1a82305c34f01de36b43058be913061104246813f29061e6c3ce8f5f1f9640dc5489449178a52ec901920aa8930f3403c8f3d81da02e40aa811721392a4630580ef069e36b45f489830882520c09f8f3d178a36b45f4844129061e747f98fcb1306450c07d920b152215141e989831b5a2fa424690370d12450c35280fb0b1e04c41bc933b1c0a47ee11582949e7b1e747e58455297e5312305c34f01de19948fd860b16ce5124077866528d238ac79e8e230a7e2dc2a34c6211625512607793d9297550fea5d86650ade2f24a1f8a8a8c170f3430551fb869e36b40778b6f289247eca61544981de0d3c6d6866507a6182c5b384a308964f64088903f07f60b7c5b78615088603bca41879f25c6151453b52e38eca1dbc2218669082251a2305c533021e04441fc92e30c161434a24460b8896128c1f0853305d201e43058109066a10a47c980870692) (q (ReplayFast.packedGroup 6 0x1234260522d891a2cb2177c63f08920bba902c3a327f52f4e0b693ce8ac710e45e943d987b2158a8f9c441284915fe1b0857e87df10ec1f744178886105a8f8c4432459478e1d19250a3a30c3c8e84e4182ee3902889c39f222504960918124a38710ec9295145a9820dda89fd1e30dad16361a3858ca03b123480e9482a233097c3068652a1ff107487f5109828640147af868d2731401e1d484c08fdb1fb43a346c79ebe401436286c708ce4e5a3d7c2a70e8e1d3c3d790052066401c20750df8a864efa86ec65f0cf9430e31493f2a16b0b7416c837ca1631a0c3525099817e2e6a5e1c309072922565e1889517912f0e1d88bc2a11712342448c66a10b11248204edb9db60c5476e503f8782502a7ebc34901293dee1f1926e9e7b09eca2f4e8b9c7639bc0f58d369ccf0eec708c345072d30d63be86a497bf50545d4862516452f4e24483ec965b1a24545c5950d4927762ca8f0093b309dc84249338966430a456c2f107f520267a485668c171d5c3d9455d8c3e19a222cc345076a48c21c4c6d10da6170c14d834f02b2117423284bd23e20e221a7c71d1ebe1dec3cd845884b30d141dc926882ff0f1c934409b950e15045db406f8cca0d3c04d817f1b5a129c037830f1516384403180770aba22d44598b2f1526151413c82590c1604a44c2880900ee1f141a48fa92871182e6d68a9304f215144c2860b10132fa431290e1213219aa305cdad15261514253844b20820fec30a82df13ba0bfc5f083451f523dea12cc0771b5a2a4c13c8545116622d403180b5015e037c066898515b2425c0c5825917d2112c084904107f6185416f836313ba0bf417f8bd28abb15744048e1100ee01c40318a8b00de110c187834f02fe129c04d8665115a15bca5c8e8b07622764499848f0a9a12ec5ef879b0f3e1e841dd87750eca1f0c30549339cce24ca4eccb2d01162f7c3cf83bb0eca442459548ad80e2129c1e985ab1f520de423f82f90a321aec435c22b052115762ae8e1101be202403b8a8b00de0c3c04d86650ade52e474583b11c2d2026037809b101203ec4ec89689013026c0bf834f094e01bc2218a8b1c2201dc404844b00e204d482083fb023a1854a0e823f05b20b7c43594b91e7a25a2435c3d31f520d141a4886a901322b407d8129101122b60388077016a066c06680df015e112c09a904107f610c408e823f05b20d8c1ca886ba12e21ac45683a51869202604b80af0296202c40487c49f53129c8454f3da5c6123c96e49dd888619ac4ee831c8abb384403b806f0886025c79e855c9d173a2c4c34f4b891e4e8c25e4e8b966215345f5489587622252733c9830c4a49ac7e1948e8ec3345c73381b51d1515761a7817f151601bc221809b016a15744ab89330ec22632545c17f1b5a026c5b78e1100ee018c1a7817f00de110c187809b0cca2a2c8a2856f2972123c836879f0eca2dc41d88e1722120eec5b54a8b80e2445c18783d30b563d2c1bc82f912d2191c86c8a8a9e97110c04b89691e7b04fc247911920d938460bf8dad01362dbc0378443228a04fc247906d0f3a3f2c858813097bf0c3c70b921307620e941a28be297a70e545f04bc5874e51324ecc4430ce11f3629f93be8c17110c2538beb17be14fc3e6432193b21fc20a5c48f1e96052a175d24707e101be037817f178a0f341908bd280df05fc6d6809b16de451409f8bc500f205fc1e6860b0cca1104247906d0f361e747af8fcb00de03ec0a580971e7901be03c845517820f349d3920b00de04cc878811706760cd40aa944105d602e47eb802097870ea45e1460b864205fc1e98bc50c162f4e22a807902624274218811d066a0bac08a460b978a01e41a7817f1b5a026c8a28bd30c162dba5e9d0d92006099c098455d8522400a190c17f01360d3c332844b06422f1403c93a7079a0fe417490dd10ee1572190c44b02fe0f4c1908bc581362d9a190c07905d23ea484e417f81360d3c257817f1c220c842218bc517aa2f4c250845126fa426c26483df17ba2f5c1ce83c50cb22f4417f85c52802470a5e2d0b508a20c841a7937d094213241ce83c501362f1486f8b76978b42d41a7809b21362dc23e8c6250fa10c8604d834f064212845e24e1181362da4708834f013640fc85a85c1078a17041ce937d08962ddc5b890dfa4a22daa85ac17f01362dba81fc17f069e026c84d8b6e9c230d3c04d84a506422f164ed8b668ec309e489f417f81362da45e2817f09720c8404d941716d915362a6808a82ff026c0bf8b688c17026c545417f8882122c25c8321075612f45e2809b0f3e1dbc3ce8fcb0f363d7c4b4813f02fe2dc429f860b21bd05fe1a7809b097205fc190844109160eac25e84a5045e1d825e2c09b097205fc58947618f3e1dbc3ce8fcb08962c4c3b08615207e03ec91489688ec3523c53b432181362dbc0bf809b064201dc03c947b1c010c86190809b088204c407d8760951f11042448625255251f23b0c97f0ce3123c91d4321826203ec2458441013648ec4b4431b875e503a0bfc09b16de19c40bf809b06360c8403b8f7a864305fc1a7911701361d845e281308637026c18d8bdd225225fa18dc34f222e0c3c85a807105ea01dc031844301360eac24584bd0f3e1d9418d82e123e50c6e2218321063638442a283c7151d47ce2218bf10cb24ba285ac34f222e) (ReplayFast.packedGroup 6 0x25d422092530f3a3f2c3cd8f5f0a9a2e94225848f027e053407d92bd176e1cec14d924f2a6b05c408b8134a97f25d4a4a879d1f9652fa42ec2a310b953ce30a90fca833418c0454f4b96e22844151897510bb123c3eec13f29111b3e50887dd174a19745da86570866107c4ba885d16e253cc07d86cf28322eda367c65d176a10bc4ba813f0e760a6c36792291e961c341ce8f5f02b202e41cc9098a9e7107c21986570cba2ed442e8b7102e2487242ec44112ea1e643cf87a70ede1d4442e909f04ee04dc0888b1e8fbb19745da87dd20ca2eda3eeca1129e619745da8433083e05c43ee8b7090bb01e403b8b81150609ec42e47dd92ea1e643ce8fcb0882123c3ee902d04f603ec91b8a82a9e719745da89750a9a2c7ca79806eaa670ad47015531880e520a997c50f0ce9454e2299152a5c7122c1d0932ea06f114c19d42698a3609a278ec65d206e3d1a757c4fb25c53a367508e85042a35da718ceaf042a3a320c4c1891c6206f43b041898312070c3b04d1f9a3e3cc418a8f1c9b073a3c10d8d8299bf00ac66f552f9e063aa4a96c2171d11548e249861f212908862e48220a7e7047408390149fd3487480f80fb00c63fa295cc43b09264ae49f949fbaa4627eaa95c53f170954a61f2823caa4f0d642f18318aa4b047c0ae4c398c5230e2a8fd52313fd27ee4fd8a0090db21b4a8f5523aa46297c3148a4aaa4718843128a4c9ecb3d9405449fb8c3e27ea60ec4d7183954869f68bff17da18a459954a58a0e5292a8fc8f510e618a4489551d8c3e18844fd53fda7fa31cc5ad862918c1546e08f82b2aa330a9c09f86830226415620a9054aa2f16246fc86d08a4f149c955832b05f211242b755158a2a0d9c1ee87ef05e53ce6a8a8f391dde178c77855159de63be42f48efcaa270384068815caa23187c8a3913d2925543e7698e6103663a228c5c11f02724edc069918aaa1b17f4a704f5b828e0572768cf050cce3bea723c6911eb536ae6d58e471da1542e0e78aecaa13398c286904ea34304fc84790f3080e468438650f3892a43caa83c4570cba047c25b8169215611ac2378471086a481c02d815caa0b05a4a66525b88ae496a27cc02709f20c541f582e52a07182c2a455018406369aa7fc50303da3ae2208c775200a453c20886c0960716642c98b029517126c54554fd875e1302a7dc4d70a56194c33d54f9813e16646a454f79fc24f22938c2ff24e153d68a086a6a9e70a2c70554f19fe62cb297fc73d29d51df63be92fea9df11bc7c954ed8282501aa75c689280d04ee344813aa9d30b2c76b4ffb8d063fea997c5cb06824cba8d6c4412359306e60d82c4a473101491c54e7a28e03ec11a861504e10ede1db8e10a9cb44c43fcc7f929c71d444f4405f80be06b2907c44f241d53867e78697240d4f0e7f991470c2a0efa8e0c2931da5466e220919b27851ebe3a387af0f5a401420291c0a9bf171c36351259e0239840f48ea88e874494884879a88d30a7c1a08499027e12bc23487690e421d0c3bb8711050a086490c54dd854e1b1c81354db884e106409b54d98c82142c33b54d787424bfc9fd879aa9ab197436b54d39b1a382412a8df68c5b141431654d18a1e0be2a67c35106260b52a66c451099d1d6e0f285ba8c5b0fac7c7875b0c590ece2f2838307653b0e0f281da9cbf13842b54e3f8b5a0de26d1cda31b2e397c1278e3e9b473b0c6d1824d1b6d3b0e12b824b1d8553262f2935ca98303c408242378c1208da0c8c4fd032152ee0d98190a943382c1658e0ea91f05b4963548b82e642aaa3ec04706ed51ee158873aa31b46346cc545f823e04e49db91af81aa414e0a2815ca097164c24d86832096414c3bb4f9382ea42aa5e9c3c517a53c9e05f82a302b24cc4793404b80f2115425182e90a660f34025833502123e4c05791aea11b050c8145089874642327cbd0891c1d36a60f48f9694eb29d4128824b1d7929d66d882451b5129ce1258df494df39846dc824b1d8929ae68983151dd91e165398a7114de29d43c28a6a81ef08e481780f702653e9ea158fa693431224245848f1341467609f919d098138f62208e3c9e9711047a5537b9fe64f227c0c13f26f5276e0b88f808e6b05b44ed44d38e5a1cd40bd84d3046d392672482d4a8bb517420f8167023e0ac40af886910ce0152a2ec167023e41227e1c4410a7e12ec7e18668a89b1fa4819926a811b059c08f865d2091015609c813500aa00e40465441830252840d05439807650ce28881a0a84b0f9c1f0811494d350cc53485451671501632c93298d1a0aac994460d8896043ca0242878c1a08ea134c269050d5056027940f804a019a865c4f70a420c5c2f48546811f023c0f14ac18896432a171cac105c51fb634182a7027e40a416284150fd90b8e22082e28fc31f84045540b8ba24822326c653271619326cacd95049e393a2c4c58903b9500608f81671ea14fee255848b244137066e08ee104a239ca9f7c3e107ca194a9e7c2a522e14e5e15a9396a7470a749954bd381962f4c0b6846d08e20e549ccc43102b94e5e08f816902c54ba601284f706ae4b8e18a82d4a5bb04fc81452a987b645ea868d0d1028a4eda937c65d242d49a621d8feea4a7123c836471182861c42928c63921b1491e2ac8551208d44960a1868d224a0b8a1a7c71d069e1dec201838aa463))))) (q (q (q (ReplayFast.packedGroup 6 0x542c0e38d2d221a38746ee852100a201a4377817b8e5a05ea696c1eb1bce37a46ea831525d234ae0288d258ebe1bdc0344cdb836207946978d2b19b6542c0e385011a5a349418a852100a201a437886f70eae1e4c16a85970a8d439e8738d28834f069c70341fd8c0207f2173cd891bc2378c1f580310dc60b9a674cce903d6338a748c03b1d21450601e9254a27f37bc0f38dd29c4b37940f38dc889eb07949588f7f04c613d428b81e52a1600940228e25033606c40e3911b03d638748868ddd0a42014496a8548a23737ac6f48de71baa4ba418a85212a05443670e83151c2542ee22590349c4b079402290bb1c4a439c28b819f039e37dc70286671c1138967bf85110a2e389285dc1e503d642ec6f68f7f0a2237a43338de29c4b38949088e1ca1cf381c85dc1eb1bc940de88689e89e8701dc7a1502782e601ba7f7c6ff01493f8e30a904c9e8305a43f746c7854e1b1a64cc40d08163d02207c7f10e361a342078ff096e32dc41f74bb9854e44248134bb78b9646425dac68d0d891dfe32e90e68e671ccc3bf4bad827e40a416284150e8e1d248028fcb21ca1b0a5d2c49b25692e6e93e9302971f187c8cc4b718f061dd490c4b1fa2821a924bad2cd227d225e3219084899f159481b4389889e05bc2674387894a1212171c97507122ee45b88387176e225c5d68b1f14220b8c5c0c16501fd2c7e09f9350912f225c5d28a8382e61fba44bc38917720e1c5db868316e225d424d82e3163e3fbc314840505423f8a367d0bb0f490e1e4ba8b7105c62c7c1c48bb9070e3f645d6848f0d9e059450882a7027e49e45d2906901f648a43868fcb1ebe1e740ab840720d91b3e4ba8b71070e3f645d683891772123c22b82e3163e1b3c50882a70f5e49e41618ba504ea41a454180fb00ee48a409c870d022e224e7af924e8d9f25d45b883871fb22eb41c48bb9091e0504150868d0d9e03ec0a684698e1a3f2c802879d0d8610148364387976a0b8c58f8b710712446c5dc42e387122ee4346897502820b8c5d69195073a0e1c5b8838917720b8c5d69195078a2e6c1eb8b811b5a2e3c0b989750d1a0a8415e8a11056e326423442e387122ee45b88975091e46541ce84c10f36224c44b910905c628448d18bb4a36718f4826519592ea2dc48828bad091e0e245dc8893112e465450891a323362ed28d1c45721a146564ba9105175a0e248948bb8a20b05cca664fe9826248741988e629ac719dc82685371fd12dc65b882271ac54066221861f2529358e13c8bad1b5a2e3c1c48bb916e24a745db8683220a25d4a278ae284f340644ba848f16e20e245dc91a31f9605c48ca8bb526061e6c8028279176e46fc8d6821d1ac509e68d18fcb232a25d424781711c022ed40b8910512ea053407d920b02622a0c03c8279170215bc58f8545051638128cac45702e225d42479105232a2edc0a680fb243a41a48968ba502062c7a8d7c6431581468e8d18a110f3a1c6c4ba848f07122ee48368407055e493a8d1c7f107122ee44498897023e059c0b1815d0536051434691a323662ed28d1c457276d406680c8b70a32b0e245dc8975228644a407d8fd5142144160a08974a13300ec098501992ea123c1c4901921322ed4220940d097a1e6c8028389218a2ee284cd01902e202e4449889708ae4264508811f231604d284cc975091e13044ba813f07122ee43cd8f5f298d406605c8975091e0e245dc9019170210fc1d28b9b0196284409f82af2346056280cc171017225d403c909d0262500408b80fb142204fc0aa91df0e353d2e34690c50a9b0aac3f8873f29d90e264ba854d175a123c1c4811f096a224c44b81652022050436780fb029a3f2c3ce8799176a197422b813908ae01e403b90970cfa19e41f3850d255615aa367c11f02ca404444988970d9e425c0a2877781a60572367c16502611a9e08f8165202246bc84b454d92ea0e240b4814126fa2edc34494cd073a0e1e6d68b8f17a62e6c1a084ab02d2047ca4587ef258e11c45d28b8102ba4f7c17f80b90eee0e1a1c4c97514220e245d6854d16e236b40b98b8f26fa2edc34480ef176a45ec3f792c7078a2e945c08b9b07be11a22a6c389175a05d4855849f171e4eec5d283df299a0e744ba929d176e126c508813f095e1a2411392c7078a2b8c5c08b9b013e0b841a0924506b50e2650886cf1e9615341c48bb7051645940b8822715c637e40eb8de487130e248278bb5297e2ed40b889db241604c45c08a8300ae15bc2a28dfb1c42376c30f81b3174a373422583ff044e1eaa1c4c615071240ec5da43898c2a153480c86a712ea04fc44988972a1218cc32192070baa2e945cd9099220a0e2407d83a513b62e0280cc44108722ed47d98ba48d4f11bc23d868108fe1a4434c8bb70552406430a86a7207610e45da8643174940663488bb70d0211bc8278ac1176a49b45d246a792ea04fc25a8893112e185481d86a7176a493c22b93a92032045c955454d92ea04fc25a8893112e2c7c2a686d108de1a0423f86910d2e1a645db92bd05522ed49d4904f0d52491c30a8b81087e1a9ca84856b249e045c23d845725551a9e4ba848f0e363d7c7e58ff30f36053c35384bd012e163c1aa839d06f62e3a2a6cb1f12ea123c09f8893112e49e42a68ba5176a4ea4827850d0c2a18c431d82a90baa2edc84c91948a9b) (ReplayFast.packedGroup 6 0x20940a093fb279210043be4e0d90fe0ea426e84eb0bc2052434d887911ba16dc0b88e0d044e215c79483dd00f23d447f48fc504ce3c02706c171001a13bc26e8653256a3f1a46ec17105b2003427584e509ba4cfc11385bb10ca4ad4905921d02624174731469b829221fc255869b1b5a05cc2cf8fd9115622e446283410b26202c344814111ba3ffc45848dd892e0f7c7f3469b8d363e4c24f887c8d373e4c243929d10fe12ac1a088dd07be378c2cf92950d3605043c787e9113e4f2417148dda776221a34dc82510420d3443f84eb09ca13742eb85b71f6e206a207c5c50fa905260a488dd1fb2227a1f1c65d28d5052646e8e0d250e21fc14f800d003e006c00a81492246126c1f193ab022e493c9e1871a87c71a2434e84b1028612ac1f1869b1146127c207834110f9237646e888e9c1b23749188e0d111e4c0e7c782e2a52b1a343448916a4630a8493d88a29c1b178446e887f09d6139493d85d71c1a223a7f1c165252938360b48ff7023e49ec7068917104a405407d9469228538360b4927b057a171415a8e0c91bb48c4006801f0036005446e93d29fb70a849bb48dd90fe48c47ed82bd11ba228c32e93ab022e3fc47af879b01163264a3693de9933123c97948dd853e21fc9188fdb0e8649841d488dd091232627edc689091a3f8c943829f02863f6c4515287801a007c00d801527a53f8e9d581170cba123494393030f3a3fcc7f1901aa607123499b84c1271e20ba943c29f211948c693d928687430e849fd879b24614a1e9438457096e047c9f5868928721c348029302a873115ca00848d205a503607d9409823e059409a5401801a007c00d801522454a1e943889ea7bf21fc99b88d909824e3e1ce9394a50f115c25b811f27d6195c16c933f1146221c34682a1250e022a93dc11f2755237643f83a5073a237493d88d899330b64479933f121d103e150840f19321da29c6c44f079d4dde34685c50d894d4616c88fb267e245a981c65711460a8436152f385b2003400f801b002a4f7499f8820a5d3190c6d74b8f88822e3a8a7c49d2749393e34884f8973719645cd4daf8896453a125cd931b5e091c1258e4ea5ab0744a1c41a7834e372223ac47b08ea10d2577c43f15dd39ae2388e6aa5a317245f34da78406369a966c4a520694b2e04f938ea5930114131819aa577094ca5247d585fe0b843ea51198a364462933c1f11d21446e022819e86871234a26926686030bfc1808342a20712ac1a090b38e8a446a2aec43b0a7e1572693c111216509cea418405230909be145863d10ca089c11894d90cee349c1168273220609ba95ac01f02294a5608f8f429267129c499527d82e64df2887c14113d203ec887527982d23fda936c2ff074e171497991bca3870bfc8e14e1f8a7e387a932d11f15cd49262e392458d1a3efa908c48106e947fe00381a2a29f04441ff500181f619c2363c6c720011bb617f839f0b925144376914ea3bf044444b5199a0da101c7f84e1585c217d470a4f998c863e626f9d2c715b5372e6e58df2a32b0e8c2c98683216246462e284110fbd446e3b6835c877b0ef4a66510da5764f2283ac11f056a057a7dfcfbf0d893f9e95d86a49f6f17142c98f349f1f05b49544f858c2a49222fac5f5235604c2757c49f1f2537b61e291049bd315eca0491ea9bcf4be49574de588760b841cf82ff1fcd378e0ba917b27523e4c23792070bf63f4c32e9509258e3786116856a9bbb04fc9148fb702ad376e1f392d09bab02cca684dc59bb607046e1454f8cbe153c33e4da784ca44da69dd3691a3109ce69d824104e600249bb4d89a71a09b2693c6931f0a4afa674c02b1d5d338e0b891fe8f67197422992470cf91cb61e6837a8e0f1974a6a92650da51b8e32e94e11cc517d602382f48b3f05cc954454982c605842198483259101ce0d5805903521394002807289f3006c00f81491ef513d698591370d69134e0bb92ca89a31294348859e85cf142c2fa85b885cb15ec2fc85ba80d3143c8f040278bd2199c18b81c509a1008e0eb8de3004e379c28082e7061e1cb46e281e500463794034819b033a00ec28892e4804737940d880271bce1404173830f0e5a37142c781e500d2008ca859501038e37b46f48ce31baa199c290911b0a9213e469387b31b12010417240698dc6098c0198d88804f1cb46e281e50a3a009c7488ce2804f1cb46e281e50f56009c0e38dd4804f1cb46e2804903ca14740d182430f5606c4173830f00a213d46c4802700d21bbc2698de104b63792269c0f109a513d63968dc503ca14746d342e78e5a37141738ce319d206c40e38dd509ea1c1c6f34da79efe3792383c04903ca14740d1870705f23db4696c4a315811c1e12180490a3a0be41f4828104be36246f0802701e25304269870689eb1cb46e28ce9039e37a40e38dd50a420b9c27b81b10b1e3794671831500560b7c6f181e50dc6008c6f681310cce011427a85491a4e1ecc172c75705c91b8e13182651b1237b43718f8e99d31cb46e281e519d201140cd82631bc933a617381308dc709946f683eb04b637843718de285cb00ac18a82e51d5e0fa41a68115002e3eaa173c72d1b8a07942c78da71d22146c28e8ded1bce03748738d2704b6098c1734cdb839641d2396c1e91bdd008e0f291370a364abc92e81b10046012401d8cdb19d2)) (q (ReplayFast.packedGroup 6 0x4e9ca2184ef09ba192c2478441075212f43cf87650f3a3fcc7e58141029a218c596914710060a24436486391b223dc17f853f06320fac710461ba0ca237a2b6c48f0282053407d861a87bb06340a483dd045a15b21eec86910fe063441785911026123c22083a9097a1e6c802886309720f74253883110e6236a418c4b5106121ce2c8887f091e110440983a9097a14fc3d087c30b9217c2434c18d10fe164440983a902e2386a431c68d2391204e41782e28b23223c417818d029213bc26e8813253a453c2c88862902706340a4887f10d2204a1a1c0fb0c2a0d0a409d29d229e204c47b814109364a7447b81751f26127c64f883f11bd21a60c68869253a227a434c3e909de052426e818d253a192c42dc61f10b5218e325885b82ea38aa426c61f11e1212e05a85b890933f8435248459fe63f2c24781410d124a3ca6b86a506ae333a418d47b1c9d20be118818c90072b9c832885a8ff70ac4987474382ea41ea313c6270a7e1514424462791a21504422459191e6187c487418d831a4e742c8461b85b20fec1ff84a50c2a40ec44f45d78c3e245a2c8c3a1031a21e40a4800d003e006c00a85912246003400f801b002a05043cc848f0f361e747af8fcb029a03ec2b690cf23ea4f4c08b8ff08b2305240c693ad111d14e60b284f9823e42721d0c14911350d0e24d91430e2e1fac80d418d8292200c27c818d068612941d085391202235421f82d9089620741fd848f01f62c2c8644539829221e440184f9031a0d0c1d084a505b2112c88b90350c2a14e42c885d70a7e21ea2ebc66b04ee21a22c8c00d003e006c00a87d920661e64891453989f2223a1d0c4a5121a23fc16c844b1036429c1fd434389f2200c1a188ed07ba21e41d091f30292510c16c853911a223fc47988e309120b848cf8f130cce3b6229cc4f910060d0c43c83a110fe17240a488ed07ba510c29c853f25ee3c8a29cc8ed07ba233c46688c924d61e6c3ba887f259e13ac00d84e5002a078c2ed81af1c610d0e43c880309f20e840a4944310fe13ac2728343119a23cc29f85390bae164447d453990f213e40c688030742129c1a188f1182223cc29c84b7119a14fc16c800d05ba007c00d80150d223dec9ee813d0f32123c3ce8fcb029e189c8ea453991e220c414f874311f612d4727434390f2200c27c887f0a72233c1a188d08a7313e443c8803031a0e8429c861b0912206c25382d905ba14fc313872386fa03941ba46278b1e4efa30dc4f9102d14e643c880309f214e22c8c5c51e6114e644783a121821e621d0c14910fe240448688f506870ea4860926a85a70ea4935879f0eca1e743b58489087e0bfc1a082e12a4e436a0c6c4f90292200ca21887f05a60e84417884d12021fec46a908b122623d41d493350d120d0c3ce88731f963fcc80d86a5165a189c30d859110c6232c2a185390bc6212c26a81930e46063497b8e7091970b6478c83eb22862072426c4ef09ba13e40a488030742192ca21884d2626240c87688f0909b13e443f814910f2200c1d0882f28860ea446588d911ee14fc935879f0eca2bbc77d82d91db609ec4268911844a0a52465c87f029221e440184f9074220bc1d491f310e3123486084bc905f234448688ff121e23cc1d2926b0ff3187c57e879c8743052443f82d90742234448688ff121e0e94344848d266a1e747f9901b216e18546d788708743052443f83a11202235448983a9266a1a24246879d1fe64f243528b2d11ca163c43184a3016a42d21d0c1490ff2364c0a08149288621fc1ee88ed19a63c94989853f11b2232434483a08ff30524a2187f90946205c67e88cb07ba3c923fcc149274913e60a48803288621fc3fc82e309de137427c914f0c9620bc40e891311ea050424a83df107e36b4472483f8d1212ac1a0910c905f21ec29f882f21da221a417c4f9113d1fe60a4880310f221fc3fc88d11222243432c82a10d1a36b47f347f990f2052443f882f122a1fe47ed482f89d6200c27285d70292510c43f9007107e17140b990271c3e20ba41fd027107d401e275880309ca175c0a4944310fe0b6480388db0a7e3c640b692c50fde4e12803c5c502da38a27f3d11311c53f1e7378d5f03ce3ad27dbc16d25893d4622891c69007200c793c3db2209200e401887a9c7f0a7c9a9480390f2052443f888f1006500421f9423074a1e7444d879f0eca152c17f8e3f053a10fc995900b28c609ec4348887108605949ec4e3fa50e122c0a08341074a3c9a706c1652415200e43f888f074a200c43e84eb0036078c16c928307a6365414a8e3f15cd200e275801b03c60b6434e8689091a4cd43ce8fcb1fe61a942c78e0d101e0f4c6ca8803052a38fe0eb8e9e9c1b0b6494780970dce21f26f0c29d280d36561e980b51c7d364e25193a499331e6c7af80bf24c52bd68fe92b12761245e3518ff315e913e625a8691094243ac27c48dd8872467a125c24b1b2609241268d948d371e6ca114149829221e434d88dc91d7483492748dd84620b8a42bc27908ae485c2198ce28d3721fc34d879b11ba0ea4475926b10ad23ae34d879b200e21fa42bc48d19311a6e34d8857111d237634d888e90af44cc2f0814910f2215c9d388a309ca13746f093a890af178443f814910f2237470688eb1f66137427585b7044e0a5c42b8f0091d70ea44758917252a) (ReplayFast.packedGroup 6 0x1fec77245858d2216140478e9b057e2fd274dc69108de3e4c5d845858d22161450a46e38a1e143481a45858b0a3a6c04786e329aa1a447718fcb0f3a494c2208bba9dc7535434b869108de3fea371c6970d321a4423f847b08de12d414d8ee31ff64ea422b8c39113a227c7f386e309e62e1413c92ab087e0ec408b88da9ff704fc91490f301f63a0c5d44ee3891e1c347e58f5f0f3a186c92780b9080e12f405f839d2951161677286970d22120c23784b51dc6413c9d48c390a4a194c7fd900b113a1612805c2d92756049c9c54ffba752149461c86cd0d220b442fe8297044615ac7f3c691113a227c9234ee38d9a3b94241930f1dc63a6c34b869108de2ec42478a15177604fc22090bf17523a0c07d923a9f3b05948b14ee5811e1a445ba4ee3811e1a44a778b749d9f02d48d44ebf85a2089c14b4e9b8d222c8a1e7c451079d35ce9fa86a4811f1a4415e8293053a29bc1598e03011e1a4415e8293053a29bc1598ecf1dca11fc07580d71dc60e5c6b98383163129be0b28e0a8f230acc77342bf82e60afa078c0f1005a1e4411b45eb85fe150c2f5464d84363a22047c691057a0a4c7f3864d011d1aa632e844f20420efa351c2471b71193632e869708f612d422b823b0c9a049c8268e6327564aac28690470302408a326c6970476197434c869108de413c731850d0c9a0b6453781810d51023e74d829d011e1a4415e829312ee3b4c348868109363afc35187e90e2a3e747d1c64f1e093e7634b869108de480c7414ebf84aa09248a19285027504ce84b8132871b0e341864e8388963e72729c6210c522e9a354c6a90721057e08f816902bd1b2e1c8851b0c99156e0229432857f11bc855408f9f461a4414e82bd05263b4c13b82bf0d2e1a640478bbb0d961a5c34c86911cc615842ad85530bb6227444f85d49b671aa4731408f9dca023c74181c71ca609441228db31a6a3afa7d1c2bd1ff60aca767c6cd1dcd0afe7fd8fa30d220af4149868120ba277c0a0829d04ea3b343668ecf053a37dc15f80d70e8e402c6b8505d827e1a4482e8275150d417614f86811d9a19b415f86cd0e8e3b3c805c73d04320a12743c21504323a1a803d1450b793fee0b28fe78d2203fa7d1c69112f13a6e13b8691057a4702047c21b042e35cc0478e9a9f030f9ca944f7b853e521a7bcc141107d044e161811324721d3a798d49b01551cb6396870a9e2f0f842118419112251bc01e833a9e270f941f084250832146c1328edb8cfa194276cc3e107ce49da734c4fd036e14842a34e4f8a1e0cd2582c46b0832039407084c895a718a43108b04959b2b4c30f8acc9c9717e4720c57b0bb538b60e4935a807f00fca124e218d5e388217ac47907c211ac90982f48837106420d4e2b836a00a4128936529750ece1a883b29c43144c9f74e1f89ae13642ec4db78876424a6d5c3111de9356609f92ee9aa735646a98f1706aa3c6a6cbc479072535666ac8f2906a6357a6acc35106ae356268acdab1a2a365c1298db696a72d4c1708b3c8f030c3c92a43b3993e0c4c7b187810765379618888ce9b530bcc91f932e865f1234220832f237d354630f94788f5f0b846a8462d854e1eba019c0330c5905ae0b592fc99bf123c8ce4cd3a50642b2467c035119d333e2488de48a930ac42a44ca7a506494264fc501299d30e632e95089637140c6d448dd89162372585c1bf25750b9e2bd82e695fb018c66f40ef8d3a03ba487d39f029123ce9d0814891e30814653420f841e4c42177c4a305dd23b69c8814885d710f4175440989561022475c3a327b523a61a691d091c7113c72046df89221b7a0d7c43f2191017695181af00ba3de246fc65f0a56398a46dc48f11d523660a1848d2911235608f932d067923461458b24919f142492b8178919b010c17d837125da4952465c8c9256e53fa464c02f06aa0292456ce4b037a38b2442c4a31159220668481b51ca121fe2c08fa290f706740cd84d9253505869e3816090e7188461c486d8a064d0a0b0c16110d3051c0ed47039ab23ca40f68e688df31c0c37c4863a932127c8a693789097123c7c047a3854a3fea388c7a3175605042478881110a218c506829f0f5a0b0c425879b0f3a3d7c7e58ff10e2240b40a781170232046c04080fb005a1b84384810504ee09d45d38a7f109b01dc8fc484b891e1e642608ba7109a212c1714863891e047c0b2829d213a2df421f8c1a8f47123c44188870d1a0a848cd9129174e28348d18fe3163629fc13a87a2909b05041d483af07622e5c5c58b7d068a3d2482180b9053a4bbc506484b9106221c93787bf14fe2c6c13a82c8908b115c0b391ee905f045401081210f89204e4268902874313ac26e83a08fe7107c8b247798ef21fcc93648038c3e1a821d0d3af10960e8234dc1772551189e0bb92c68c3704fc0ac4591893e05b47a3456d80f23d4a1eec43f24321dd434d43a185b20b741e8849f06ed05260a483a0831b40cc97d4149a80205240c6882f10060f740b893a7288608b43138e0487bb0f74409887f031a164430d8591091e21fc2208813075212f43ce8fcb0ad9200e1ee8591091e21fc0c6882f0882204c1d484bd0f3a3f2c0a488630c3615b6225856c8c37123c22083a9097a1e7416c8803108a186a401c48f08820ea425e879d1f9605044749485044e200a431c1711b26))) (q (q (ReplayFast.packedGroup 6 0x1b549738f969107220c2478bab17362e9a441cf8902a621147ea803908ae220c0b88115003a007c8c54c1182e2089c22b811f1faa211413784f91fc6443401c8057022a007400f814528be057406585dd18223a3a7c4cbab22522832449c45702e20eec7f78139026210c408e8f8926120de475f88929fdf01e49da4deb83ae37aa39ccfef0e71334e3cd879d0e7a3f2c630cff301e121a689890c50cb23182331c68d0d1231aa323ca4f2262292231bd13117551636801828f21b218dc3238691096a4a0c2d584a719a6198c80b842521220acc1a3858d10d21212388c71116d9495e2c29206910f02fc32a4883910e220c8d18a0ca44b48943a74fa98a22146c33d4dd58b56129c1e98fa91baa0dd2928c79d24a5444605791108d9b04343665247855e537a230c29d01e1117e230845ea47705948fa52398b8e5372847c079211d43e615e902681e3050409d849b228e450c94790f901e136366c68ac2a463477455f8597155d351e77b8e5903da351a8eec5990b2a302461f4cfb836e33ea22fc45f23b9489e08786cc976f0bfc15780bf176d44ce89987dea4330ab49bb4ad38b8e172462b4acd95a62b3290bc1870302368a906c3ab2665480e6898e6103863bea8ffcd4f1e0207ac7544e979d2e08546b851fd8196059408f91f502c608c42e882b4a3eb032c1e383970f5212049cc4ee1a79a0322765c01726113af6817824d849a3af472282531d9539ce0b8920a8d471a8c762424d9ce639441268ee0a3e7508495786b4801f001400780b6a3ab014429092d6a33b0b748ce51d188da11c404a51c9842a38da8e0c2db05ba0e4c0a451b9924e02fc4d751a9a536067a8cfd19f09e536de2488db6a33f129434986350d6d3a3e7588f2b042e3a3a8cec2db233a052200cc01926e1374615482ab14ad2b5e2559458802f005c00480b6959f09546e8438787c20e1a4a2cacf15ae251489489e0a33b0f1c1ca519b8016007408a4f4d820643847a6930491a3234415582cb02e2383a468d0ad11a1455e008800502293d3e08184951e9e43828a2c19b25921b326f5c0231bd5448e065941aa227034c0b150ed828243b2886c1db278e02440ae50ed8cb20c8634681d705560c8486250db888212f2867c03b26d24abc33b50358896379e252916b1bce4b326cec1dd03b613648ff4a759bce40d2365ca750d9636726e0c2451d9136860038da09b6337046d8825304aa36726d8cdb104ae3942864c51b24b9387601d819a9c2713640ee4dfb86821b7a6ebce1d1c260c4470c4dcd89ae46e26e2cdcd1b8a375a6e6d0c91bf606cc6e650c9836e06ec6e347f38fe644ea851c61521a93a0e24f84cc9be304440984d8d957e14fc5524d839b063caa543cd8d150e41841308e82950f2a1c6c6cdf71be2091412482471c1237241348d8ca117120c23892d89f07138c7c14e839bee37241288d8c950f2a1ca69823f0012422a543c0451a6a136c0d04a85a61e11c48544a7f8cba161436946cd82e2428a1cdc47f0d9a0e6a53ec4a3089240d2387cfd501f61c3a3bec77d13ad29ee860808a908712349e483af244d1df634e81530efa24c45408a85150e40ec832861514fe210c53b88d9853e2362421c689027e2b042518a7b289e21061138a628efb24c45408843108204fc8938a890cba432453385851d06481c3698a7f0536413c61c8631202e17541718a7d07521df2864d12715123ecc53f87e10c2a413a1f1c58507c52a1e3328a8721922a02543ca67150e24c44eb849b21721fa43c590e114fe12747c993d114ed43265428a67257a2a1a863c2f707fd423e22a915e909f08ec143860f20991a1e1a2884e8c7318e4847406d80da04c22bbc6870aee1a923acc2c50e8e1d3c802903304e51676280905d0eb2167285fc29f142542de5d7808b174d39ce12282491ce542b6165873a919707b446550ab8866107c07580e90271429e14e82a91409424e498827b12ed423e229865d22ad422e12f941ca0f7178c9ae505d8a0200c416a502189fa070c679500b80a206d40334ffb89ae4d82309c62f0c253f9e253837a9b9f112417c4d2f804634bc6f581e71b9d3f3e22484349eff128c8ac4ee38a22073c2b545698a22073c2b44ec7894e0dda75fc45306692c7e28b820d1efd0d762328467163e0d7275dd53102ad3a6e15489f084fb09f475d4e4fa9d236ce73282451d8d237e727856e9127149428582e7044615aa3d9c40711251df605f884a8dc712ec50346cb9ca2091c7224699875e1df49e44697965a4bfc3ef4585811e05c42c2808f0d223afa2c2c08f08eb05c415fc29b294109e62b78efa811f0afc74d87b308ae1974348829304f216140a0808f0d2e1a64237887716de21e47418b6d0dc613cc77184751b6629dc7e288df0d96543a771c65d0a520c1433a8b670c2a10fc80e46cb84d21b2a74dc08f16253a0e21c908e8f6711bc34086910d2e023c2c28279057e1ecca908b7320762dba3d9c14109363a0c07d814d1f961e743d98b6f218e2dca3d9cb33292a2cba371c4490dc618fc33a42799d36161404789550f66201c771869727523f9c40293a90d2e3f3c13c4fe7902e20547e789c28f67255474d85851dc6413c30a8973091a406c3f490330976201440387b312d53b9661a84bc9dc725dc95e89729d3753bc04789688b0b1a444bc84830b0a) (ReplayFast.packedGroup 6 0x4ee21c808b0d3204ec3ce4a5794f6295a6efc457092a05947f1811f1c1603fc80a80fb04c6099c8f78e01205a374c33b806b1f964d643ce8ddf011606cc55e4ad795ae1fc25d0cf7917413e2e33c8f8b0cf93efe1528e3f28fe0b127cbd2a107e13c362858cda9d1f0a9c09f8bad205203ec08b90149cc7171c15286831f7d38fe2e382a51f7d35ce24a8c1e8fbb0c0c9c9473982064a0211bc2a30fb904ee344813f095e12541ef873f1fe61da409d828520361a94042823703d61ce2443cf5f1c7d000e443927d110e000c24a8bbb1e4e36b41718b910e6f0a749fb45b39f961cfc39b45a78b66169a671c2e1146131a620f8433246d2c061478a6e910f000c14e82c507d21d3c81990b68fc310e460d46dd853a125482493f9211a2c0436e8d58811f0e9c443400380063c9c047430d84ea275a047c003061a197415e808f240e17f4731454f80220474926430da70e1974826861511da1efc44587e11139004e22b854f0cba402493d87bf002631a41868c958ba248ea634c11f0cba413422b84b5086a05948a48c94864f3fd4a414003864e000a633c4e309d10c9e1938c61857a29ce0b982b31e390c9e22b865d096a047ca839505215211ac21a832721fd1cde7f98a728d2f14c47ba400385c629ec00141d988fa057200ec47102b9000e00182bd14fe0acc15e8a7f2a36115c9d583e902ca0072001c65d23661a5c001873714a9000e32e91b30006076200ec11f23de04d40388115003a462a62ecb1d04ea2a02423c0e906f1000e09f84af092a0f7c5cb80fd02020a8ca4b8d59058a02ec05e87470e923fcc2bb873d027e12541ef868927f248cc0be82d700051cde09f8495053a22244468bb12092356496e94a727f21b765cb80bb017a046408086dc8d2f115c93d888b21a107661218495108e29544f48141053a1a5c34494870e8e1d24a538adf0e7a3f2c09d8285205a076407e8101014a1bf439b8236908f115c7f1816524f6434429c84df09ce060c0c088470ad6371262dc77d15753166860906c89d313a42ed4c4d8196399a611c0cb20e530862a185f0983f40dc8164c11862e47525cbc29f027e51a40a64b7d875e17c2581c3af0bdd2b7e2c98d7294e704eca739142949f16ac8514a4d85c628b60c68a2d17da29345278a7329ca31a2539c16908a23f246338689093605046d68bd3171629cc6264a4f97da292c527923918d1293e2288dad02e62e2c7e493f918cd29365168c5b091e06345f68f97075e3a3a516c18d153e2b7c813845102e62c0c5168bd3078a293425084c8945b409c5818a2d147f4e5c06c9504945b36b45c5817308a2293451f8a4f0942478c5164b0388a205cc7e48dad171628345a793bd053a0b045818748969f05cc2289200949b293c6d68b8b093229348829195078a28fa516d10714592c0609f829f294d2b7e0c68710956b031c0304a9f831a2db2539c3a314934a149e447118e222e8a523c73f18c121a69e48849a9c61faa0c6c18d12e1191e29b908e8c6f3fbc80f45eb8b2e2b9a0c6c23105c618dc2f586bf0c8e43645c58849182221a45d387f708820632424d29d0d1a0aac89887f10e7e53b41138b008c6f17ac86c8b8b0d7e18dc5d445eb8bd6191ca3d8baa8bd7191c08f816721b22e2c4248451258e132c5e98ce3184631ac8ed8c4f156a0eb42f548498c8e059c86c8b8b0932212404684f9250e31aa424d0d917162e8c5d38b4f1751191e5398849253a191c524912918b1191e424929d14e61afc86c8b8b0d1a2a7c52383af0c8e0aac97187f7147e40cc9f48a2d07820aec7864a9f90924a745399129174521261718a7321b22e2c24c868d109229342c991330d4921260b890d917162df49638adf055a2a7c1d6884921d2319a424c68d093221225bed1290d1a126462e8849a04a164c4244adfa2f60f145d48b7d20962e5a54fc4990d1a308460f85930d4a3f84a084a7385c629cc86c8b8b09322a7c1d784c10f3a3f2c9368ade953f4a745d14a7382e243645c58a7318ca293c635884318be4b1c61183ad0b264f243ef87e70eea1f0c8e78c4f078a45ec634853f0be529ce171817121b229cc9638de3045a2ea45c58593044e15bc2de8ba7153e3cba5a7c4410d3129ce0b890d91716126453983af09821e74581cff327922ea2539d0d91716126462e859316064f247058e2705121fa4a13820d169e1c5411d8dd314e640b2943cc5f184652bc9e451dba3b6172c2e38c4aa3b7476c6324637a7923f8431b52858fbe172420452838cba49de99c938096072e2c2de8b031c4d49be89889c0a4db0504a4251f58ba247d2912c5250cf946666658d4ea1b33abc1a68f97174542461668ee6a093050424d86968a9b1a342a691308d473b4c6dc86a304aa08fc7824ee5891a1a247725017a9e21fc27cbc24112e13e26663843484e709cc7e5873f1fe60aac07842738f3a1fc415582729d1f48944f44b9b856a383a449c79917d909061208710910711bc23f8376857f1c347e58f5f0f3a4662120cb8b110608c412082bf11262b7e1138ade9127224c3f4848f05c62cb45d44893a0661e645d3447582e25282120c231057e224c827863302e2089c9f9824108ea53546fc8f969127413c9d4850d0b0a194c9038fd309d2224c2ed42bf82e20afc39d4661856215263fd854920924b7c24186610482)) (q (ReplayFast.packedGroup 6 0x1614a2d401382262a0c0898fd90226004c0018a0d18c22ea43f68baa8227004c089832b10b241a407d83d90aae1d642b088a108d1158615388f88aaf209c234d33f05b241ba1ecd06901f618ec88b91d90eb23174234945707b22eca234d33f05b220cc837432b8026044c00188ef0aae41a407d832b0eb241a407d8469142d155e3ac906901f61c345d943d9827e4154a3a42c98c2a1f8a13ac4570c8604448ef92e90262487446a41138226004c42c82c9120e1d142ab82750c5a10cc42680fb0c7d09d613a83d91765155e42c82c90226241c2ab85610c5b18b462e95191761158622485610cf618547ee8bb10c5b123c31682a70589155e0898907002621643a287ad04eb2ecc59285570f4609d49a447ad845e0b223d1c48f027e4f94a58463f854e23e432b82a7027e2ec424d906b23090f6621983d9109a03ec9148b871f9610fc9284557891e04fc3d682c31ef22c921e3c149078e4702186c4490c7e155c33a41138026241c42c82c90e8a283c00987a3142e4f2c50a848f13e21a0c18681128f47112450b82a5142a15847fc86150cf6195c1ec907f087e281a3a2c2bd1f660f8a39bc13f05862e64443874689830acca6a42c98026216448382c90e6d0cae9148fcb0f3a494c15184071bb90b2642e8745091e0b8c4f8832b061a0b243a3874f200a40cc26081af075e28543d18a07141220f4025432b80ee285424784490656282444284c1035e0e7481c8a06910b1e6c80287a3142d0cae247832a8e8b0af41f1410f821e221239bc2e3002621643a2885908922ec424d8b9701f61cdc5c690410c2a3dea3a2ca5114aa126c344829d0e8a521c56f80fb0c2a421451b49098b925232483c85911af190c7e288d691f703ec47cd2291bba3f2c203925090b3000c42c48ef941a21745d148d78c86044497491df23f238cc33b46bf8892190c08886bf25d12356719867a8d7f477c73e40138006004c46a859102da49e47c787ef02da2f4c35f8b8b0bba476c64e88d729ca318a46bc499095a1a0c7318c4b02820a841a0918c91ab004c001885911ae41a407d8469267e0b6435f82bd02ca222c15a88d488d30a84247868d08d240b246bc8d7057a0a4c0b286bf057a0a84a9948d795ae2162331c471027a3ee2204c5c3224503fe24c8ba105c5004e0098f4100263e3c00180ff11ae31945c58bd3189e0e8c93c8c6b0932050433193c90fbe476c20448d782da49e47c7948f0cba3d1c23786d1089e0af470582950cfa14941128f8a8027000c00988d70d3a4d445d59069267e011c0b2890891af004c15e88d70526059448348d78026000c56b88fb11f2468a345c10927350cae1d784c10f3a3f2c3b58ff30d15004e07f800300262164348865d096e0f84224863b20d24cfc32286752106047c19542c791ae0f744774013858e004c5c04bad842a3aa2581c2151d112b5e08f816502224052345d3f10c2a164c34586a48fb70e540a4468b8d16439416f87da94a7164c58140ff8b2203fa483c2bd056a0a7470143438a660d0c1fc455f830a4c0207fc34d00060af408f816501fe1a74483855f26a24cb4484c2bd056a228419e49078eb21c4207fc16510b2477c07f4859857a1c423acc4490c7643f23a2c49b183d157e1208c5e856f10840ae415f803a132209dc5c516e1000e00182b70abe04ec0b9815f21361fb45dd415f856e0a9c09f9029058a10543a39005279e0b8a001c55f056e04ec00182bd02e6057c15082b90d1a380c71f8a59213647ea0afc55f02e6114400182bd0e8a0f6c2648471056a057a3a2c55f17a60adc09d829d05c62b5c5ce470d9f7e0b8a255c4ab24411b26238905a84d709ac136455f856e216415b813b0abe2ee4529455f856e04ec150868d028212b424a83df1c7e31b416292450e8e170c2e58745120e314a15bc003177a04ee09d859f056e3f246ef813b000612542af92610abe0a9c09f8b1d21e61c347af873d200a493c30d868d082a0a1410c86c88abf4f942af8a0f201e09d44f8455f845e275a15bc13b0b3e3f246ef813b00060fa415e82b727ca1d647fa89090c7a44842af85571baa0bcc7888f0707d62eb27fac7ed1f911d666ef800327ca3f2409d849507d21d64484863d2366448432b855f1baa283c5038a090d1a10e495247599f92377c00193e50eb2283a7edc3ab21f537562d590d508fe37527e4c13b0b3e000c6ef8fc927ca2ecc09f849529113f266ef8003142d377e0018dde9ef309d45444e8f83da34a26efc457023e0af40b291ef056a444a53dc68324d1241e1e380cb067e0e5a09dc13b1fb2241a1afc61506bd241e17189070006539424a8a7b0872316253dcb59028240dc879490794f6000c4838bb31ba24922483c00329ca241c48591a291fb23fc47e91a295af17149224a57824201ac09c4531894e40f2135d0f504d5017e21a853100bd1b76a728c708277000c09d86dd02e6295c5df8e8f1429295e6d68bd3177e0b8c0a0868d173e2e4c56b8fda920b150c8e146dd8dba04ec16382e31b5a000c50b93f9172904ee09d8905058e242650a91291761241609d86dd9cc60b8a163c45702ca047c70580ff202a099c8f7904d0cee197c7f784dd09be468a09dc003027631c40458ddf0f4e0b1c530413b8006377c1718003092a295c8d0829f172e040407e9469251a04ec48489050db9) (q (ReplayFast.packedGroup 6 0xbac313952a8db71a0c32c83d9087a187c07d89171ce629a222fc18d027e117c591930d1775117e09f845f16424a4494546cfa4e618a420292888d1f2d8c0ba8b652776524207fc06501fe0412342c5bd1e3503fe5df93bb031a0f7c75787431bda03fc5ca410580060414589466da04e2cca311c1731ffd173e8138bec8453000c8138c00820b000c31181050b3e173c5ba41058c4608a400182ad020a2dca311c00316ed173e00182e31b5a05cc9638ded16d22d9c2d4d04b16d514ee8138b7288bf18a436790f28237171c2e58be280cb019408d845f044e2b8222fc0650212046e94e90eb0235105e32c85c5082e0bfc22f44178cb212b429f877905fe105a206d0c51fbe4382032c06515c20194573800315b20e240ba93bb1d5e37cc2068f8f031a2ba42de843b052e3c049398acb15a110364f089ef14f6279a1c4c29715ce0e243278acd1e090e2600193bb15b10b06314862518ed0afe31487a48453000c5ba411b8006281208cc5dd1e05019603281191766283c5d88b1d09360aac0828baf1faa03ec11482e31f6a44c208cc0650213000c5b74065820205d408482bb142e0aac0328a1313e2213c16882031c9d01961558a1500ca4eeca8e410982ea1d0c15f810905c6046408d8b21226247943f8937b162d04662288bbb113a227c08c411b82ea126c341811b1faa3ffc07d8a85031a3fac14d8629080a4ecc8b8411b893644c43f88ff31f764eec7294109857e046c59182ab0211046e32c90c50fe2152c08d410980ca187c08442bf88a2228445182bf02322ef215fcb25177e22143f4878b0237438408441198b520e22084d3bb0319041631080648203000c51f8a0481772fe42c98bd880cb126c84a402d82ea382a009c6e50d1d000e42b80031772173a001c0030b9e21fc0099117027e0b0408482a3005a06c4444888d1746125411782e31e7627a481492ef205a045c20984150232046c3a580bb01f604043b787650ada1b6c5bf86ef00c900b6160813f021251cc1518a81174610f4336874d017202fc1718b9922ce174421787a8802700b403b810505820a8c0849449027e004c58e82e30e8a4ffc5268737080e112c38c85370a7e457c5bf410585820a8c08494490f6e1cda016c2c105460424a24813f222a0af416082a30212512415f82b310d63b32001c62304860b0408485cf095e04fc1518889111a2ec424d8d5925ba529c16280bb017a101c206841502321d1c3a4874b1f96152c7f9876f029a15dc01686e10db61c243aa81050c3e5154001866907da1a1427b853b0f45188e2e7810905820a8c58e91cb1761173e16082bf141d10de0a480cb233a243a15fc857057d0b0e2a28c24857f0afc0b282c10212004c1618437045e4f649058a4d01f635ca21bc11f02ca079415e823305820424a3981e5221a40ac21b8499013e0b0408494730282188a21bc0231bfa16ac5c642c383ca0af414894491bed0afe16185cf0f3a3f2c247902d01f604247f9879b0e7a110415e93a30fc609dc42c82bf119205949058b01086d232670694a2857f0afc08448599c1a299a388c6152149118600388588587059408f82c115c21c44161938317610b0e14e82c10212118416194732416349c07d951117451c4616081411116223c08f81652022042415e8b1d261a1f14388488782ca3802442c49b217121fe1608bb290c741047b6485d8d062a2a42bd0c10b9d118608487470e921cf47e58ff3057f4284230406580ca0afa413c49509322e2a1e1c3c31ea11d3613d8ac88583447c16043d9887a187c7cb42c1821243e41ec8f27142a14e45e98dad08a20f6408482e30582209c6068c1729462a941d18856858314fc14e882729460b043a687c312122e7a15fc43d0a7e46dc15f43d987b22174084861f092a3dea42ec3d91b5a05cc793885d08a20424a06951090bb042430f8a0905c64fc43f487e50f161dbca498f3d01f6482c4eb48598692484a1ecca8300260f6200ec01d2151215e2a094029067125c8ca44db89b6547a185d1c1061515860578560904f0594900480389ee41ea1d9c02b07651fb604088ca830707b40c147e3a1c604223dec1bd21951ede11887bc8f5b00a481047a386ae4172309c65b0c2507fe0ff887e8eff00ac64f47458f6e0422389c18d1305043e225810e8b9f1e6408440138cca004a2e6d2090b9a173ca0581491f990c0616b83008e1b138ca7d452789ae149a31fc4970e2518c61e888628c5b0af442b45a982ca517a001c8030005060e04088c880e7060c039418980c6062227cc39f2031136e33289fa88d339e46b7821b1d8111162a08d8c857f14fc221831c8213000c00982bf150604221eccf2714990afe5268f27021108de2228da4821311a40098003174e08dc15e8013053a0afc0b28b9b11da112c247940901f604248168fcb0f3a41b421f93b709f2234a15fc2bf057a0acc009823707b223b444c85a887b3050414e848f09b6497c1ec42bf87b2004c85f848f00060afc5dd8cd320da101c7f88a470e3515861e98f688aaf047c9174133823e0594808813289b7004c5de4237846e004c0018a4d089611a4a04848f221d08de0098469091e08dc509446980262eba1ecc01314250cae80f867a861b1dfc089c65d061a190c318811281ef09d422b823b050e03dc81784db00f2421486341138cba) (ReplayFast.packedGroup 6 0x723d4cc0718260eb461946f98df203023d2c5cb1e0500b60168f2712e51e464d5899d073e26da3c6c2191d511de6490891f05c224923aaca3b19c6292a3a6c0d71afd1d2e10c8d7e8e8b273c2e489b68e3326ac170899c8e2b079c6a746e1a69e3a2214fc2ab131900b601690a70f2100b6016929d12e500b614f802d12e50a7e14f86e1124e522c0b992c7093a1c62370c29f123a24bc15086e0853f0a7c4e389a3130a4fe44e1429f88a20a7ca45817300de4b1c24e8715134a26ec4e5899705c219746d48eec8e2b522c24e8173258e01bc14f874513521c544e84745a91612742438ded02e64b1c037829f198a1d1438a87499366050c41f474582e601bc53989a68e6f262430f87128e1320cc4d9429f8e120a7c37047158cba113c38a8da91e023bb42c994308e3324a4490892d124a247c2c994ad1e021c5449547178c3e42f238ac65d089e49da384c91d12fe262c4c380ff13191bbe24b90b08dcb072c74446e185723b9a36dc6db129e26942cc89cc8db71b6c932859713511b6e2ca89488bd73b4c730950f037e4d3c6894101820231bc2f58c3c82030404583859315ed0786049837506f6010c17c84d903c1175e32c86830bad1b3e001849909362f6a361cbff00de289a360c17300f20f5c9f14151892a524c3c687870e2e1f940a8846728a910461d1841081ff03fc9e4466d95ca50444f145cf88a20cae08f8fe48277381c7478dc8820316542cc8c3a80cb077c011401980ca006458e4065820204ec2e7832b00c9173e09d822d0032040409d817100ca0794445884f08ae451454086cb0316223c165918b1ba23992080c13b045a04ec0b885cf0032040403281e521da2ae40c58e610c4738740cd80450261173e00c8baf00ca04ec11681e5228a52dc728818b15010cae0b8822d08ae07942e791371c3a2bb419545cfa0463b4c730825304a23c141308db8857f42447054299889645ac53a413b82120066080806500324a7409d817505323ffc8f2818d057e189c3a185f5164607942de94b516822ce42cc924a857f05d47ff818d23ca079431387431bda16f415f85dd05c62b4c79a859717250afe081813f24e60afc21d87e90e2a4c145bc42eb813e165c6af429982ea114409f81e5053236b49dd818d104e189c3a185bd05d62b2c2e78b61168a2cf404f8b53075a478c5a683c51aae487c78a45cf8d061b6ca278b4285d72d7436d8b5a853304fc6d693bb031a209c313874305320bac08190c324e60f643f4843b0e2a4c146054299853231047a68c7282774a749dd8dad0276173c31189f08b9f173c0c6864f03ca17842de8acb052e4a4477f45cf8b9e188c34d89fc8c4705d48bd81e50cda180c2de45cf83ca0a5c3a18b5d0c9e07943a185bd27fa4a5c5a0413b9b5a4eec0c681e5020604ec2f085bd0b9e188c3368a3d013e165c6af8ecb1b7d19b60ba8f4708e2079408f8fd5108a057414b8ecb219e4f1c56346238b9e0bac0c645cf83ca17842de818d020618a42ca8dbf1e6e3b7c95882611b8239ba09dd3bb0276173c981869b14b5173e0c681e50c9e0a5c5dd86251e0904ee9dd818d020636b424a81750d0649cc15f83d9080a10ec3ef87e9200a1c54361829b0b9e45ec542839d0d3628e404f85990275173e0ba8a8514b247a451842998206125493983d9087630a2082d13d1aa1006608080650032447c0f28003020a36b42cf85bd0c7e188c58981e50532000c2e78bef17b6040c04f8db51d9635222e7c827027e1a0c35287e90e2a000c5b68b6902064c121f9c0f5261104160f282990006409c6d681730cda2ffc5ec87ef013e548432785cf1a9a3b2c9214019820201940828fd90c46000c00c89f3144e287c24d868324e618a415f8103080a10ec3ef87e9143240143c586c107e60b7c2cf8a230b8a287403c92928033079414c844f000636b42cf88f30b7a18fc347809f00323522347c00316d118fe31f85950b2e2f6a31fcbfb0b322f5a082c065223e2a0c0f280030532548432781051c11006600c80171d9604ca082c00302d227cc5128a272782287a080c065020204145d9445f88ae18ec6f3884f04990b0605787c5023a04848884105827e0794082929d02ea0b047ff91e5031a117c5b28b470c4e1d0c2cc8b3f0bea16f4925445f82ea45ec1ce8fff031a479494e81030d36189c6f6845f18ea31246188c570b2e37ea22fc10308be027c98285990c7d117e3148c432572303a160d29d0d1e4a749dd818d027e040c160874308be3d349828c770e2e1faca0f445f88be36b4624445f9b5a311c62190e1227a430a114c1711fed04161148fd9020a08a40018b37027e300c24d862317e2040c31481510e2e1fac861941f17fa4e345ee41058006027c6d68bdc8203000c0808b59166e280c082835d91c62112082c003166e4a74347410180ca04045d9405580aa058a080c1e5020204149dd818d02064a7414b884f1da636e47628249048a3c149588e60820b0404082818d253a193c94e82c103ca0a5c782413b86ba4c12082d3bb020101960328ae1044e019408440ffa2121f7a032d11f00ca041407f845f02ea3ffc0c691e50d9e2c8c08186270e8637b41718b9f172604ec5c246cf82ea3ffc0c691e50d9e1a6c3138ded162e0b8c58a904b1631117e03293bb08bd0bae5dd87430206125432c862505c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb41b985e706221ed4734460b8ad220ca01ac4fd069a0dac1b88ef51dda00d447745699e06398401685691d52079c2a3cd4f0432151a2b4c79700d1082677d8027069a344c90183b3062e29ac1b38ef483fb01a40fe952f00d207f47448f031eae14120fecf031f3635fc3cb878c805b39840348027069a07f477d84fd04123aa40168e89036e15a46a785e58e4e4adc75c4569869a0dac1b885691de900b603485751a2600b40e4886d14c515d6013834d0f5a1ca437f83730e4e33a42ba42099cc207f4016820900d115d677683711a9d08267308efb09fa009c1a682011ede353c03f802f01521bf42c5886d19e507f60fe8ea92a5e182c78141fd80d23c0c7ab8d7f03fa38b432641fd80d239840168f571afe3c0c68981fd036a1e5c74441fd94c6086c372402d80d23c0c013834d03ca08240fb8d4f1d521c9c37e858b043254bc6bf8f9b005901a67818f010aea01a42f28ea903d607f22f2c1e50bca3a447b584d91d121d7428245e59e0239840f681fd81ba353a034c57503ca3c0c7808027069a344c2f281fd1d5207ac6a788f11df613dc3a588d500d11d2e3d581c72a5907f67b581fc8bcb3c042ba8e6103d23aa40f681e5233101a668980691dd915d67818f010bca3bec2ba874b1a261eec744952f039a07c44838a628f773dac75482190f73034c6bf474b8aea3c0c013834d10061eec37f87b91ec633a4776874b1d12086ca978d7f03e24f1a3a5c027069a071c7b587ab1d5208146a78083004a02a22bacf03004e0d3440187bb0dfe39842ba8ea9043235fc39380d11a9d1c9e0178f908aeb009c1a688030f72162c73087ad1a26178c2ba87271d1206dca7f821b019a353a393ce610f5a344c013834d03923eb42618d4f10da1c9a2f2cf030bca14440e7874b1a26499c754935b2a591d2e781874b039e3dac0f88e891192298a2f2cf031e0217946898e2d1d12034c28245e59cc23c0c2f28d4f1196228c74448cb84362522451ce6100523e6c6bf8f8d0dfa162c48b94fe8bcb3c0c2f2874b9d5254bc305cf9b0e9517960fa85e503fb3a2410d81fc8bcb07d40e5891714c515a66f28eec8a0b086c6bf40cd819a35fa0e8c33103a10ece0128081282a479c05141fda78e35fa034ca6b19d2182c28f4027913a009a016cefb09fa21b475c4027804e344c0168517040e0b9478180691a9e223477a91c10bca141477691f70f56111c0e781c706763a2418282170766160475440a1a3ee421c8b540338d3a073c771950b0ad2067c3d5830f0486199431e80451dda3c140198db880d3145c10382e51a0a083c75480d1038e3a1c6bf402d804e39844468ef5005a353c43581fd1df601a418780a11dda142448441fd9a26223477a802d1a9e009c4358e61062e232c4518eed0a2a07f2034c6010a16336c9c48e891d52085c7819031044a19fa016c88d004e08240688d7f00d200b419b80430a2a02dc1728089119d00b66bf8ef5004e00b430090311e0632141c1899f075e26c2034c027111a3bd4689802d00d2263c1d789970c0208bc9018934914700a49aa87ac8bcb3db477683530626263a1d9c5170302467c2df4027913a3c040138d4f111a3bd41aa8d1311460ecc2f28efb066e17a44d2822f04561eaa2f2cd1311460ecc187888d1dea009c6a78f0106aa14440e789d71dda47dc3d58391045626942f28f0311ae1f2a4ebc501121202044a448a39e02009c6a7888d1dea0d5401688a3131e0ec44d249839d12241e0dd8ed291ab071476943b3804e353c780830f11aa241c77641d18bf60742013cf0101ca034406e8ef51afe344c0138d05040a23c47548efb062e085474481c70f563bb419b8351131d009e6898e61004e07940f48ea901123d8405b8f0300860ecc776494fa64e4bea2fbc5f723d5233e3c68f0290db070476947938bd23bd228fc5e32695009e7308d130a3e3bb448b8d13005221b4394872b0dea1e4c467850f0a323bec78280271da5233e68991e1061e019c027854781a235fa28fce611a260c4c1a88917119d02866a78d130a2a0c3c05081fd9cc2344c0f281e705ca3aa478185811eae4e240fe8d7f0bc23bec90184fd0a3e505496985468143353c4358e61004a028437e858b0de61eb477d894f1afe3e6c8058e88929f39846a789172829235673081ed1a26009446a8ef506523bec3d687290dfe3e3406c8d7e91ab39840f685031a2600941aa88d501563c0c37e858b0bd633ca16ac517040e3a42018c0311eca0b52282c20710d60b7c1878ef5066e242430081cf2a161414a1493e70c7a3c124a4c8591afd245e0df8ed292130d4c9a249079cc2344c01883570f4607b4467875f240606d43808e891f1a3e6c6bf48ef86220b520e8c52503a244e2465c311119523560558f672991232e1a984fb89f64d12451c355114608ac1178aeb153607b40f58e611d523dac74488c983723b4a451c3550bc2009418b83131df63bb42fe8f6d1e0639842ba81ed0a063cc2435c083010221ac75448a1911a3bd244fc51523c101a618b83131df601a4776489d81ce382a447c2191e0522360758e0a911308546bf4885839a073c3f1487f9fc25152435cf571afd216606b8e0a90af2f545f482e1178d00b6537802c909f47144c648339d12086c78147eb853a25a214fc29d053d1f8e5358efa8e8b171c3a2401d823e) (ReplayFast.packedGroup 6 0x3c7b58e61001e01a410981f5036e088c1bf41b79e02003c0fa81fd1a9e07b40db41f5845a01a40e58efb1e02003c0138003045e0bdc78185e3004e000c0fa809301a203946bf8ef5072e0e0c5f1421380d21e5400741d183da353a007c1d1001e3c0403481c726da0ed477d41d1842608b413c41b7804e000ca5e400f801e08b40db400f842606dc7548f0100d208c415f852f035a4db477d832903ca07ac6a781d1001d0afe03481b7042608c415f83299082089c76992591df607146898e910766146c7688b0c857f3c0c7808ea903d6151a109cea91cc206dc78081e900d2210476981bf0382084a0dbc069036e071c13cc1b71e023aa401380031cc207a4a5e42139df64d6c68941b780d24d7c7548f031c1608643a6417b9d12084c15f406982f608b4034417b9e02009c0018069036e353c0bd81cd04f105ee74483291df63c040bd8068876b17a4450417b9a2606c40bd88a084f309e47304329804e000c7808069039e39840db82f79a9e09e60f694bc823311c49084069836e009c7808e891a9e13ec03482f7086a398413c822714c61eac19481eb013e3aa41da84f50b2a2abc56283790b8e0eec08c44f59a9e009c1138a63013e2aac446837884f33c0421a8e61004e000c54a8a9309ea07940f88ea9010608546bf80d301b2344c77a802504f20d549b586f089eb2b641948595153110d6013800303da00bca7f8a630e52089c37a8a95152609e468980d301d235fc3f68ef484f3014403383b1114101a627d8027000606dc6a78e891e020bdc21a84f5152a09e4689806901d21e4c77d44f59a9e3c0411384f514c509e6012802700062a545498a9704f2141437886fb0eae1e8c77687ab03ca07c47548083042a02946bf83af01b23bd221ac2f709f6009c00181b71a9e3a247808e6103da53fc53187290dea089c54b8279086a1416028940e84f3009c001830f297209e217bc4fb004e000c0db8d4f1e020bdc730822b04622b643d5809f0dce2a3217bc1ed05ed13ee74488c9086b227468940698a2201a421a44f583d64dbc7544435a4ce54ba1dac65d044e545a1d9ce9126d2146c33b438f86d61ae21b9c46f0d790dae23791d686d311c490d43298d6a18f427a431197e6000c4e141b7836e07f47448f0301a214120dbc0d1036e3a2217bc22b14c50b9e2888f7684130b340d3420184023bac18b8d0a84030c441898d0e83233a5c73d412b82563bda053c0a71de105e60d581a909ae00140cf412f9af234840f68d64825739640f48ea0819b0f847e740ab9de2395c0f68d44814f3a7c0f48e56814704bc095843480ff07940ee40698a221f2a026c77d128100d6020804906f900060538001015500760b4801c806747dc194916c805b330c65c83eb191900ae18782f6804f00b403485f90af600d416a82070a2e344c2dc80331df6009c0d881bd033e3a24002934c804f00b403485f9006a081c28b857b0b7200cc77d82d51a26009c1a6802b1a9e21ac012804d1d12014403f83671dea0c5c05191e700cd01fe013834d005a01a401a820705aa17e428b857b0b7200cc77d802b09f500ce292803280570b54689834d06e223c41078eed1df6071c442802b19d234ac7444035805a17ac7308069005a009c1a680351a2601fc75480cd1a9e00bc0f387270dfa162c679817909fa3bb477d81d3065a19fa03fd3c500d100d603180351d1215a4034802d004e331c664818503ee3d5c1008f6f012635fc6a7801b012208242858525239a0b9a01ace610052018c0168069004e14bc725834500fe417c0d681cb1df63b4c3cb8ea90aea079c6a7803506e61ca4054c191161609441228f051b720984762407f80d200b42978e4b0bf2009c1b5838f076a353c6bf8f0d041101a601680691df601fc0548368836f2eb46bf40a980fe01a446a8efa80ff01fc013802d1e0201a477d81d10152344c9a78e8901d20de428e92671d5208543dc40a9804e00b478080691df607446a784f7004a02a474481b71dea17a460841b781523a24016807f01b235fc10a8ea903e237e2054c027005a3c040348efb03a2353c03f834d038e4d1c6bf83b3062e228203fc0691df600b4730807f240606dc370407f804e00b478080691df607446a7802f03da0d34a7f87290dfe1c9c0548ea900fe177a0e8c1d111aa0da6689934f130507460fe8ea903a2344c066d34f1d12085406641d183a23984102834d009a0da20bdc5210f7a05ec3d8404d80c614bc0e381ad0f5601347768a6b19d200ac69241d183fa3aa42bc81e903a2344c9a783698c163a220e8c4f7069a1eb4394872b06e61bac674859b1dda17a41b48ef480d300b401385fd0a4a01a4744860b0c9a1b9477188c903a11b9632685eb00591936013802d00d23a243058d4f0a4a17f4780864d1cc214440e78ee30e963aa437281d19a26074419683788dcb009c1a68051004a1b9437e86f28e9707c42c391a88de7020c0f580a88dcb0c3c379940e8c9b009c01680691d12182c6a78f01069a07b40178f9529fd182e0fe85699d52216444441fd8b0e130a034c02d03964d7a016cf0300d200b4744821b1afe3d5ca97402d83fa3bec034802d05aa081c013834d038e083c3d584fb9a9e3bb4535886b09f500b60348f03004e398401681fd1df615a4744860b1afe3d5c75481e71a9e0dac1b880351dea)) (q (ReplayFast.packedGroup 6 0x7fe8a5802681ab009c1ae80a9a23e02a400180d516ed04861eb910481ab36b40548003004e167c0b98ded258e2da40018b7500062d9c2d482e28153009c7ec8293004e02a44ea8dad135603fc4e78593104620944c6812102e6522c88293f30c9a01e484b846d08e20e7406f80d51382267404a88e903fe358a07fc59f004d02a605480271316167c4c384111b5a03fa054ca3f02e602a21adc9cd247224b2156ccd119ae0d5c64441efa47e3e7c33b416f892e0ab2082c49729ea0d62054c2a528cd009e25c802702de1b0c01384b900320d6c0f78dad004e05bc9dd8827031a05dc31380a9051204141c18e1503190e0e47993bb031a05dc3138c2f11a630a4228910521a213d2082c3df18ee30b49328ded05c20504346809f020a31521adc74302dd07be6d680a9188e05bc01384b900320a2457c87430a9a30fa0b7d11f004e000c0548dad17b230045ff800302e63c9c6f692c705ee2f948258bca820b0e7c255876d06b502a688f84b9004e00646d680a9020a0a240bb816f03de3c9c42f942c8657037c6af41efa77606340bb951101f63c9c09885e3188505be9dd818d02ee189c9328c3118920b8479385f50b7a45a463a41058152009c0018dad172a300c5418bf102e63c9c9638bfd295a2f3a054c4b9004e00646d680a90512189c9dd818d104e10f408286830bae51543f3872f046208b46048a6523ba027c0eb81ee820b009c05484b900320a2487692648153009c6d68105015205cc79387ef149902a6341800307d205cc05492c7070504160138003020a2a0c5f74105804e000c46188c51b5a0fa40b99105258e0e0c3538168804f36b40138105223e269c4e8849712c6274c0b78627277626644de82ad85c210ec31492a107d905be4e885df13a50416082929d020a4eec0b78105004e36b40c68627055a26ac4ea899d295a3c9c4e742ad8c4e063438b89a90de23c9c4e6416f820a009c6d6816f0fde0634327862717a60ab44d589d5133a1e445aa94ad1e5a0f6c4e742ad804e04140b787ef031a2f4c3138dad1e4e0cac37986f11399041688f8dad004e041437f8a830d82149c1569027125d0ab60b992c700de0ed2082c02721d60a4a013cdad020a17ac14483d9134e254431393bb092e16644cc89bd05c2009c49582ad028648f44a8402797a626cc1cf82ff004e1f4a2f5c1051b5a274c4d3911f0dde177e7938ded0e120bda082cdad0dfa17ac14582890bbe189c9dd82bd0e261c5c4d58953020a267238bc2bd0e26187c21e86c11f761f7c3f490050f160fb48c387788bbf189c0bb84511e4e44146f685df139917ae54187170dfa36b48828f27204e0f5c2f589288e2f1bf488f86ffa04e1b8237ed505003a03540b443d985162742195c61f1f26121c22883d91f7603ec3ef832b200a461c48d46f3971626a44cf89a50d061b0443f91d2876b000c48f891908860ed2378c99b0fa22592377c9d100062ffa372cbfb00062732370ca27000624b2361c28b00311b06249949e8d7b1a3414245cf800625eca918970815302a43f4878b0b9e524a2b4c0030d1215a433fc53f12d516461d1849b0d1205045244411923a164420845eb8bd6182ca5689208b17162c50d464d893a46ba305ca1f000624922f5ca190006247a2f1c43d092a187c2f185950d421fa43c583ed00f22e1c1708b948bc7178c6f944f5892a0e741e285eb0b2a21743ef87e90ee6442427a8a3a8bd737cc57f904b15f1178ea568afa8bbf0e742ef45cf81f6173a2efc9d113aa266c20b89b48b37125c1f786df0f0e118c3f286a48b17286451294ad143d15d63e085ec855b274c156892a8ad31c5c054454789b2465a08dc11b25a103fe07f897e8a4f409c48e4411923a25fc4c68bd30b261bbc3418981109e10443ef4521800621a4490412191e6113c00182e31cc6208c4d58173203e2f0413a813902622704218812101f6043413386c1004219ec4ce8537075a3f0485789b688cf125c1518adf08ce40a227dc5c90fa913d6521875522b5131e2c986ee857f1bb44da416982d20afa1c1c06f0d86286450f8a1b0d060e0a21ac87316850ed63418659098e2762082c10528250e0e08280a886ff124c7cb42bf88a247ba054c49328a9009e4e985cb1365003e42c802702f608cc689888d1dea02a477d83171afe013c013800f03ca081c73092030f5a4d8c21a40a9804e05ec119800f1afe07dc754936d1605009e42c817b1a26009c0018d7f076a3a240e58efb01523c0c4468ef50bce0c5c1c18bc9190a2f8a054c3b51d12072c77d81c71cc2344c0148ed31afe013c0d8800f06fe3aa415f8ef5062e019c378872501510dfe0fb837e857f009c0728d4f02f6000c0f394bc82f705ec007822d278a3aa427a8f9b057e398490180d1044e353c0f38a6289eb003c9e28ea91afe223c116935f02f510d6007940f00ce353c014820f1cc105ee21a800f1eae05ec75444359d120ed66bf800f278a2eb2172c50b05ca14944048e4a857f071c10381788403080415f43b39cba359410c8e38865335ac0f38d648447088c66e42138426205217bcbf90006272a17acc15184a30ec1cf8c50857f3bbc68683151dd109e660287a88447340c0f38cee8427000c45941238246414a0fac2db05ba1f6a094c32d007a15ac17a81290a4d06de8a8815680d33894694400f80d2) (ReplayFast.packedGroup 6 0x126c0138595165a1f9c165822d0f861df42a085ed0be6170c1ce86d70daa10cc217901f08de11fc84e8d270726037490987a8817702ec17140d5855253aa05dc2a9209102a661a9494804f02a40138de3017502a605d929d017603549dd818d0c4e009c7938dad024207bc1468ded220a08b41ce82e301522d846168c55120a2b0a054d105073a009c05d822d1bda0a346d680d51e4e04840f793bb031a209c31384cb0b2602a44ff8a310206166a054c59303fe0afc08180a917050afe59d8a711696150c667428d9e4e0b8c1468f270176189c116856f02424eec327844517be3cca146c0bb02424eec32780bb2776216c0c641efa77606344138627099607bc5a18c45187e28ec6058873020610ec1f887831bda1dd40478c3683df4eec3278627045a15bc6048b9303de3cca090c0bb01aa4eec0c6862702ee3c9c6d6828902420a346f69105073a17d411682bf177605040c683df104e166404f868922062e72146cf27051a0b8a15fc56f1be62994885428d9e4e02ec6d680d50512048488285bd051a499407282ea851b02ec882828901aa4eec0c681770c3e52b42c98f371be6099c04f832b026104866d68b911e4e0b8c6d68b9301764eec0c682891b5a187c090859515b904867938dad01760a242de8627277605dc79b82672376482c6048f2e8177447c05d40ff85c62d9c29f8b7281770a4c88f80ff1e4e03540138dad02e6522c6f68121220a1fbc237839d0176483c90383bf0d523ddc133920a81771b3c0018bf917b21bbc05d8be5179629341a082ff05c210ec3ea86df0ec6170c07d85430da231a454b40ffa04e199479380d501fe2a0c52640ff8cca3c9c06a8003004e36b41f486fd024205cc9be80ff0dc108a60f2829483ff050c1ef8629107e2d2a0f7cb8b0c3e10d2082c2b322e503fe2c58a2281ab03540138dad0b0a03fc0bb93bb020a128414682310fe63fdc2698de90d664b842ed816f89ae4aca082c0ff277605dc06a80270b0a36b4082844f0cba1a6c903917b078a1aa41df867d0ca63f4c2744105a77606343138ded1e4e04144b6896b05c625dc31294ad0a7e333c4da410592c6256c4b28959295a258207fd11f05260356013817326fa009c06a8de302e6009c06a8f1d01fe054c15940d59e4e05cc96387ef01fe03546d681ef0512063436d816f1bda12441ef81050e92272a082c49107be187c08294ad23262642082c99713620b841a0839f0d1204120b7c0d502e61fbc0f7818d092236b479382890db616f4963802707b227344cd9431087a0eb429f816f288a26d20b7c3ad09a60f14237816f1e2a3f4c7ae41ef82e603fc037897682df14fc1d694711e4103fe013817301fe128426683db078a44ec20c8691051e12c43f98e430d3a49946d68de91bd503fe0b987ef01aa009c07f865d1e8e483c8bd846f0da2170c2fd92c7078a05bc492892d1252247c3ea892282df45ec1e292c7004e483c32e8f4708de1b442fd8fd309960a542ed84d9044a15aa07fc1730fde035401380ff258e05bc492892d125624a4a56891e82df4b1c3f784cb02de26244c58713130e52b44be416f97a605bc0f789bd13320bdc27d89b283df2f4c0b781ff03de2d3c84941ff935a26ec376899283df15a4171416f93a2273415f899a81ff05cc3f780d5004e36b426291e901fe2494496892b1246247c3bc84910c3e0d041cf8d51199e45543c485370b861dc41ac858f07b6181a07fc027099647ea06acdad12d9009e25c816f004e0062054c3ef0dbe1e1c2319298804f035418780a9004e0d743f7818d1b5a05bc8bd839d01fe08a414481ef25520f142de81ff05c20cc442f8f1a86630b8421d8c5715ce027c1af41ff9b5a03fc5ca40d582de12e400c80a9004e0d743f7818d07be36b40b7882722f60e7407f822901aa0a246f98627078a303c6188a351832027c2cc813f0d12440a0b7c0ff0452009c0548dad1356275424b835d22f61fbc1ce818d02de259c31481ff133a1c646db87890ee24aa41e289cf22ba26da0ffc0ff015208a44ea835d0fde06340b789670c520f7c6d689ab092e035449781ff077a273c4db8593232505be054802706ba1fbc0c680ff045227546d689ab0512254c2cc816f03de1c64954868482df009c1ae917b089e0cc207fc4b902de03fc00c435f9f0a358a07fc0ff02de0e0c1148027015236b4144864d03de06341ef835d06be4b0409f917b073a12646f9809f0d360f141da86830b32440c5bd43b5895a30ac60b859706821a34859435f804e0d748bd839d015219340c683df1b5a0e0c0f7828901fe05bc11480d5076a0b8495485bd06be27ac78d435f94b62b9c6b18597013e0d7a1dac4991466050495483c5145e20fc51540ff82de12e400c816f081e03fc1148027015236b4144864d104e05d48bd8b93078a2e2417183b515b9103e07f816f01aa02a46d684b914720064144854d13c90ed680b9218845302a4114802682df0e0c06a8027015236b407f835d22f61fbc7fb818d076a103c208816f1b5a009c05480d5070603fc1ae917b1fee0ed420787ef031a0b8414481ef0b7a1b6c78d44119fee25e2207c39d1336265c1e28683098e46444c8416f878a05bc4b0840f12b90ed68bd839d1fee263c49089a90d060f145db899e8707189c05443319fd2099c33b86790662407a1aec1750151))) (q (q (ReplayFast.packedGroup 6 0x12a40eb868d055605047a586bd081619643a0873f179640cc3c787f1266e0cfc362840917c9099e1a283bb161e03248884055823e01548b14265902e000c45a425b86562dba0ffc167051907be1d28be4810b07bc8fd808483df08c40424109a36a07fa07fcd3f03da38ea042c109004e03fc04281ef17ea1b7463741ef804e03fc08489c705122b9c63780850a9a31c2084c085004e03fc5d980ff03de03fc12d80270211098e5108003124d096e171825b01fe009c4b98289004e2b8442e87df2212283a12dc0ff004e098c188802701fe098c1448b07138623f412d4263810a098c2e382ab056a3c3c2ee8165023e032c0b1426381fe0a240b3828d031a098c2498683004e44cc59694551611098e07f8fd501f6059c146818d09260a2401391310fe23f2c7f98b2d2286253212dd0ed18d903fe04280ff04b60994131825b01fe099c001835a84cf1b84894898a84c7021412d80ff04c60996601800313a9098e12d80ff0dca03fc12d82630d1a38fc4c542638006123c1318bff0a7250145e642638006230c46291a284b703fc0428bbf01fe0b8c1448ae70a9a25e20d2d011086e425a0b5d135097503fe07f808502d602140d2848d24c2000c132891a834b069424692610006246a0d2c2a1000625dc15f85ce82d7000c4bd40ff81fe05ac13182e304b60a240d2823484b7235c12d8265900a201c8d14263810a0a2446b818d087206da12dc70f031905ae042816b16ee05f6502912912d105ae07f8877024321e48d140ff81fe0214090817d03fe0b8c22082890d12123434c823502d648b43ef87e9200a40cca0891bd0976282450585c308b2281a11ac9472252278a0ffca13225225da0bec28902fa11040dbc97b06622ba20bec9d303fe2c42090c08501fe28a45bb91ad16e503fe04282e301fe0a24090817c834b44cc916417d891a2ba45de85390b2a1f345c341218d12123489887f10fee3fcc819922d0976048207fc48d12d22ddc5b984410a720afc07f85d714990486144812128aa0afc0c641218a722bca078c45d08b63782042c0f1063e0212078c0f1010a000c09088ed100a1efa090c085000604840788979057a429c46c848d00060af4494852123be1f84305412181e219741c981a481e3021415e80f10dde000c090895102fa2364495417d891a000c15e85391332430425d822b05ed02160be823102fa0214827826718724ea473989db1eee0b2ca6a417d82fa0d7447688770f7d069622b940882fb0bac43b887906ba197422b89110706009c0be867b0c2a18cc320864304ce09945ba877d0566429c0d285d526be371407380eb0dd233c476a833b1129069625a86d908f61a048239437064e14d4182819988724d5a0bec38305660e0c1de829506ba2444078819902fa2dd20ccc6410e0d05f6013877d214e14942e18537048606dc13182e7033215b42b98117140a123425486890286055c38d8f5f0e421cfc7f9879b050605f480d86a52906022c30484ff0802100c202862b0ed21f2416b84d5034a148a0dbd0a704b628143448143073e09c42b68235022e06da12dc39f076906660cc825b208a13ca1dec35d070613021dad43507690e7e07d839e876b1a241da814305061d04819871f1d750ed6511891d143216cc1d8879d26690e7e50288f912d10e0e1ae927b004e0e0c45991a287070d7493d83831186468a1c1c39f06ba49ec08f865d0d7e0d7c21c8383234614e426f84e70ad50e7e7f1835c8727099c826438388ae19ec30a901c86bf22bc8d1435d81e22dca193c48d064d0d66935932726fd03560a180d48663494c3ce8ff3245a0b8a180c449223a29f2078c02701e20c04195c00312e50c7e00181ee860303c4332808505d7009c5b740f185d603c4001897885d703c4332808516e903c6078848d08823162078c665010a25a40788665010a525483290a719a503c6332808501e21a247e88737057f0594146c11f1a4d03c63328085292a40ec832879b0f3a185439e8fcb1fe603c414d8b6d1f96123422586631f3903be4c280ef124d05ae246922d07524a7a090c1e5010a0a5205dc599013e126c25e879d0ed63fcc9158ba4810b0a2405d8ae7128e021414486cd13c6214c42a816a810b08c41448027010a2c24146849b161a05c44ed920b02622bcc2b78a6500c610fc25d83b11c2e1a643cf8af90eca0eec5778afe810b08c409f84af09360a240b8812108820a343cc89db241604c43cd879d0f3e15bc53280631f963fcc3b28c9b029e15dc571885115b61a6481d923307620c7c30b861d010a0c02090c289004e2b8205dc0bb177602ec4bc8231017604840b882cb142a047c2a44121824202ec1718171051a276c905844521dd04860138bb1017702ec4bb823102410a3607d811124523fb40c64121817604840ffc2e302821a24a27849b245a1fa4819808b097622645c8818d00962e0a090c0bb004e2eba05dc23101761a2409081ef804e25ca090c48d1fa202a430a861f0b3216540c68d2d134902ee11881710d9a1a2409080bb0562047c0b18d27019606340a48861067a03ec0c394aa8177048434480bb093607bc0c6811113b60b8c50385950f9907be430945501f61fa44ed90330dc60b8a090c1710d9a009c09082b1023e058c065814911160cf2090c0bb004e048452840bb846202ea090c1710d9a) (ReplayFast.packedGroup 6 0x140018bcb02ca01cc08f83d304562b64886827103ae300474f91f503dd01ce29c8245000a047c0b29011034a000c59888b9116e01cc0a084b903521f1400280031792199452694171e9e040c5eb809722ee129c14442458a720912136c00316d5091603981a5023e05948088665000a000c1228a4d10f221dc3e242458006001424781dd09762d9a0eec0030f3a152c8708b12835319940018293001e01dc0d441a58a72069403b80130972003a0d2c003000a01cc33281a502ca43ba0ecc481072d06a62b78efb034b51dca5c8bc88243061c0c0826c80e700140018b7300e60484348813480b7047c0b290110a5a016c0ae8145212e04cc9849157071a03b20acc4bb0762150ca1f413582ca047c7a1865d08ae14e433e8fd31f150486002800310ee0014001812118022fe424791310fee40cc25d85391795048603980050006048409a414f82ca41d209ac45702ca047c8f7813500e2053c15a8054829f007c16c933f022901ce002829314dd00160b3811f0cc20012008cf3f1be9001611882e3045a089c0ec8159029e059c08f800501a603a406e816302ba0b2c2388481028a1b2473581a50a2650ec278865106ee112c1fb8134800b07640a78167097204c4551800500220b2c0bd401182ce04c408f81390896466c29c856f086e4c3c96f816300e60cf423884812612032c06c804706ee177460a8a891a361d842e48543183100160b3811f0272112c0ec81311546053c29c856f000a15345314005800a045400881a8800b00140d4c1a91b8907660b3811f1a4e004c0ac86cd0a72089c0ec80d301d203740ae8471090205147359213287606920ecc013097205ea02cc4b700b20764a1b415982b2053c0b3811f03ba01dc03c82270489066608f84b7028a45d40ae823b0196138c3078198848b15bc14b910d1df64c0453241dd82ce047c29c81390262112c11382450022193c81780fb045a2a8c0ee42458c9e40bc07d8115000a01140eec24d03b9090e113829683bb08b42b781a91b8a1e120acc14f02b106ae6708d41038a35720acc167023e349c0c8822d086e1b3411381590356034c82981a48357434420e811f202204c455a90668323061c26f818109e2192c136415982f206ac2718dcd05e9053e0a7826f02b1053e0b3811f091e053c19f8d2703ba06320a7cfd5048640bc422803908ae059c08f84b71e86404452b814f0662058c0ae8145034a5104273818509da17641658469076609140c8415988ae047c25b8fd5108a00e4a12815902ce034c0ae8483028a045431d86451fde19da19fc84502ce047c198815d028a219c0d2433181a6211213cd12d10ca18f432d82d505e9077621c8167023e349c9f98fd5108a00e425c8539034a09bc0c384df09ce060427684f105f2077417a85d90a961e74935839d01a605742388481072e09e41bb8ecf06e90c9e1d8853f1c79053ea1b81ab07c2053a054c48d0151046e2f0811a85ef009c77d42f58026396a175c01327a904960fa812484f309e417a401980260062012c0251f190b5e27b851e806700cc7b642c5831a182a15fd117206909b6009826c852f004c14b429180260a42149c01305250a861b8889e852b1a4c309428f8026388201fc013007d0a2e009950084ff004c664426b84861a8a0f0c0131b110776009826a83330f9c2a7417d837a47520acc65f2201053e32f870c829b0d5c2ce40fd84862a1a078c0511c5502167058013804e0214145801304b5027625380930ea607740ed8ccb01220df426c8007070e0be204cc4332a361b4a009c0850026027488b93870516000c3f580f10882306c04c80850026000c1458489134220442c640f1800650644de409d810a0a2c0098003053e445c04e82c4817b122460d4099817a0264042911700260b140098003010a0a3c3a3874f0e7a40cc04589bd12961104078906c813302149c39117002602f40018099058902f614e8012813b1d3c81994c281331d1c3a790052066022c93789ba80270214145896900260664042828b051e2b6404c9117017a44a404e87b7270e03f49368fcb0f3a022c44940fd97b22f4464c8798813b2fc404e8bdc817b286c04e860a81330504009848f010a0d342d583d3222e090421c808b0f3a3f2c2a5814f012e1b9c1b982df149e0fb2009c013010a445c145828f15b202645eb8beb013b3fb49364099810a0a2c1478ad90332050488b8013013a44a404c9387145a022c3ce8fcb24da2da204ccbdd01322fc204eca231436182c04cc3af2595004e1718085222e0d34120808b0f363d7c14a814103320a2c00990a702b202e405f8f4916d5004e121808505160a3c56c817d222e0d34120808b0f363d7c39e8141091e1e747e5814f013a02640a680fd052a004c3cf87650332429c5b383b10a7e10e424781e0802722ec45f81d70552498ca76827f017a004a14ac199010a0a2c50241e1a49e4cc420a831907d63f0a0bec08505164e1c5bb808503320a2c0be4199810a0a2c88b85390332059414a8141091e0a3c56c906d0f3a3f2c936814f029a025c07d920b03c202141458b6883c3129c2d583d30dce07843d58d2e852b021414591170a7206640b28141091e41b43ce8fcb029a03ec90580850516532a144c165073a2254065834501da01c49094283914e22948d1421f843e1ccc1c54271891e)) (q (ReplayFast.packedGroup 6 0xc4d1433f8006267a198c8b700062062190cb2716622cdc595841716650c3605783491fcd06260c48d18821b04346c5430188ba0c82155c0b90b8e075c89882ab0e610bd616694a085df383c6e9818b2691097e0118dd68153097c05442c99ba6389c0f68d30858f445c04242b584e645da144c937075e24f2141d247156509ce17183b112d509c61e0887484df197c912426d823a08fa129c6950b490916225839125f2507485d423597660016002897a84433a0468081bf1c6d07be1a8869e83bb4a9c8178d14836f154c86e41a999b233441f58c92834b026c55d41a1836633e20b5ce6d1dba06fc68e4145804e0b420a0d2050e660882099c01905a1044e00c8e0a809b316c04d804c821f0aa45074109872a0e5c1848fae81ab2ae4042893e8153097443183fe8137026c05480d50f321e747e58b9324da089c57340d5815201745dd40a981aa1a24084809b00b6043c95e80a913ee164c11889fc821f1a240a0810900ba026c02d8a3b289e089c4f6410981aa017404d808507d2016c0849495257a3a6c66941098d1204fc5c8944f044e2b9206ac05d046212e4042805b0222004c0b889db1ce637c46fb856f0efa38140dd80571bb1017602d805d142a017404280fd1f66161490385c30cba026c08488ed2446035480482c711cd042604280fd1f6629fc14d8585275230e47e9816a80bb03f40428fb30b0a481c53f865d08920f84084904f275230e430a8fd300ba17f40429227026504260428fb314fe0a6c22494f3228e40743d987de81fb03f40a280fd00b6285207ec231013603f48948b9510860b8a07ec09b04620b8c02d8a1700b644aca7b8a0881ab044c827409b81aa08c422092530f3e1d943b7879d1f96021422580fd0cca123c04d810905c62e1429f83b1205a03ec8f8409b82e21104929879f0eca1dbc332808509462b04088822d1be21854299809b05c6018c3348b85076241c2084c3f92896012a06ac08501aa043c0d08fb30211043e06a810f03432eec042844b068603f421f8b82821f02141f08fb314fe161432e844927523f4c02e904f0536481c177810f02d705c47f788fb0261043e30a8085021e0bbc02d81331076012c1168f768267016c24784b9228e28443f490330976281c92d877d03420b2ca8740fda03a0b2425f40d58462021406a80fd18ee0d0c617843f097e407407d871081fb0354894805b010a123c52f834302650356247805b010a035407e816b028a02141a181a901f6421430a81a5203906a625f81a5887e2e1a0b5c4a314ba298441e80b502e2012c51a843f09760ec4772879d0f3e163c7f98765161e406c522861505fe29f418082df2306407a07ed12900b62854042805b01fa0fe430a91470fbe40148988835009503f6171805b091e05ac50340d5834a2ba404281a503520a5c8ef80d516ca05c411680fc81ab03545af81710c5a03f206ad22d0fbe1cf406a41a980b6123c52e8a61107a27bc91687e92066012c25d8a34834b44a402d8235010a0fa402d82730a9a296a0ccd43f20d905168948bbe8213495c2fe93a8810b08c404282a908e902161718085021206640d2805b097242b40a241a5831a016c26d81a514be28040818a8f045a277a0d2c43900b6123c9dc91470fd240cc3c584bd0976158c1ce83a913ea0b7c3ee89f8833304240428c39275229fc08485851fa612e47f782cb001d026e04d8bba828b08b4723817b1df601e42b8410d84a6361a084c10d031a02140a2805b142e066402d8659021210344fe41098332016c11382ab02121fc42a590e10a9a2782042c1710109066602d8a12826729640b58a30821b04340c68133028b44a439c8b24826704340c6805b0e7227c2086c013021a44848d992750cbe05c431b410d821a063421c8bbf044e06da086c18d01161e6c8028171021a04cc3cd900522620b8a099c45714ae1b349f99129031a10e402d848f097a0e740998835106e4854010830b207e0d2c51783ab1472444490982271bf24742099d1310fe23fcc894805b044e28549168234821b1a34894805b226229041558d9881ef040c8c7407389ca13ac2ec91c080b70014001887700e605948fe81490aae14e4086807301ee016c002800316da47f4220800504da1a3c0ee9422821b059403980f700b61994002811f000608ac56c8291221a043480193ed0c9e4baa086c165023e01cc115910d000a0a440018ad9069a090407b805b028204340a28f4f012e08bc099414580b619940398005000609c459b41338b5644bc89b8ac6821b19949f68fa281ef0594042405b8a72047c0b2901100e60014001805b23fa052407b88bd0f8903de0b28073000a016c8fe8149023e4cb422580f7021a0cf4186800505690436001887680b70014001810d034a2dcc03991fd02920014001845700b604cc5b6800500061a3c8c78b668267059400180fb02060664457813280b7115c8fe8149000a047c25b834d07a608ac1208291020636e48cd81450cba495c02d8f88828b466c0b2814f056a11c42408145067a4c24a3e41a5821a00140018b12821b001400181a9021a06945e58bed231e2f620d2c283034a463c458835e834b22ac45491a2821b004c08f816500e6069422b81390eee059408f9015021a115c09c83d308e2120406e9212835300140018165023e03ec80a8b72834b) (q (ReplayFast.packedGroup 6 0x5658e84a1253a3f64228817326fa36b484d84c9220e0e741e283210006259c4b1895912ba256c8f1896080170b34034400582ce002c4bb85390009002e00684571faa211404680fb001609d413c818d0872468c4118121103e18541bf400b8972005429c800a802b023411a400b844e0174171800b002a117c4b5827312f210fc2ca8ee4802b3f544228039023e089c02e811501e60aac0ae400b85c60014113805d12ee25541398457108a09d42e38279031a0d644bc4005800a1964113805d06020052002c4b9000a08d4366800d023e1fec238860d031a0ac40b1822728f60a5c004800b000e199411c945d0c9e189415a80fb1b4601b45768ce71e65001625c8005046a199408f822728f60ac43fd82971f62058c96f847128ba08e400f844b0532003402a944b03b9007e0068227022a193c90b8da300da066a002c00d0cca07fc002947b0562064419e401585c64ca44b5400d900e003400f84a505b2112c1fd80fb002a033c02d8828802b01cc06780150882089c02e801f02920b640a58097013e14c443e40cf802a003400f84a500e620c494e890b0cb2089c7a5805c80e7038c403401f803e033c0018820803f033c001807305b6052416e817f086e007c00a800d06a220943ff82a7235a453c13240cf80e6467405c83c70b860b6c0a482dd02fe10dc00f8015118a231c41691bf055e1fdc38f861b101501ce039801f002a0d4427584e509ba16dc0818567019e229c46288ab210222e2067c00309ba040c03984eb0b6e206c410880f0b26033a081c00d06a209c40a440cf802a0d4427284dd0ace33f4797407386a2364c006401f803e01cc113805d09d613742df9315019e240c40b88e10b32027c6af40cf801a0b640138af503bd007e0398227001a052416c84eb05b61374251801f0d0e033c9dd85b9102e096408940738136201a00fc00d02920b6416e84eb09ba128c163401b844e017416782c8802b0d4444d400d801a37b40a4400d80e60d440a482dd020605440fa800d118a230445888ab0c3e23744538015031e0e3200ac073020600344628351118222c430f81f5115613bc26e864b09d616dc82c88b8801b000c039882106b607d40a8800d20ca2e2a006c35b0006003417a8151048211048e0839d097a1e747f99464801b00340a485d100e60d442e1835b0006054412084ef09ba192c16c82f5104a3c7c19782a503dd00360a8835b0882000c0fa800d0b860054407881b129e294a00ac003021d0036001807310420544120835b0006003400f801b002a4f7422091c1073a1fe425e435b83ea05441a8807311ea244c472843906b61a64486435b82a20d4447a835102920f1c8ce80cb11da170c41c86c7122909060398489091a23da0fac34d03ea0bd40a8810300e60d440018241118a187c46042f580e60d44006801f00360054410881d0c3e4f720fac351020601cc27784dd0c960a4c782415184ca040e0818806821f01cc4104103844e0174039808512060d444808813031a13bc26e864b001a007c0878013022a21bc0d190e102061e1c6cd81510fca07b4350410f80e602141a88901102613bc26e864b1e0901ce1a882f5100e000c0398901010a2302039c80700060bd40fa810f00e6099441688c70f3204fc3cd8f5f248e531c45c80b9233901ce40382f5021e089c02e8085046201cc47f8351029213ac27284dd07760f0447085bb262a159c9898597013e356a17ac10f11e60f0c0a441f5886e043e40380e310621ceca3d80850942043c17a40e3800621e2067c0e3019e07d21a8c38b06ea089c1a89315070613ac26e85bb001a08b40cf835b06ba3ef21a8c375044e0e0c0a482d909d6139426e83bb03ea47042ec83890b720de406783508713129c4184375870605241ba83bb0712469c1d0438982920dd41dd91c1070613ac27281f50bb202e416d8c2304ca0e2445c880b105a4eac9ca8117114e0ec466f438984ca05241ba83bb070607d416d82d90006206c06b80d31c363afc1d8880c86eb0dd41c4826510f20b7416d814926321a741c182d90006206c40792f3075e49ac3d087c3071619748b285c316fa17bc98f858f00ba354c11283c11002150c406438b870601cc1c180d9121d0dd61ba8389071609941c6c8c71016231402d912710590e2e9d5927b022e21e41c180031036203c41084670ffd0e260a483c503ea035c8bd438386ea08c443c43758006201a1afc2cf1a5d0d7611382cb03bd0d6e27584dd052e16fc0ef4351844e017400a801f003600349b9802309d6137447685b91c4d0b1e85a8377077216e20efc4eb0036077c108c211158e017207ed00d290501761ae894700062b64163805d010a11241f0835b05b203f431d84a506a2004c896886526421b24090842b1ee6415a1a8c94700062b6404282c700ba03f402d835108be251202ec0850eb201721adc351128e000c56c835b010a2b821adc35b06bb0d44570435b858e4cfc1ad894686a3009c1a842c786be0b1c4a3838906ba2b821afc35d0d3a4994570435d928e016c4f18ae5128e000c56c809b00062b64042844b0882494c3ce8fcb0f3640147af813f091e016c336902d15d203ec39d829b2a6a055a1adc00301362b62163c35b128e000c56c8ae1058e026a1adc01306a3251c0018e0b02ea2b621a5cd711aee199c6be434397aa) (ReplayFast.packedGroup 6 0x3431c40ff801a20ba06ac00d09a102ae0069214813f00348c44095801a5432042c00d234501b600693b680d7003434a4065801a425a026c00d0215008600685b0803b0034279401b801a008200bcfc71d1607a407f400b9a1a179c6874005845a001494e801700162a0200bc017010a013200bc1711c16003400281710462445c036801d044e0afc00b82c100ca1abc00d4065a22e3af41fe4005801624c40b88005013e04cc0058231013e01ac9dd801d244e05c42258a57034a0254113810f0b7a019204ac23100160074113805d00962a2453c82e30936058a035c005013e05c402681450462002c0558094809b002c4984005801a027c118800b02e2089c03580710b7a36b40268557012a02ac002893a8157089c02e80850a9a2ada035c09f015600341138297001605c4026811f221a063c0c0862302f21b348688065083a01ac55a40aba20a03a40b482ba813f08c40058171044e02ac08785bd01aa0ac4026862727763e4c0c685f5220a37b423780e9215603943688131013e170c07d8937126a2dc449c40d5846202ac0878d32815736b40058171044e0a5c16882b1009902564a180851579019603280e501ba44140bd4065801a04e40c6811d046208b40058171044e019407d8107004202540bd86271b5a17d404f893701aa1b6c49a839d078a1b7c1a08938813f36b4118822d0016089c02e809f157e53e4555409f9b5a189c116800b044e01740558aaf154a165c04f87ae8157089c4ee805c812b089c03c80e901a602ac1a481db06d2025470982f8815703a403c818d046208b400591ab01aa02140559105027502ae074807900c608c4116800b02e2089c02e80ab1a76381c0808eef11c648c206ac941126e24f449a8593267901960c68231045a002c0b88227026248744ed80e900ca1c2c0cf936903b6146c0b3816b01aa074404281ab19ce3bba0e8c13b020236ea0b5c171026203a4882406582e2019209dcaa115520eb455b4139823a08b4005817127760a34026411d801a08b40b8813b01ba04c40ef811d0aae05aa08ec17101ba04c40ef80fb044e08b4311800b031a04541f9811d0272115c32780d5254e2c8c5c78a6c83570214144413b82e2089c02e822d0c4604ea0b5c00b009901c626f94b28017089c005807102e2115c09881b1203e05ac7d4911a80e307bc366800b00e206c4113816b033e144477d8171044e06c411881ef001605ac3d586cd033e14449728df100ba07440ee8eaf220a03940d5809f18122e420f7c00b036205c4113862302d5077e1138dad27763b2a0eec1d1010a07742a18541184d002e06e8071036205c4113805d001604ec873822726dd07761618c6c80170b540b8807105a203741138753001501c60b882270362004c311807102d706c40a5936d02d607740e081c31a11077687b8e5080e3003411381710362004c311808d05960174038833d0486234439d82ee83b7037442341d18362339c4e585431331072e126902f1b6106fe7b0821083430b8c5ba859316d1049e0938d148323286c0018920831f089c104805c830f0c3c2b54127824e41820bfc895178e2f841d38bf2821b04340bf8251159d05fe6ff82571b8d04360868d8e82ef090c14941759a6a09320b3c4570cf5058ea57885c82c3357473681e71d6505462978e4a8297088444081b90341002e1658227001601720a4c7151cc1024673081d11e010196113813b00b9005e11381710026005c0cd8007033a1364048806500b9043e00b8227002636740b8822700ba008c048c171021e389a00bc01700d3089c4688296802f0244034810f0026089c14b8017047a08fc30886b3094a3b2c6d8411383964db2048c10f0035021e113835f00b901a6087822700ba01a41af8013044e0b2c727824d0d9600fc7658fab052e0fd43569375010d01a60a58227059601a402e8df90daa0b3c0c58161045a4d246e540698596044c1138093021e004c02e82970d621ab403481db000e02440a8814909090546a128ca31916091c650414b844e16220a4d3750859044e113810f052e044c25285890d65044e1258227002636840ed410f844e16f40b888d10d5e044c12682270b7a05c408986af257e2344009810e8227004c58f90992841043e69a8db08207008c70c408d803a023443b40e39bde374c0f38d30819f000c3fe408d80062012039d08b00b9007600e8073044e017446881850302061c12686af0596393c0468e451d2a07a4764408d830a060413e407384860076113855f00b9005600a89fd011a2d5c013896100062cc48758eaf003a089c02e8b5d16824f1c2de8599255a3a8a00ac07312c204fc113805d002a2d7c0468b57253a05d47c994cd27763abc5ae8487073a2d445a085990d060f7c04f91031bda2d2200ac073011a2d5c3138b3927762d440bb92c51682089c02e80cf16b602345ab8961013e00546f68b5d09f22d22067c08d16ae25840018de31661023604680728137135c56a408d80da026c4b040739662000c4b0406d80da089c02e88d1260101b600a822700ba2344049822d10f6162403680dd03b61d4c0488cbf070e02144aa406d844e076c0b8822700ba23440368589045a21ec0498089012232fc1c38da1026101b6113875280d3089c665405584c234d430886ba807333fc73f81bf1c69007e597800312bd))))) (q (q (q (ReplayFast.packedGroup 6 0x8960fc8956841f082435c409983f208c404c8f27165d02660fc8231013227cc154895722522cdc1f18b330f321e6c7af9263017e2cac3db8b3520ca334a04cc231013207e6001895483ef122ca7e41e1887e3f6a0efc1e70bc9053e002814e839709dc0a14087810e08420cbc3a70ca900760c2801c81ff023407f417b8bf2099a090c12103c1059e3a282e2828f018400d4143800625da00ec525003904f65b7805b12d104a62878128821f3d7c3cd871d0ef6508c201917882170744009828700ba0acc8538ed71b660052084d02f04da4052008c0111c0104167568d3d06ae3aaa080ce6d1b7a095c79940c3800629da059c17703be005400986af039502be10b8e3680d317841d783a9067e01a204fc17f0006051a034c31b07522f42026c31f0286000c15e813b05264b0ca4b848b12de08e44b6401f8d3a0a4a00ac013004e0054034801e802b01a400a804c8133016c4ab4015815e004c04f8b370526054c08280af00260aa44ab80991666170c00a90130c350056057801312ae123c149813b01322ccc04f8b37088202fc59587b70472005459483af25f61e843e194510332191c593409f815e004c0594099815e01a4009809f01322cdc059d12912ad026604f80af00d2004c154865d0166030c348920912ae23e422b809901f609bc2b6884d1f15030e0348292816702bc034801305261974046920922ce329c08085c316562ca41ee8b26809b013402d80af0026255a04fc04d00b6027a057c003013f004c4aa404d80d2004c4f980031231002604f804d0972002409d800f039a05aa04fc00903a2013425c8181016a066c0ee809f032e003c07480e701a60da40618118813f074409c81dd009a12e4004839103b6003a026cfb704b500660048019009a0eec0658345184603248218431061204242ec80c30af6160c13984710946057438580e106f1013600c80090bb900660028fb700120b8c026800300b62fdc04f80191e05027e2e185c5189a2f82026c00905c601342e18c4d0e890136026800905c63edc04f89c9091a02bc1dd80cb1c220d1461190430a5a26742ec83b102b215ec79489430b2a04e2057c2e30bba26dc1d480a99e5603ac714409f809a00241718fb7000a027c0c0810b015e261405985dd13020ea40548f2b087e0f344be40b39f6e261417183bb019638441a29043016625f405a83b104523bd2054c48d0d060ea405484bc815f01340048005013e0604057810b0d0604f4149829f0d8a1fc439f8de1016a02cc781410b88e202be0b2811f02ba032c54840a98f36401414f86c4809b00241718fb7000a027c05489c713aa262c02684a3137e171c152808b0f3640145da404d9f6e027c00480050152275417181810b8e042c05a80af0452059c78185dd1c3e0eec1a28c230192410c343810f0416107402641678a2e089c781410b9f6e027c00480050152275417185c7030202cc08582291e05042e4ea85c703a23c0a059c5dd1c3e3e0c6118b0f0612089c085409f9f6e027c0bd81d103ed027e002813b013e0024121803b001d027e04f801300120b54007409f8026129c0c086b90d6a39ac0b39513015e02cc04f417b802605ea0fbc133016a094c1b581e582720e420bdc133016a094c0b386b4809b0134385416788fe129c35586490e5a0df20a3c147135e0e9c4ca414787620ea44c84119813e0572063c11b00061d12004c16907a608bc0f7811f0012544c10781188013002411781ef07a61b9c16a816501d9030e05781471fad002606b822f0012030c1b685a102ce145c24f846f01960f4c0bd8265002608c430085f903f1030e0b480c3045e07ba061c3d3018d02a6001805b17e900260b4822f0152002406183d303de031e06883788187145c0bc8166815308bc06580c3018e0f4c0c0801b020e02a4024803b03ca0d1c112837903ee004c2fc82310c02035c83e81f984ea07e43684275866e09d400187e313221e944ce4275866e09d44c0897d131a172c68f427580b63bb47028dab178d09ce25b8ddb0153060400d81070151079623f846f008202a60248376809b060402680a922e906fe0f281be844f07947c3407183ca01c202ec22700b902760f2809c84e3079460e426783ca0b92132c1e526cd02860f280a084c3079415f425983ca17da085c10b00b9094e96d805c848f079483c424383ca47ca120c1e51ff508fe0f290c884732a9c02e423583ca332a119c1e5200d08b60f28f6e8457079496442259b2a0172110c1e51d2108360f2916a83c307940f0420b83ca4972104c1e50b11081e0f28752840b0794a1d420383ca49620ffc1e526d107ee0f28f6083f3079498341f783ca4c2a0fac1e5278d07ce0f292b083e307943ae41ef83ca1eaa049c1e5012507a60f28f5483bf083402e41dd840e01720cbc19700b9068e0f281a283a3080c02e41ab841601720d2c1fb00b9067e102805c833b07e402e419b83e201720c9c1f700b9063e0f9805c831b064c02e417b83ca06720bcc1e5033d05c60f2819a82d707941194169845601720b3c5ad00b9058e0f285bc816f079405b414583ca16e209dc1e5052104e6112805c815b02b402e40b181620172099c5b500b90036006805c816b02d402e4131800a0c4208ecf5b003500762c3801c801b0034129410f801a099a085c00d0b4d041e00691108203) (ReplayFast.packedGroup 6 0xa260088ef284fb0044688427980223be213ac0111a9509ce0088d7a84df004471c426580223952108c011042109760088d9e84ab004465542538022325a128c0111ddd093e0088d448497004469442498022395a11fc0111ad108f60088dd8847700446bb423180223592115c0111a4108860088ea4841f00446b5420b802239d20ffc0111d4d07e60088d4e83eb004477d41eb80223c120e8c0111afd072e0088ed2838b081c0bb4021802201ac01090d2836b0d145e141a7802233220bbc0b302ed067e00892f0833b0044a97418380223c0a0bbc011026602d4108400f8022003a0abc32d267638cc44b856e827706d43f5412d80223a2207fc0111cc103ee187828081eb0c4c1a98e492829038e001898e81b7004478040c78022331a05bc0111de902ce0089300814b00444ee409780223392048c0110d69021e0088e0a81070044118406d8022449202ec011034d01360088d12806f0044048402f802247fa013c3470e45007e05b8cf5003e33ec676401f838622b200ac5310bb50046036801f0276017400a819f110e004200fc13b00ba004401381b4802301b4008891b027601740268969002304ec02e802700062dbc001813b00ba281400f80150f321e742a590e1000604ec02e8b6d088219c407d813f027601743cc879b1ebe0044225802f214e055a017c117026d007e09d805d0339005e2ee80c701bd004e0758dea8023005c00f812d02760a2c01b8015002602b407f80f50021007e1458017002a036c6c840178516005c6a080151a6e0944691812d1a61005e00f828b002e079c0738dd2802f007c00b80b301a6361410c8f35269e0854749401f802e0a2c04b81771d6a02cc07380e2802f0a2c04b81770b1e005c06980e9003e38ec6b68eb10a061fb41aa81830e021baca648eb7269e39dc0d98e98803f03a4073801f06aa386a00fc083051605dc04b858f01a6021c01787010dd6029400f8b1a814b359c10c82151ce24d3c71b402f851605dc04b858f002e039c052802f1ba5063e098805b130d05de0c7813b800a04ea01fc03f03b905d620f9234829f053c103820e829f009c98041358b020512085d16d01d60f5c1e29514821319fc17140f3a2a611e48d8406d800a042c036817500260594084406d80da00140ba8013011a16140bb810b0b9a04d2036c00508ae0234085814f00da03cc8ba410b82ea04ec0854175838a115c0098015209a19dc7e2865b0396156c0ba41cb802a004c09b92d50476092a0e2c005027604e20e0d1f7229a1c2a05bccf5038202da0dbc05b0e2506d602d825a835706d468341a984c60ebc0c8419f839625a20cec00316e5053622b81b6828f094c099836a824306f46e1411583de0de206fce711d6e079c6b040b7837607146754089862a1ed437a85048083022405b4031889e369479380311fb24a0a018d1051e4e1974227802701ca03ac1eb83c51e8e11bc9038c67013619f4137801d1dc60842016c79b03ed008e01680e1005a067c0188cd70082008a016c03b07c21c2c018802d08f211ac1be8b8b00760f8438582ac806300c4663403f839e05aa018c015163e0a3c65b8c9304aa3362016ccc7005a00c414783e100761c2c0d44031805a2c7c663402d87c20f9c018803f07c200ec38580df08d600b423d80310d72446206fc03100263e02022c23f033d00fe022825d022900c666b803f0062071c7b58cad198e00540e8822b1b4e07ac127403187c20f9c06f80450062004c08a4031828e00fc090819b07c200ec3858cad08f211ac1be8031195231e465c821700760c541898cbd197633040e7860505cd04860a380df08f211ac1f0803b0e1600fc1be8caf196a07cc63f8cb9198631e41ab824916f22c5c18a81211979051e06f847908d60f8401d870b007e0df414581cd04d2051c0ff814c828f0a2c0ce83e100761c2c02e819b195a00c41708146833b0f8401d870b1971037e23c846b07c200ec385803f06fa536c14581cd01be146c1328cb900ba31fc1ab81478d1e25b201fc147007e331a0a3c1ab033901060cf804103023dac04484c303ea1364110814683570a2ca6d419d87c200ec385802d1906536a06fc46b07c200ec385847906fa037a01dc03b033a09d41c8419d80760f848fb84230832073c0e6833b07960f240078013041a07420b8c003135100c602e8cb918fe140404183570d1e00c20a6c425083219ec65c8cc3196a32f463f8ca906ae199c0dd8aac82431444090403b84ea00ea06fc3e103522e2c66b8c7f06ae32e201dc20b0076037c03e817081bf037c10592d5035606746568f131db20c3c0a641ab84164b541f283e1084a10640d5851b1db506ae105803b035601f4a1741ab88f611ac35d8ed900ba106410592d507c2109433a81ab07ce0f9411e81f884173b6413c414d8166017400a83e507ce0a4c11e869d041609cc1278579029909e62138f52849f31ec643824f18f909ce6488cd5049e32ca105cccd191e093c65841f984e607e20d5d52119b1037e211841901be0ce4288820b0355037e211841925aa037c19942758026331a139cc8d1986093c65741ab8356331a133c0070459095e2f485e71df9090e1f380f31ef9051e213842307ce051a11ac3291a4105260a48e988463024411a9124841f009c250820e8453128420d91c68127024c1048fa11d85)) (q (ReplayFast.packedGroup 6 0x2bc005c22304fa05e40e7800b05c502be05e802902c60ba416d82f106da0d9c28a8145044e15fc1388207048e03c40a48ee3015d052606f81a3038e225c007949905c6016c06b853f04f20a7c10d823a81e30b6c0f7820101bf0ac418b8160817b00a41238515017a1c2c17c82f3000e011c1b3836d06c208b4057c2db056205dc11183170466089c0b0854701be3c340a480af01e2082c0f382aa81e3085c12e80f10a0e07fc3398da5001d02be057826e817b00a405e836705a105d6152825503ce0a9a05ec02902ea0db405e41a784360a7a0bac02902c60ae405ed16f001d00a6123860300ba180478b802904ce47dc0cf40298c06180401481f5034e02dc026831705b605d4223822f017a0cea123c3710542091c16886030c022332168c16305720ad2123c2fb07c20a841b880430a2a10a41838305064a0c8c1688163040a0ae4035824685a300a411781ac83af0ce416d406980d2087c1d1810f821e000c4d7417182e2075a15cc4a1001d0ad6883800e85670f4400741bd894e07a4146402980520b6c0fa804d062e02da07fc1f5009a06f40964029861e06a42f08169045e07bc0fa80ff009a00a4096426784ce22420bec30f058601747b6402989fa00a40be429384760c54149429d81ae021a0c8c06f032106a619b81a8823b048c08e41c18b8207020cac01b032a0baa142c1dd06f1098e18182da84b7113416d4253a2de0b6a098c1310006248a09dc9b7000604ea0d4c01105b5001600281a8807f001401f4017800a005a112c005044906460028190849300141314069800a01a20d0c0050341084e0028212843f00141a141df800a096a077c00501dd046e002811a83af001431f41d5800a14ea0e1c005214d06de002882a833b00145bb418f800a2dd20c5c00510ed050e0028bd0827b00145b4413b800a2f9a098c005143904860028b6a821f00145f04109800a261207ec00512d103560028b12813300145024093a34a0e5203fcaf10386048202ec17f00fe017423b847d08e2024a03fc3710b4217e403f809903de071c0ce409980fe067a02ec22f00b9024e049802e80bb0f4c06a81ef00ba030c04c827f018f00dc0638f7c813302640c580fe81ab07bc02e819f00ba081c1b940c187ee194a041c4531b9d01761b783710106158411781ef01c207a402e40bd8862017a041c371017a020c01dc3e100761c2a05ec36306de094c24240b380f20b6a054c46d08fe0a2a03ec07d05b50276073808680b7050c02d4095827e123c1a78155080e104c93f84bc810b02fc087926280b700145b940599e8a0b6a004c53f1789000637e800504b6001400480650006000416d844300b2030c13d8979027603f202cc22f00ca00040078665000604240fa81d30add002600490eb00b21d6402d80650006000408481f480cb001409e405980b2002403280030212199402d81f480cb0024332805b21d61a4425a82db031e14fc03282c7026602740eb8eb280cb001416d82b305723c6442b82e1036d016e34882ad28c1016634e80bd00a70014875813c801343ac15a805305660b6c004805b052225c402d82b527ad014e04680d48013001416d82b504260354159800910ae0a42004c0050426035415a834300060b444dc4001828602540008143006202f400182db013e014c09889b1087e123497a86890f361e7439e87751fe61a942c78009000a0cc404292568013001414e82ff0006170c1c291ed08ca26946f08285016a00240ea4053828600c4000809f017a0b6c16e8001028600c405e869d000626bc2e48053013601641a685932682036a02cc005028600c414e8003000226bc2e4805305b60bfc04f89a30012016405c80d901a2520410f8249049e150c29e81de80b3000404d8143006200141098457023e3f8c0b29011018601647bb812300ca007a029c09f015100060a182db00623254065838102a60b942e982e703a202dc00780dd269e07e4096808100a6030438286fb05c6000c1d680b300010b9e074800e85cb032c4ba920708fe120c1cd8397086203ac0ae42dd887e21c205ec003017a0b744e890eb13890b76018832a817b000c4bb82db000a10fc25c800305ba1d644b8813b01790b7600280950dca0a7483181ae85b70b6c16e41d583aa084216ec00516cd0b6e001896a85b3128488342d185c20a420c7c005031d025604684570cba025433e40b380fe02ca0b5c00502d5030e00280c312610ae6002897f00b60d0a129c0e104a505fe070808681c7001454e83af0762038a04fc00502fe027c001899713620e940984185800a0ae2037c00500dd00560b7820d002906060c0818502ed0b3e03582988403136472f401180220802166c011071d08d60088234829300440a442cb80224c6a0a3c011028d04be008812e84af004412b42238022088a095c0110255029e00880a680e7004403942c78022434a161c0110fc506fe00881be80ab004402a41278022049a005c01100150b06008834a801b004400640a180220282135c01104d50afe0088d4681ab004406a42bd80223a3215dc0111e710ad6008900285670044a1e42b180224c72156c01124e90aae0088d388553004471742a780223292152c01119010a7e0088e848533004435b42978022350a149c0111ae90a460088eec851f004474e428d80221aea145c0110d71) (ReplayFast.packedGroup 6 0x24032816d17a604840258001258a04f2025c003001201945e9812102da019c8a685910279000600182db0002412c0ce404387920b6a004c0430012070c02680670006021c0b981df0046449c090819d0cba012c3cd8f5f0c36493c05c811701e5012e0c5808b03ee2a7c025813c80870134001804303aa077a021c00908aa016c02680670bc2000c01184410242010c18183c100f202e419a83951e9215fc8b0813c8013070c026813f00ce126c00182db0012077c21f81af0762236c3cf9331082a1dbc3b2806100b614fc2ae8fc306322a7c30a862105be36bc06a4061809a00240ef82db087e010c05c80030046048403085c31cce0b6c1d8843f00ce126c2f08003027a068405d90df00d304e40614061809a00240ef81c305b606bc3d087c3076210fc46d81171842030c800884c80130b6c0e1804d027e019c00180610242172404783a724e200243bd841500b61fd483b80310339018616d81c3009a000c1e28dad027a0eb403085e1034206140ce8f090b8e50ac7b88f0a80c3000c01881d48087123c836879b1ebe054c03640278006008c09080270a6e14fc84782da804f000c0118121091e04fc013866f0cd2433406a40238752172401140278f321e6c9238003033a11042478011047204f41d780270b860662013d38700b6445c2f08a4d02a6070c24a843d00060044929879b0f3a1e7c7af854b0eca186c92780b9017e104c20a81210472514c09e82db298a0c9a011c0bf0129006608d82e2802b47dc024851d264a004488b81390489004e01e801300f24602009c09100f24502008c019002a004400980710595004e00c80150025006600c82d50015006600a8011033e039405b40158412010c103828a8023004401f807b05b60e7417183ad074e026400a91a700162f4c02d80e70321005619f8142802300fc1ce8015061a008c00881fb003201bc15f825705c500661ce8015061a00440de807b008600641bc802709850046011839d002a01ec16d817700c2073400880e104be01ec00c8090802305dc16d804300220dcc00c828c80c305dc0f781db0351008e1ce8015061a008c0bb81cf11e20452011c04303d20a2a00ac5af030200fc03d839d00860054035802301c2034426681b5013d008e00a839d110600fc0e282d5014100560558015090201bc03d839d1d8e071400cc70b0c92083200ac0ab03020e7400a84b312662ac41a283e70046041c0348ec6802b00fc03d80ab0b4606041ce809f0962469c82892c50452029c8b6841d083e10840738349003202248b281f31eb200540a8816b01f2065406b8060803300fc03d809f073a469c00c40ab80860a62053cb0506c9006603d82db007e0b8c1d3813b00b614fc2c7839d0086118404480190262171c9238574811308b40bb407b807e05ac03d800a80d31aac063404388da129c2508089073a00fc1718069013246c4821830301ae034c021816b099e016a04cc2db01c60eb410f4089816e03a4005407181c2040a037c0dd001501b60e1861a80cf25e4001818e80bb115416d40518a5214941cc404d9236000c04c404385c601060378004807f05a4017c09d001705fc0178051007e08c4020826f2392002c02181130351010e017804100ba010a01fc03f0083081c020403f807e01b4021804d00a200bc11a81e700160a3c2848afd01ea0ac402ec0eb227d01460208f57008600bc06b913e8087010c11580d70495010e021804d00160a5c020803f0352093c18982db017205ac0898565055605ec10d8274808300fc026800b005e2bf406d804100ba06a4381877f06261d7c37b807100a204bc027806d00cd01467cd816b055606c4028806680e3036c3bf875f0dee0c4c0f68071025e3e6c0b582a903621412038c50100da03d202ec02f00e1010e075824a80830a5c0f68264807f00bc01b800b008100be005802f007e01063018601035100fe0268041005e010c01f800b0352017406c829280bb145c16d80d9079a08fc9c48259041e085c1394043805e145c020800b008602240d480eb00ba0b6c1e68259047a086c10a8220811300fc0174043840e00be021802f001d01b60d8816a805f002c01781a900da0f5c16d406d805e017600582c28087002c01781a90bfe036c020804d01fe05f414881f503f204b40c1808905ad00be01780410a22073c3a5812d0306086c14e81d080833dac02080130016080c0d44041838e002c0b582030c0606a2014c601007d002e005802900ba08bc0f780a70086010403640a7805208bc0f7800b006d00a600582e30052010c07280e1001e17040e080a70a1e4f841b18630814f036c15d81fd014e17a40954029801600dc00580db05c616542cb802902e202860078f45046e1c2a038c0eb059100a60a7800e8017028428a802900e21d6c0058207017a091c17180ab008e0bb483482db0a8e016c29f8160815700a4038800b05720ad492a40a1801614540148071040a090403580a080e3002c10380bd04c205da005c207017a00a4123851502c609c42bf8071044e05141b382e905e215f416d80af0502002c07880df1dc605d415882430156042c04f40ab81560e5a06fc00b01be071c007814905120c5c13c414985c6526406b83b70292016c018811b82ce000c08d41498a7e069c16040af817a00a40b182f106ce14541138207048e))) (q (q (ReplayFast.packedGroup 6 0x4e40e9800a803f01841bc850f000e00fc02c816b01860254074818700ae0084295827f009a003c0188042800f00fc02c8061000e007c0e980df0a16143c1bc401f800e00fc02c8061003e0de47bf850f0132037c02480370271007e003803f00b2142c03780de800f001c0d48061000e034c708934f007e0de4171805900ee05ac06181930a860af2003c06b068a02bc033803f05c60164030800701ce034c01e8e11072a170c20e8431085e007c09c80c300560da48ac8f7f02ba121c0688159008a19ec02d402b80b200fc1718007003e04e4061854301a638449a781930579007e01f807702d5001e003801f0a2a018c1a280c9007e00ac05b813901864d3401d402b80c203b4259917f083a10c4211802b00df002c09c402b81861a5c01d401f80c2001c07680c500b23dfc0158099008e012400f90f122fd007e0308345019206fc00f402b80c203b426b84d90a3a08440f8813901863dd401d40078966018406b806f06e60da4003851d018e38441a280c9003f04e4061934d003d001e030806f1efe035c0da8e11068a032402c8099000e01240df802a80df035c0da8e11068a032401f8515016e0024015c139005501ae1a2849f1d06035c04940638016002202cc09d00b2003a02bc0090509007604d8c670a4a0074720805706f1018603780b480af0024108404d8a1e022c0308e330042061a025c0eb010d010e00c8022807701fc04b402b818606b400f400983ca00ec8fb88d700b60054033818d0186002428e80490056012c02680430222047c09b404d807638cc0c680570185002601d818d018647dc0888f9900b6002413d8034808700d40ef94950f4e1d44a4e804c8067035c70d4009a3ee127428e8049005600cc00482e30a823b7201dc07b016601cc28e804901322b0430a818d0222477c88b804300f6018c13f803b05be030c033805b0a8a01f404180c300b6151401f806a81071514221806301460bf418e87650ece1e7c3eb94950cd609ec072407d8886195c90e866902ca1f3c3eb87d91ebe1d9c819831d292a104c0728ff10491010e28e8049031a0f3c17180c3008602642a191df012a0bda021c073008501ee6d6800f807e003a039c03f00e5015e02b812d03ea01e60dd81ca80e7147402484a3013202cc24f800e80d702547114001800246e2022c00101dd00960008024807300044d64035800203f2010c021006a00fc1718071027100d6000803f05c601cc1bc8391044a030c035804500f200d40808543007200b404780e7021900d6010807306f20e4410884e309c2135c32984a3006a0dea03cc07306f2138c26b8021018201cc1bc804700d6135c04180450cbe19d2022c00100d6089403983790722135c0368045008e03ec0418099284a128c1bd8473024e4aaa022c0010a5201ac32f822500e60de41c884e309ae0084022837b08e636c432980cd04da1b2a022c4e309ae0084251804480d700840354073807e0b8c01080b500e30294033406b8002019c112924100b618840f540458ca636c201ac34903c5008607180110042011403581a5006901ae03580d9002201e405a80fb017101ae07c80010d960892022c07707a60aca010c09f012205dc0109447006b0e4405c402182ee146c01a808d00d605dc07c82950a3605340104035813e0244000803502ee03e41128045013e01cc05e868b01f609aa01ac177094e00d4025807b019e4b34134851b0c6a008403e803900e2075a035c16f00d602aa01ac177094e027c055809101521a4c28d8035004219440a6941c81f30a1c06c40f78a8603d601f82e281e705b4264846d01960e54218815e81e311b423f828c81d314940c340e580020422071c0af08fe02aa06fc1870a5214948bf40db812a4c8c0508138811704a40ab40898002089203ac26300ea0222004c00904a5004e0458013011d010e021825281b3027c04840d584c601d41cc40af802202d405740d18a320262067c04b00f60fea05fc263072901fe031807e8043060401040bd894e0b3205dc011026902e60088146816f004411340af813e3f9a039c01100e502ae04f82c6814f00440b140a1802209c204fc0110265026618782f8812b0c3c2b7408f86760b6a045c33305b5022619a82da80f70ba416d4079879a0b6a03ac3c105b501c62aa82da80db154416d40658ab20b6a030c32d05b5014e03a82da8097111c16d4039860a0b6a016c45305b5000e09e800312d9009e06781b6801b004400640238072008c67b81b91c99008e0d981aa80130f5416d4001807e0b8c0018023033a00040ef806500a6013409e92470059000601180090002128402587350099008e004800105b2002400181df00ca0134011812100a604f40fb83af0f421f0c8478537004e02e4a2985c30be1009e001800100ca01340ef8053027a07dc3cf876f0f3a3f2c1d7884b19be0a6c20384151f7a009c02d40538006077c032804d00460484000801104710026000911f00a60024026813f05b60004008800303be008c21f81af02421e6c3ce879f0f4208e47af8fcb0ede1f0c09e806100b6009c20a924f02aa0874a28406180061d649c38a9f01ee0352029c009009a0b6c001819d00960a0c0ef404b80060674157813f00960f441e2813d0242056c05f84152111012e0008003234e0752004c0010006014a000c00300ce) (ReplayFast.packedGroup 5 0x3c200bc00301ee00fc6c0818903ba066c00482190209004600194cd007a000c00880ed002a0924109802b006e014a008c023000600bc09c80c300ce0374058917d002e122c008806b0032170c0ec95248023098c00680d500ba170c008401980060054013848b01ee01ac90685c30f3e0e64185876505fa435c0f082c4802f0054124802f016202b402181230426006c0188118801710c420e850b00150056001802f0272030c00a803f01ee3c940118015005e04e40338017055a004a00bc003002a00fc0194015804600bc09c80c300ce098c00b802d000e01b400680d31eea01d400a814a801b008c0338263005a001c05f846d011a003200bc02300c6098c017813900ce054c02d801900ba005c00340198082386a00bc26301ce035c00b801880c7008c031401980320352031c25b238e019a007c0b3001d004e02880128093108c6cb4023806a008c001404580e2000a01ec03d1c3500de01f8e1a8023000c01e848b00b6004486d80670f42001c3e18537006d010e065804309020f147fe80f280870f1406582b701e5007e0b280868023016c34e804900863b7c00f80110186011476e401f803e04e2024c05b009209ec0618077001d0126072805b0882018a006c00d00ca01b4167402390920122005c00b01e9008601180f48027008407a4007800e004a00ac0070029000e00380028083001c02080f4800b03d4003800480e307dc07a406f828203d2035c15901e9007600e80f48033006407a4017802e03d2031c69901e9018616980f4802303d4003801080b306bc07a40578c3203d2026c8eb01e901269e480f4808b150407a40438b2603d201fc3ad01e900f61d780f48077172407a40378be203d200fc00701ea007c052400d855a18bc036800c80570494770802a80631204064402b824a0472014c0070f01002e2f0800a8047178407440218bc2061a00fc5e1014d00762f08fa4803317843e540178bc2237a008c5e11f4d002e9558186800f001c1e983d105cd001e0308059007e0b8c0038011001600a4285801f003a0ec41d3810f0062006405d8016803b00fc1718011013e019c005850b005214dc2c7800700b201842f987c10f8e1dd48199335004204e400e8193030e14ac00c810f0b9238c40cb401980160044285803f00b204e40c3852b01860184003801d003e00a424f8031099a00640738022804302ec158401f8a1600fc06d400b800e00fc171805900420044003803f00b2007c09c80a10016392c06981c91b05007e17180c30a860942008c059007e001c00f801105c6030c2a1825100430ec41d38dad021d004601f82e302720044038401f803e)) (q (ReplayFast.packedGroup 3 0xa00bcc1b0069005603080028027427c01a4011809a000a006c48b0005002e13b803480130a8c01a40078046019c01784a50896445c044800700b64cfc31d906900120934023802900a9001e0018035007e09dc02b4005800e032c06b94cd002a001470d4007804600bc09c80670016098c00680d5017e004402e80068023014498b801d01e1002e011800300220384073802f0272030c0338015070200fc07b800b00260ab401040139aaa345c6c0804f004a020437c400b8046000c0178139018603dc01f801101c2039c03384b300920e6420e8431085e017c00580171e45002e1cb8399009212cc009800b0a1a) (q (ReplayFast.packedGroup 2 0x1c1628015000a04c2000c005003a00240a9800d0006000401080c28007006c88b8089000601143cd87a722121d4409d80130eb2002c5ce400d805e01a400481530002003400180390872005a000c001021e006401d8079002100160258004804300bc09c401da23e006e011806680070214001401980de) (ReplayFast.packedGroup 0 0x801d003e003c12480590f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30326 : (runProg 6 (evenMask 217) (s30326,get4 s30326 0) p30326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h64 h72 h76 h78 h87 h88 h91 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4128 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,Z5245,Z1131,Z1131⟩,⟨(R u43 Z2210 43),Z5787,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2879 88),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4489 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5358 u27 27) u91 91),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2326 109),(R Z6068 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z477,Z4700,Z477,Z477⟩,⟨(R u43 Z1792 43),Z5494,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3380,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1996,(R (R Z5676 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5272,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2230 107),Z5805,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,(R Z7390 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4510 u27 27) u91 91),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1576 29),Z5385,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2358 109),Z6306,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7600 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5065 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1863,(R (R Z5595 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z6892 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,Z7833,Z3467,Z3467⟩⟩,⟨⟨Z933,(R Z5166 u78 78),Z933,Z933⟩,⟨Z2051,(R (R Z5692 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2763,(R Z7238 u92 92),Z2763,Z2763⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4266 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1306 u91 91) u93 93),Z5294,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2248 43),Z5833,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,Z7438,Z2987,Z2987⟩⟩,⟨⟨(R Z322 u8 8),Z4580,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5414,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6590 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7702 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5086 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u45 Z1892 45),Z5628,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2646,Z2646⟩,Z3595⟩,⟨⟨Z1004,(R Z5182 u78 78),Z1004,Z1004⟩,⟨(R u72 Z2082 72),Z5753,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2786,(R (R Z7292 u64 64) u128 128),Z2786,Z2786⟩,Z3826⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨(R u45 Z2307 45),Z5857,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4632,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1742,(R (R Z5449 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z774,(R Z5123 u78 78),Z774,Z774⟩,⟨Z1975,Z5650,Z1975,Z1975⟩,⟨Z2672,(R (R Z7035 u64 64) u128 128),Z2672,Z2672⟩,Z3652⟩,⟨⟨(R Z1093 u93 93),Z5209,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5769,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R Z7321 u16 16),Z2840,Z2840⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1137 88),(R (R Z5250 u27 27) u91 91),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u43 Z2216 43),Z5792,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4493 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1556,(R (R Z5362 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 Z2330 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),Z4707,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u107 Z1827 107),Z5500,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,Z7804,Z3417,Z3417⟩⟩,⟨⟨Z883,(R Z5154 u78 78),Z883,Z883⟩,⟨Z2020,(R (R Z5680 u27 27) u91 91),Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R Z7175 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4208 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1242 88),Z5276,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u107 Z2235 107),Z5811,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z272,Z4558,Z272,Z272⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5392,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5069 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1875,Z5609,Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R (R Z7839 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5170 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2057,(R (R Z5696 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2771,(R (R Z7247 u64 64) u128 128),Z2771,Z2771⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4300,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,Z5299,Z1311,Z1311⟩,⟨(R u107 Z2271 107),Z5837,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2991,(R Z7447 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z333 72),Z4592,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5434,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2483,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2483,Z2483⟩,⟨Z3237,(R (R Z7729 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5094 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u109 Z1925 109),Z5634,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2652,(R Z7005 u30 30),Z2652,Z2652⟩,Z3615⟩,⟨⟨(R u88 Z1021 88),(R Z5186 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2086,Z5757,Z2086,Z2086⟩,⟨(R u23 Z2797 23),(R (R Z7298 u16 16) u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3842⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4424 u27 27) u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1353,Z5343,Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z5861,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4644,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1768,(R (R Z5453 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z6775 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z7776 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z810 76),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1982,(R (R Z5664 u27 27) u91 91),Z1982,Z1982⟩,⟨Z2676,(R Z7086 u30 30),Z2676,Z2676⟩,Z3665⟩,⟨⟨Z1102,Z5217,Z1102,Z1102⟩,⟨Z2155,Z5774,Z2155,Z2155⟩,⟨Z2852,(R Z7327 u16 16),Z2852,Z2852⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z5254 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u43 Z2222 43),Z5796,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R Z7377 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4497 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5376,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2334 45),Z6218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3134 109),Z7558,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z501 76),Z4720,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1849,Z5507,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z6853 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R (R Z7817 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z907,(R Z5158 u78 78),Z907,Z907⟩,⟨Z2041,(R (R Z5684 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2736,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2736,Z2736⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5282,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2239 107),Z5816,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,Z7405,Z2975,Z2975⟩⟩,⟨⟨(R u72 Z285 72),Z4568,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1608,Z5398,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6506,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3203,(R (R Z7622 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1882,Z5613,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,(R (R Z7847 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z989,(R Z5174 u78 78),Z989,Z989⟩,⟨Z2066,(R (R Z5700 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2778,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2778,Z2778⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4321 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,Z5303,Z1321,Z1321⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5843,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2996,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4608,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5439,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u128 128),(R (R Z7739 u30 30) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5099 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1955,Z5639,Z1955,Z1955⟩,⟨Z2662,Z7018,Z2662,Z2662⟩,Z3619⟩,⟨⟨Z1031,(R Z5190 u78 78),Z1031,Z1031⟩,⟨(R u72 Z2090 72),Z5761,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2821,(R Z7305 u16 16),Z2821,Z2821⟩,Z3859⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4456,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1357 u92 92),Z5349,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),Z5868,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1775,Z5477,Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6785,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7783 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1988,(R (R Z5668 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2680,(R (R Z7128 u30 30) u92 92),Z2680,Z2680⟩,Z3675⟩,⟨⟨(R u88 Z1122 88),(R (R Z5235 u27 27) u91 91),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2178,Z5778,Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7344 u16 16) u30 30),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4174 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1164 23),Z5268,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2226 107),Z5801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2950,(R Z7384 u16 16),Z2950,Z2950⟩⟩,⟨⟨Z255,(R (R Z4502 u27 27) u91 91),Z255,Z255⟩,⟨(R Z1571 u78 78),Z5380,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2338 45),(R Z6261 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 Z525 43),(R Z5060 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1858,(R (R Z5591 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,(R (R Z7826 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z927,(R Z5162 u78 78),Z927,Z927⟩,⟨Z2047,(R (R Z5688 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2754,Z7196,Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5288,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),Z5825,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R Z7414 u30 30),Z2983,Z2983⟩⟩,⟨⟨Z300,Z4576,Z300,Z300⟩,⟨(R (R Z1622 u87 87) u93 93),Z5409,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2435,(R Z6574 u30 30),Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R Z7691 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z5081 u78 78),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1887,Z5621,Z1887,Z1887⟩,⟨Z2634,(R Z6950 u30 30),Z2634,Z2634⟩,Z3560⟩,⟨⟨Z997,(R Z5178 u78 78),Z997,Z997⟩,⟨Z2078,(R (R Z5704 u27 27) u91 91),Z2078,Z2078⟩,⟨Z2782,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2782,Z2782⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4346,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1333 u30 30),Z5307,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2299 45),Z5853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3005 43),(R Z7456 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4616,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5444 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z7748 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z5118 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1964,Z5646,Z1964,Z1964⟩,⟨Z2668,(R (R Z7026 u64 64) u128 128),Z2668,Z2668⟩,Z3635⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5199,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u72 Z2094 72),Z5765,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2835 u87 87),(R (R Z7311 u16 16) u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3863⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z4476 u27 27) u91 91),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1428,(R (R Z5354 u27 27) u91 91),Z1428,Z1428⟩,⟨(R u109 Z2322 109),(R Z5994 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7513 u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z455,Z4690,Z455,Z455⟩,⟨Z1781,Z5485,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7788 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1992,(R (R Z5672 u27 27) u91 91),Z1992,Z1992⟩,⟨(R u49 Z2688 49),(R Z7141 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3683⟩,⟨⟨Z1126,Z5240,Z1126,Z1126⟩,⟨Z2202,Z5783,Z2202,Z2202⟩,⟨(R u88 Z2870 88),(R (R Z7354 u16 16) u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1132 88),Z5246,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u43 Z2212 43),Z5788,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2882 88),(R (R Z7362 u16 16) u30 30),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4490 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5359 u27 27) u91 91),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2327 109),Z6070,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R Z7531 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z478,Z4704,Z478,Z478⟩,⟨(R u107 Z1815 107),Z5495,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z6809 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2006,(R (R Z5677 u27 27) u91 91),Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R Z4186 u78 78),Z35,Z35⟩,⟨(R u88 Z1238 88),Z5273,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u107 Z2232 107),Z5806,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2961,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4512 u27 27) u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1580 23),Z5386,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2360 109),(R Z6310 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7601 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5066 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1864,(R (R Z5596 u27 27) u91 91),Z1864,Z1864⟩,⟨Z2600,(R (R Z6916 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3488,Z7834,Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z5167 u78 78),Z934,Z934⟩,⟨Z2052,(R (R Z5693 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2768,(R Z7239 u30 30),Z2768,Z2768⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4268 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨(R u43 Z2250 43),Z5834,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,Z7442,Z2988,Z2988⟩⟩,⟨⟨(R u72 Z328 72),Z4582,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5415,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6594 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7703 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5087 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1913,Z5629,Z1913,Z1913⟩,⟨Z2647,(R Z7002 u30 30),Z2647,Z2647⟩,Z3596⟩,⟨⟨Z1005,(R Z5183 u78 78),Z1005,Z1005⟩,⟨Z2083,Z5754,Z2083,Z2083⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨Z1350,(R (R Z5315 u27 27) u91 91),Z1350,Z1350⟩,⟨(R u45 Z2309 45),Z5858,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),Z7463,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z394 72),Z4636,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1754,(R (R Z5450 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6766 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R Z7770 u30 30),Z3324,Z3324⟩⟩,⟨⟨Z775,(R Z5124 u78 78),Z775,Z775⟩,⟨Z1976,Z5651,Z1976,Z1976⟩,⟨Z2673,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2673,Z2673⟩,Z3653⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5210 u27 27) u91 91),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5770,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R (R Z7322 u16 16) u92 92),Z2841,Z2841⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4152 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,(R (R Z5251 u27 27) u91 91),Z1138,Z1138⟩,⟨(R u43 Z2217 43),Z5793,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2924 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4494 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1558,Z5373,Z1558,Z1558⟩,⟨(R u45 Z2331 45),Z6174,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3119 45),Z7552,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z495,Z4708,Z495,Z495⟩,⟨(R u107 Z1828 107),Z5502,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z6849 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3418,Z7805,Z3418,Z3418⟩⟩,⟨⟨Z894,(R Z5155 u78 78),Z894,Z894⟩,⟨Z2021,(R (R Z5681 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5278,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2236 107),Z5812,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2970,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R Z273 u8 8),Z4560,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5393,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6416 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,Z7612,Z3189,Z3189⟩⟩,⟨⟨(R u76 Z596 76),(R Z5070 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1877,Z5610,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z6925 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R (R Z7841 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5171 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2060,(R (R Z5697 u27 27) u91 91),Z2060,Z2060⟩,⟨Z2774,(R (R Z7248 u30 30) u92 92),Z2774,Z2774⟩,Z3769⟩⟩,⟨⟨⟨Z87,Z4304,Z87,Z87⟩,⟨Z1315,Z5300,Z1315,Z1315⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5839,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2993,(R Z7448 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u72 Z335 72),Z4596,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u88 Z1653 88),Z5435,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R Z2484 u128 128),Z6616,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3248,(R (R Z7732 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R Z693 u16 16),(R Z5096 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z1931 109),Z5635,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,(R Z7006 u30 30),Z2653,Z2653⟩,Z3616⟩,⟨⟨(R u88 Z1022 88),(R Z5187 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2087,Z5758,Z2087,Z2087⟩,⟨(R u23 Z2807 23),(R Z7299 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3847⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4430,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R Z1354 u92 92),Z5346,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),Z5862,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),Z7480,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4648,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1770,Z5473,Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6779,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R Z7777 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u72 Z811 72),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1985,(R (R Z5665 u27 27) u91 91),Z1985,Z1985⟩,⟨Z2677,(R Z7098 u30 30),Z2677,Z2677⟩,Z3670⟩,⟨⟨Z1105,Z5218,Z1105,Z1105⟩,⟨Z2175,Z5775,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R Z7328 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4168 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1159 23),(R (R Z5255 u27 27) u91 91),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2223 43),Z5797,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R Z7379 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4498 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5377,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2335 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z7563 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z505,Z4724,Z505,Z505⟩,⟨Z1850,(R (R Z5588 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,Z7818,Z3455,Z3455⟩⟩,⟨⟨Z920,(R Z5159 u78 78),Z920,Z920⟩,⟨Z2043,(R (R Z5685 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2748,Z7191,Z2748,Z2748⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5283,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2240 107),Z5818,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2976,Z7406,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z286 72),Z4570,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),Z5404,(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6518,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3205 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z613 76),(R Z5078 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1884,Z5614,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z6937 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3543,(R (R Z7848 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z991,(R Z5175 u78 78),Z991,Z991⟩,⟨(R Z2072 u8 8),(R (R Z5701 u27 27) u91 91),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2779,(R Z7257 u30 30),Z2779,Z2779⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4322 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨(R u107 Z2276 107),Z5844,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2997,(R Z7453 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4610,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1678,Z5440,Z1678,Z1678⟩,⟨(R u49 Z2496 49),(R (R Z6669 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3260 u128 128),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z724,(R Z5101 u78 78),Z724,Z724⟩,⟨Z1956,Z5641,Z1956,Z1956⟩,⟨Z2663,(R (R Z7021 u64 64) u128 128),Z2663,Z2663⟩,Z3620⟩,⟨⟨(R u88 Z1034 88),(R Z5191 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u72 Z2091 72),Z5762,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2827,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2827,Z2827⟩,Z3860⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4460,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1359 u92 92),Z5350,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2319 109),Z5869,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,(R (R Z7488 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),Z4680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1778,Z5478,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6786,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,(R Z7784 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1989,(R (R Z5669 u27 27) u91 91),Z1989,Z1989⟩,⟨Z2681,(R Z7137 u30 30),Z2681,Z2681⟩,Z3677⟩,⟨⟨(R u88 Z1123 88),Z5237,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2180,Z5779,Z2180,Z2180⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7345 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4176 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1167 23),Z5269,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2227 107),Z5802,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z256,(R (R Z4504 u27 27) u91 91),Z256,Z256⟩,⟨Z1572,Z5382,Z1572,Z1572⟩,⟨(R u45 Z2339 45),(R Z6273 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3153 u93 93),(R Z7597 u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1859,(R (R Z5592 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R (R Z7829 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z930,(R Z5163 u78 78),Z930,Z930⟩,⟨Z2048,(R (R Z5689 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2757,Z7200,Z2757,Z2757⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5289,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2244 43),Z5828,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R (R Z7422 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u23 Z314 23),Z4577,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),Z5410,(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R Z2456 u64 64),(R Z6578 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3209,(R Z7695 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z5083 u78 78),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1888,Z5622,Z1888,Z1888⟩,⟨Z2636,(R Z6962 u30 30),Z2636,Z2636⟩,Z3570⟩,⟨⟨Z998,(R Z5179 u78 78),Z998,Z998⟩,⟨(R u72 Z2079 72),(R (R Z5705 u27 27) u91 91),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2783,Z7279,Z2783,Z2783⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1338,Z5308,Z1338,Z1338⟩,⟨(R u45 Z2300 45),Z5854,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),(R Z7457 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z390 72),Z4620,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5445 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6715 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z750,(R Z5119 u78 78),Z750,Z750⟩,⟨Z1965,Z5647,Z1965,Z1965⟩,⟨Z2669,Z7027,Z2669,Z2669⟩,Z3637⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5204,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u72 Z2095 72),Z5766,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2836 u87 87),(R Z7315 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4480 u27 27) u91 91),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1431,(R (R Z5355 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u92 92),(R (R Z7522 u30 30) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1782,Z5487,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6796 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1993,(R (R Z5673 u27 27) u91 91),Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R Z7142 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩,⟨⟨Z1127,Z5241,Z1127,Z1127⟩,⟨Z2203,Z5784,Z2203,Z2203⟩,⟨Z2872,(R (R Z7357 u16 16) u92 92),Z2872,Z2872⟩,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1133 88),(R (R Z5248 u27 27) u91 91),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u43 Z2213 43),Z5789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2885 88),(R (R Z7365 u16 16) u30 30),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4491 u27 27) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5360 u27 27) u91 91),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2328 109),Z6072,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3111 45),(R Z7534 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z483 u12 12),Z4705,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u107 Z1818 107),Z5496,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6843 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5152 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2017,(R (R Z5678 u27 27) u91 91),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4188 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5274,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u107 Z2233 107),Z5807,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,(R Z7393 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R Z270 u8 8),Z4554,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1581 23),Z5388,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2361 109),(R Z6316 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7602 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5067 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1866,(R (R Z5597 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z6918 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R (R Z7836 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u23 Z943 23),(R Z5168 u78 78),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨Z2054,(R (R Z5694 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2769,Z7242,Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4280,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,Z5297,Z1309,Z1309⟩,⟨(R u107 Z2269 107),Z5835,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R (R Z7443 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z330 72),Z4584,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5417,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2479,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3235 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5089 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1918 109),Z5630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,(R Z7003 u30 30),Z2648,Z2648⟩,Z3613⟩,⟨⟨Z1009,(R Z5184 u78 78),Z1009,Z1009⟩,⟨(R u72 Z2084 72),Z5755,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2795,(R Z7294 u16 16),Z2795,Z2795⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4364,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1351,Z5324,Z1351,Z1351⟩,⟨(R u45 Z2310 45),Z5859,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R (R Z7467 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4640,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1755,(R (R Z5451 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R Z7773 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z5125 u78 78),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1979,Z5652,Z1979,Z1979⟩,⟨Z2674,(R Z7073 u30 30),Z2674,Z2674⟩,Z3654⟩,⟨⟨Z1095,Z5214,Z1095,Z1095⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5771,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,(R (R Z7323 u16 16) u30 30),Z2843,Z2843⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z5252 u27 27) u91 91),Z1139,Z1139⟩,⟨(R u43 Z2218 43),Z5794,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),(R Z7374 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4495 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1560,Z5374,Z1560,Z1560⟩,⟨(R u45 Z2332 45),(R Z6198 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7554,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4712,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1833,Z5503,Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z6850 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R (R Z7807 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z905,(R Z5156 u78 78),Z905,Z905⟩,⟨Z2028,(R (R Z5682 u27 27) u91 91),Z2028,Z2028⟩,⟨Z2731,(R (R Z7179 u16 16) u30 30),Z2731,Z2731⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5279,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2237 107),Z5814,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2972,(R Z7401 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u72 Z276 72),Z4562,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1588 29),Z5394,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3191,Z7619,Z3191,Z3191⟩⟩,⟨⟨(R u76 Z602 76),(R Z5071 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z6927 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R (R Z7842 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z985 u87 87),(R Z5172 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2061,(R (R Z5698 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2776,(R Z7251 u92 92),Z2776,Z2776⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨(R u107 Z2273 107),Z5840,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2994,(R Z7450 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z380 72),Z4600,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u88 Z1659 88),Z5437,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R Z2485 u128 128),Z6646,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3252,(R (R Z7733 u30 30) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5097 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1943,Z5636,Z1943,Z1943⟩,⟨Z2654,(R Z7007 u30 30),Z2654,Z2654⟩,Z3617⟩,⟨⟨(R u88 Z1027 88),(R Z5188 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u72 Z2088 72),Z5759,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2815,(R Z7302 u16 16),Z2815,Z2815⟩,Z3854⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4448,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1355 u92 92),Z5347,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),Z5863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u72 Z401 72),Z4656,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1772,Z5475,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z6783 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u72 Z812 72),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1986,(R (R Z5666 u27 27) u91 91),Z1986,Z1986⟩,⟨Z2678,(R (R Z7106 u64 64) u128 128),Z2678,Z2678⟩,Z3671⟩,⟨⟨Z1114,Z5219,Z1114,Z1114⟩,⟨Z2176,Z5776,Z2176,Z2176⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7330 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4170 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1160 23),(R (R Z5256 u27 27) u91 91),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2224 43),Z5798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z244,(R (R Z4499 u27 27) u91 91),Z244,Z244⟩,⟨(R (R Z1569 u78 78) u93 93),Z5378,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2336 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3139 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4728,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1853,(R (R Z5589 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6858,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,Z7819,Z3456,Z3456⟩⟩,⟨⟨Z923,(R Z5160 u78 78),Z923,Z923⟩,⟨Z2044,(R (R Z5686 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2749,(R Z7192 u92 92),Z2749,Z2749⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4238,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨(R u107 Z2241 107),Z5819,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,Z7408,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z289 72),Z4572,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),Z5407,(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6534 u30 30) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3206 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5079 u78 78),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2626,Z6939,Z2626,Z2626⟩,⟨Z3553,(R (R Z7850 u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨Z992,(R Z5176 u78 78),Z992,Z992⟩,⟨Z2076,(R (R Z5702 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2780,(R Z7261 u30 30),Z2780,Z2780⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4324 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z5305,Z1323,Z1323⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5850,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2998,(R Z7454 u30 30),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z386 72),Z4612,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5441,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z6694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),(R Z7742 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1959,Z5642,Z1959,Z1959⟩,⟨Z2664,Z7022,Z2664,Z2664⟩,Z3632⟩,⟨⟨Z1042,(R Z5192 u78 78),Z1042,Z1042⟩,⟨Z2092,Z5763,Z2092,Z2092⟩,⟨Z2830,(R Z7307 u16 16),Z2830,Z2830⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4464,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1424,Z5351,Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z5871,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3099 u128 128),(R Z7492 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1779,Z5480,Z1779,Z1779⟩,⟨Z2522,Z6788,Z2522,Z2522⟩,⟨Z3357,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z822 76),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1990,(R (R Z5670 u27 27) u91 91),Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R Z7138 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3680⟩,⟨⟨(R u88 Z1124 88),Z5238,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2200,Z5781,Z2200,Z2200⟩,⟨Z2867,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2867,Z2867⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4180 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1168 23),Z5270,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2228 107),Z5803,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R Z7388 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z264,(R (R Z4506 u27 27) u91 91),Z264,Z264⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5383,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2356 109),(R Z6281 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z7598 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5063 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1861,(R (R Z5593 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,(R (R Z7831 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z931,(R Z5164 u78 78),Z931,Z931⟩,⟨Z2049,(R (R Z5690 u27 27) u91 91),Z2049,Z2049⟩,⟨Z2759,(R (R Z7201 u64 64) u128 128),Z2759,Z2759⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4250,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1304 u91 91),Z5290,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2245 43),Z5830,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2985,(R Z7434 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u23 Z317 23),Z4578,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1625,Z5411,Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R Z6582 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3210 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z618,(R Z5084 u78 78),Z618,Z618⟩,⟨Z1889,Z5623,Z1889,Z1889⟩,⟨Z2640,Z6965,Z2640,Z2640⟩,Z3589⟩,⟨⟨Z999,(R Z5180 u78 78),Z999,Z999⟩,⟨Z2080,(R (R Z5706 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2784,(R (R Z7286 u64 64) u128 128),Z2784,Z2784⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z5855,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R Z7458 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4624,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5446 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6722 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z772,(R Z5120 u78 78),Z772,Z772⟩,⟨Z1967,Z5648,Z1967,Z1967⟩,⟨Z2670,(R (R Z7030 u64 64) u128 128),Z2670,Z2670⟩,Z3639⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5205,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2096,Z5767,Z2096,Z2096⟩,⟨(R Z2837 u87 87),(R Z7316 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4484 u27 27) u91 91),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1477 29),(R (R Z5356 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6058,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7526 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z466,Z4694,Z466,Z466⟩,⟨Z1784,Z5489,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,(R Z7791 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5148 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1994,(R (R Z5674 u27 27) u91 91),Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R Z7143 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3686⟩,⟨⟨Z1129,Z5243,Z1129,Z1129⟩,⟨Z2204,Z5785,Z2204,Z2204⟩,⟨(R u88 Z2873 88),(R (R Z7358 u16 16) u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4122 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1134 88),(R (R Z5249 u27 27) u91 91),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u43 Z2214 43),Z5791,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),(R (R Z7366 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4492 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1492 29),(R (R Z5361 u27 27) u91 91),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨(R u45 Z3113 45),(R Z7536 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z488 76),Z4706,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u107 Z1819 107),Z5499,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6845 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,(R (R Z7802 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5153 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2018,(R (R Z5679 u27 27) u91 91),Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R Z7173 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4206 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5275,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u107 Z2234 107),Z5808,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R Z271 u8 8),Z4556,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1582,Z5389,Z1582,Z1582⟩,⟨(R u109 Z2363 109),Z6320,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3183 u30 30),(R Z7603 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5068 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1869,Z5608,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R Z6919 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z7838,Z3491,Z3491⟩⟩,⟨⟨(R Z960 u27 27),(R Z5169 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2055,(R (R Z5695 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2770,Z7246,Z2770,Z2770⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,Z5298,Z1310,Z1310⟩,⟨(R u107 Z2270 107),Z5836,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,(R (R Z7444 u30 30) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z331 72),Z4588,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5431 u27 27) u91 91),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u128 128),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3236 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1924 109),Z5631,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R Z7004 u30 30),Z2651,Z2651⟩,Z3614⟩,⟨⟨(R u88 Z1016 88),(R Z5185 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u72 Z2085 72),Z5756,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u23 Z2796 23),(R (R Z7297 u16 16) u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3831⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4422 u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1352,(R (R Z5340 u27 27) u91 91),Z1352,Z1352⟩,⟨(R u45 Z2311 45),Z5860,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,Z7474,Z3067,Z3067⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4642,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1756,(R (R Z5452 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z6774 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z809 76),(R Z5126 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1981,(R (R Z5663 u27 27) u91 91),Z1981,Z1981⟩,⟨Z2675,(R (R Z7081 u64 64) u128 128),Z2675,Z2675⟩,Z3656⟩,⟨⟨Z1101,Z5216,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5773,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R Z7325 u16 16),Z2846,Z2846⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4160 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R Z5253 u27 27) u91 91),Z1140,Z1140⟩,⟨(R u43 Z2221 43),Z5795,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4496 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1563,Z5375,Z1563,Z1563⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7556 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z500 76),Z4716,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1837,Z5505,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6851 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R (R Z7816 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z906,(R Z5157 u78 78),Z906,Z906⟩,⟨Z2032,(R (R Z5683 u27 27) u91 91),Z2032,Z2032⟩,⟨Z2734,(R Z7186 u16 16),Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5281,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2238 107),Z5815,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2973,(R Z7402 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z277 72),Z4566,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u23 Z1592 23),Z5395,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6498 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3202,Z7620,Z3202,Z3202⟩⟩,⟨⟨(R u76 Z609 76),(R Z5072 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1880,Z5612,Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z6928 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,(R (R Z7845 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5173 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2063,(R (R Z5699 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2777,(R Z7255 u92 92),Z2777,Z2777⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨(R u107 Z2274 107),Z5842,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2995,(R Z7451 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u72 Z381 72),Z4604,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u88 Z1665 88),Z5438,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R Z2486 u128 128),(R (R Z6649 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3255,(R (R Z7738 u30 30) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5098 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1953,Z5638,Z1953,Z1953⟩,⟨Z2659,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2659,Z2659⟩,Z3618⟩,⟨⟨(R u88 Z1028 88),(R Z5189 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2089,Z5760,Z2089,Z2089⟩,⟨Z2818,(R Z7303 u16 16),Z2818,Z2818⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4452,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1356 u92 92),Z5348,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),Z5864,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1774,Z5476,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6784 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7782 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z813,(R (R (R Z5131 u27 27) u78 78) u91 91),Z813,Z813⟩,⟨Z1987,(R (R Z5667 u27 27) u91 91),Z1987,Z1987⟩,⟨Z2679,(R Z7119 u30 30),Z2679,Z2679⟩,Z3672⟩,⟨⟨(R (R Z1119 u24 24) u30 30),Z5221,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4172 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),(R (R Z5257 u27 27) u91 91),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2225 43),Z5800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2947,(R Z7383 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z247,(R (R Z4500 u27 27) u91 91),Z247,Z247⟩,⟨(R (R Z1570 u78 78) u93 93),Z5379,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2337 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R (R Z7588 u30 30) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨Z1856,(R (R Z5590 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R (R Z7822 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z5161 u78 78),Z926,Z926⟩,⟨Z2046,(R (R Z5687 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2750,(R Z7193 u30 30),Z2750,Z2750⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1278 u27 27),Z5287,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,⟨Z2979,(R (R Z7410 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z298 u78 78),Z4574,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5408,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3207 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z5080 u78 78),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1886,Z5616,Z1886,Z1886⟩,⟨Z2628,(R (R Z6945 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3557,(R (R Z7851 u64 64) u128 128),Z3557,Z3557⟩⟩,⟨⟨Z993,(R Z5177 u78 78),Z993,Z993⟩,⟨Z2077,(R (R Z5703 u27 27) u91 91),Z2077,Z2077⟩,⟨Z2781,(R Z7263 u30 30),Z2781,Z2781⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4340,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5852,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2999,(R Z7455 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4614,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5442,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5117 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1962,Z5643,Z1962,Z1962⟩,⟨Z2665,Z7023,Z2665,Z2665⟩,Z3633⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5196 u27 27) u91 91),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u72 Z2093 72),Z5764,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2834,(R (R Z7310 u16 16) u92 92),Z2834,Z2834⟩,Z3862⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R (R Z4474 u27 27) u91 91),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1426,(R (R Z5353 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z5872,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1780,Z5483,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6790,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R Z7787 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z823 72),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1991,(R (R Z5671 u27 27) u91 91),Z1991,Z1991⟩,⟨(R u49 Z2687 49),(R Z7140 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3682⟩,⟨⟨(R u88 Z1125 88),Z5239,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2201,Z5782,Z2201,Z2201⟩,⟨Z2869,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2869,Z2869⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4182 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5271,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u107 Z2229 107),Z5804,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R Z7389 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z267,(R (R Z4508 u27 27) u91 91),Z267,Z267⟩,⟨(R u29 Z1575 29),Z5384,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3179 u64 64),(R Z7599 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5064 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1862,(R (R Z5594 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R (R Z7832 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z932,(R Z5165 u78 78),Z932,Z932⟩,⟨Z2050,(R (R Z5691 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2762,(R Z7218 u30 30),Z2762,Z2762⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4252,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1305 u93 93),Z5292,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2247 43),Z5832,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7435 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R u23 Z320 23),Z4579,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5413,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6588 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z7697 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z622 45),(R Z5085 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1890,Z5624,Z1890,Z1890⟩,⟨Z2645,(R (R Z6970 u64 64) u128 128),Z2645,Z2645⟩,Z3591⟩,⟨⟨Z1003,(R Z5181 u78 78),Z1003,Z1003⟩,⟨Z2081,(R (R Z5707 u27 27) u91 91),Z2081,Z2081⟩,⟨Z2785,(R (R Z7289 u64 64) u128 128),Z2785,Z2785⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,Z5310,Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z5856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R Z7459 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z392 72),Z4628,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1731,(R (R Z5448 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6724,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z773,(R Z5122 u78 78),Z773,Z773⟩,⟨Z1969,Z5649,Z1969,Z1969⟩,⟨Z2671,(R (R Z7033 u64 64) u128 128),Z2671,Z2671⟩,Z3641⟩,⟨⟨(R Z1091 u87 87),Z5206,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5768,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2838 u87 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3873⟩⟩,⟨⟨⟨Z194,(R (R Z4488 u27 27) u91 91),Z194,Z194⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5357 u27 27) u91 91),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2325 109),(R Z6066 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7528 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z476,Z4696,Z476,Z476⟩,⟨(R u43 Z1789 43),Z5491,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3378,(R Z7792 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1995,(R (R Z5675 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3688⟩,⟨⟨Z1130,Z5244,Z1130,Z1130⟩,⟨Z2205,Z5786,Z2205,Z2205⟩,⟨(R u88 Z2876 88),(R (R Z7360 u16 16) u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R Z4124 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30326 ok30326)
