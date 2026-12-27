import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s30938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 1279072873654468620) (lf 92363272028188) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 679984) (lf 1663171) (lf 1663171)) (lf 1876069)) (node (node (lf 79791760605869320014209030) (lf 3506557) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 954849990743326750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 10738565132) (lf 13893214411) (lf 13893214411)) (lf 15772246187)) (node (node (lf 9961376916589078724614) (lf 13423370312) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 12214599734) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448525) (lf 12751994942) (lf 14027448525) (lf 14027448525)) (lf 2023655)) (node (node (lf 83418980840614172431630340) (lf 810727104206766096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220161190) (lf 927843784262795322) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311240331416) (lf 12751192112) (lf 119311240331416) (lf 119311240331416)) (lf 3293461))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 855771900802187414) (lf 98962489376796) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412670170696942895236) (lf 15839420524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933)) (node (node (lf 110512261243017) (lf 878301993096364056) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 810740298346299432) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 129751768203276) (lf 114912724082829) (lf 114912724082829)) (lf 1648378493627318350)) (node (node (lf 1187857) (lf 98962489499700) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 13422559304) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 8560036937906308562980) (lf 64327135043605) (lf 64327135043605)) (lf 8389615675)) (node (node (lf 1677910023) (lf 837753097467166744) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542169) (lf 8322285632) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 15972810808) (lf 2056403) (lf 2056403)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 918844280247222300) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1098966279136378888) (lf 57730333745221) (lf 57730333745221)) (lf 16577781927)) (node (node (lf 11476885643) (lf 116553870237724) (lf 11476885643) (lf 11476885643)) (node (lf 10994520700901422022666) (lf 98967589650476) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707800064226900869260) (lf 104463134605326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941713)) (node (node (lf 88520417992845) (lf 112163273048140) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412517) (lf 837768491032854580) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 93469628776486) (lf 729111) (lf 729111)) (lf 2023615)) (node (node (lf 31337759301641) (lf 7822194189957278826520) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 116008006647822) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 129755526299716) (lf 8389369885) (lf 8389369885)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 112160789856286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 104462731952136) (lf 128106595131529) (lf 128106595131529)) (lf 1049465172316979368)) (node (node (lf 95117487743115) (lf 11543273516) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 954857685445673004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656526) (lf 93469226172458) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389566517)) (node (node (lf 3422724115) (lf 86871082516496) (lf 3422724115) (lf 3422724115)) (node (lf 134152566751380) (lf 900819985864589366) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023575) (lf 134151559610406) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 972865490711117960) (lf 819738703387082776) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 1310815) (lf 12819325111) (lf 12819325111)) (lf 106994141370981130044981282) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 12080021532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 134154579509296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149)) (node (node (lf 110510650499207) (lf 13087408144) (lf 110510650499207) (lf 110510650499207)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 765688906225369100) (lf 13893197963) (lf 13893197963)) (lf 68726792233005)) (node (node (lf 87420906365067) (lf 786467) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369121227708629008) (lf 112162668904506) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432137) (lf 15839002732) (lf 14027432137) (lf 14027432137)) (lf 7986815033)) (node (node (lf 117110136283283) (lf 819734303461523472) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 954873077803057216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 15838576688) (lf 680011) (lf 680011)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 100062001020956) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893181639) (lf 1099008065611399276) (lf 13893181639) (lf 13893181639)) (lf 15369543845)) (node (node (lf 7379454317793297612932) (lf 107212585271320) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 819747497601056808) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301381) (lf 10738581518) (lf 121510062301381) (lf 121510062301381)) (lf 16040943823)) (node (node (lf 26939175854089) (lf 107214598307894) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 13691224140) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 936838887815643172) (lf 134704738771141) (lf 134704738771141)) (lf 16846315707)) (node (node (lf 3691241495) (lf 83571205439512) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 950350789967396872) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 1062953972912341048) (lf 2056347) (lf 2056347)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 112158508154908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 8560027915313891016712) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274569)) (node (node (lf 15944059559947) (lf 10603487262) (lf 15944059559947) (lf 15944059559947)) (node (lf 837764100167843978) (lf 109962706092076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 129751902421006) (lf 1695823) (lf 1695823)) (lf 111830139851395719213236274)) (node (node (lf 114909770817679) (lf 6198790635077291409424) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864341) (lf 918833285130879028) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 1044926379994775590) (lf 581655) (lf 581655)) (lf 3227907)) (node (node (lf 10330573028832560988180) (lf 102264782405656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078618) (lf 950350790772703252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 130855843250256) (lf 778319) (lf 778319)) (lf 3260721))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 10604216350) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 129751499767816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763)) (node (node (lf 112709673787525) (lf 12080930868) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1310768) (lf 44535523156041) (lf 44535523156041)) (lf 134705544077493)) (node (node (lf 12013756563) (lf 756683906530738192) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 100062001102902) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1062942977796014122) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 2080595987) (lf 954846689523925016) (lf 2080595987) (lf 2080595987)) (node (lf 35738356228145) (lf 127554087092307) (lf 35738356228145) (lf 35738356228145)) (lf 1876163) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 88521357615247) (lf 13422362652) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840344261) (lf 1728568) (lf 125907840344261) (lf 125907840344261)) (lf 7852564549)) (node (node (lf 84122371432581) (lf 79169334018064) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128487) (lf 113260972589096) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 936825693676109836) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 113810124972175) (lf 1335420) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 12483264570) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 1044939577892864062) (lf 696403) (lf 696403)) (lf 1693418338862825528)) (node (node (lf 117110136283269) (lf 900799095143661584) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 954875276826345536) (lf 3825655861) (lf 3825655861)) (node (lf 614427) (lf 104465550524466) (lf 614427) (lf 614427)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 102261024309276) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 8559919828922833928200) (lf 13893165191) (lf 13893165191)) (lf 7449927719)) (node (node (lf 2885804043) (lf 1597468) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402121) (lf 927833887450071080) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301325) (lf 91268994875406) (lf 121510062301325) (lf 121510062301325)) (lf 16040960233)) (node (node (lf 44531361882121) (lf 112161125400640) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 14227865684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 936838887815708708) (lf 134704470204565) (lf 134704470204565)) (lf 1711436586065756252)) (node (node (lf 10268893319) (lf 711652308303462424) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1062965519663857672) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 107764890763326) (lf 6510321741) (lf 6510321741)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 92369580261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 8560036922513145774088) (lf 128106595147973) (lf 128106595147973)) (lf 13282128667113555558440)) (node (node (lf 42334217707533) (lf 810740302842593320) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053944578863022218) (lf 11543511084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 91269397528596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846348531)) (node (node (lf 114909770817673) (lf 6862873421732043227152) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716797751741530132) (lf 98964368523316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777863) (lf 936839987327336486) (lf 1777863) (lf 1777863)) (lf 3293443)) (node (node (lf 88520954912905) (lf 113259898847256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1062965520469164052) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 130857722298476) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 810734800788160542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 720654015100207116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235)) (node (node (lf 918813498284261508) (lf 12214362166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119165653132) (lf 12080382004) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523123217) (lf 134151156957232) (lf 44535523123217) (lf 44535523123217)) (lf 1103514964915290292)) (node (node (lf 46731190509587) (lf 102264245534736) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680279) (lf 100063880413238) (lf 34638307680279) (lf 34638307680279)) (node (lf 794713) (lf 127554758180906) (lf 794713) (lf 794713)) (lf 3293455)) (node (node (lf 10671579275) (lf 819741997224149020) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 14161313828) (lf 175926223028272) (lf 175926223028272)) (lf 1892547) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 105014166282383) (lf 786460) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 14161576004) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645)) (node (node (lf 110511187370117) (lf 878288798956634136) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061861) (lf 6715425583125804515368) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 104463000387596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307497500845)) (node (node (lf 927820697673220230) (lf 98960341893155) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 14227767360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 747687701318516772) (lf 1728707) (lf 1728707)) (lf 1693417238545760312)) (node (node (lf 954862087049461892) (lf 79173159223312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772715033) (lf 113256140750912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 13153894456) (lf 1810635) (lf 1810635)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 113254932676636) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 81372987424776) (lf 57729259987013) (lf 57729259987013)) (lf 15638257831)) (node (node (lf 13624254603) (lf 10939269148) (lf 13624254603) (lf 13624254603)) (node (lf 1044928033423917192) (lf 7527172394363048755240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 936826793187737614) (lf 130305886822541) (lf 130305886822541)) (lf 16040927441)) (node (node (lf 10035389073414974177288) (lf 13087244352) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579237) (lf 819754092523339828) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 127554355527716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056439)) (node (node (lf 10671546503) (lf 756688304577249304) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 14161117196) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 130854635290686) (lf 8389369941) (lf 8389369941)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 936823494652854280) (lf 128107132035269) (lf 128107132035269)) (lf 15638241481)) (node (node (lf 81000834017446539126980612) (lf 92365419733032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 7822230229749414133804) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 129752305074196) (lf 114912858300559) (lf 114912858300559)) (lf 2007157)) (node (node (lf 936836693155233932) (lf 837748699420655632) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702322573461) (lf 954862085371232308) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 114360350015526) (lf 2023635) (lf 2023635)) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 6715425574329711493144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576148511) (lf 10738098232) (lf 34638576148511) (lf 34638576148511)) (lf 876645) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 819747502366670982) (lf 918821190502973470) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7181279307) (lf 7674485122781442850828) (lf 7181279307) (lf 7181279307)) (lf 16846282987)) (node (node (lf 918828891648401540) (lf 524323) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 109963377180726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 107762877497400) (lf 53331750395921) (lf 53331750395921)) (lf 974951)) (node (node (lf 46732801155093) (lf 116557896908816) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 102261024358458) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729113) (lf 104457765847088) (lf 729113) (lf 729113)) (lf 3522833)) (node (node (lf 837756402512576650) (lf 86867861291036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 581699) (lf 1044951123167608870) (lf 581699) (lf 581699)) (lf 1990851) (lf 3473729))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 1279072873654419468) (lf 900812289282998300) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1613893) (lf 1728560) (lf 1613893) (lf 1613893)) (lf 7315726437)) (node (node (lf 79791760605869320014209028) (lf 3539325) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 936836692819181580) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610)) (node (node (lf 9961593089371192508422) (lf 13691805772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 12214829110) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 13154648132) (lf 14027448521) (lf 14027448521)) (lf 2023607)) (node (node (lf 83418980840616371454885892) (lf 810727106085814288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107989974220161174) (lf 954865382027067450) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 13153894448) (lf 761931) (lf 761931)) (lf 3326229))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 855771900802187406) (lf 98964368424988) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670172895966150788) (lf 15973638254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901)) (node (node (lf 6198790635083801870468) (lf 107212584779800) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 6863008542915004121128) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 130851279847436) (lf 130305886871749) (lf 130305886871749)) (lf 201218077835342)) (node (node (lf 9346855575561) (lf 107214464090164) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816485367955) (lf 13422788680) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 93469494558756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056435)) (node (node (lf 3691192343) (lf 83567178907672) (lf 3691192343) (lf 3691192343)) (node (lf 4362543157) (lf 112158508318796) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 16375513144) (lf 1728667) (lf 1728667)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 109957605818396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959)) (node (node (lf 13624500363) (lf 116561319460892) (lf 13624500363) (lf 13624500363)) (node (lf 10994736873683535806474) (lf 100067101294636) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132620) (lf 107761669537806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1908945)) (node (node (lf 114908697059469) (lf 116561319559252) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 7600896326860307644468) (lf 64324987412501) (lf 64324987412501)) (node (lf 974931) (lf 91263223595046) (lf 974931) (lf 974931)) (lf 1958079)) (node (node (lf 31337759285257) (lf 774702705234247704) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 14161133582) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 130855037943876) (lf 14832804045) (lf 14832804045)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 113260301500446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 107761266884616) (lf 128107668971721) (lf 128107668971721)) (lf 1925227)) (node (node (lf 112709673787531) (lf 13087637548) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 100067638165556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071971074416623758) (lf 11409817642) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7852433461)) (node (node (lf 10403094675) (lf 711647910256951312) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 918834384642506806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108004269683425430) (lf 93462246850602) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178765)) (node (node (lf 1269787) (lf 837753097870065688) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 116011228725310) (lf 12819325087) (lf 12819325087)) (lf 1892581) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 12214255644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 14161428530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117)) (node (node (lf 92919001325703) (lf 878301992559493136) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241189) (lf 11274813480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 93467883945996) (lf 1679437) (lf 1679437)) (lf 13429720636300764741676)) (node (node (lf 113809185431691) (lf 1335392) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369129474381414416) (lf 113262180548666) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724066449) (lf 15973220462) (lf 114912724066449) (lf 114912724066449)) (lf 7852597337)) (node (node (lf 99516071190661) (lf 819734305340571664) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 109957605818432) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 15972810800) (lf 1007699) (lf 1007699)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 10805821592) (lf 100063880069148) (lf 10805821592) (lf 10805821592)) (node (lf 15503794375) (lf 5239505895649074839560) (lf 15503794375) (lf 15503794375)) (lf 1892455)) (node (node (lf 1006739467) (lf 107212987154460) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 837761893963087912) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 936836692953399310) (lf 130306155323589) (lf 130306155323589)) (lf 1958119)) (node (node (lf 44531361898505) (lf 107214598537270) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 116562057658446) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 1044925280483147812) (lf 134705007206597) (lf 134705007206597)) (lf 16846250171)) (node (node (lf 3691175943) (lf 86871619387416) (lf 3691175943) (lf 3691175943)) (node (lf 4362543145) (lf 950357387037261832) (lf 4362543145) (lf 4362543145)) (node (lf 1126020867216195738) (lf 1044949469739221048) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 113256140750876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527523827993837576) (lf 747672308155727880) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7047274537)) (node (node (lf 42333143932939) (lf 10603749406) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053944578930204834) (lf 112161729380396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028331806795) (lf 130851414065166) (lf 61028331806795) (lf 61028331806795)) (lf 16577896691)) (node (node (lf 88520417976457) (lf 6346364587667236257808) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 927840484519837748) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 97867675353126) (lf 974871) (lf 974871)) (lf 3252619)) (node (node (lf 10330573028832560988168) (lf 10201071640) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 116008409235476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778271) (lf 134154378182736) (lf 778271) (lf 778271)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 10846928731713944436742) (lf 6715425577628246376478) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7969930299079227113608) (lf 130851011411976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960491)) (node (node (lf 112711552868493) (lf 13087703092) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 114359947362352) (lf 53331750412365) (lf 53331750412365)) (lf 134706416615636)) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 100063880151094) (lf 31339772796967) (lf 31339772796967)) (node (lf 729173) (lf 104465013653546) (lf 729173) (lf 729173)) (lf 3326221)) (node (node (lf 2080595979) (lf 83569326686232) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047669808) (lf 129756533358700) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1876131) (lf 3211583)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 105014166282395) (lf 13690830876) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713432342661) (lf 129756532932664) (lf 112713432342661) (lf 112713432342661)) (lf 7852564517)) (node (node (lf 92918464454789) (lf 107212047908880) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174537) (lf 116559507521576) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 9395699724) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 113810124955787) (lf 1597564) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 13422362688) (lf 32439284441139) (lf 32439284441139)) (node (lf 942163) (lf 1098982773421408318) (lf 942163) (lf 942163)) (lf 1693418338862694456)) (node (node (lf 810731505810817156) (lf 918813493921579024) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 112156629106752) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 129754318340146) (lf 1007643) (lf 1007643)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 102262903357468) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 720654014831771656) (lf 15503777927) (lf 15503777927)) (lf 16040927463)) (node (node (lf 9597722763) (lf 107214463729692) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 954855485616947240) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 93468018163726) (lf 130306155323533) (lf 130306155323533)) (lf 1958125)) (node (node (lf 44533509398541) (lf 116559171977280) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061900174174208146) (lf 14228095060) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 1044925280483213348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711436586065690716)) (node (node (lf 12282175639) (lf 92369177608216) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 1071972718918615048) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389402717) (lf 114361960628286) (lf 8389402717) (lf 8389402717)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 99517145063557) (lf 6715371534432717832222) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 93467615510536) (lf 110514274869385) (lf 110514274869385)) (lf 15638257865)) (node (node (lf 42334217805837) (lf 878301994170105896) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 11543740460) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 9932505108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880243)) (node (node (lf 720655664502898824) (lf 684626314640162832) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716796102272647188) (lf 7822320306140008218676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023641) (lf 1044926379994841126) (lf 2023641) (lf 2023641)) (lf 3318163)) (node (node (lf 119307817394325) (lf 116558433779736) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244535) (lf 116009618112550) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 134156257230956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227955))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 810734802667208734) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443753096) (lf 639588116121894924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846266603)) (node (node (lf 7527046280383705464964) (lf 13087719478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129753983303844) (lf 12080611380) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412305) (lf 11946688562) (lf 53331750412305) (lf 53331750412305)) (lf 134705476960436)) (node (node (lf 15944596496389) (lf 9664200720) (lf 15944596496389) (lf 15944596496389)) (node (lf 65425170161715) (lf 900822184887844922) (lf 65425170161715) (lf 65425170161715)) (node (lf 6510288921) (lf 129753781469226) (lf 6510288921) (lf 6510288921)) (lf 3326223)) (node (node (lf 12550660251) (lf 837756396002066460) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 950357389050527782) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990891) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 105014032031895) (lf 1015836) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747289221) (lf 13959323728) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477)) (node (node (lf 92919001391241) (lf 774708756306296856) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786647049) (lf 810740296198815784) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 107761535320076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1067481769849749676)) (node (node (lf 927828394321764490) (lf 98966985769012) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031319405306755432466) (lf 786496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 747687701855387684) (lf 1990867) (lf 1990867)) (lf 2056315)) (node (node (lf 954862087250813060) (lf 79173159485456) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655849) (lf 113258019799104) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 13959299128) (lf 2056413) (lf 2056413)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 116553870213148) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 87970057420808) (lf 57729259986953) (lf 57729259986953)) (lf 16577847527)) (node (node (lf 10403045515) (lf 13086752796) (lf 10403045515) (lf 10403045515)) (node (lf 127554691580040) (lf 7822338313941447966760) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629901) (lf 9529917454) (lf 130306960629901) (lf 130306960629901)) (lf 1958097)) (node (node (lf 10035389090457605750796) (lf 918844288233209928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579221) (lf 7822239241346715402292) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 129753378816036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056431)) (node (node (lf 12282224791) (lf 7822176175558769311768) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 1044951121422778380) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 134153170223166) (lf 6241820701) (lf 6241820701)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 102265185058846) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 1044909887320358920) (lf 114912455598217) (lf 114912455598217)) (lf 15638241449)) (node (node (lf 81000834017453136398098442) (lf 107213658783784) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 810742497369554988) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 134150351650836) (lf 131405532684431) (lf 131405532684431)) (lf 8389566579)) (node (node (lf 936836693155233928) (lf 79169132396560) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702322458773) (lf 98964368785460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 127554489745446) (lf 1728663) (lf 1728663)) (lf 3211529)) (node (node (lf 972865490711134356) (lf 810731500105793560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1432179870104240182) (lf 14161281080) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 942181) (lf 3506485))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981128999074) (lf 954849988058808350) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5167996939) (lf 81373255860236) (lf 5167996939) (lf 5167996939)) (lf 16040943819)) (node (node (lf 1171471) (lf 1335360) (lf 1171471) (lf 1171471)) (node (lf 129753983254668) (lf 112162400469046) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750363153) (lf 114359947362360) (lf 53331750363153) (lf 53331750363153)) (lf 974903)) (node (node (lf 46731190509573) (lf 9664462864) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 102262903406650) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 114354578456624) (lf 14564368585) (lf 14564368585)) (lf 3178773)) (node (node (lf 1279038238836817932) (lf 86869740339228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 1071972720931880998) (lf 614467) (lf 614467)) (lf 1990819) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 11543085084) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 778288) (lf 46734412161093) (lf 46734412161093)) (lf 7852597349)) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 90169349013516) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 9961593097067841052682) (lf 13826023502) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11215908654132547092496) (lf 12482773050) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858284177) (lf 13959954512) (lf 114912858284177) (lf 114912858284177)) (lf 16577781943)) (node (node (lf 99516071190675) (lf 819734301314039824) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 918844280247222336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 13959299120) (lf 1007709) (lf 1007709)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771900802154638) (lf 100059853537308) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630279) (lf 16376291444) (lf 1630279) (lf 1630279)) (lf 16443547845)) (node (node (lf 7379382255801213173892) (lf 918817891967852568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061833) (lf 819747495453573160) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713566560397) (lf 134149814779916) (lf 112713566560397) (lf 112713566560397)) (lf 201218077802574)) (node (node (lf 26939175854093) (lf 954870335600754742) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213615283) (lf 116561923440716) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 90163711967268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056427)) (node (node (lf 2080563219) (lf 954846689523630104) (lf 2080563219) (lf 2080563219)) (node (lf 3825639465) (lf 116556554829908) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 882809985133166648) (lf 2056395) (lf 2056395)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 954875276826345500) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 738665108900970504) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902)) (node (node (lf 7453250302387237781643) (lf 13087014940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 102266124582956) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 114358739402766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130857723298000)) (node (node (lf 88520417992841) (lf 13087244384) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638464533) (lf 837768493180338228) (lf 31339638464533) (lf 31339638464533)) (node (lf 679959) (lf 11140464678) (lf 679959) (lf 679959)) (lf 137455464202430)) (node (node (lf 10330428896601853558792) (lf 98966247473176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 1098994317085540366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832795852) (lf 127557308317776) (lf 14832795852) (lf 14832795852)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 116558836432926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 114358336749576) (lf 128107132035209) (lf 128107132035209)) (lf 7449976939)) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 102266661453876) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071970524325265550) (lf 1062942981286101034) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 68727329169461)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 927841584031465526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 11408900138) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 2080612379) (lf 837753100017549336) (lf 2080612379) (lf 2080612379)) (node (lf 12819292319) (lf 114359947386960) (lf 12819292319) (lf 12819292319)) (lf 1925349) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 12482723868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 1071972721737187378) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637)) (node (node (lf 110511187370119) (lf 79169132453904) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061863) (lf 109962437656616) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336231399437) (lf 76969572433932) (lf 42336231399437) (lf 42336231399437)) (lf 15906726093)) (node (node (lf 87420906365063) (lf 786499) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381381648) (lf 116560715481146) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027432081) (lf 16375873652) (lf 14027432081) (lf 14027432081)) (lf 7852597305)) (node (node (lf 117108257235077) (lf 837748699823554576) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 109959484866624) (lf 31339772813353) (lf 31339772813353)) (node (lf 679963) (lf 16375513136) (lf 679963) (lf 679963)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 10805821584) (lf 102258876825628) (lf 10805821584) (lf 10805821584)) (node (lf 13490512007) (lf 630578717843881992) (lf 13490512007) (lf 13490512007)) (lf 7449944167)) (node (node (lf 2885787659) (lf 107213658325020) (lf 2885787659) (lf 2885787659)) (node (lf 92919941079177) (lf 900812289283194920) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1098966279539032078) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055)) (node (node (lf 44533509398543) (lf 102265520652346) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213598867) (lf 13825212494) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 97867541135396) (lf 121510330671253) (lf 121510330671253)) (lf 68727732084845)) (node (node (lf 10268893331) (lf 6641539518842936737816) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 116007603994632) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1071971067906097208) (lf 1810525) (lf 1810525)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 99517413531813) (lf 116556554731548) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877768) (lf 747672308692598792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047258185)) (node (node (lf 24740957921293) (lf 13087522846) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053936882281627786) (lf 113261241024556) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 10738630676) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147)) (node (node (lf 114908697043081) (lf 83572547584016) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363446580124630417428) (lf 954862082686713908) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038938879508502) (lf 11140530214) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3260675)) (node (node (lf 10330573028832560971784) (lf 109961363914776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 116008409301012) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 129757942218856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912192706764834) (lf 6862999530218191224862) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560226109437932765320) (lf 8560172030501967134728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8255266859)) (node (node (lf 112711552835717) (lf 12214255651) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 113261777895476) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 127554087092272) (lf 44535523155985) (lf 44535523155985)) (lf 134706416615604)) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 7600959378354602573878) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 107763548586026) (lf 5973385241) (lf 5973385241)) (lf 3162383)) (node (node (lf 3959676955) (lf 954846690329395224) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 134154579869812) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1925351) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 88521357582479) (lf 13825064988) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377215173) (lf 130856044576824) (lf 125908377215173) (lf 125908377215173)) (lf 6778560549)) (node (node (lf 110510650499205) (lf 107212048171024) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 11275075624) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 936825693676175372) (lf 59928820162573) (lf 59928820162573)) (lf 15906676909)) (node (node (lf 113810124955783) (lf 819754099167117364) (lf 113810124955783) (lf 113810124955783)) (node (lf 30240126951443) (lf 13690830912) (lf 30240126951443) (lf 30240126951443)) (node (lf 679955) (lf 1098992669026058320) (lf 679955) (lf 679955)) (lf 13872483031964266987576)) (node (node (lf 954846693886673028) (lf 927820693310537744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 112158508154944) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 134152364916786) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 109955995140124) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 639585917098639368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577798375)) (node (node (lf 10403029131) (lf 100066497314844) (lf 10403029131) (lf 10403029131)) (node (lf 92919873962120) (lf 92365419708456) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960629957) (lf 78069084061710) (lf 130306960629957) (lf 130306960629957)) (lf 16040960209)) (node (node (lf 44533509398537) (lf 116561319460928) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 1015904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 107763145932836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 6641584554839210524696) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957843482) (lf 950340894631034892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 127556100358206) (lf 6510321693) (lf 6510321693)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 94568603549726) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 74770549178376) (lf 128107132035271) (lf 128107132035271)) (lf 15638257833)) (node (node (lf 80999653353768227677749252) (lf 92363272028195) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 7379508371979579588652) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 97866467393556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699)) (node (node (lf 7674566190327676371080) (lf 711647907975233552) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517816152213) (lf 7822338320538517733428) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 104464745218086) (lf 1777815) (lf 1777815)) (lf 3350935)) (node (node (lf 119307817394313) (lf 10201333784) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 10738098224) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 134156391448686) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277107))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 819741997895434270) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 639588116658765836) (lf 1663051) (lf 1663051)) (lf 15906726091)) (node (node (lf 918828891648401546) (lf 12483584058) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 102266795671606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1098976176351641650) (lf 53331750395977) (lf 53331750395977)) (lf 2023543)) (node (node (lf 29139004497941) (lf 112159850332176) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 918836583665762362) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729161) (lf 134151828045866) (lf 729161) (lf 729161)) (lf 3375377)) (node (node (lf 12550627475) (lf 918821190502694940) (lf 12550627475) (lf 12550627475)) (node (lf 175926222979120) (lf 116009617260582) (lf 175926222979120) (lf 175926222979120)) (lf 1925315) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 105014032031887) (lf 837768490630152220) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 14161674320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241445)) (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128485) (lf 7379508369780556333096) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 927828394321764486) (lf 98960543318068) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816619602099) (lf 1015872) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728659) (lf 91270471270436) (lf 1728659) (lf 1728659)) (lf 8389615731)) (node (node (lf 1237015) (lf 711652306021744664) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 116554675683392) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 15570108472) (lf 1810587) (lf 1810587)) (lf 3473695))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 6442975260) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 10738532360) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047)) (node (node (lf 11476787339) (lf 116553869975580) (lf 11476787339) (lf 11476787339)) (node (lf 127554691563656) (lf 954855488301465640) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854109071898132676) (lf 855761998687174670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941737)) (node (node (lf 10035389090457605734408) (lf 927851487487967304) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864371) (lf 819754094670823476) (lf 64325255864371) (lf 64325255864371)) (node (lf 729159) (lf 130852890460196) (lf 729159) (lf 729159)) (lf 2056383)) (node (node (lf 12282159239) (lf 94568200896536) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 1098994316951322636) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 114362363281476) (lf 8389369933) (lf 8389369933)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 125905692565637) (lf 10603724830) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 9127264264) (lf 128107668906181) (lf 128107668906181)) (lf 128108474212521)) (node (node (lf 81000834017453136196747268) (lf 11543085091) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 819749696624312364) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416656582) (lf 11007164452) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8389566565)) (node (node (lf 936836693155217544) (lf 900799095143366672) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 99517749035156) (lf 837769590544482358) (lf 99517749035156) (lf 99517749035156)) (node (lf 2023623) (lf 129753513033766) (lf 2023623) (lf 2023623)) (lf 3227913)) (node (node (lf 972861642219094152) (lf 819738699360550936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1432179320012849182) (lf 1310803) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 876647) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 86867861569566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181295691) (lf 87970325856268) (lf 7181295691) (lf 7181295691)) (lf 16040943787)) (node (node (lf 17043571204107) (lf 548928) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605737) (lf 113261912113206) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 129753110380600) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023667)) (node (node (lf 46732801187861) (lf 9664692240) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 900822188377571386) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 127550328602672) (lf 14564368537) (lf 14564368537)) (lf 3227925)) (node (node (lf 10478164980977407000588) (lf 11274616860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 14161362986) (lf 1614019) (lf 1614019)) (lf 1597603) (lf 3522881))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 810742494416699420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042054213) (lf 116012436029488) (lf 55531042054213) (lf 55531042054213)) (lf 7047258181)) (node (node (lf 92918464454791) (lf 107212047613968) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 91268860657676) (lf 15772278987) (lf 15772278987)) (lf 68726792478797)) (node (node (lf 9961593097067841052678) (lf 14228676692) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1369129474381414440) (lf 109963645616186) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027448465) (lf 15570567272) (lf 14027448465) (lf 14027448465)) (lf 7986913385)) (node (node (lf 117108257235091) (lf 7527091316375616405520) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220062870) (lf 927851479636181056) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 15570108464) (lf 761883) (lf 761883)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 954863182198259740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302198343) (lf 1098994320709419076) (lf 5302198343) (lf 5302198343)) (lf 16443547813)) (node (node (lf 7379454313395251101828) (lf 107212585041944) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728186064937) (lf 7379517376979811090472) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886871693) (lf 87970460073998) (lf 130305886871693) (lf 130305886871693)) (lf 1958123)) (node (node (lf 44531361898509) (lf 100066497658934) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602810945683) (lf 13690994764) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 11006246948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056379)) (node (node (lf 2080563207) (lf 83569326391320) (lf 2080563207) (lf 2080563207)) (node (lf 3825639449) (lf 950340894362599432) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 936853181466918968) (lf 1663131) (lf 1663131)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 112156629106716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 90169080578056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841)) (node (node (lf 1155085) (lf 13087244316) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 11543248940) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 127552879132686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219)) (node (node (lf 114908697059465) (lf 5829855753602429288464) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 900818886352961588) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 936839987327270950) (lf 974919) (lf 974919)) (lf 3162371)) (node (node (lf 10330573011789929414664) (lf 100065759117336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 950349691261059092) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 129756331606096) (lf 794719) (lf 794719)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 10603986974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 127552476479496) (lf 128107668906121) (lf 128107668906121)) (lf 7315742795)) (node (node (lf 95117487743109) (lf 107213927219244) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 12080119860) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 10737877040) (lf 1712209) (lf 1712209)) (lf 134706483601589)) (node (node (lf 12013723795) (lf 6715371526736136437776) (lf 12013723795) (lf 12013723795)) (node (lf 134152566636692) (lf 954863182198341686) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288981) (lf 11408965674) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 3959660571) (lf 918817891968090136) (lf 3959660571) (lf 3959660571)) (node (lf 105015844192414) (lf 116012436684880) (lf 105015844192414) (lf 105015844192414)) (lf 1990885) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 88521357615255) (lf 524316) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111747322053) (lf 679992) (lf 117111747322053) (lf 117111747322053)) (lf 7315693605)) (node (node (lf 110512261111943) (lf 89619861864464) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786663433) (lf 112161460944936) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 9395634188) (lf 59928551710733) (lf 59928551710733)) (lf 15906726061)) (node (node (lf 113809185431687) (lf 1597536) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215908654132547092496) (lf 12483035194) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 936853186835775550) (lf 14027399313) (lf 14027399313)) (lf 1693418338862825560)) (node (node (lf 117110136316053) (lf 837748701971038224) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 927853678659469376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 11945836594) (lf 1007691) (lf 1007691)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 10805772432) (lf 954865381221548060) (lf 10805772432) (lf 10805772432)) (node (lf 15503843527) (lf 76974940848136) (lf 15503843527) (lf 15503843527)) (lf 7047274535)) (node (node (lf 5033271307) (lf 1335324) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402149) (lf 918826688061112360) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960662733) (lf 90169483231246) (lf 130306960662733) (lf 130306960662733)) (lf 1958095)) (node (node (lf 26939175837705) (lf 109962102112320) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273753084066) (lf 13825441870) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134705007206549) (lf 11006312484) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065756268)) (node (node (lf 10671562903) (lf 6862900447727854010392) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 14161084424) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 1098992666072973368) (lf 6510321749) (lf 6510321749)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 8322285596) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485861384) (lf 91268592222216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7047028777)) (node (node (lf 42333143965709) (lf 107212987695134) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 116559775957036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 90169885884436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515)) (node (node (lf 114909770817677) (lf 6715299469142098378768) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716797751741530148) (lf 98962489475124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777875) (lf 855775192826708006) (lf 1777875) (lf 1777875)) (lf 3285391)) (node (node (lf 88520954929289) (lf 112160387203096) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 14161182740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 130857453863016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 7822230222052832739358) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262138234951729288) (lf 8707908112678497615880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7181262891)) (node (node (lf 774698310208405636) (lf 12215148598) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 129753110380592) (lf 53331750412361) (lf 53331750412361)) (lf 134706416484532)) (node (node (lf 15944596496403) (lf 100065222246416) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638307680295) (lf 954863183003811894) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 114360618450986) (lf 6510288969) (lf 6510288969)) (lf 3244303)) (node (node (lf 10671579283) (lf 10603446300) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028280) (lf 950357388916310052) (lf 175926223028280) (lf 175926223028280)) (lf 1990887) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 105014166282391) (lf 14227767324) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111478853765) (lf 14161526846) (lf 117111478853765) (lf 117111478853765)) (lf 15906709733)) (node (node (lf 92919001325701) (lf 107212584484888) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 11275305000) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 1062926485121597452) (lf 59928551661581) (lf 59928551661581)) (lf 15906480301)) (node (node (lf 711647915559436422) (lf 878301994975412276) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225878470707) (lf 13825065024) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 1099008062188847212) (lf 1745107) (lf 1745107)) (lf 1693418338057388088)) (node (node (lf 954862087250813074) (lf 79171280175120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543159) (lf 954876376337989696) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 12751192120) (lf 1810643) (lf 1810643)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 112155286831132) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (lf 15638257863)) (node (node (lf 11476770955) (lf 107214597963804) (lf 11476770955) (lf 11476770955)) (node (lf 127554691580068) (lf 92367298756648) (lf 127554691580068) (lf 127554691580068)) (node (lf 121509793800333) (lf 9529851918) (lf 121509793800333) (lf 121509793800333)) (lf 1958121)) (node (node (lf 10035244958226898321416) (lf 13087014976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1482805) (lf 6863008549512073887796) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 114360215797796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436585663037532)) (node (node (lf 12282159251) (lf 6715371531134182948888) (lf 12282159251) (lf 12282159251)) (node (lf 11585104749883086422042) (lf 116007872430092) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 129755123646526) (lf 6241820749) (lf 6241820749)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 125905424130181) (lf 98966650126366) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 9127198728) (lf 114912455614601) (lf 114912455614601)) (lf 128108608430249)) (node (node (lf 81000833945388945089052676) (lf 92363473551400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 9932570644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9224480056519836713138)) (node (node (lf 936828446616682632) (lf 9663905808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573477) (lf 954862083492184116) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 107763280150566) (lf 1728711) (lf 1728711)) (lf 3547567)) (node (node (lf 720660063086346376) (lf 10201563160) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 14161281072) (lf 35738356211743) (lf 35738356211743)) (lf 843877) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774343) (lf 819742000042917918) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302231115) (lf 78074720927756) (lf 5302231115) (lf 5302231115)) (lf 15906726059)) (node (node (lf 918828891447050372) (lf 13087752250) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129753983303820) (lf 12214337590) (lf 129753983303820) (lf 129753983303820)) (node (lf 44535388905489) (lf 1310776) (lf 44535388905489) (lf 44535388905489)) (lf 974963)) (node (node (lf 46731190542357) (lf 113259361976336) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 954865381221597242) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 458800) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 12550627467) (lf 954849988058529820) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 14161330214) (lf 565315) (lf 565315)) (lf 1925283) (lf 3440961)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 720663361889681550) (lf 98960341893148) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 15570985064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413)) (node (node (lf 110512261177481) (lf 810737553325326360) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833158153) (lf 7527082322370501181480) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 127552744914956) (lf 114912724082885) (lf 114912724082885)) (lf 201218077835366)) (node (node (lf 927828394254614662) (lf 107214463828020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617462112403) (lf 116561655005256) (lf 100617462112403) (lf 100617462112403)) (node (lf 1744981) (lf 7674593222366639472676) (lf 1744981) (lf 1744981)) (lf 8389615723)) (node (node (lf 2080579607) (lf 10200776728) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542185) (lf 116556554731584) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 15838576696) (lf 1728715) (lf 1728715)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 8322023452) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 936836692550746120) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015)) (node (node (lf 13624270987) (lf 116559171977244) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 92367299018792) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 936826793187803150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906709713)) (node (node (lf 79724190736521) (lf 927853686511222860) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 819754096549871668) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 134151425392676) (lf 974937) (lf 974937)) (lf 2023663)) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 116009215311886) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 127556503011396) (lf 6241755165) (lf 6241755165)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 109961766567966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502109321) (lf 1044909887320424456) (lf 119310502109321) (lf 119310502109321)) (lf 15638012073)) (node (node (lf 81000834017453136398098436) (lf 11544059948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 7822338316140471222316) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 11141382182) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389566549)) (node (node (lf 1204243) (lf 79173158928400) (lf 1204243) (lf 1204243)) (node (lf 134152566751396) (lf 7379535399074901999670) (lf 134152566751396) (lf 134152566751396)) (node (lf 1630359) (lf 130853024677926) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 972865490711134344) (lf 819738701508034584) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911309471) (lf 1728672) (lf 105015911309471) (lf 105015911309471)) (lf 942187) (lf 3408183))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 86869740617758) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 87970325921804) (lf 5302214667) (lf 5302214667)) (lf 16846250155)) (node (node (lf 43432789811215) (lf 1597504) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 116560447045686) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858317001) (lf 134151156957240) (lf 114912858317001) (lf 114912858317001)) (lf 16577880247)) (node (node (lf 83417800140907063963435012) (lf 810727102059282448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 918836585008037946) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 129749620293680) (lf 14564270233) (lf 14564270233)) (lf 3277077)) (node (node (lf 1279072873654468628) (lf 819747494782369820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 14160429104) (lf 1630403) (lf 1630403)) (lf 8929278100447367282850) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p30938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab4389438190fa21aa1bfc37f0ac20e027b2c795107a22027b1c7211ec31b843984f5f83663d762be81da9eb714447acc6df0a4d3d5e2e085790dbe3bea7aac2091d720fca7a9c12507e13d462be8f129e1703ec7854ef18b3a3bc2772c3e11dc93d3e04e8e109e9b38344354f4b812202140124ec98b8e15c42d98ec88fbf0dd41d987df0fcb21f43f24f498a2210142914f47807a03ca3eec8850fb93d164358712904b2214412854c9e1f1bf438085fe9d770f5c75d8f0e8ffb1ffc3fe481790c6205a7a1c17703913d0637087129bd31bec1c88de89e7f15c42da85d09c6b38d41e54f3d87a60fba79dc31303c137ae1f18dea8a6f063c29b4f39863a0d8279bc51b0b553cd605c80249e67141c2714f318a8e1132797c17503fd3cb603a81c69e5715bc27d85ce9dfb16d477047998fe61fec442883d0f3220ec77e82089e533b840cf883f04121e863ff87a09e4f16d42b98ee103923c9641b8f2390de1e22790cebb04113c7e3f987fb110a20f43cc883b0412161c2e84f1d8d5e1372779cef30f313c6e39287230bfd3c6628d87230dad3c5e39383e30e893c4e28b8f129e2b10942b14f138b8614da788c5170a6d14ce20785329e1f06a476c4f0d818e0802785c0c702a53c2628b85329e0f20f441d4f0583ce07fa781c1ff0f0f1e443c34f01833e3b6277fc42d0ac53bf62a085d09df705dc765c5111d953be639087309b230c4c6c84ef7863a0f2277ac6a70d5617fa779c88510653bc60dd82209ddf20f43ca81fe9ddb07c4084821e9d9b15b42888ecc9dd73784774c3ef1dcf20ec41e87fa9dcb0c741c14ed382fa3b4a771c3df037637aa770c5730ba13b7e21484709dbb38143984edb90fa21ea76cc5cb07aa07b41044ed790fe20842934ed58e6238146f0482190de2082769c5bb1da314442b385271d9f383c6f04ecd8a4e072440fc81f10fa1e1a765c527104221bc3c981fe9d931cc42e88e059c0a21ea763c1b303b53b162c987308f3f20f43cf4ec387a208223c8c87d0f213b063898ebf907620f44384ebd87ae37b475dc3ef1d731e6444287f29d6f06cc38183829d6b07c411042478076091a759c5c3081e14d2758c3ad0af2072a757c0b71c651ebe03e86438f5e21d43ac46418c8619042b14e838476190c74145f78bee17b402f827c9d5b21c43c5c83d0f153aae05b80ee9d53189429886f29d4f186c71286609d4b0c1472fce5f0f493a6e1b686311d3539fe31c8e7e81f303042d540f581ea002c07c44c78c7e19f426382809d4719dc1654ea18c4a1bb274fc66b1d390e361c68af68777018c2b1421d877608741f34e9d81620b0a74dc231050e09b274cc0bd059910361fb849708193a5e2d580b9094a03da74ac7b90f45201e41888069d2739743d14e91896e16aa747c42d00493a361fb852108153a2e11f85ed0be60a0400a833494d70f541e98a6a9d1308fc009801b050217bc19a4e878af6158a742c68f0bfd3a0e035827e9c2f013470b484d90ce2132740c1f703ea009273fc06505011d9643b87649cfb1ef43a58e308e8f1d1c0034e7b80ca0b342f682809cf307d41e44e778f5e21d43e183049ceb19fc2d54e7390ce215a738ce570619108e1fe84b9084539be1fb86110a4210323e7c4b5094616aa3c6c8750f9d1d5e0e587570f1939b62d284c29cd71f4c43387bc9cd30ff42114e6780d6158a732ce5f10a9398e032827c9cc31d9472fc8770f89216e13c827b002617b416847558eaa216a72ec8750f5d396e11c804f0c5209923d9c8530d151d2e3a587b2908f17843aa884689b70ffc03384db0c7a10d233ac6730cea16aa72cc3071caf1ebc43a87c29cab06f41c34e538f860c22728c6cf0dd9393e1f483069c9b1ec43ddc8770f75392e004800b04fa17b416647d58cee0b323a7c74f0fa91d8e3dc87629c930ff40278629083d391e1fe804f0c5210823c0c1810ea71d4c3c047b990ea1ee2722c7b10fa321dc3e844c780260b32260c4c70b321302721c485098539062bf84709c7f21643b4c8310ed11d9e3b38e3d90ce201271dc239009e18a41314e3990ae1e9e43387a69c6f1a0406182ce90871d2c42185e09c6b02f4719c67d059938c611a805904dd047644287988237046c009811c98df0eac1cb83ad136d31b61cd83af13b930c66368c6f092e30c2717c0570c5e09ba716c0c30b5538ae36786190dd502fe05f85aa9c5302f433b82d09c4f21b443787f69c4b117422885629c4719fc1664e218ac616ac36887250bfd387e1e68e1d8e561ca42ff4e1b9be2089c70cc1f1004911ce215842d050111b6239855108d9385e1fe85310c4a108a70ac67b0cf216aa709c57f03b938462bf81de9c1f20d4706c87d103d382e0f880c49c1316d40fe85cf1c0f1e44702c87d1069380e23b849a9c0312242724dff8ac61ce42d54dfd8cbe11c26fdc18f03b937e621484e29bef1c9c36a83329beb312c62a829518b537ce33e82d090371e64442878483c3079c1d941d783c215540eb43c7900621dc40d43c5878e16a41e24df1836a07bc1134def87460fba6f6c5cb03ca377a6f5c1f3044137a618983749bcf15742a98de5814211ba6f1c579073a1c4a6efc3d71bbd37862e385670b5e17426efc1a9041137762d884f9093517362b985cc817302d405c85aa9bb705941984dd98462091a6ebc04501e1) (ReplayFast.packedGroup 6 0x1352377c6f30bce1bba766c56d0dbe16e42938ecd1c1a152c7a24ea59d4a3762805c6091bb140260da816aa00f0f4411350059c920d9a801c7511055400621d88249fff186c20f4ffd8b823be27f3c1450126386a72ac2731ca93e8e7d1870e9fc71d1c3bd4fc58dbe378a7d9c04f0c52099a7d1c547088d3e0e41985d49e7f1d4c3e54f2b88ee133a793c25504a639a278fc42908d13bee0b68f129dab00fc02185349da306f4751c0610ac53a7636c816d0a7139ee0db802487330e647c14e4b8afa3f9a717c5bb1f6538262d98ed498db171c79348858b8e3c7a43ec5bb1df51e662e3879890ef171c70448758afe3f8a437c5691f8921b62d78ed090cf170479748658a063e8a431c5c71e55091e30a824690c3171c79f485b847a216a42fc23d1cf5217611e8ea290ab08cc74e440d8c1a1032263c23d098d21461d58c6c908b0a5c717483d847a392a3ffc57d1bf5082e2e5820a84d708cc13545d58b8e175218cc23706310c6e11b831a84df08cc137426d846609b2161c23505850b0611a82c088130fdc204440b87ee102a122c2310489092e118824a89a3172426845278a22149a291c5110a45174e2e385d2840f172c103420d8b96083226bc5c909ad13562e484d4899f172426744d38b92134a124c2310491090e11882428fd31ffc3f44595907a16523cac83d0f291d2643387488efb219c3be475d90ce1d72401c87710051e9643b87a4908321dc42a477790c61dda2a6c86f0a9920c6437886c8d9321f4364482790fa209a407c87d101d1f6643e87d89053221441447e3910a1f8a3f8c7f110c120be3f8885090131fc4404477190621dc23afc8310ebd1fbe42f87ee8eff217c3bf45e190ea17823a3c8750e8d20b643a885c8edb21d43b646c990ca1b222f0c8410bc120ae42285e08b2b20bc2ca482990561652413c82d0b291536414854c8e9b209c2a640078e9a001a3a4c749000d09c611982709ff706a4104c5cb04113fe62b985cf8b8e173a299c57b0b8614ca7fbc1af0441378e37d8de29bbf172c6ef4fd18afe3f42737c0391cdd39fe11d8e7e9d3f08d474f4e99847a3a62731c23b1cc53abe11e8eae9c5308f47144473847611ca711c23d1c4537de11f8df69be708f46f942678472099a132c23904c910761fe841c88430ff421046d78a361b5a0b5c51d02d5098611c826084c708e4131425f8472097a13fc23b04fd0a0611d8280859308f4164427d847609f213dc23b04f509e611d82788a77145c29d45358a2e14d229cc5170a71107e1fe841e886b0ffc21a42d1847a0b42165c23d05950b3e11e82ce859b08f41664333847e0cca19ac23f06690cc611f8330865f08fc1974ddb847e376a7bac3df1ee93c6637e8f189c6f08f471b4ff5835a07627e2c4f71f893fce214850508e117362b985c703963c942e64ff18902130a3abc757107d3bc61f28ef09fdf18d43304fed8852158a7f5c349069634ba7f3c1db03be061c7a54fbb87be06ec1c14e738d0a130241dc6e5107520163458e7310093d362e08f049dc31b947f3483b8a22170441d4ed79046220241dc73102fa3b5a3c4c5c71dc220ec41b883d10de21c43c48fba9dfb171c77e47158af21b7c7ac8f4d0e293fa6084810d00493d662bc85c11eb13eee2bc83af00f2193c7dd4fe78b823eca7f2c1af1bd517462e385d09fc7143c04e81d90abe11c27f0c39b0df61c4a7efc7211d913f760c78f5e9fb7172c0cf82089fb316ec0bb8f049f6f13bc7db4f898b8e3e227ebc16d1e213f560b681da901b21bc4064fd39e4a07123cbc7ff0f2d3eee7dd81ca9fa306bc114809d03b11f4e43387d29f9f3afc38b4fcd8a3a158a7e5c1ef1c313f261cd8fc78df61c5a7e2c64f00ee10142274fc388ee13ac2b885c70c9e1014213844709a2202e408880a9f8304ec15281389f7f03a401245258a2214927dec0cf04013d562e58f549f77152c38b4fb98f221fd27dbc42708993db62df8f6c9d9716ec7654fb584720d7a7d9c17d1d953e961af8fa506c13ec61a181fe8ea3001c41887509f1b0f847c64faf8b6a0794794c5cb1e5138ce11e8e329f5b067c0e44ec38b963b0a7d5c09d0a1e056a761c6f50a963b0c1c14fa9818e055a039c07303953e9e288816d0a4d3e9602582629f4710a478e4fa188d63e7e2af81d8904720f441147798ffe1de21cfc3a9073e26fa408c88510211f5601e80ee839b08f43ea41c5839a15040e24f9d8b2616140ff4f9b9e461fda3bac4f30b6a171c23b8f970eea1ddc4428863102220e4268853d0b9d3e66288856b02fa1b8c2dd85268a67145c2994f97819e13b409d4eb38a2e3aca7cac64f0aea01dc21384f108993e4e3fe83f49f23171c79f8ee71bdd3e3e20884c09f1b0c7475b4e358e0638d478b4f438ada3d0a6facd49055637d27c5cd7718ba0a6c6974f899e7e3e1e41d883d0ff60fd27c2c5031bf13e0e0d18377052e072a790c17703fd21ee2e58f208a6f145c29b43818e260e0443d4eb987aa067c1f78eb91db13e066f78f631eff3b6c3fa4f7d8b8205d47978f7b8f0e072271ac72707c207cc71a8f749ef30e9c0ba86e11ecf15e47b34f779e9a1c4a7acc51102ee3d620c8c191031200927bac1bb1ee707cc1134f718dc23b227b7c1e71e5d3db606781fc9ed712042d54f698b4e1312760c5711bc21b8c7604f678392)) (q (ReplayFast.packedGroup 6 0xd4477787daa30302e44f680ee804300840118f0ea2ff188c130517d808a066283fc00f00223c3a101c63f20fd07ee0fd8587040545ee0268024a2f315c42e844d389a6160c2e7517782da38628bac5b10b9d45ce08a8113004945c6024916f816603c28b6c0b701e145ae025804f0a693d9e7e785ce8b1b0a04380863f0e891536207911e87f300ac7ed820d0b1a07940f581e900aa15340c183f91fc53ace2bd85331d661b640b68f66a2d308cc11b8376a2cf16cc2e751658af207227b3c6fb1ecd458678491611e21458e37686250a69458602681929bfb143c6fe515f8a1e39228aec00901e1456e3208280a2b3033c27b8138a2af157c0dc84df221b12240124fe989c613842af85a7044d38662bd8eb293db011402485348d0f45147f485cda28a089411181b91c31145604980870049126e023910c893302cc08c443b89f627b2065c5730ba101c627a85b30ae6171c2e681c9005610ec0388443104a162428a849b09321a1c41587530195455604f815aa2a719448a8c82f0f5943462138447101a43428a7c5a5097945360f98222a29715542af846ea293142c2364ebf9bc63afc77e410f8862043c26f50d1906e43428a3c5f30de1447e04f911ea28b07bc0da8220a2871b9443650218b5e40828a0d0b3081144fe287815ca01307bc804513d8ca201f489dc75f109d40ae287902aa273068c8794f7b82ea16d47bd513783de16aa7bdcf7b1edd44d60d18c6ca26700f4078513189d644be23b84d2a08b15ac82246d58daa0cc280bc1b9202d3dde36f8f768e2b1bec38a4f779eee148a896c6e11fbd44ae2d98380a25316544404cad825232b2893c7250e8944963578118a2471a24399512185e238a417d511f8cbe4476287846c87031b841c0511b8dc21b7c5ab5115a22a447488d8d64a23b0b541708c8aa2370b6c64751159a4e4454691511985aa0b8c6b9511785ba362288ac2d71909444e02591118c4e099a231c57108c527b603a85cc88c715ac2bc89ec88ab118c22a8562a21f18dc31a8562a21b188c1778266a217068c0e44525880a14924c1c6e3130544263898ebf0b9d441e2bc88311e461c5c2a581c8a20b0f2471183c4a207002c166510185da073287fc2c70bfd41662b586df0b7241627b3c1a31ecd0e061c08f62a1fb1eec3e240cb8306032c3a850fb83ce170410050f98852140c23848778ae221da851c5b50ae2428a847c5b5211d22161eb81a9110a0fba87bc5b510c2381c84750f5814206cc70850f382ea31b2878c7550d1543660ba90d89c1f1abc7a2419b9c1e3e620cbc19b001a065a877c4f9019e21da876c6df0e2543ae31c8280a1d31b7c39850e78a1a055a872c175074e31b2871c04701dd438605e802490bf02f442f50df9e9a43767038efca1b71b3c37850d9871e0722039c3af00e5435e36c88311bc5435628084e0a1a710042d54fc59f8a3afc6f050d18b5e173a81cc6df2071433e2b08226a19b18cc30c85fea1971a0406182cca193188c863c04704cd197632b865d0bfd431630f90c38ce217fa860c82b100e102285fc31d217b1c9c1e450bb8ece1022830c0ff20c2134a85cc0ff040d42de41b8f2310661f740d181c9039605b4037836105760c441348376a16b38f420450b390121eb2858c621083d42be0f28208a15b10d42b150ab81fe40ba854c7211051419e8338206a14f17bc37647e987661fa444150a5a11e428e70385d0a1433c1c2e846cd8d9a1bb284fc0b301dd42761c88712a1371c9c3a2509982da077284bc55d08e1425621484dc9c973bb47255093811606c40ec5091906a40563c88edb20293e8e2e18f130a6a1b642018fa2893b163c24e508f83ca07fa846c4771051422e3a38852a11315840ed50878b4e130a842c6250841420e2138f2aa03716bc2b384f5080a406a810d0210a4d42062108621098541fe03282808f67193c7e445e18bc21eca83ec667105141ee77985cea0f3026c0eb50778136077a83ac55d0aae41c2839c32b0dad41c63a282130b5541be2a8855f03b941b60ce8206a0d718a47344e2b86ba38ac1b34839902e20e2834c1af03bd419e2a484d0a0cb13ac795506387b207b47fd50618b22081a82fc82d0d3d41760d1839d1e85416e1f28220a0b33ddc29350578092107a82ac0b301e540d62819034a06f06ec38183e50705113e2bb86d90a76100c22790370891414e2d284c4a0a309d43828644a09f010c052504d8e060f943a24eff80c63bfa7d3c6d91f4d412e1d381c92093152c3895047808a03ba40fc81f038941167cc86e31eed410e37f83210dad41060f9831d1eea0f241e2872b1d3140fe21c870e87870f0c2d5474d8a2211c4236842508061d3470685229d5b40c47568fc6a07b00fc052500f8bde1baa0dbc1b7201d40ee05e8e32a07340c47568de2a06f152438681ca9faf1b647eb4fc7873a3f1a81ac42909bd40ce2029026a063068c1ce81caa05f109c268502d890616aa815c09f0cbe05740ad846d009239ee05980f6837b06f473d50298d0a1b12813c5af0dbe3784812ce0f0a45408e2da85d103ca20cc08e8206a043383441a85d0a03f16a43a24de98fba37a280ec0fb09a5406e2928e0d203320d42e75013a0261d1280bc1b5004940567ce8730a0271a7426a501190fe1cc2807c31f02d54036312841e9e8b120426e46f3884e) (ReplayFast.packedGroup 6 0xd7a963c0b3022d4b160b2833284f309e413d80690c814b0e06182d0a58310b474352bf810e09cc15a52bd847208f41784fff88b23ffa95dc56b1eb54ae63118264a56f19dc168529d8aaa154c1c2926b25394ad62f285f30dd94ace2f285f30dd54a3e15b928f05794ac60cf90b8a55f1b3c94852ad8c3e188429d50a98b9642a294ac6e125294aae2759174a553188c13340f3816e03ca953c2c507954a9634282f6a547189c13252a18a0e138294fc4291d0d4a761398024a5370e9438952999c0a3be294bc72122454a562b885d1106e20c4791904aa13b1bec84e529380be029a812c4f5080a40942e752918c4e1bb2947c05f0501451e2f29146a51b08e41ae528b8dc6149a944c57903961c5c03792878c8e0aea942c3ef10f61fd42c98edb1ec14a0e004800b022d486618083f49eab07b41ea8f54893b161424e481b87aa067c90c881b1d614a062bc83ad0e2d49fe32a865b1e3549f693e86e10dbe2d3293ecb510dc62e7a93dc24d056949e61ff85190ac549de07080e700493fd62be81871fe93c9e79382bca4eb13a427a8a4aa4e70c8c0b552718bca17b4330416b835a05aa844c553211149be0d8806ca4db1af424d82bca4d708fc11d8384a4d3360c6c6852119a53e7e2a88f9e9783016c01e80a691872f042b148bf917e230c01248b5916e22d40124083831e41e2040c0810002020a388c7110a7e1c62854c1ed215141de0d99076a39b02840eb51c78e061bf419851558a1e4552292c5b70a49454e14e9152a37b0b9c8e350d9852246f27dec5bf1f7940ce0d190d880e715e40394ead8ade40ca704c5791d591b963728e08a36f0b5c8db51998c12466288bc349239942fe16a9116a04f159c813503187c242fa7e3c5791f8d1b262bc90308a27144c364487d8c4a21f2625c0b71895416e05e82c8848f06ec82d42318462091a206c0350819444e1ad9112a4cf0c9478c526586220edc15f82f69d7b0e5c75e52638ad620ea886c4e309c210c48864e878a2e3a1a930c4ef084e133a92fc11d0b961c8476c81ed0a8a20a2772c7031dc949762af85550cbe1aec238525b80c2114c21a483b9dc2164c41d525983e6087a92bc477236949561e988f2a4a736cc1f48d9aa4a3367c64984971b31493e6cf8dd3068e34ea925c3fd0bf217a42be85351e12063c3764c458a1e492a621cc4318890ef61de85aaa49b466c1794de58afe0ff41ff865f1bc9491e28c83ff127f1c0c923493d927e13ac27a893c927f24fc277893aa4970ff41ff809d0afe11aa64bc507249132266468c9705b23222924c40107fe3c72923c1b30ac549160dd8386a487093415e524185c635da244c3ad22c9042e085848909bd3c7e2818f1e90fb14c421047378ada21f2397c72f0b0a1cda91fc5d31de6082a211c0490c42108a91ec4ab1c9148ee55986df156d48e6004800b023d244648889130bfd48de1aa83c8a46b08fc11e83cca20302dc88052338d0617fa8ddc059237521161198844a463017c051522f801e03da916c047232148ae2f28262a45302dc16452278c3a48960238262a447052c11651d39d2a474a910c63904f5487e363831aa43b1d743de521b8c32198290cc1ed1fb5485e30e82b3242b01041315213813608aa3d5c07d0ebe1eaa8e1c2d72385484623280a6a41f0dec1b145db8bb60c62906c63f04f5482e0c281b6a413297458b80ff12e5481e332868aa40b017c13e520380be09e2894d0fd06151cd602f866f8c7209f2336c66d0cde44a439a52019d2647a28ffc56f171147f602b91e0a3f7017c8fcc63f04f90db61b6826ca3ef1e943e28308a3eb02c416151f3888a19428f8c66b0585454e304862d22a609128f7c62d0ca147b6059811ea3d7048407851e980b247828f3c05f004947964138834a3c7016413751e18c6209ba8efc0590c5e09ba8eec0bd1be507f60f285b503f9476e2b885d4a3b31d743e351d7905e1eda8e0c0b1060b470418251d58c7e398a8e9c0330485474605e91cf80ca047a8e6c3451a7d035e01a84090ece035a8e5c02d1bb1471e30791c7239338e434551c3815a470a8e3c0331bb1471622d8e48a38719ac18491c1a1fa0b0a8dec059237946fe1848e6101b146f631791bb8612395c13751b98bae1774345480990121d828dbc0ad058546d621384ef09a146ce3678330a2df00f409f916ea3631ab421784dca35f170c24085010d26106425e51ad88c2186c0218420a35715bc27785ce82c7058c05d8024a2cf15bc8b351a98ade17528d3c5070d894696032858ca34720e426751a18afa02440c681d8a33f16d477485d0a33b323c69382e71b11466e16582d1016e0bea7b7c0430c36118420f4c4b85d2011c07b4c498296054425f4c45988a34cc6908293189131166228287053e3142622cc5f0512354a621cc45053a0a441548c42988b3114151828b189531167b78c44a31734e464f82e11b0d0b761b3816506690b6e16d918b19160b74642518b85be462a16dcca11a760b6c6b95199851609128cbc28b0522349a8cacdb71ad60b7c64c5193802e0064787507f8c4641fc13151918c46098a8c7c779107d463669b8c9d05c236128c5c2e71a454626023825ea0f70494099907b040d461e7038200a0331e4480c51858cfa0b2a8c1c0971ef7022c0124f6f852e3462777d0dd1edd1f6e2b98f7a86a3))) (q (q (ReplayFast.packedGroup 6 0x28cc23c870b0e424bd47648af088f31c2c96b872108f228cc57585c315e22714764857d14121b647888d0f82da43da385c70b1e292f8e1cb8eba91d30f54572479f83ca08240ff819d1fa91c2e3858a3321e91c2e47483e10e06426c35b8d110f3e1bbc689870b0e1a446c574c3ef1dce3eaa3cfc3e111d21c0c84d930f1a1e2f8c23c8a3315d61adc35986af040a2bc457685711f5613bc279883715d225b4791857b0f3e288c1d689c4a1eb2b8c75e8a0891d328cc23c83d107ae43d457186d90e4e1c0c987909b20e62bc447488eb25ea2bac34e86af0d663bd42b88fab0a66170c576841910662ba425e8427102213bc23a84cea1eb0f5c5198ae307a228cc23c8703261e426c5788aeb0d3a1abc2b88fab15da20cc41b88111e464b0457491ed07560eb454290f513894b06930858f1d9147b62b883d10e06426c35b86b30f3e1f863778d0c8f3f23a42bd840f1c32170c25e84c108d205b402284851f5a3a3c0c389c486eb1bec0d483750fc23c1c3cf91eca52f02cc0ae5285a5de21a4438811d1e0e47b66ef85870ba1468e34e86af24c22c2a884c6ef0b4a166c3668419221144fe2d2859b0a66103c36691098c3e12f2824c5c103fd160e2c785831ec13eae2d985d09f3f15d41eb83d121364ba434e86af0b663b2457e85d10b1e109c27791a29f27180c32882fd0d153df62b891089cd70f5c5814cff9f2621ca510c6e107460fbc3fb88310c7a4a142c3887a8c7b150482444f799fe21ea23dc7030366426c2b1863d086a3b440358f9f071205b4188835088f328cc5798a330b7a3df451085710ba220cc41a811d0fc63b6c27b81ed07aa1c8492f8ed920c63be494b83b3076a11e423d81a50db60c6450ece6b058513de5198f7d09ee28727bec5bd0b9607945ee8f7d0e423eac2b885d1106620d43c88edb1d8208027d5ca3315e13df627b8f1594662b92760c5bd105320a424787329d430f545884b578a6a3a847884867853a341a27bc4f7141213dc5ab85bd03ca3af457885710ba220cc41a811d10221e4410080c7019e25b457183e10e064c3c84d869d0d5e056407d82070a92419457648139eca080227bcb570dc20e8c2de84f70ae217447648867106620d441b859307a2047440887911db620c439787130dea152c2a3909b040e1a7435786bb01f6204c8328a149027080406380cf092a05644094a238e7e3eac89f8eff23d913de5ab886725d22d5c27b8a229bf327f4181895690cf1b841d18df919fe0fba27bc3e10e06426c34e86e10746145c98786af0d5628640f292fd10ce0fd478a89d50afa06cc7608563164210d426d84f700c2056c4bd4f1583ca067c2bc8f7c9d83243c48581b321ea4b0454a827d06060bf41c4897b15a20ca499748678b7a145c3f987f510221e4476d886704021cbc4ea84950afa06cc78a8f2a99ff1fdc5acc54125f12d5e5798b350b6215c42e888350f22288c4428a1b03ca3e4487b820107a205d406380cf1606145c381909b261e275c4be857d036644fc0ac84db0ac5288e5ab8a230dde4cc45774b5794462d64519c3a319ed288e3778a230dbe3432511ca2315e615ac37192f31e0628ca511cb57144633fc9948aef260e2bfa67fcb3314472d5c2d885710ba220dc41886ef14461b7c8138d1719fe4bbc5714cff8b6215c42e8883f0ffa20dc41888351db60e8c98f931c94474cac5118b570dde0e8c3718ec10df64c945154b57a65a2d5c377933307461b8467f5333974a4cb62b5932d266620ec57853338dde4cb451086df074633fa995caf31e0715ac371932a89133c0c24453318dc23432983c3a3260d4cbe93b913ea65b4c9c579856b149e4cae0f28e2ea6531bbc97a930f0e060f8468a909b09d61abc59549d9872e0e8c1d689d89a2f4c3c68b53278dc62bca992d30f0e060f8468a909b09d61abc5974def87aa37ba68bc6df204e34542488d170e060f84991c6b321354c8635d909aa63f15c4370871307de1aec37a83d121354c7668a84910e5d22162b8839711094c6e357930ca6330f541eb8b36a62f2d1c1d28aac8b6f10142db531596c20e6c55645b78ad616dc29152fd8d5e2cb288dd2fd22362d6a554c3ab072e2aa2989c2e901e54c461818a94a61f1aec986c70307c2426a985c1b303b94c2607d815287db0bf41f6530787ae06a46fc5305889601bc0eb530383664c060508e12a5ff16f489152fd866e446c3718ba4a5f715d42db84050a461c3422352f387aa07b41d18def10f64be43fb4f7f9c924bcc20f4f1f87aa3be47bf83ee9c0713b470148159c3a16aa3d0c6471e3d13de1d185750b7a03fc27b88150f424be64189048a5ef0afc1da50ab8806111a27bc4f708ee42aa97ac6e10dbe2bba747c3ff1d1d4bce31082f290330e9c1ce8b3890273cac4bb47a19026206476d87a11ec2164c10352f18cbe1b12977c6fb072e1c4a95fc24d257d4a5e2de9296a5db211402b87aea5d71c043a252e987ae2c02973c7510f6937e62de92848a0b14146fc52e5886201b2971c5eb25c317ec37652df93d60f544f252dd96364b6e1ea8b0ea5b3179434a82d105e9429e2f190a6a5af0eb475c52d59a5e363c19f8cd68fd31fa477c52d38c7e0aea73fc2b51cfe0af2968c4e50d76137a967c0b3259b016c08b513f813a44fa835c04f20d54b2e0258264a59309341b342dd85ba) (ReplayFast.packedGroup 6 0x419451c487581063f740c78a01144a3f243d9864710ea28d2676c04503291fbe2e087ee97d3170c2d54bd58f022c6a1edc78107b62c6a3f7c689134e3d9439947c98f0228f21edc709234607942da8efd106a1e441ed8f0d033e20cc08e820701f627421edc78107b62c52384c78116390f6e5f483b12346377c0f285711f5620cc08e819f040e03ec7d788371e4620d43c885b30f02172c8e683af073a2a941ed915516c10f6e2b88fab106613d409083db17aa33ac28386c316ca33b4213870910490f6e18683db0fde1f226efcbe92346067c0f285711f5620cc08e820701f620d43c885b3261e377a5f4c781162a1e048d181e50ae23eac41a85cb20b22c144e6c7211fbe28744e6870d0d862fa282cc5711f5620d43c881e5106e3c8c419811d0b664162921c6c324854b7e2878470a5bb4c3c67d52bb8f02272a942c50f1e1a0552939c40324571b6429c4a1d906a1e440f285cb0e42287487d51cd83ca41667869058a1031c0c1f09080a3471e0450750dd94763ab451a50819dea426a82cc1e5033e072c103806f26113e8686e90fa9efb42044384f778afe16cc2b890591eee3df40b6840309ce3e828a4c09b02b943d61d290f4a1db13d45c450819e0e4b026b1c68519120b7c1728d62a0f71b7c7ef50498a16103c25f4f27813e197c793911e8777019c1dd50438dce410a794c5b31e513f1602d80249f3f15ac87647b38aea1eca7a9c56b1d613c7e286815c9d9715ac760c6df1fc13ac636f92ee9c8b0fc47dc82009bbf4bcc1004be583ea49ca5f1d081097d069e0d389d697070af415a81b121d5279604b818b03ad269e2df80d304011e060d3878116691e7e0d38b348f031e7c3c08861106604746f681a7160521ee02380b705d248ac166479f90f615c40d3878103ca16d44308833106a20fc08e87910ffa1e7c1ea88a51e0a082c1f88201075605b40928a9720f225f23cfc4791f1a1e7a43dc781034e21ec4eb48a587aa467a43dc70310c220dc7918833023a07940d3819f1f5e3b641038eb107a203ec037879f261e426c357815b165e03fc4be479f834e2c423c0c1a7143513de2dc83fb8dbe3be21fcc50d09810c6e27b83ee834f0c6c0d383f906eb3af458041a7834e11e47ee831b066e3e341fc85c106ea05b48248793114a208495d8b8286eb3e3419b8cf707560dd436f92dd152a41e458788a51ffa21e4441811d0ffa0fec4bd43f9863628621bacfdd16610c6e0d383f908f20cdc18d85711f5620fc3fe88350f2220cc08e85b310f60dd487b816d19ee0eac844878115fe1b7c54391cd20f22be44b78f9f07f51e0684481e5040215f43cf81db07a20fa40ce909b150e081c04186bb12de049c675448d82c21e0218dc48d0ae23eac41f87fd106e20c441987dd023a1bec1cb831a86eb0dd41cb8a0a86eb11e419b848d0ae23eac41f87fd106e20c441987dd023a282c37d831b87ae06a41ba92851bbe0de438b83f3041a1b6c0f480590c5e0a4418d8e4504dd21ee23c8337134e12365f1848c87f3069c23c8f8d034e21ec23c90f702da3b1c2bf90890b6615c47d588350f220cdc1b4848d1fba20fc3fe8edb1066204408e8cf707562c3436f87310b1e1c6c544907907f20fec4b8487b88f20cdc1b4848d14190fe61e8874523462c1a0d3c1a707f2079475e89e513be0eb40cf92e910f527961fc81a713ca3af44e349e58b8207942b88fab106a1e44100883f0ffa20dc7918833023a3af41d6819f07ea3ac483d806f229225ba1fcca19133e069c23c83370ae23eac41b8833023a1f745058571033e3c8c1d681cb1f5a172c37d83d71f8a0fe24d3c88515e9069e4d381a6939b17043c88edb04021ccc247849517ca209a4d3c3ad19ed268637484190a75199e37386d6834f27341b48479066e069c4d389a1091b15c47d5883f0ffa20d476d88330fc604742d981ed0ccd069e23c8337034e1b7c2468fdf139112362b586df03ca3b2c0bd85c113ca4b7c39088a51ffa3c7c10088791102220c1d5811d0fc6497c41187fd07f60ed4057852307e2123416b91be834f17040f2847913aa15c47d590f7106620d441f811d0fc61e4476d87fd040200c40d3848b13920f54390919f24be0ed41fd83f10e660eac05782df237d27462868158834f15c47d58833023a20d419b89c907aa1c840d349cda61e1c9c1f087030e8a1a7435786b3139a267c2dc856b03ca27547d59027106a100c3c88201018e130476049cd933e07942e089d50ae23eac87b8833106a05b440887910402031c76089d313a2170c70c84c3139a11d49304ec1939e27442758d0487f345a41fc4a1d906620d476d8ec0914b1e5c44187910fea1e3c3f1811d0b823af40f2866787aa1c8477c925f1db20ed410583f107661ccc36d8667034a02c418c82d914391e063c087d68e8f0c041f843fb83ca17041008f530415069e76d87910b9607942e08201209208241058733015600c42a281a5034e209c0c083fb091e1dec45287469ce7080439780c71ce54c767cd83f4a60f033410052f9813e057220bc065022d014620b8ed513da45ac02852f3818e0562841c4e921054b062b88faaa093079482451ed8b724aea8a4c1e504023c2e7858206a1eb193c3884fd5881e02748a44f1586060fd275dc74b23c1344e24f85aa9a2316e477c470b81d6057223cca3315e6)) (q (ReplayFast.packedGroup 6 0x14048d888148837106c29a482b9006212a3a9c753105513fe24084ff212920568d788149e6b17fc70e8f369e3b11dc07f9066840f081c8308587102220cc7fc44d38f3a047440b883309a53c2e24085011e393b462838f1c9d8710bc7994e738ca611b2734c5b52149395e2ad81b11e69066e0cd8de08a4f05dc2934e0f82ee423a05cc0b901ed377e0bb901a83b3027c0ec4d178c4239a268ac5e706652fb61ce8aa497cb15f48498535083600925ecc16517ab012c0cc4b978c1e09124efc397075a277a5c8c3ad138d21f6026887c9713417c4294b398612395c1354a398fe21eda51ac16d1e0928b629a900d1e21287685087fa93cf1bd43a249e387563e224e6c18517c908360d483d7041922e611f823b07111d363fa87911f391c661eb8af48e1737b477988608e131e641f745b9851e47f22c5c3e919d10f6e11f823d07890766285870a821f043c384415582da075a087c78103b2043c8d18b1b0a1a079436f85b91bc2409c41a84030f223b6c739410f8f0207644f3810f147607945ce85b30ae23eac41a87911e1a20dc4188833023a14341ed8b890b162d9c0d487b3040e2acc07d809b02a9162e4f3810f0f022e7451d85711f5620d43c883db171220dc418858b24fa2d3487a908f143a2aca2c5c9e7021e1e040ec8b9d147615c47d581e507b63e345c48b9d0ae23eac41a8edb0f2228ec5bb8f4d02da41e4559864f0a1a28ec5ce85b31e1a2ddc3908f4d0e6605b434281d7098246b468343db906a1e442bf8ed120b1043e0ec87810b96143408787192346170458985750e9a0f6c5a78b690dc206a437d909d10d221ac76d87310b16209421284271c1e2e621edc74d021e0f6c8d1474d8f02076428687191626170c2be8083031e3c4429a840316361b642ba87811f5620dc3a6864f15151d3640688310aea1c3c2a393048e3338640c6818f0e99043e3c08b1b03b214347ee81b323421d3438c8575021e3eac41a87911ec91f2634b82fa8e9b14cc7ea874d0c324b8238cc10f0afa41dc7ee878117164c5c38c410f836646842be90771fba076428685c32496145c3c087c91172287c50085b30dc21d3451a90f510d621c476d8f071df246ac5168a39090246bc8d88e1d0b56043c740474d8afa170c28b8e19081e027489f818708d63a3c05c848520910e9621384e9089107665ea8571074a1e042e589e703b21d3451b8b63172206a437d85110dbe409c7d58833106e278c4128831207e2e123a6c5710e9a3eac4e689e3906a38343c88833023a07942d98571013a15fc942905901f605b41038f5b03522d9a4e6c5711f5620dc41888351c1a16cc58c86df204a3d6c5b0816d1fc241e4556474d8b6615c42e58a3b21ba289436f850f013a15fc0d486fb0e9a3ddc32f839b140107664f385b30ae20e943c081b303b228dc5c881e50dbe20ec7d58fdf169220cc41a883716ea04747068831063a3d3c7ad8ec3170a05b438790790c9e2aba0ecc1b30b6615c43c089cd0dde49f47d58bed1fbe20d4706870313c6143c04e857f1a2a07647f684eb02da3d6c5cb49e393c64c3c68b90ed1a2928760b69078939b1e040d98f4f21ba27347ef8f8d13c72ddc7568b72939b15c47d587810dbe2e2427a89e3139a3e345bb49e3a5ba2f6450e8b7690eb1bec1cd8fce88f7188430f8f08874b21d43c089e308f60e941ed8b6907222d3a1edc1e507b61e042b88fab106620d441b811d0f2220c46ef8b390afa026c83c81df02da067478581fc874b11ec4f183db0f0241944f58b4f0afa0e9483b8ab4a0cb21d41ed85711f5620d43c892bb1ecb3d7c768c16d211d11ee4f188750f0211ec58d83db0f0215c47d58833106a20dc08e87911062377c59c809b15ce17040f286e1040218f47854b398b82079459c809d1e9e3d949424b3996721b8484e8aa521ea2d8259ccb4715361ecc59c4ddf93ba276c511c6e1213911ee4f188750b82079428b83db0f0208146ef89eb169e15f40d986e120ee4684768870307c2426c3578a2308f53b4655a8b4f0dc217045bc8d0d1ec64a8c43f8cdd10621c4414e8ce89bbf278c43a89e70e3315f483b81b30a2e1e0410287030ac6109438c930f07c2426c35786ab1446136c21a8ed102b51c662be85711f5620dc4068831106a3b6c3c885c1211e05b482c81d91bbe01bc38c864f15363d8c55547198e3249cc2254ddf96e63d8c5a349e387b61e048328ddf13c627ac5b4808307362ad24f1c3db10ea41946ef81e50f0215c47d58833023a20444f189e70afa020c0c781db211241640ce931504120f4484d869d0d5e41b41cd8a8aa0db2d8c8418b6493cf0f6c95d49e38ae23eac419811d07b61e044f1808313ce418c1cd8aaa93cf2d8c4e68b5c93c7279c4f189cd8ae23eac41a81e50b962732832c78116360f6c43a8ddf03ca1e042b88fab106620d441b811d0f2220c483281a90df6081c38b80fb20da2c4c32789cb01062a2a836c5c1250a02744e550658ae23eac41b880d10620f6c3c089dd16c615f4041818f154a41645b084f50c9e1c6438b86d90a8e42ac29c5059906a1e44419811d0b82079404e928503b23d9607d906c9bbf1e047ee89ca90eb0f6c3c087c9134628dc2b88fab106620d441b88111db620c42be85b30ae221d450f86e11ec642745168a2520ee280494d85470dea0f8484d869d0d5e) (q (ReplayFast.packedGroup 6 0x339417282df19c1339667282d719dd0fce18183f29d9b05dc7665383874243ca9c0c76901b107060e0863ca167185420590b304614dfe12385a920994df6117822d035e3dca9bdd0170ac54de62f9832ea5ff0c0c5425295872e3cf2891c5c12245463e2da80cd0602463a92cc22b021d1d263a4876f0201404636f90209c07269c2c992fe904317040ba929487870f041e145278b76149a2dfc8210b264042227c01301e1071e278902e838b16fc0678e028383113c0b681c5038e1c340e04f1d835e08a492c44ed89da3c729bbc09703b9463e8c785d28b2b1c8428886df0b2a22046885375813607728b8c4ad22e14b2e31392ca86ff08fc11d837e9eab181c7aa534183e61c9c1f183caa5d718c4335934090ab39743dc8e310bba21527e9c27b241a4baa292c5c3081e12f21d4c3a902ee01e42924ee99fa617426f4cee91df92d6605a80f093074dd44c14a73847e08f41e747e78e421b841d183130df61f9c2c38f61070221e42a08de88fcf1bec1d987df16b21f9a4c1c98314e54dd637086e315014c9e38c8a5907a6296a06ec76701b929be22180d693071b7c5374457930625e2030c45700c210d288cd2f5264e2cca1eccb0514ba0f6457b50bf836606bc1f34e57835a395a4c1c6df1305348e6919119217e3592691cd271a760b646914ed78dbe3ff476b91ec9fd73fac66b434186820cf41a38d2c868334bc1a08d8e9fd73fac6d15373811a0264953c0251d024a9a9b8c6a921294dbe0d981dd070e021404e90aca6db08a47f2513f812e062c129913ea6d70b1401250df82ea437a9b4c19903b94d9e32784ef1ecd078639081e0a6cb0e2c1f74a1d943a0fc2816d02d0bfd4d8e035827ca67b16cc2b98a1d2679206e37d881a8fd31c843f44e118362023470841c983460e740e450cfa19e1d129b0c6930bfd4d7e07280ed0049172627591750b9220ca9aec3db0e4e1c0c1e58e551d0143061fb90c09a0334042c5c58b19ed39f673e8854a6b718e473152338a32146c2cf85a124654d666668d0d069233da9abc61b084147d633491f4a6ab124421f8408a6a7116420e5351899a13f23c6c78d269138e634b84c0849738e41255201a40209224bbc12d099a25da9a7cb8b09e22e626cac2eb242d34fe66e8ce9050a337a19fc33f199e34fc1a18d2c867f0cfc66a834119b50cfe1a5833f1b294d360938c7ca69705840c053498d8e0c62309c613069600dc124410381623a7c08187710f7d4d1e3048248a68b0a1c12453438f6e1f049a0c26f000a0b0a99fc1bb20e616a4113533d872a3cf2885c39522154cee2bf8e8f004a023423552dd8222141c96e533980b6126240fc1ef043d149640f8524a66f06c4114810d043d4cd60b0817ea667189482b53318c321bb2997c48709c94cb600a801b023129162d785b10b6a291288ec6bd22394cae11c823b05692e8e2df85c117453d9e2b88f66a653396c132861d08dd4c962b89022a47f079491f531fa11a463e8c7813aa62f2a5417e8ad0a627181c221808110121022984d2b905ee097a982ce071e994bce02092e18c3a099296ec1af1dda087c0ad81ef1e9540662de80cf203243ea965c35b259547ce301862f23e54b0e30388450812200c3d841798c2a1e94401817904914aee05e82d0990b002c08c42e785ce321294dc1f30e4e3c5c81d83ca8b1b48dc15b444d8b1a46940dc8226838315dc2a481c1089914de2be853680a315ec028436d851a0db2167c67f059d4a666ca8d3f0672368a5f3cbe70b5546766cf836b1b25458e2be85c322c63c4a702cde11c0a3ff2895c4dd09c210c408b4d3380be0ab40544d259a4a34cc1488d1a85cf0b9c8ce82e119410b9e17382e3191d321669d8c85233942b632090aca1cb19fc165508d8b6213e42e945c98b9216c484650738e061d127edc55f043d3e0e30b866082f305e42054f5588861022717c1e71c5d3bce33b8e98903715c48954817833e43923cec3d503da15c440d8fdb1eaa047409a8f828a7b418c77992c089a71e7426988170a7a135282cc1f520b13dde2b38f769d171bfc83945258ad214925e0c13f17811a0634092c29d130dec1dc8e891d160b427d1c5751f4519b6334866ca303145c8c0504b8af2412a759c39d1d65455e0da9156a07315ac81c528d89061a0a945c5b325323eaa942c35721b549ce05e8416a39b13ec8d451b18d861af42604f8f8d2e14242614c8585ca321265cc40107fa1312267c69d099d31e663c812f19711e162858f8e87e70e4c1f940cb8f0a3c8c08e88370196161c7ed4fcf8ae63eaa4eec5711f9d206640c89db07222772773cee70ba946be2af8386a297028432f914aa1bb196486e51a3808e4c4a8a5c57f229607728aac24d06b944fe71582bca1db16cc7b150dd8ca617fa86ac0fb2369434e24280c4a1571a5c261848325860bda852c789160d428628c90d29eab067c1d68f54a1271abc79b508987aa2c32836c1d10575419e4c8906589e62e1a830cdd31aea0b646c6505f89f613bc4ca5059865205aa824cab70c9e01dc7ca844d1736109478545138a26400a806c23f25193fe60468e129fdb12042704fdd89de2c5a7eac0fb02ad3f3e2d7928a9f3b1c842d98fab1f1338143994f778b5e148a38cc3d50e313d061d18f409ecb0c041818a829eb701bc0ee4f378902435240ac5170902) (ReplayFast.packedGroup 6 0x16b42b883fd0ba220cc41b881110623c8c26a85fd002222ac45d88c7116e22b451192ef112e4ee445940118e4e4ef42d685710ba220cc40885fd09aa20dc41880110046007c00c88bb118e22dc7a988be8bfb1c9c9de81bb0e0649e445585fd0b89135639393bd0b5a15c42e88833102222640dd8f75209a1c0c2fe80fb0d3a49e42e2857b09a9226645388b511322274483924b1205226639393bd0b5a15c42e888331022122c2e288ab116a22641f181f3003e00644548727277a122c2e285ad0ae2174441b883107fa4bbc36c853902da381c44e936d111122661f181f3003e006444c88a0916b229c39393bd0b5a15c42e888371e4620c4419881107fa241c45588f3115b378c74e81c891571c9c9de85c307c607cc2a985550af63c5c113869d01f61352453c727277a16b42b885d1106e3c8c41a8e0d0a3e17142fe88a720ba3d6449545fd87fa17f400f80191eea38d471c8118914f0f8c0f9801f0032229c454c8991145229e39393bd0b5a15c42e888371062229c4548eb11141229e1f181f3003e006444cc1af26da4f1a44ac6df0e5d1356482893d225e1354213893a841707941054887872a4c74885453f89d616c429f85470b9e20e4795479d813a384a3c3c56f210620449e245af82da3d6a041c08311ed134e0bb910a840f067c07f84f309a6081a1f9c5b51e410fae0b686d90bd1020e04188ff120a16bc3ce83eb07e6079c43085b5106a20fc3c887fd03fe4a540b6878711c624923c3c3fd0a721b647ef892a87e715c40088023003e006445a83d307e6226444b43f39bca3114456888709e63b9c1f943eb918a16bc1fe81e70f0e22ac2dd8929114e0e5c1e98de5188a236c44a830307d61fd43c88fbd0402250406380cd0a12130434b88e69157079c49488a712860e5c1e98de5188a236c44a830307d61fd43c88fbd249625023c3c79d07fa1e1c4a1891712511e1e1d681e70f0e3d5c0d1892a8f3b15fc2bd879d118a24a44ef88a71e86250a3cec0110046007c00c879d112e22d444cd33d118d1e764308835107e1e443fe929511423f6449245af91a6233c3ce857b113a16bc43088350f223f6448345af8022008c00f8019112e22fc2d793c311020fec463479d9132225c38193b7045622ac3ce810f110d22664308833023a22641d68eb9119a1c0c9db48998e0649e49db819d1db22262467c8c50e06079c45388cf0af6250c7ab8944919f0eb49db8eb9119d234e28c83ff11a532e618189e2922f3e6c94a816d0fee435c29c4911845206bc7a748e390c241ec41a87911fb2218441f87fd252a24ac28c83ff1152234e2bf893e8bd317047a6879711063be22eacd031a0e10f46824083920223fc482890f0baa22c42b792ab107e1ff427788331022495c07d90830d3a20d43c881e71f7a4a5441b880d1c1a109c2f4933f111649542b7919f1f224bec1d583ad122e249446988a10452020a2f4c8cd0ade4aac41a87910b62079c1008f050062269c7de883f0ffa20dc4068e0d10660474277842707aa22947808def1db20fc497d83ab034a0c2479f81808bab240c482890f0bd213bc2ea88b08bf3422c34545d583ce16d42b785d5106a1e441008889018e033447189130d2e41ec65c85c3120d17a627793c90bea17e42f885e912214f2639085b322ce20d43c88edb0e661a1445883fd21f6031c1fc89029c7314340758e38a497170c92547078a320ffc2be893e8a4b142434b85248c9b05dc76b40718b6213bc8b388351db63d8c41b8f23101e20cc390864d0c9215e40f38fdf0b921c3438386db0a8a01c299fc3e5267d4f1e08c8226a30f03348c350258ace40929e2c83325554a6609791c286830d0494c53c39e0e1e547ec8de111893e6e2bc92951f36442a9e0c22b0f0134467cf86df10d63b6c68853bf8afa14d29dec1f3214140462b8816d20214eee2b89010a7731b649d4c57d27514bce15992f2a76f06ec93c53b58b42158a7dbc597221d1a962b78fb68d471a8c2ee86a4a767053c07a4e858d2a3a12848cefd02ea4242942c627250945e610c92cca2cb19a48db515d895a03c27dac18f1c313216059915d0931202e0048c84874b109c2028477074a202c2684f2583460e748b28f2522f13d760c78f5c9f4b0bdc4de48479f6a3e92119c2330c62211a9d8cc47051e3472875c2b521d60af29d7c47108da104c74753ad850e35f29d5d1d5070d40060d186fb1f8e4004364539fa73e4232703c0cf211a381c0fd53a9831e14e29d3d29b1ee53cb62e885418a823b62766c3ad1d9915de2bb8f2ca2d745ac88853a5847608e415b53a38432046a856ce6721594e8628e9136a73f381c7de4d298b361a0a68fcd1f1af635441428d309a3f4e7c694828d1a3d4e7e14382991a8d45ee19983829baf02cc6eb4e11813a3d3c70881d7035a45ea7a1c1a30f0f3f643c38f429eab00bc7aa539d8d4e1a0a9cdc09b04594e666a9829d1a854e5e2b99032902b170c40a53958a0642529c9c5ef0cc136461e98d90a72344ac08d538f895a3ffa74bc0491d2d4e3630d90569c6318bc32891d71c610cd61d88334a71715f4784538986d609b29c3cce305b233a2746c0391d1909c602b862f052e09c290fc01301dd213e1b4833482f3058490f407f9096213c0bc875f00fd4e166748c8105ae338a677c2d301e9339621b80a499c3))))) (q (q (q (ReplayFast.packedGroup 6 0x904188835c974f146c28c90c48f772fc4608831105ae0afc063851b0a32156c2a78239174e1eec1b08c230c4e18fc2ff8ba90ce207745e48fa497530ab490249bb843208aa3ddcc11062215642ad8385174e2fdc3dd836b05ae0afc06382f715851eee1b58239066e146c28c8623184619c42ff862b17521ec43e887bb236e177c4dd8318974f304416b80ad23e21ef43a58ba717632fdc5d6c28d06d62eae318826c97530a349c44ba7815a0b5c8f887bf0d3a2e9c5d4825b04b22eac31c82bf018e307c17b82a7238604cc3608c1c975708e405682bf046a146c28c85170bfe48cc3488d17179e3064018816107ee1d44029827c97532e9c16b8a83054e0a9460f9217175d2e9e14182ad25322eba56fc1331839270635d8156937705845e7476380660a6412144fd854e0c1a135cd330806031c30e8bfd0b3e145c2cb82d709fa131413587631762125c695826315be012c2908ba68ec7031c5fe82d705ee031c2cb84030b3e131428b82631506012c1528bcd1912304a135c4fd17fa0b5c6998035015a2ebc097826b1826125c8b2876301b109ae5fe8d33049a2ebc16b85170ab6153c135816d0a42070c0ee89c084d72ff430e82af175e0a0c308803507ee08e428d8519175218cc2ff866317ee04bc16b80ad00ae46dc18287bd0e961d74135839500f513f65fe82d71a6618441fb80ad0472145c2ad854f18be26ec14182af049a2eb45d4816d0a4207744e081c309fa2ecc31891f1158e1ef41ca874b04d92ea6157828317fa0b5c0568c230cd647c43e08d43174e2ea41aa82330d8e2eaa6a1c2d7015a0efc5fb4bad975a30541df8bf4937730446998bfd13760b5c6a48d43150535261528bae937714840b6854f0ab6077428b8c11175e2f2415289ba9a672ff411c921705a634cc62f8d491aa602b473788010f7247c46114d5389261afc60e4d499a66485c5fe8d43815a08e462f82d30c220fdc11a851b0a322f3c61183550cd6302c16186c70f7a210c3158e849a67485c695c0c705ed34960e88bde9a43125c4a24d1b8a1211c268cce5d0b7133b62dc828f1ced336e28b851d0ab6153c9b44c978a2e155c2a7846f08e212b48354bd58a2e14745ea428b8c120a2c317865098bf18cc62f4c898a42125c56f49df8886277a62fc51b0a32185c8614c5b80aa04a403e4c559d0a0bd2626c5170a3a00fc6264287850e09b413585d700024d12628c03d0a3214740598fc4989b07440ca4c458a2e14746764bc9979e070c5d744fd9752070c5e443c788120f1c27e481d825620725f2c5c309852076248881c94a718c48f4891394721a82487cd89191e0b7c6b249079ac6322416b8d689207358c6bf44578dde418422b830124f924061d5839714a523ce059841691d715a47a448b1817a045a44ec6df17410d1e7f59117199e0d1c66d4889a25a2e521dfc66b23fa393416143bd877e0ef240ec937087e38f440e93508e0f07cc85e44e587fe004420086af09ca03ec46d85031202244c2808903121e15c427385b30b9e20fc3bc850711121c1c8ac88b08e0f004446d85031202244c2808903121e15c427385b30b9e20d47068ba3120e20dc4188507111200640378075113a06bc38387ff11e6288c47540198022236c283840107fe007c00c811725a12e8e36f85b6889f0744227903c87b34c9c1ec4b3b87c64a6a4efc02f258525160179312928713e480c48b5807622d22fec5670bf907262bc81c8928302f48bc493d8e4a4e7249dc03b216524de306935490370e4440d49358b624092495c2d923e905e61a18178924b050c8b84923827e4b3a293c56d0a4d245e2439370920b184474648ff808234ca47bc6cb2661239e2da8ba291c70bbc91648dba4920042469cc970021233e2e18be48f9303ac3e448cd813e37f2463c28100d2399a462c4f9263d22fe0d791a10d0d22ee01e909e8e531ca474548b7807a02dc0a680ee916b18548a082309167183c6ec441b8b86106a456c8ad116637d415382a518a122ce4568c4d1a860aa46a948ad915a22cc147829118bd22ce4568c55052e35f2456c28d052a0a4c62d48a7915a229c692828d052a34aa456c8ad27320a641508d48915b346c68c82a71a41229e142828b2759228e11e800b003e02f42e64223a0b6088a450c5390b89088e11181f105910c2e3e5830a8f1b10dc21a477b8b6a48fa396cdeb0ac23c5a1dbc0eb0d2e143471c86c5235a055a064c72d106a1e4441987e303ce3c1487d8fbd0062032406688a10cd20edc9a581610f1a1dea450c68b10a6215c3dc877d05864d2c1db40839ee22cea008c011115a06a44798905002222c40f288a710c220cc08e88a3106a38343c885b50106081400f8019023e0794102851907fe24fc98788a10f0208b40ea8fa9040122b648280111162079445388611066047445188350f2216d404182050a320ffc99290b901f622b41168201018e22cc49f930f03aa055a17ec2fd13c522ce47f8ebd11e522b608787811125228e102822b021e1e0445192b11125229e00888a7040a4f0449b48a7802222c404189371d7a229c49448ab849a38aa454c6df0e21229e7c6870712463c0c4a148a19f1a1c1c48f8f9912690046008890e91331bec0d188248a6b3c241ad8534912f0d541ab853a8bfb05dc8104011919a004404144d5a6fa4532008c727277a) (ReplayFast.packedGroup 6 0x1c9c11792bb024205043708dd51aea32948e18d8c86e30dc41b9c36f04550dc603383d10b5206ec3dd822686df019c38183d100461c9c391859b065e1b8411b86ef0746368a197c1b3062b4b141c142378afa2d5a041c1b30e060f441c1406787a2008c39387230b521c6c197851900ce364404182371fee1b847648a76846f276467b40838e4e008c391832f07a2019c6c8871b01060dbc11b4083862a1b84041817d0bd1020e0418b6e86df008c391859b0a3e15f45ab81d107461b8462e8da31d521bb494886190c3e36646978d9d1b3e110c151924112750c5651486e5144d08de50589c721be2c02033c37306e21c6428c87270e460cbc1e885a90b36159403382271be206bc8b08b570716363c11b816d0a620c541fb8d9880cf1c641c587270e460cbc033826906dd019e38c838b06e2159467b82150b5216942d0859b1bfe019c10a915b1a990dbe6c7836f1a991596393932686e7008c393871b06e61b9458743738e4e2c321b8c72700461c8c197871907160dc438d837314621b9451743738aca20ec58643718afa363c1b98371141a3de44e447198e4e2bd228cc7270e31115e2e0871b0b361e4476d81ff1fae1cc2011c02314d21c9c58883d505831cf41d18d9680471c9c39187250b521464160870303760f9411392bb004608bc088814100221f6c22b9309001a45ea22bc7030e461c9439384568fb70bc488a8ad288af22e41c3838304ea4b142ff869105ee2b4c8ca890f07d2241a011c7270e4a0b041f285a90376089c95d870311721464391859b04521eec1c3838304ea37dc962801b001a008c98185ff08ae15f48b18a2c88af1bbc1a3825108ae2b4a3ddc7030e461c9c1c3838300ca09f46fb92c50bc6003413290a7068d1d261818a968d23188c30f834688af0b4c07791150c46115c48742c18e4e2c0c1c58723065e0b045884315871632ec6c78cd7062a064c0138045007e324c62e80ab024601543a445198a321c9c58845198e4e1c8c2d48247065e286c28c8cf306261a4439e82208d2306740d789e107421f6a28cc7270e4616a4123832f19e60c4c5b844598fc61fca20ec2971b0d0b061898d8e8497183c125868a84d708640a4822c82ef1eec22c833702ee0b0428c82430f4a1f1413586c115be0c22136c51b0a2e1baa135c7bb0a3209b41358c210d2210744a4c49718311a4628b841d091612543488c1c883b46f43328c2284d730843dd845902ee031c17d83370582146412187a50f8a1eb43aa826d04d62ff431983370c1e145c6118c1f178619944a49153237a306421b848b083a179474c4abb876238a2348c61b26a514660bb8bf088b305dc348440d80b24b9a0bbc17704da09ac5fe85570ab2146422c82d3081a20f222cc7bb0a322a0c12d8458957339841844859824a46ea41ec2e51841146612a84598a36145c3758177183e30443868c24881b188c4278263107a19120bbc0c70b2e14642cf8459098a1eec136851702ee0acc90b82d318422f3c6118c190c1a2524018849710a6215c55d8e5d1c7a14842048c25179a10dc6058c11243618e45d84177818e146422c87bb04da30845d78bcf18463064172812f0052183424b894910ae216471e875d0ed2103406c80df000a05dc03d45198f7609ac5fe823d018e167c28d85190b2e19dc42782eb1b2a195486e86bf1c7612fc5d78c19183a10fc2498ab88f771eec1468c108f771eec5fb49498cca125c34547bb8f76252431c8bf1053a307a4a4c7bb050648145f8829b175d1eee3dd8ba9175e0a9460844598b3e145c2cb906b1c8e1164261484f847a146c28c86770c4617fa3ddc639183e0a9c608476b8d660bea3b1c29123bd18ce09283088c57002c168426d982209b417286b3184109b6136826b17fa19f411e851b0a3218ac31f85ff04aa096c313920d1e724612315c26d04d62ff433e823d0a36146431585ff04aa096c30e85dd150518ae5fb87630c6609b41358bfd0ed640ec315476b8bba09ac5fe823d0a321474175824d04b20b14012862b00b6153c2ad81dd018e167c28b8597183e30845d78bc917be04bc690894918320524261906a8ec718cc1358bfd23ba2fdc315cbc3098e307a2eec28d054e2fe2136c26b17fa08f4063826d05a60d9c17d8ba70c5618fc2ee835d04d62ff419b83b90ed61d8c5f8476b8f4639745fb836d182d17761358bfd047a19f41b385dd04da031c17d8ba70c7e229c31582d3066e47745f887630f4639745e191e317ed131e09290d884db09ac5fe867d047a0d741b39185063a131c2ee826d0d230b845f845dd8a361464866426d856e229c541426b84da1aec13542c1806600c45e3426d979e09ac16b80ad006209b460e8c21026619a424a80d90ed61adc3aa8c1f0c061a2a136c6b304d71eec605826d0d220d5c16b80ad057e145c5fb8c23184a30441468bb3077e307c5d7826b235a3062136cbf10d220cdc3dd82c1066e09b2160c2d7015a30345f98bef23e20a148e9426d85ae00cc13687a30ec6090c1428bf484db0b5c056851b0a3a39743dc91f1182a2fec14c91b7058217741d8884f04d91a463dd8c0b066e1a445e682d7015a308c6088bf123e23a543b14bcd86ae3092348c23b057e146c28c851717662f3460f8639055e187413592330bfe306483586911c752f3636c836697671c3460847bb8f76)) (q (ReplayFast.packedGroup 6 0x145448a8e09113d009e0078aa117de09fc21786af0a0e044402287731e6e3e147998e830a0a1af41d481931532234454e89b5072a44346988dab197e35446d680270c1248020c9c347136e46cc96a4045832628b40228156885f10bc00745058472141495c489b8d5a3b0a282d17f00822d4a217c1110d664cfa13fcbef001e044435e86b31e6610c4217827f1eea09f41d48a9b1372280455a8371155509fe13f83a9154a2a6c4dc8a01156a26dc89c43a9914e22b402092b8801f2a845f78b4d1136003c08887730a0e055c1cf86b71e6e13847c28f330b321544218842f243645840cb834713b60ea411e927721950ea669182f315b22a0c4df8a0715aa0ea456b439f808e4b82007c14b145a4bcc17382fb0d6e04440078a83158e0e7c97987730a0e3cdc7f484e11f0a3ccc88683d10b321544217921b1daa0d1c5228ada801f005c00780a90d6e141244dcb4d15422fbc088877317f6052c516851525e60b9c17d823f11ca226c56383a125a92fee99581110a0e055c5a6865b0ee62fec1578b53218d2fee08886af1e664cfc21890ea91cb052c28a82e705f623925a7c23f04720cfa5a6c6af234d276e50f89db16922d3c5a38ddf16992fe690288a697e713d48d44bef84522a863578aa096ab1dcc28a815a936f2d541d0838b136d2d56552838f13712d4e088815701ce49dc8ab92e4948b0fbc3fd8f07148a3bac2e98b5309ea2d525f6c5731dd12a86088850709c23ccc2d38fda953f1bec7b34a9d95422a7427a8a9e97cb179c9c94bcd852239c48ef4bc78012004c07b4b4180ae18bc89e477388022d022ecc76f0ee61e9c3f882490baf175c2ec86a097670ffc20084dd00212ec66bb8c9305ca367a5d3c3231cf12d2e05b8b4a973b440c1314b798caa17fa5a0c3ff168200425b7c01d245d2d5e6c68ca505ae35d2487c90f16ae2dbc16b8ca096df35cc5abc2e505b2322a5a5c03d01ed2d0628384de83330054004819895bf04449504a778592416c538c0c1043d241e8638a2f1a29240e483890294db45ac7844a6ba21e1982517c01b001a03ba516c1d1007e064a513c2e517fd27fe020825e93e704d40948c7893c3178c80749afa6fe475411249ad831e075a49dc6412409247e0898e008dab0f1436a83ca8fd316d485182008ea3179c132474f83ce1fa2305c1b11ff1178637d928088b3182c2f0417987a63cec22c9364800f1bec75f839d1f8e05bc3648055000e1d443a787b502f221141bb491d8c5e400a3c1c68b0eaa1e0a48dc41f0a7124662bf8ff291d31a5c71c80eb0a1a1f2417b8e470d022f92441c5b5260e1d1c8c781e31105231e38f907d0e65220e07d9006891317042444863872e33fc38b4813859a432c16581f70b551f6e1d589fe8f771bd42a390128e1307b41ea87088f2f170480a470787c61c1a3cac35725451e2e306803508111c8e05e81188e331c64096813518651c6661d812b194d1b963728c6f13711b966378bec8c8701ec32191fc8c3f18241518dd88bd30a5c01492ec8ad70c9c36b45658b863daa298c5c31fe1132e16c8129125643f418444478dd23c4221dc1e70b82204c7fe43fba13e002424c41c18d2e03ac26140758ace3b82038c275070d008e0e083fb0876079c011807100ea111c2be8457106a132a223c71b0ac901d62e087230b363d8c93188810f2a3d340b68237163101c60e083fb0876079c2e080230e3601c42b5853103fd01c601181c107f610ec0f389db1eae2d3448d891f0e7617042d2871b0b362d3c2658ec9106a20dc36c87911db6115c418880d1e463d3439985510af605b43428b470a761e242018a9b24fe01c4117897f1a0e1c3403a40718af2246448e8ed116961b1427784270a1a111c0388b488ad705d47b889ea8acb49f42b28fdf169d15962b2856b1c5d15967b88b9c8a631e5c4418f6289974b045a7443b87f6008c393871b16823dc45bc41c188760702246c5710dc23df484e443b94120fec8968a1883831c9c50640758ae610ec03a84fb03810fee0118b1c86e316d4777436f8b6a218a160c573072a0f4c8cf402380462bcc0118727058228245788ae515c60cbe1e983970ae2467a18aca6b263229b2160c2c107ca1c0c39380230e46166c18a832f046e2bc4572907b15dd0c5618a85a90582091c0dd83e5044e1c9c0118725045e4aec088814902821704393871b0e760dbc6c28c051802362c5788ae515da21840f384cb23c90dbe2e08af115ca218441a87911db643ec399868505ca0bdc56042c185820c560118a0885830c542e082c106d2008c38d836f0f221f9476d81e107f61cc41b881bf1e0a43ec1b9c161006212349a44371a78226b41d68de914e10dbe011883510c22bc218ac72700462b92160c727004623a452b40678c82231a011c2c1004616a40338315048e0dbc393878113e644b44fc436f862a1e0401185c10e4e0dc40b685a900ce0c54123836f0e360dcc28cc6e11ec2220443f878b1062412a1b9c9af0dc217a21b8c5a900ce0c54123836f199a0dc40ba872713560f544e443718b52019c18a82470f0227ba18ac3d100ce1c0c1b981bb0e4e1c8c18a83d100ce1c0c1b981bb117216a4113837106de1c8c2cd851916ae1544117814911a649fc39d90510d8a4ab478d451980ce0dcc1b8828306de008c377873b03760f442d482270e4a) (ReplayFast.packedGroup 6 0x100c34283f915f52fbe25080f4923b044478e437382da0dca39bc16d1d8d16fe7d3835c8adb158c32093628a4f16ec39b85bf0a4d134e2b684d28faf06cc381926b07ca2c7c1148225135e0444008891c8f071abc7c242df8e4207942e585bb0a221f9476d882703c20ed477c8733015e4d2416f87d687af0f5c0f2878296a71c843ef82e50e652d3e0c58024969b29dc6714b338bc6196c9474b2b81ea3c2c1fd418b83164dda592c1bb1dc91dee45c83830ef60af258fc70307ca4912577cf1707c615847b943cf87c607cc1e74a719be6477453849618606258256dc4a1096216aa56ccedd1f55115622a90ac929f06bc4a7838695af0f4c4b84ad5913e2b3e045936a93a70a7c693494f929e413499f85a10c82398a4a7c3e5035e18fc8ea827d044e01ac2d1893e841b3c148478a5a82fb05f48a141eb929e37b44a3418387a62722064c20d13a6032458c8b3110c220fc3fe88371e4620c41f18727075a07cc0f583f520622bfc2268fc703061b22064c0c913a52af6357850702223fa2064cb19075a2c340f38b31019216d44308de9065e20cc41a83d115fe1f8c3c88edb03761c0c100862b1666031c56787210e6624663428918953b1a5c36245198b8205d428c4a9b8b8248647dc89b6923b08a483b855120f2026c0d98eed13ca0614343929d004a0dec086806c8fbf079c10044d587c6135218bc6fb034617041d681e70e423cf41e98f9b0fbe1fcc3fa87f702e605bc18b87dd0fc61e4476d88311e460de41da90fb1ffa1ccc7e386c900ae02b436e866912392a06243868294f70aa47e446ff8dfe0e0a522d16d05e5281e0d881de93ef4a5c0ad49db89ca1a1a462c0cf118926e60b68c6c936b16942d383c8922b3b6c3c88e028ef70c7c28a462b83ce269a111cd9f05c634ba065c223270d032650b80838ef60da448a8083035e06fc0658b2507ca1c0c45c8577019225e22bbc8d30aed03262da862b01922cca3c7c7f3136a1fd23c1c0cd060239123bdc0cb15fe0cbc58c453d876a0ecc334878326950d8e34b81af0a1a38e407582291371020e59280cb122a14f40d980830ef61e3c5328369037e0d8a4dfc59b0b4a12fa1b1c5b507aa0d8c4308833106a1f8c76d8799808a2cca3c7c1e70b6a2e7c56387211fbe218436c88350f223b6c4db820103fe1ccc4bc80c702da1a143ce83671c8e0fe23bdcaef0c5744b459940838a7a0da40df85b50762276c19b808312f22c643158a81019321843908fdf106a1b7476d80c90e6518ae0f385b507aa1e641f88363040204cc092877a86c71e3c3c8811d106a3cb2041c69706d206fc0f380eb13ee0d8c0418a8086c706cc2da870906c6343c3ce43639c72143434b80eb1c8e0bd41d886810986166c315836301360ad40ab82bd23ba4d5c839818b241d0d8e0f3886121ee0eac419816d157a1f8c1b1872124c918ae959862b210926e67a789bf137127de1b481bf03ce2e7c041c72110c220cc41a87e30f223b6c93280830089276e37789db045a446468649db8d2e1434075877311d20bdc04d83a923ba055a29ecaff065e29ec29e8b9e937f05740ac91ad23ba1b124dcce4705e91f5e9c087d6936f079c98349b58fc61e4476d8044922b245406581e70b6a1c0c4e98efd106620d441f811d0fc61e4476d87fd16323c041d6820114ca2ccc1fa80c703760f94390873305ca1a145678919a4ca0e0a48ac0cb15fe274c58c933d1665032e0658a1691cb08a477140cb81962c32468c3e50e0639540d782271c36168c04b818b20de24fa460c2bd0e17196c93f8ef520e515de114850d0d0e0244074815c8197032c3858576917b1a349b0489f812e0ad22bbc57716323e343778a651dc608a44bc930d261e1abc577911916560e8c2798dae8f0b0e8c1fa45778aee2c643938a6515fe2ccc0f98fe526da0f8c960839712f2113441f87fd07ea48641818acf1526093493d82b703a222aa2bbc57715fd1c2e0658b250e1606cc58c8f8d03ca08142da86ef0e521c0c98683e1261e22e434e88db21021abc3598861106620d440887911db62bbc5998b2b0b061e041009261045a031c3c28b1e8e172c643858afe8ee738e472d87c88d231e4476d82010e66031c95245779666123457743a98a124bc2065ca17161a274c065820d03763b940f5420d84562c643c08a6483d72ccc2da8aef25ea4242065c3a913a62c3457f80cb142d07a60718fbe81973bf441f87fd106e3c8c41880cb03e6068c2b983e316320e540e583f50e4e11347e3818380de191c15482bb1525032e0d18573066e15dc45e88c1149a28ec4fb8fab072a0f5c06588331f5a072c794811d005607a40f5820d030601547f145779dfa20cc08e8a651bda2c62282c16d0aed10be25682fa8753285c4e98aff1dfa20dc791939715dd0dce06681fa84ff49941b04193813a2462022c1e703c217047fe8f4d21f63ec41b94027a4520b9a007c50702221dcc5f78aa1001e009c022819304fe145435981110a0e055c3b98f3709c2443424380e70d221a6a13fd2e3169d064e28381110ee6003c01381930472126c28a81568327009c00781110ee6064c0dd827f056e0ad435885151e661574935427f8222009c00787730a0e08ec28a926d02ad064e01381111136003c5f78773032608ec28a82bd0d623ccc218828083270adc15a864700de))) (q (q (ReplayFast.packedGroup 6 0x14f2494caf1166a1f9c587489f834e2c041cb86fb113e0cdc4bd8b35161e3cf40f383d30fe61fd43f187911db63ef429ec1e70b821c84688853c913f227c493c3a3072e2cf244fcb0115e221a43cbc6fb208a2cd45878b310f2e3cf2434c98f0fce266a0d3c18326da069a0f5c3971601069e0f9818303d6251c0d383a3072e2cf456e8929124e4d0412689cd07c61c9c44f84d4834f2c040d783ef07a23dcc07d894703e61bec2728ad1121625ec393844d034e2bc49a0824d139a2b5493d41a7921613940f9904516622cd42e086e1129a21a443588111db630ec0d38583164e2c8440a81c7165925363708f410e2215d43238b2101420aea4a3caa907ea2466988897a83d707cc0c181af07c63dcc0f583a3072e2aa459e8add1252249c9a0824d139a1c9c44fc44d058a227c7bd8e7e83d70f8c0f58ad1160207cc0c1897b0e4e113459a890b09ca1bec3fb8831035e3e7c598857d0f2e2bc49a089cd03162b3c93d47978fee20c43fa86e11446069c2ba8b2087af3c4c72441eb95a22c040c181af07c63dcc07d87f90eee1fdc41887f503e61bec3938a73166a13944bd8a951f3e4c443d98b31164215f40d386d90dc214cc5788b272682499c4e68f97058e35f459690dd21f1069e2e08797187605b470c8b268307069c11589190305069e4a381eb13aa218441a8edb0f2216d40d389c916a6275a0d3c183034e07ac1eb89d5128e252c088801120b6042408689c507ca06ec38188b905fa0e0c18f802519d2050488a82531365252e1f28861106a1e442da81bb267e089c8c281e30402031c359890e928f069c1eb83df03761c0c45c8e3487af354c0f589d510c220dc418883505fa15c44e3818311a60f8c0f98727089a1bec1cb92ef0e2e1b644d9864703e629cc0c18df513ae163415d89151f3e024c04389cf01921a1c78985551fcd060e0c1822f128e275443088350f2216d40c181eb260e07944d541eb834e26f20c1c183045e069c77181eb0b6a218441a879107ae25444a5937f0fbe46143598ce087af08bc9bf82470d76078c6828201026633a20f5c22f1386254c1808ce88307060c4ea8861106604740f589d50b6a069c4e389bd07ae26aa0c1c9d510c220fc3fe8183045e069c4a689bd09aa1cb43578301019a0fec63e4919821e26aa0d3c919040a08ac0d34df781d63c7a48ccdf71c0227544d583e50e0606ec4e489d703ce218441a8edb0f2220cc3f185b50a871c8487d8733018e246222cc5430df2231c22c88268ef739540dd877b057a3f9c77649c593aa275c4e4912d1389381e0dd937f048e29c435981e31e1a0bda700cdf71aa72754430883f0ffa060e6a98183138d354e6a983ee8a7b3d3487d8ffd0e6600c436e853c9bef37dc7038df71c0226ac39381f307c6113468a8c6f1aee35344d989c713aa0a442b8887510c137de7008df51bee1c9c1f090730d6e1c0c469822b03763dd40a293ab1c231c9c1f081f314e61c0c7dd82bd065609448404e07964a26aa700c22f13564d040dcc4d51bd61cb40dc86af0e4537f66378cf69bef3b8c4d54df5938e27144ea848d13ad08ce11987b69bdf1cdc8f64cff890a2f8a389c6fb072e33fc3894de5a1fe0f2a45fc229117d377e1978afe889f00f42274ddd809245726ecc6310d412ece5d9910c9a57038c695476984521da240ec02f103937560a0909e9b5f0a5c8f943cf8e4e0f3a30fc02d0c3d1e2e24b878a917704fc45d426d8c3209b26d6c357255d25060a28940926f00bc49b441b8afa106a6d5c049271d245e28189169b231aac35386af002217fa6bfc579200135f61ed93729ad30f849ae407f806e01fa6b1c3fd1c2122662bc88988e2b0e7438a47e787a61f9a5c8c3971721251e3c089469aa70e5c4e34d5189122b8a11bc6cf046d294e2668a529a930e5c4b7451996224b5c5344489875a1b8428c81750b261e5c244886b0c79350e0c390589a6715b41c44d3189e63612695c50d1c852a0635482c7150134862428e19081e14240c3933a92370f8c2be870726822cec8e3903b219602f4166800d030e31b42f292b5272a246a68bc4251a2d322e23b8c8a9a2f1a7426b470b8e0606ec1f288b90e15230612692bf07063f9c19088c08bf31ca42948562891f02bc24785f89a2b0f8c39381f314e6234c9a08707058a0b1c687c323064a14545bc4cf39dfa0e547c34b7994e60aec32d8b7899af06cc1c148d18e0606cc1f288b90a2e15f449f9247031e07744a780a109b623420bcc17502f11d3e2e0874e9927324c4bc4ccd8db23bea649d39f0105070628681c0991713a4817441b831a106a644c19f270531b69968df098771e4476d8ec51f791d366198b2882f30f4c0bc874d26c91cc68468e07273e30cc41a816d0b26100c76d922b0e6130ce067908d273e20d42c8880f1bb90b060d19383058120e670e902c821713ac41c9130801f042c00748399072174a5d2c18702d52b861b88af289bf137c0084415882a14e21f5ce1907d614ca475c39522690b061608ae48fa7020c5d247bf81062cc22b4c08315c10e962b484e9074916be2d781368ed3026c83445bf903e003a161c5bf06bd036616187bd0f7e1f4c3b4934911d6036260ad39b261530361168d00980b15b41c347e583ce1f9497b869088b3123c22c4c0189ca00921c9c3931e292ffe32082b697f7) (ReplayFast.packedGroup 6 0x47b2392c97d12de245437d92ef12ea1c5c7cf86d90c8e25e48368f508b5f218441f87790ffa20d43c881af11060c041b984f309f60fd42a9857f072e3c5c3578b6c86e703342d781fa82a70b4c0a9413790c220fc3fe82fd0e4a0fd41cb88350f221f9426a80fb12ce0dcc09b47258602259209bc861107e1de43fe88350f220bf40d78967019a220c180813709f601bc7098aa68e3b19ac2bbc0570ad318c4137849994721a7a0d3c1130306069c0d7936d04520b5405c822905a64c5c67442d585a629dc9c38b4d1a1207ae67482d305aa0b5c66e90c91901069e0898183034e15a438e849903d60f9475b8321072615dc2728b0f166a1c2c21d85f18e1a361a0f5c1eb09320e4c2f883f48e3b20a42bb45f18fea1e4458790fb166915de1c98d768ad3044c26a839305a625ec0668b3b191e157459541a78226069c0c14499819a25ea0d3c02307260b4c0a981a707ca413475b91850d66243c4838d2287270c044bd41a7834e033449383f50fea1e441c98b4521f62d6a1c9c1a7124e1e5c580428781ea170c8c041a7930221a44c44153804606bc0f983e309aa0f2c59d87072196154c2ac855d238e37fc6368f0b1236171205cd079030a1da42a7809b13ca06bc77688d32656009499b810d0b3a16a40a9815b0a1a490c05c413ba1620bea089c1830276218441a81a702260a1c1c984990fae115e4be87d703ce3b6c27b897911a215f422b904c8933139438181af07ca22e42da8861106a1e443ef80c70046413424c82290d0e024435d815c8933218441a8edb12da43b44be439390c220d43c885b503060a1c782816d065e044c2b881af09ca23bc4b782291fa22be483c8a870756467c1e892dd117e08942bb8afd1bbe03ec7e18afa850f044c1c989710fae0a1c57243938226218441f87fd106e20c44b88af50df60e5c1c9428791ea139443088351c1a3e447cc8286872723d42728b1107de3e7c143c3d1117e2c32089c5f102420e4c4308cb903ce4e7c24c88351db61c740898861106a1e442da8f0502da3b6c5698acb09ee3f7c14385688e3b1c0c1f2894f152e15f427b8a9289330cbc57d8b0310c220d43c885b51e0a05b41978edb09ee3f7c1438afe87270e4c56285f1024232e45448113849a0f940d78703070e09d472a8eb7064222e408943938be22b14430883710622bd41cb85710df61c5c32392ef0db220fc3fe81af16220e4c7cf8499161a093494785170afa2ffa2f8c861106a1e442da80230be21f7c38e83e5209a1abc35d87250266494a392c861107e1ff43c28d8509e62bb238ec861065e20d476d8ae321da2c0a2f8c0230be20f94826871d0d5e1aec58584f324a51c7601185f1209a218441f87fd0f0a1abc35d8d31168517c657a8ae5091a2c42143c6d91ea1069e0c187e50276060c0d382870e4e0f8c0f9844d26da218441f87fd106e20c42b8896b12de1bec1cb871707ea191c26e89650b1b0a446a64287834e27349b684d501f607cc39383e314e611347f283b1035e08142c68ac309ca4d04162828706062a1c8c1927a850f0cdc430883f0ffa16d42b88a1d13c60fd41ee8a870fda09343d3874b1a8a0a1c693458d90c220fc3bc87fd106e20c42b886fb072e4bbc1c987170db2191c2f8858d05761374980806f03aa2b4c5648f9f22b215a47898aca8be32a5c7cf849889bb093415b4499952615f40c793a91e26100c6198a8e834f4db40f9872707c611347f28861106e20c42b881a712de4bbc4b686e112f9069e1d88861106e20c441a8edb0b6a15c410281a711e22c0c57188ed1ec20e8c7c88f410dc21c7c38e83dd0df21c4439787ed0c06210a17ac2f506062a1a17ac861107e1ff44f187851531069e430883f0ffa20dc41885710df60e5c977871707ea1b6488c86470afa069c83685391e260bd4201848d0e990bd629c8f13080630cc57541a7a5fe12343a4413b8306069c3f2875103062b441f28eb706420dfc58f87030fae06bc09d824d1caa09d4089c1130d6e1abc15e8011012e386c8ee82f482272c7c13a83e50e0639541268eb706420c7c1bf87d7209a4dfc99f85a50e4a4aec17a8113093215440ea84dd0b771b0c15e4499835e4edc5a742f58022126462a413b87ca3adc190831f06fe2c7c38187d7035e24644a785510afa15fc44f87f50f2204ec3558d9123aa09f412d82270012004c96c81e3018e2d64100848b0b7617043e9413b8ff21ddc3fa87911232413499f859b0b4a1c9407d92bb1cc601942f185f11252139c36087e11e16247c473802504b20bd406387df0276263a3f0c0fb023212643f0800b08421312494c0fb09ba046424c87e1001633fa44fc3f510530eac54a47e18fea1fe43c887770fc2079c4bd8fbd164d1f864c78b811f2e2dfa3a8c183034e1f940d7802307ca1c0c82688b90d5e00443a88229117e446c3f047518046413435986af0d4e1aac0c18ad107ca31b400881af0e0622e49268751049e39540128e1b093202f417b4751835e1c0c1f28b1f070609f419980090ea11f961ef81f30e4e29cc71a83df11ca3dd498d8703261a004435b86b30a7a2c7c7088e55055a1c8c24c82f48a7b4c347ba91d5163d069e580889f034e24a458792950fea3b6c3c887f307a60cdc1cb86fb030608a429e8b350b821c843f2453d8fc6079c5698be117ba170439090fb1052)) (q (ReplayFast.packedGroup 6 0xaf40d9870324d60d441e88eb706420d321a8c20b01f61b0c0ab431b834e02e422b42f585aa02bc4308833023a069c6f688351db61e443f180b916062bd4993804485ab01d40c18257015e2184419811d034e37b40f288351db638343c885b50ae202e47c68b030f0243dc100822d02da031c04d82d50afa15fc57f8af9112a409c5d18bfa84af02bc4308833023a069c6f688351db61e443f182f504ae0eac54b831b1511095e12b80af034e0bd43818861106a1e4405c85b5041a05b40f28201030601d40d9883f0ffa20dc4188571114a0fbc1fa8a8916220f4422b8177070e1e742b68b070afa193c454908885eb095c0c18f8d00e9095e0578861106604740d38ded160602bc4308833023a069c6f68a87075623b40f28837106220d476d87910b6a171c87b82010062095c2888f9f0dbe225481388c70df21bdc3888603092e193c8604257815e2184419811d034e37b454389e303ca15c41d588a515ea1c9c41f87fd07de0f447e988350f2216d4100807521ee05b40bb8031018e02e43c0822d05fa2b0c47888ed066e20dc4188edb0b8e060c57f857d04ae0bd407d93250a8a152c0d2863d118e1c5c0c086db0dba192c3a94257839e095a17ac57102ae439c283850f15f62bf457c87870c9e1a744f3871684af1e746a68285052234bc6ce825b14d5069e0578861106a1e442da81a71e0a05b405c818304ae0bd418a835085eb060c03a825703660bd41e880af10c2069c05c8703070e20d43c885b51e0a05b43ef8a5113c605dc2b6857d06a3299483d8a6885eb02bc43088350f22069c19788331db61f8c05c804514d1095e05781a7065e0bd20d3c1a70172095c52d434da4fe196c6c8874484af01d40c18f8d0172095c03a80af10c220dc41888351db61e442b880b90306296453486fb25de3e7c36c8a650afa063c7898a611c064b2452a42f58172296212bc39714b1069e05c8a5b00ea060c7c680af10c220fc3fe8837106215c405c818312021c9c1f783f507a23f4c52c8a510f663f2453d896114be0a4404e8c4e80eb095c17a81a700ea0da40578861106a3b6c3c888330fc62b94579831b87aa011217ac2f5034e01d40578861106a383405c81831f223e6418d90f7211205b418a431b83060bd418d809b015e3e441e883a300ea218441a87d90172008c8398eb70d6e0c4415e8241069a0d3c0b6831513050c6e0578f9107a202e460642f5834e02bc12b82f5150a15c41d588a515c90bd612b81a7030601d40d980af1f223c0c1e890890a2e15f43818c0484af069c05c8a57017202bc43088351db6296c8768a68834f01d405c818305ea0f84986930f00323adc1bf86ab0d4e1adc19585ff034e026c15e825104ae35a4757903b02ad069e0d380b9045a11e217ac1a703ca060c03a80af10c220d43c885b501720f849868703261e1aac87b820102da031c17a43158afa30547af42f583660e1c9028e6303ae055c11641a78172295c05c83b100ea0da40578861107e1ff441b8831106a3b6c41988110ae20e8c7c88785261a1a7498d8a6907ba298c2c18f711e821b843f687eb0a7e498438f86f90e5e1c4442688411f2501d60578861106604740d38ded00ea20d476d87910fc602e417a8b37062a011459f42f580ea02bc05c93271f2101d605781a710c220cc08e8ded15c602bc43088350f2216d40d381e50402031c03a8837106215c405c81831f220f4473587811e8208b437a854b0136426c81186bb1fa901d60d380af10c220cc08e8ded063620d43c885b503ca080406390f702da20dc418857103060bd4735896f150e2b8c03a86e115fe43d42be8af9013a0b5218dc861107e1ff47c883ef07562a6216ac1dd033a158481190af01f60f449908156834f02e4057817b94ae29a42468a5881b30abc36240af86a2069c05c83750e4a0b5422b8b3503063e3496d81e50b9606cc1b483370b820c6c04d87ff161e2cc439085110dbe13dc76b85950e9e10ec43c888102da05c40bd80af0fc6208c3ce83b516420b5c33680d88637060c7c692db03ca0da45878a9507560c6c1f786df0f1d1c960c18f8d06d20b5459a92db07e21fcc3fa87e30f223b6c587804589ee01121bac37505a90dce04e92de86a302e41b982d508ae060c59a835125b61c921a8c5c103ca1c0c1f0931b15e20e8c78186e11662145c2be8cd706220d440b6936e8e4b28845784457845a1e021b9c2d525d23af459e8a2116e10b5605c8a6683f7191c6f341a78172048411681378f3e299a089cc57024632da05cc1830226069c0fd8229026e06bc16a87d7035e04dc0fd822905aa0bf405c8a87065e2a220fdc1fb026e218441a83730e4a115c4b84725826e07ec16981af00460f9482691850d5e1acc691890f21c60fec2d7c1f1044d0dce430883f0ef21ff441a8edb0f2216d40d7888306021d1c4db930709f213ec1e881e30b26089c07d83730afa15fc04190e916f907ee09b8861107e1ff40fd81531a920fba0fdc861107e1ff441a879105fa16d40d780cd11060c044db81fb09f60fd40b6839715464c045af415395ae25ba09bd36d026e07cc4308837106220d4706857105a606bc0a989cd1fca1f941f1872709aa113453980fb0b5e1c941cb888b131624544c393412076432c05e82cd1e2e17942f685530ab21574710818b0b8600944bc805b2132) (q (ReplayFast.packedGroup 6 0x1bec39381f30af20eb41fa888710c61c4c3f987f50fee05b436c8811122a3c8c59386c90b863acc7b58f130b562c84596855308ea109c22284cf1e2d02e62ad8559274d014600c8ad08063060c0188a57008a060c018848914d100c6018802310c220d43c885b5003201141d680511bd20b041e88ae320e6461405c8ae50d661f7c063890e80a300641f181f302de07cc1f18031004611340228861106e3c8c41883ad01720bf45428ae30df6068c94440318046218441f87fd106e3c8c2da8019008a0eb40df90f31f2205d49cb80310f0a06741e88bed220e078c037864705520884117813702de41cc34e805082df008c5398e34826f113415d8a8681730064560405190c220cc4088045075a43cc1b880310a92078c2c8822701f6044426b8b0a8063218441a87910b6a3cbc0224019803201140288519008a06fc028822b003204dc018931b261a1a745348b2f021e081c4be405182f201140df803101722c940dd8019026e218441a87910b6a3f6478287df09ca03240b680c700a21acc0b78a7105ed05be35d86ab045e05bc58f91d5240a055a028c4e50e060f940dd88b9037e41349bf933f0b3616a41178109021a06dc0b78025152e01443c48b2282f300c405c8b2500322c4205cc019026e02e40228af3191229a205cc137003205e405c8b1082f32b8402240b98062008c82686af00221adc02281bf0171006609b8045075a37a41e88861107e1ff41fa81bf1d9a032441b8f23106220d476d879110661f8c2da85c700620b4c0bc825704561e0400c824b03ce1c847a690fb1ffa1ccc46588c902da031c36c82690d0a499494081a70a2e1c0c2bc8a510f120aa452f81cb0af60674699424b808a06fc115878114b5006612b8019008a06fc1158179026e0eb46f483d11d9a032441080310e06218441a8edb0f2220cc2da85c705a60c74987930d20621c9c33386b303c60f6c6848bdd1a0a42040ff8201118e125412d81730496337212bc179008a06fc76680c9026e0eb46f483d110c200c438188351db61e4441987e30b6a2c940dd82d504ae079c2a142d58062218441a87910b6a381a12bc1bf0376145c381822f11a605bc58f856d0af6429454441a1a09a4cfc38d814920521cca0bcc137008a06fc410817904561e0452b417980621c0c09b8045075a37a41e880230e8a1abc00886b70d4e21840df88350b6a06ec05c817903ce1c8434882d123ba16ba0bcc04510422b9209bc183026e2cd402292d714ce01140df864d019200c41d684e502f233dc0b7822e82f32a540dd85170e060eb458f856d0af62c8403c864f18ba1cd46ce416f8e0606ec1f288b9118104de02281bf02de08ac09b416f8062060c5928b0e81730f84986870303763dd477193ab045e05147084031817205e41978b03017205e40228fdf0dba218441a8edb0b6a1c8439987911e0a05bc0f38201006220dc79188310af20eb419788f111da20cc2e382d304d24a0412b81cb0a8a0684463848f104d09a636d8edb08b21cca12bc0b902f20cbc02283ad10c220fc3fe83f50b6a079c41a87910402031c1b88ae30e4220cc3f18edb0e661a149328fdf0db23c140b682a9150e069e126836482f302e458080450af20eb437d817903464a541e987f30fee1f744188f2306f245a405786c904d20a5c323806f034e082402288d9062e2afa104c24d0571069e0228b5b12420c5a0d2c045075a15540ce89b91e2105ee1288b32817305ec05c81a510c220fc3fe8837106216d402283ad037e37a41fa83d115ea095c0d3822b0f0229620d3c24d15ea23bc27283d1066e0b4c0df82050e0e069c10483dd064a08bc3f6820b19ba341c3d3919884af1c9c47784e5075a06fc5438dfd1fa61e241158d4d15f24d043838291058e0c9486e8d9c841b01bc049808703961a1c0ce8fe68417191c1a686f52501082639381f3034e11341178cde82f701140d28861106e3c8c364806f1d7e15e441880af0c0a191c36c83ad10661f7437d81a311d605cc0b680b9107e1ff42e38de907ea0f4453d817b049a0ae4134837706220d920bdc6c9037e2a243938c0f19ee3f4c6bf822f1a9a04845a040b9834a02e40228861106e3c8c364806f0af220c40578647206620cc08e8ded004620fc3fe83ad1bd20fd4160817b07a229ec0f98a85089a0aea0d2c1a51601069e39383e303e6113468a41a5830601140df8ebd034a299c58784e507c64d040f987270e0e0b14163844d064a2de468a822f09aa1cb402d9124834b0eb45338a95161e0f8c3938fd31a9a35dc14782911c11060e0228af109122cd205ccb031aa20112057c6fb072e1c5a03ac59b0a6d011605c80af034e0b541b4818310c220d43c885b5041a05b403a825706360bd418a81e50402031c2728edb1066047402283d107aa3a848448eb7158a225436f835105ca36b46c640458636095c05c80af034e0b540c1809b0242218441a87910b6a08340f282010062031c419811d1bda01d419b82090416069407d90e706ea01144d38b0905be2ca2022c36905aa02bc4308833023a069c6f688351db61e443f18ac5008a2b4a1bac183017202bc43088350f2216d416a820d02da095c17a8315106604740d38ded1db61f8c3cc8b0c86d3060c12b831b015e218441a87910b6a0bd40d381e50402031c03a84e51066047412683518136) (ReplayFast.packedGroup 6 0x1eac30f4823886e19821bfc82d06fe04623f5c19f0ae6408a19dc33b0fd5207e1758ef2902b19dc175862317391fde3e186a3905a1a8a3ccc79909ea13ac5c343c7899a0f1a3fac21b0b551fb609f93388fd7371463284431b791f963f587e50fd91fbe16b8c9c89bf06d440f43ff87fe100426f47eb8fd631da3f6ccb7024e36123f5cc8f025a32723f2c133024a33123f0c0b71e8d1f7e5f88c0305c22ee21c7c38f00f51f4e2f08c028f3f31ec64d852119491e7614682911b39172e2e58c57191e04c46c24799971613a45cc454387620cca144c2890a8635122a5c1410a951b2e36592908f2f0ba49144103899a040a2a5c06504324b1a2a2c54b1b0e35dc1558c56854715146938c570546361a36dc21924e5133e26786db18ad1e4e157846500824a4a2e4c22b1a110026004921e859b0b4c16641138b92044a3c7c6650ad11e1e66482d919651e160a591328ecf39c42dc4753816e0ba487147518c1a124434543659b0610fc1b246db8db636123a7c9730e9b00644ab474b80ba3a8a3a4c14b1a1103be16980ee8513150c1448d268c7b015c31e47478b3639b2392c59b20a51c7e2ce90868e3706bc1134713894a3a4237ccb1b0032286237bcbc918210cee19d8dbf088a318a19dc43d087e319a19cc3391a5a0cec667433986720d1466a46dd9782140c99c42f58156048c17a42898512315a089c113191d1b6e0958cb68da307540e785628d43004c00580a88a6339242988e468cdb37e450745cb8cda172a105c20b147d0b2e16982ca85ff3d9417f8a8a8d23405c113466d826a04bc64e464d8da24ed2267c4cf18ca04b461b464b808248c206fc1bd0709036e07f89ee8007036c00180de8c7b00a403e45e182ee2ee22e5cc2f026631922e4c5c9185e049461b45c9825204bc63b45958cca294a2c8c291189d162e6128c190a422f3a2c1c7b925d515e672c85b88a97152c63382a51b39152e15482a718b915261718dcc8a8b151462382a91a71151614e829b18cd150e9d8829b050a313a293cdb70a33250468444d7a2a208c220bd05b1d32105c0f98e7489a710dc20f437588860dd2267c13502523312247c631122647f2244c665069910260a78d0884df397c19740018c5e1944424884b1cba200c1378001081111e641591ee88b30ac49ad445785d23aba17ec05b05f90fd633490f126850f7610c8922876b04b48dd83091cca46e21c9c28505c6183c903885310ae39743d391e1000222ca1c3c84523ae36ba07ac2ef029a03d21bfc4c90d410de6032872286eb00bc3038c5b227647ba1b4c03d029a48421b2c49111690d463178651105e4d0a1a6c5b914723762197c1290611035e05580d6863700d409984932176037a06bc12701ad037601a80dd08110c5e01a82e5092e1e2c3b380de85fb051c05340d7887a124c30380d685eb180c24b8a6e85bf188482b42d585064d6a06ac0ab02460352160ca13142a13a450842699cba394a12bc60723dd092e5078a0d07a6282a11bc67f257503fe4ab80ff142908364cf839d1415082e36f8a3a840f2ddc36f8b7a83c74e1c68441a79a760ce46c941a582ca45f20d0c57d046e3c420cec0eb13a105e600c8b1682df38746f241538dbe149a09bc0191631014600c8b1c808b006457340319396006600c8045037e08149e04019806201140df801904560eb42c58de88063299c00cc03100a204dc0bc8153008a0eb46f483d110c220fc3fe83f505fa20d42da80191296416c3818791008a0eb40b787df05ae359a0b7c1bb117213943c88a8916222454038816f07062c2419088bc82a701141d68de910c220fc3fe83f50602054c41a8edb0f2216d40ce8af516a62c0a0cec861008a20dc7918831106a20cc2e381bf065e134c2f086c91622032448a8b091d66143458381839afe111460d4179803204dc562804515a63f7c36c8721065e2b0c0dd870310c220d43c885b51e0a05b441f87fd075a0fd46f483d10fbe079c47088df11ba20dc4188edb1066171c0df82692502191c0bc8a83070634041b38321045e068412a8d9082f31c8402281bf10c220d43c88fd90192079c41b8f230b6a00642bc83ad0f120aa456481cb07d64a7c2a28acb0b922b320b7c019008a0eb40df816f03c607c410082c9018e240a0b7c221044e08bc82d8141120501c63828070826f1c9c02283ad02de37a41e881f3164a11345398861107e1ff41fa84e506020bf441b8f23106215e40df817912de2a1c581820d1d9a0aec09b80c882f31c9c02283ad02de37a41e881f3164a1134539886109ca0bf441b8f23106220cc4088835037e3afc26985e10d921b64064864700de145c15d8a97122a2a3c2e18eb3102a06942d58a8d15223dcc23a90d482df07cc43088371e4620c400c804507c61c9c592844d158617843648cf300de191c15482bb150504de10586fd064a199a028c031026e01440b78b0103760f943818b0f03ce242c2728019008a0eb459a872115361fbc4bd8b2702f24c5c58f83831caa09d418f832103d222f45d84179875a35da0b7cb0f121224340228317166904de59a8b251602139402881f307c61c9c539844d003201140df8ecd0192145c09b9317072605bc3c9887f1c062c9c2e185ab2196120c2428d0f079d05be0f98a730af20eb44188f23015e08349434137808a06fc76680c90a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec018822903c2003c008818304ff06bc72541e1806208a44848183806224440f08183026e00c4114800f00322c542b885b500321e6417f41e1806208a40c1800f0032143493e86ef1b963f7458941838306006413f81e102da2c6400c8ed7070507860188229154209fc1cc85710b6a006483c83f30f3245d441987e306c608a455088d3035e3bb400c806f01223d2c34381ef20120f4410f831101f607841d243f396c62abc1cd8b8516c62abc24e8b8e86c700c411481d684ff00c411483b1035e00642458363010629dc46983f302da09fa1f9c019158e00c4114907903ae02441f9449d8df64d9a1f9c1af04523bb47a581ef043e04fc88a9191121d0e663eb803087072e5480d8b8c86e31e4451a8e1885ff173c41a8e0d1f322b9a13fced71639081e52282fa8373366c1538d84830708fc2f582390bf61bac1af41638bde278416e413b89ca058a018c019037200c477e813b0ae6060a09dc0b9045e3b8c09d41ff89ca05ba0e5c2c50da9042e28b8564817306e405c80230b6a006408582ff006205d477e8371226a2fb441b8b5d00de07cc1f19107089a191c45682bb1549042e0dc80b9004606ec1f28703209a22e409d8ee31eea05240888141275600c40ff801101f61a7400c81cb0d66042c10388211729081e28b87030982153420c84db0bf242020ffc1b900623bf441a8e0d02ea2774064413b8372006409d8030830720dc7918182839700644108b9a837302e4022400f8a0e06e42af81b5001d06e60888eed0b7d060e8198af682770dc458240b982764d0405c822f037102e609d80b926820b1c1628707064a1c9c59281f307c611341d88019079e00c477e88371e4620c42b985b51a2a234c0c181ff1516068c42881cb00de22b43238fc883ff2a943c48b6121ba229c4568259028a1a420c1c3e30d0e1cb412c80e70ed504ee00c8b05006202e400c8b1d1dfa20d476d88330fc615cc0f385b50e423e844858ffd018e1ccc0b686d90d0a09fa065ce49027502e600c80310ae63bf441988370fba20c479180cb03e60f8c59287270e0e0c4422680b916d61bec7e386c90c8e0e6403782bb156d02e606581f30e4e02e49a0801907c6432c2d58b25089a00c477e8835158e24540c188cb10a5060e77e88351c1a170c7ac80c8819700645638031040e145c77e88350f2207fc1c185c300a2060c11783f310321274065890d21ca38dc3fa43f38b261c8449088b287071e4400c88c90bf9060e00c8ac7040e170c2868051030638dc914885d0985060e2868019158e081c77e88371e4620c441a87911066171c1f98b5d1f8e1b24759818316e507fe00c8ac7006223bc0ff822f12a107fe4778019158e3bf441a879103fe0e0c2fec62b16f50e0e3c88019158e24541f98b7483ff234c47783e50e0606ec00c8ac7040e3bf441a87910b6a17f41c18b7b156e079c3c481ff22ee2e324a8d37f0d66078a477d0e5230a41322fec8d300322b1c10383e50e0606ec77e88350f220fcc1c188ef163d0e0e45c807107060c8472a88bd063e07a448743f3a1f61c8406388190d0a243a103cefd106a1e4400c83f3040e17f2429c01910a62daa37fc3df208102e61f180b88c5718ac5ca419189ca0642190c3210dfd253e2f2825b129b1a5492648c5819e13e42b888c514f604e24a5c5ff128f3c6c839867d0ce20bca496c6d902da0d9a445c72d11164d02468c83710620e747e38647216d20662d988d08af30a3c2bc46dd829a1b72200c40112590bfe4ec881881ab0b4c17f4029805203521bac2a906e9249e30191ee81eb12cc07a472b8e562a021b9c57f06e5192e1f28926889f052c22742df855a192a0e4c4b905bd001e00381c89283021c7f3492d88363482494c2971681042e2d8810a924f06ec4d749218b824c1a3edc0190fb50fce31583f2923f1a5c075850d0e3d246e5b48019145123b60c7857d25161b6478988ec8b5f416c2d782c881970b4c065490d85a6243248cca7d003227e2489c59d1ed1243653b938692174c147d54909835e3d72421c843267a282a483c56723fd0f3e11f823d079e24b2481c23d21c2386a480c5b315b117f677e85fd106a2e7c48a808287e7020c0f383f291eb139478d42098af6027c466865f08e60822478c7430d8923be28b85b3155615b43c4857b16e523b658a89430e9d23ae33786c491cf0c0450e48e189f613e45c24689947a1e044fc449d8b664e1c46840d1a58220d440785b30d12034427c849d11a1232648a88c891bf1a2406985c10b9e20d44078edb093a448a465c861106e3c8c418872707c607cc539801902a60e7489a8ebf1f8e1b24425816d0db2191c0379267057622b455788cb1e2636442a98f1691bb081492c48d98b82461c96048d19f124b0220ac57b0829232e2e189a09193006458a48c794fe00644fd43a5973e2e345cd83a51729037e93591e701bd230600c8a0c917f006450448b5a4b61b423edc3970fb522ce4c6801912b122a64b1801912a922964c8801912b9227e0f484c090a306fc4284895821e26c2371c9790dc625fa445d03b2299221e9868f750d3a4072441c18f1f4521fe00c8a1290d31e0400c89ee90c704b40998c2a826304c463946e590a21b9242bc0191435214e48a8b629097032451d48458032282a421c019133d210600c89fc905700645084829888a) (ReplayFast.packedGroup 6 0xf5c29c40cf8dce499a041c5e50bda251a018c57125163334485401185ca3612007c019163a04dc00780310022008c0f9931b0106042c00c80cf0afa05f2067c91d12fe4c6c1f58998801f04dc0088031010615f428b81af001e16d400c80cf02420f3c01183e309aa03ec0bc84f30ba620cc41a8837107e204440788310ef21eec2b88163110e134409c8425050e158c0d58b6b16a22e541c888c5038a1c5c55b840303f506ae01880830afa16d4067817909e6174c4198811026e048426a80fb02c6003c00c83cf002204e4143888702fb079c5a4848d16c5058e0bc81370106004401181f30a2e00642c7847508ee16ac2e18b491ee22e5209cc887236a2d1c5b0848d1719033e09b80110062020c2be851700324db426a899912fe265407d92c1091a3dc441989850b1e20449868d17127d004601880830afa06bc0078019031e0f3c09b89cd26da13549a080fb017a004435781151e2e033c430883f0ef20bfc281891710ca236c7878599088d033e041813703e600c4393801102164db426a9341017a06bc1f18f8d139a003c00c83cf0afa26644498985132615c44308171106a20dc4b4891510621ecc7e48ac71322191c6be90f88023020c018813726da13549a080bd01f606bc3938f8d139a07cc0078019079e16d400880cf10c220cc408817102c605f409c8517155a071c645847517d20fca0bec083006204dc9b684d501f606bc43080cf02c6003c00c83cf139a4d0405e801102e220dc4068f8d031e15f47ca817d027300c4041813726da003c00c83cf050e135407d81af10c220cc408872707c6033c0b184f30f7627349a080bd002205c441f8779027105f6430883f0ef220dc41885710b6a00645b08fe1118a1b6478983f282c700c40d78083001e00641e78137139a4db426a9341017a00440b88163156105c62be87ff03163dea0b1c019010600c409b8f8d16ca218441f8779106e20c4067936d09aa03ec00783cf0f6623145c38287171d033e0418031026e4db426a80fb035e4d043938f8d03e6003c00c83cf031e26644c289950ae221844198837102220c41d2899126020a1c4b489931fc213ac46f912f0db22b1c34e84150e460b1c8c98f16810705f40b1813700624db426a80fb035e1c9c0078019079e07cc4e68f8d02e21abc78b85530aba3c2c2e290a122e6062c4308837107e20c43bc80cf01062d9c4628ab2819f06ac09b8031035e4db426a80fb02c605c43578f170aba3c2c2a9800f00320f3c4e6872703e6171485091730316218441b8831106a38342b886f51f1a033c55b923b155e409c7cf870f1746100c3d09314819f218441f8779106e20c42b88019019e2dac4628b94819f006436f8f9f06de033c7e041ab826e00c40d7936d09aa058c0b886af1e2e15747858553001e00641e789cd0e4e07cc2e290a122e6062c430883710621bd47c684f909f623840418b9501320d8a0b8c019163204dc018936d09aa4d04391805b06f206bc00c817124f62cec2a98b1d202207720b8c13700624db426a805b00a606ac0d78861106e20c44198811106a15c49a080bd0e0e0c447c689cd02c603ec39383e3003207843dd82c3156e48ec46b88d5204e4eec1b1870f0072101c0b8864908010b0e430883f0ef220dc40688310ae2003c00c83cf006206bc7ca836316d62e344628fc90afe0b0a1b1d3bb1f3e05b4709931483c32d945cd8ec1156106ae09b803110c220dc41885711f1a058c9b6801909f213cc0f0808316ca2e6c36f902727763f84201816d22962ac20b1c13700624db426a80fb0b8e0064446889112f20d8c4cc857110c214447c686df204e4eec4198835106e1c1c4c28403007205b40b8881110620c4437d8fe10e1e25a4303914b1322058c21c8649104a06ac20089950d5e3c2c2ae8f16880346d42c7847d08fe144a1f5c48d13090e9628b91b5191611d45f489928707042c2188fca86e30f7c1ed4363803225e44bf86e31da504e62da8019162e2c5454584f3019e1dd409c8fc105523d9a17fc57d0032139458980250836062c58a8a8b00ee4562161c647172a14249d742879f6a0a1a0f3c5b50e6105f600c8b1915ce05f458e413780322c14007c1e70b6a0064007813706c60b0c4478861273e20d41b8893085870e0c1b18137001e00c414382ff03ce00649cf888905850a1e2bf85090b86103c2998401097e4424292828687331c0c2b68b1e87070e0c1b181370062063c70c857100322c544a18050870700641b18031001e26642b888ec86df2d8c7f08aae86c7003c0f38c9320f60142161c01916a20fac5a44137826e44b40284137808a003c01885b5003204dc11f8239111e24bc2b7836f106a383480682c3031e24ca09bc1370062063c2be83630db24ea4789900486c73f7c0284163803222944bc89931d5a266209bc13705fe00642da89070ba220d43c889b7158e20dc40681e702c643bc0b68b13126a21bc36c92c91515058e00c816316290bfe00c800f12e5058e00c8907001e079c1d885b50916020c2e88835106e1e4441882ff20f62e344cc8b6b09f626dc3d98ac7156e1a5c126816305f6031c43b816d11564a3a17fc5b50ba220dc40688350f22003c1d88031035e006483d8939171a266427d89b7158e41241f28321049a01c44a7894a83c3417c83341839c8e21f41af400f8032)) (q (ReplayFast.packedGroup 6 0x85402085150136051413382cb16ae091c44ec92d0032003c44e80c8925b118c3208a4d149e26a451581fb1bc1190636f8a1685970d6c9429008842b043435e8239043e042416581110a1a19043b4859f094e0852320c239043e042416581110a1a165c25d821582ba08544968641057524b632484350dfa158a3b4d3a10c9b08e460081e912590b2e286911f0cbe23349d784b50946155c89b421f8c4608e410f88cd085623d210fc50d125e169434b8239043e1ac4423865515be19342ff80e30212055a10fc50d125e1da42d28239043e157c2b085ff01c604240ab8e0b11fe0b2c498c6b30c890b2e34b86230b5216942cd868d047217ec165421f8d2e188c2d28239043e19343598ade843f143449785a90b42190410f81090e7a089a497c5a50b36011c496c04f097d087e2d485a50b3608e41338c01057624b47238be3189222ec10f492d8472064409b90088c9b192421a864c9243181c221892888f711ec34d491f82b2484c0ab491d9d9e3dda1b1c2931a890b4e1698362888f4554223491585a646221e4c2d3079116be16985ae804f0b4c01344018802111a198c331088d0826104844686df0b4c1b7490f9f1e111a0b7c16f088d072e0e5844683ef07dc223417b82f6111a0f3c1e7088d243689084468107020c223470b8e16111a0e0c1c1088d081e103844683c30784223401f803e111a0b1c163088d06ae0d584468197032c22346ff85a61bfa485c2d320a924264a7844691170b4c4454907923e111a3eac2d30fa9240e1698b4a80130b4c00447e185a61f82477c2d3242923b61699224882f0b4c20b48e985a62fba470c2d3208d1cae3958446833b067422344dd89ba111a0ffc1ff088d237e6fb844691b74b2422341cd85a6073246bc2d31cf5235616989fe91a70b4c5b747738ee6111a468c2d3178d233e16990e290270b4c40948bb85a622ea465c8e9088d23261698a2e918b0b4c91448bd85a637521fdc2d307f522ae4558446916f0b4c45b43b7876e111a305c60b088d22e616993b2915f0b4c77948a59c72111a44fc2d31d2d224e1698fb291230b4c863488f85a62cea167c2d3059d223616990e491130b4c86547c98f92111a443c2d3222121de169910490df42ac22341d983b2111a42fcf7f088d217616992a890a70b4c42e40f385a603ca428d27b088d179e2f38446908f0b4c90b484185a6489a41cc2d323092086169903a901f0b4c71947fb85a641fa3fac2d3213d1fce169917e8fc70b4c82d47d785a6444a3ddc2d320551eae16988468f430b4c71a479f85a6217a3ccc2d31d5d1e261698e3a8ef70b4c71b477985a6388a177c2ef088d093e127844684b30964223426785a6099a174c2e9088d0bb6176844681db03b422342eb85d6111a163c2c7088d03960728446849b0934223426185a60982131c2d304c5097e169825e85930b4c164468f8d1e111a34bc697088d1a6e169869a81ef0b4c07b42fb85f6111a34cc699088d094612884468d2b1a54223425d84ba111a12dc25b088d0bc6178844681c3038422340e781ce111a162c2c5088d03ae07584468a6b1d0c66043638a6a0d8a2f8ca31062628a2217c5f120c210bc3bacd9f0e1a37322f8d0610be235da3b5c0e913b5160e72e85828a4349a43cf82e519b237042908dd28e63371c69b82e31b091c5e3d5824889cb342466e82e319d11006272840084ff139413f416f89ca05ba0e5c4e503950e0e27283828e1713949af470989ca45ca0b8c4e502e1058e27281628dd7139448140df89ca037a371c4e526f51a4627286908dab13943bd468789ca20e232ec4e50e1507a627281e88c93139445e462b89ca2502305c4e51d09145627285148bff139480b45fd89ca395a2fdc4e51e6917e627288ce8beb139484045eb89ca49fa2f3c4e524ed06f627281bc8b9b139474045bf89ca17322dbc4e50cb9164e2728f4a8b1f1394787458789ca38722c2c4e51c3515962728e1e8a9b13942ff45499a7215246c3453989ca227a299d1f90d8902fe53c801913e90096272855b00c63a0405f80248a4b04cc8e145138a5e17121c4c703047608fc1f281bb0711134647d8019115d127611e8239257a445422342f385e6348c223447f8b36453a23ec4e5047a4382022c045141111d648782f785ee111a17cccf7067a34320f5d3871a1207ac67142db85f20b6c22343b387a60c4c1d983ee88bf0f4c94a831307671fcc3fd87e31e0e0ecc2e84447940a006456344398b661c221d9c5870b0a0eca217c2d91ae235d43868d668837114c22f8562880f2e4c00c8a46880308f487f43ff8df2003c50443fda412006406d43f390822a2a1f5c00f0df10f5e1eb8125025a32521ebccbf026631d21e7c151028a0ffc28a43c9817a432c71185aa874b0b946404223844635da1b7c2e71d56348a09bc357026d009e0138d2286c73ecc53643318a1a2a72104c24d0f92082479340838bea020a17fc5b7125a406a0e5c1cb02df3874740802507920cb40b742c38116281a143c36702ca0d7a0fdc6fb106e435c46841f78bca09444a641e78b4e167425f82ef09790786255842e839707dc00d81ca838f179c198401f803e004c005801b02c507161988340835727340c7857d0a6e4ea41b383610b360ff412c81370c16058a0bec13706cd058e1ed92a6827301b4600413786aa) (ReplayFast.packedGroup 6 0xfba06dc12101b51a468cd82f28cf700bc490427f845209fa33cc3890f4119360a08dd6882f1a3c395440589d6193c202857121a108fe11f86cf0a990fd605e841686a30b641fa42fb85220d420ffc3db03fd0b9e17382fa85e34454178464197fa160660182d9184114ee3c48221098114e6090880a8a4700843e444bb82961392253ce5b122a1fcc26043efa65a0fba251cbf118420b8c60143d78fca1d3a093c3d7191a32d40938d7a8663016c23e4197832e0cc46388133194d0cc6096934c849f1c646758cab025230fa095c889101e44aa091c12318ca0cc40958c348263093c17d4123824604c2231cc6918ae0b8c6234447817a21dc3f14435801e28021f7c0b300ca30021e7c0570f5e16e21e6c5cd07990cc619889f318c90ede5db8a2718250cc64f98862865b0f8c4454327863a111a169c31d06b90b2e1d1839104ef2da40078a24848f265c007895a843f20840ac42158b1e4c8a054c4370151082e0e8822e83b323d43a241c1887a181c18d419d8d664132095c12d024e30b2091c12b024504c663c81350261065e6758c83024a32aa0c4c1871801054e28792f8824727cc63c8123192102e66db8d6b05b23602043c00f1419008611c850d0042021c34b890701d602e40ab818902a60acc348874306610626010850d010e03ac0ab819d045202e4483823903121a8434883e311950626043869701d6229423a80210a1a055c037819d04520484207808908c20edc0cb82c523f21d0c58f81890496283c6378d9d1a9e32f486c8d78832f00842868087114a103c1db80b9120e08e43a1869082a7143411c80130036038c695853902ae170c0cb40b9808e01040ab40878a1a008405c808702a61b1499f8aef10820acc0ad822903230fac37c8a0d1436210c50741538172021c2868239004203a407185ff0d4e0b349a087430e7e16fc3488585029616742d384bd0f120a0c1f58e55049636dc29a8c611ad6132c6c0408781d2038c25d84a70d6608e4311868d0b1e08842ff802102a6064439e80210a1a08e43b48015010e01b483a8b54832300842868239055a056c109873d0ed216ac13b851b0c91054e80f86908173008428681570172054c0c883f90f12065e04f8e468323214c3598aee82a7222428b85c309861a344298727102502e62868239004205641148157008201bc23a822110ba0ab40438b1f01720f4410990d31802065c0a984a30382064444b900883830b2c5ab81890c82286a0cbc5ad0b860b2c5ab846303121be42e8883f0ffa082c10683ee8313006400780c9036a27ac81c891a82a71cf43b440b9810e37c42c283cf041e434a010c1530b36008434b868d017208640cb87fb0311065e01081530172051411484b50b86447c2c08214817304240108697039a054c25d86230b86143411c80b922920574020851504ce0b2c0cb8b56836f19142a641979de2227205cc153004212ec34b86230a1a23bc0ae402182a6170c286823901720704010878909821dac42088f08043054c2e180b9021a07040cb85990b2e0444084823904aa094c2ff8c011bd606dc3f18475127a22ec25b8021223e160437190ad086a3edc15d41c182820fe423a87891c8e20841d441b58032003c5d041978172054c2ce850d11261304448861d036a1b1205cc1530b8604240868239114a03ac02786291c8e300405c824d075207641148197201208e46c886a7065a4aec23a40b98212043411c88a5009e30042ff81530b86391c07585ad0b36165c72d891108ea0b4c075847508c62294201850d0cfa0b1c362904d0c8e38943a081c11096087c7068523048e02e41054247947a2e844f587151235087e43588350ba22ad47e4891a83830064637824b1b2d054e0a9821f001a088412381c1114a03ac2d284831cb611d4169d2bb07c62e9a123c153043e0034110850d04721e2413184c10c3a0504362874313b5088631182630d2d087e2868153047204340f481091802013c02088a509821acc3268483125e057410c87fb0e89054e084810d0a1a08e40a9821f1802013c29c421f8472054c286821f0d8a195430e824705660424086800d04ce03ac46f82190441091e086810902a609341298239180207bc28e83c9049a11d40a081e2843f054c084810d0a1a08e410f8247049a09541298821180211d445d853b0a9a163c47a832705a61b5a29dc65525a5091e3558153048e169c0da8251049e08e42868109021a03ac3a1822182de21ba0dac10d0a1a08e444984c10a7205040da87430441091e28681c1112612f210fc109021a19ec33c876882a7087c2a986970a1a054c24d885d008224bc0ae821903131acc3a241538d7a0424086823904a63004169821f02a612e40a0911f036e062429d8580831306242c041b7830a41e20a9c50d02a608a48a441538212043411c825318021a5c0e6821f03de153c311850d036e15ec04f911f02ba0aec3e78219268223d413a89330032003c0648ba102a627aa0dbc21f04720424086825318020b4c0f78697039a188c2868247055a057410c858103224d040db83eb1267092c496cd8119320b5c6b542d386b636b480442478212043460085530aa21a34123819120120c9c2a686ab0c89091e2a985510a1a2f8c2d286b30c8a15ac324421f82121a5c0e68623021a143411c821f0ed2169c25384a305a6))) (q (q (ReplayFast.packedGroup 6 0xf621aec239047a0bca1adc5610aa61f5447081dc868733242488cc28673011c48541ed83da0d7402241c59086071402243338aa615742358fee862f08d412342f78b3234a217ac39b04ed0afe1d1838d07222a92132c435156908d69a784fb20c908ce05b80f683db0ce496a40ff98ae323c6c48d87196e0bd46c140f598ae0d8c6bb40df9b06315c6c389df1a89037634880c98cfa19c417940c5a412006407f40ad80b63002047c1ed0b8e16cc85487211066209c7d5879b0a8102260458c008097012c027851720d6023c110804b0a2e02b48d6808f0f12022417482390c52300c5d780c90c720312064cbf7051e0fca056c04b011e1e24044851720d608e428e870b01d612b42458c9718a2017c046822f0b4616842cf859717ce2f4c5df8bd717d62f6c14683b48113012c04787890a2e0222047c0dd0096013c28b906b0472167c28e85970192037c056865f0576116c04784c3016e300206fc0c901ba012c28b906b0472037c32f82ba81bf167c28e859708b6023c38584c281930374025851720d6167c2cb8423121e012c2ab8559015a0324498884e81bb145c025906b0aae153c15782ad1a3503260258789015a195c42740c58d6e48ca056c51717fa190421184be811341ac2cf8597121d012e6018c1100960a9c152828d183e2fdc31c8ba9175d012e06480f5049a02241ad8517046a10dc25e808901ea012c608801907d230645ef8c170c1a02b41328bb901ba0c5c18d80ab024230745e18503274502b65ef82e9015a19345fe84cb178502b65d78c4d17bd012e07a804b05ee2ff2025cc03182203240448355057e15642ad8233070a03d4126804b086e08e42ab854f18420bbc056846f08d21bc469282de815b0afc2ac855b070a168c2cf851d18be18e473180c501be02b2119c0f506662ff411982ef18410cce07a82f785d63082119c239019202241ad80f5049a08cc15f82f70aae153c91086c108d102b660c8bb9175e308c5e18035015a0a948f8921d18b508ce1198c110fb6300c2ee8517046b48ec6124233857e0bdc62f823308ca300c6088bb917ee308c60e828d0a4908ce6018bb917ee2ebc61180ad051e0efa07ac0f5011208cc3b58235177108ce2ac854f019202241ad82330aae11a423780f5097e2ff41568877046a0edc4274235907a300a119c0890096187432f826281eb022402584bd0472155c2a780f50c82468c05b86f70286053409c846f02ef0abc42040f581121dac064835506b608e428d8c19184a300c60583f70c221b1c07a884718be16dc1578baf1846198c5fb82330b7103d62ab854f08de03d42344089980603241998357066e10dc11c851d02ee0d0c5fe858b18a208d42c08089081a11945e78c191786308460e80390c1a24ac24890b50f79103611a823918a216045e78c19183e30446058bc3184200e430182a7125619a417d87bd0f722fdc3be87c305be0c1c0df8019266908d611c8c51046a0bbc4718847055a2f3c60c8c1f18162f0c5fb803907ee0584058840d0ec5162e2f080c886870d0c06443b78d6a19120bbc0c902ee0d0e1a187d282ef0324199854f0aae11ac23781770d7e19020bbc1771772189c11c82ef0d710cce6128c0318320ccc21b8bcf0b16241440087b9076e1bdc0a78bde8def08e428e85570a9e11ac234884701110ede11c85170aae153c4bc83b708d63074628812d17850ede28b897906860edc1808b18876f2ff406482390aae153c177825b184224ac35c8bc318a211ba1a1c4bd1895022604485e686671f4c064426592922ee2064c51704ca2f541a180410666221c12f885d01420edc29080c90e550ede1db8891111a2ed41a48bbc8de3168c2cf851d0112051c0628c008667146c28b83330c4e1bc2199cbd50686010428b83332572028437b858b10951bde45f83a318210cce1328bd50686010411c85170a3a11d437b808d18020b1419946f78aae153c1a192f308d22f7c0a8822e8687153c2ab846f0c3a2f5428d85170ab6384c37885170b161bdc4374333984a49f428e851b06660d0a448c3b717a20d24614488d8d0a0b941db8bcb0692302235cc6b90ca648ca1a1c343117d099602385570a9e0994237865f2651099624d84bd086e08e428d85170aae153c9798c5108d205348d18bfd19de09941418251055a1bc428b85570ab2156c2a78c1f18062234302927d117e0e8c4618e3117e922366138c290c1a2242132c5570a9e4bcc234814d097a011c8d18bfd0472314421b82650bc6300c902804704ca18044468bc291232f14446cbf7183e0a44718488b897e2ff243bcbbd176e1c345dd44bf97720b5c6014343979e30941a18c0a897b14242cf85570b2e153c25e84bf08d611a442382ee90df27a400c89a490d735c416b8d8690c70b5c6b64843868e0a1c0b2834100891fbe6b787ef1b09203e27c84f512b91c1638291af0c89202e57788af26811fee0c793be868f0d9c1a3804486bf0d7c02247f38e8a426c44646a19b761a846cb42cf859e16aa09cc55b0aae147409c42ab9b9a31a41558d9e8f43434c600476b8c46012c131476991120ef407c42c98cee188c34d40f99112223407c82c88e5722fc50f41c7824203ba006c25f04c200340e34719896633ba38ac1bd1f9a300236bc0b705991b3e1f1914c8d431c346da462b812618ac4ed43ef8476) (ReplayFast.packedGroup 6 0x197c1578e491aba37043618dc702ae10fc410863d1ba234643ac40d981ae31a404080cb08ea362400186470576036466481570a1e392419181e881b320843cf87e301b21b14771850723a1035e04080cb08ea32846c480030242027c15682b31c9235746e68dc101ae2f346648821028e1b1206bc0191a1205140a88cc901ae371a040c0cb194236240408c69055a0acc6ae8dcd098e03a666481451a110206126804504a204c46c4828300060484074830f0f8e1d746cf808104e23732040c257074e0202074cd9f049a0e8c02240cb819609340a980450746367a065c0cb0e9231a2065c0cb061a3702065c2ab04d2000c0908e49086e143c36280cb1b120a0c3cc80e900560cf2186c02f04d2373422182ab1b120a0c09080e90197032c66442ab84d236246cf83e91a1236dc0a788f084d3362414180030242197c42382af271a31a46ae8dc100ae00bc35b86c31ba2371c2dc843f0f5d060e35b8dd082a7000c0c18d8905060484187824d0f8e01143ae81530cbe0acc157938d18d235746cf8dc100ae00bc1c78b3882a736240908283061e1f1c3ae8183049a01140708251008e000c6e6822318d2054c12bc4370886107c6e042238f0a34220c1cd8906ba0a0c00181211a760bcc17380b70306373430482231d4a00b4634809b0a2a04fc3c284df0b91088e0c18dcd05e60b9c05b8d890006240c07b80cb18d20124664879903d337040c9c3751ba1060e17982e71a76362414180030242196c32f90571b82185401d8ea5120631a40658cc90d86371c21f80e9861a476462d40cb9b120a0c001812101d20c3c3e387a7019634ec173823122de3704634861f1b9a197c9c640cb81d236240908283061e1f1c3ae81830006312c1268045019605140a48c691b8e09c46e6844502a702041d38d9e819736240908283061e1f1c42681310006054c0658dc103261b0c35d81471b9a3744634844304ad064e6508dc702ba124c1598b85087a37320c1c1eb08e903a600180e908ea0bcc02388d681d336241418003024220846e880e91aba1d9c6348903028a051c17382b3043d03a607488210f3e1f8c06c8ee30b9103660a0814901b20b9a074c8211ba202f46c482830242026c63487671aba1e7c3f1806511ca047c2838d090d8a050415782e6800704842868dc7000634ec3e480e918d200b40c181930b9206fc6c482f30536193435b81e903d7050468441e99ba2332402a84cd00f61a8c3ac419380060b9a0c1c00305ce08140018d3b01d231a401687c90a1a371c0908d8905e6060c14d81411992015432686b71ba21334082876f0eda17643ae87c300f60c341d0822283071f2428682f302b60cb43f140e98006038e3a482e68007008407181931b12000c2e440e38042122c09081eb18d2038c3c48dc107f221042e48dcd037e0aac4a240e383d631a4010850d1b8e122c09082831b1209a42e481bf0006038c6e0843f128a02046e687590d6e0abc72e8dd10b723572071c50d047203a4071838b096e060c72387ff03d219021c5c3a90cbe49747209301030a3a3a0f4c7ff0e4e07a20c1c23920f226b46b18355030509a60f5850d184211d41fc871f0646439c02786c507524d5c2e183c883d700840f5809b0b9107ae020850d0e9214ea0c9c02104722294483824d03d6064c6e691ad0b86172469585371b5a063c0b58592832700840f58d8901d611d4452850d0242191c3628193199243648fd8d5c8327016c05e811f0b92064c29841eb9b1203ac650850d1b8e048463490e703d63734362844523aa17a46ae41eb83d61adc9ad8dd11aba09a42dc41eb851e0aa46ae935b1b99000e0df850d1b8e122c090804503d603ac3b98ca10506026c63482711b9a1114040875b0ebe1d943e5800300320c3a138c2830d6e0abc6e88d9f1aba33b402b838b167107ae0df850d091604844498271094e37041fc8c69050625140f54349876220e219ec42f0fae3362194ca0300322ab20dbc2ad0ab206da12fc787196d07ae20688931b7e126c6e6804704be0a0c6c383291b8a0cf40f581410296331c19d8c67005e24dc4048c5a867b126c2068dcd1b0e0b643a98d708653103424d8dcd1b0e0b646b88753081a053c68342679ac2353419e83491a9633441948dda83d7011c13385e50dae07aa363c4cf0e9d1ae611684e48caf08ac2724363a19e0d8a1afc34106bd12069c88481023519363cc86c48c8315f44f685fc815b00f405980ac8c4f44a4495461180b22ce22f0c22b004208ba2eec02d105116de2a9909681e712b402480f28b430dbc4f682e683d306c426881ad03d2312c0d98229217e167e1ec80b8864720844e042cf86463002083c77b059d04160828005020d1666179847511da2104313842e8b1721ac64f43a59a120e94674458186aa2f621a5c34b1a75087e10f86c48ab706242be82c28a9f00ac494454185a237cc89341b78aae146c0db45258d76052457744198832229225fc37905710ece2b983b284e3026c46a410180ae1ebc13840ab8156040225ecb1b08df003c5074189831a0622226c60d092e1a2c71f8002886b0e8c4b9440d808e187413343f7822e093c3a743bf8b1e1d121dbc3a3074e268a1dac3e912e504c60738130873741cc2264391817a02cc16d438d818238b21c2cd031a1630f46838ce906ea32a21b1c3d120e6)) (q (ReplayFast.packedGroup 6 0x36da01fcd890c62367c016836d23d236dc28c8cc8806700246c488471b9a00cc6cf803f0e1a374a01fc0090082211c6e68d9f055a357401f8cc900b611f400187d7110e0d5c80488b0807f18b400487630f621edc3e887f10e1a374c3eb888719b20cdc1ab8d9306d6058418c85df0d3d00ce6c4802d000603544b2402d9b120a0c0168c691b3e0a9c1468dcd0e6a3572016c0591b11002669d802d0066002401f8c6900b60b9c14183691b9a0a846cf403f85363622004c0431aba0b9c016800300ae248c9638c69001200fa02bcd09005a08440218d5d1a1200b41c882e705e600cc6108057007e1de456d88b880af31a402b87ec808700b417382f30066000c1bc804318d2015e280916e808700b400182f300660de426c82e711e61a744928dc10df2003c36193951b9a110c508403f85ce36240198d3b0b723a4c0554037895a012448540339a76367c01982991b1100ce01680d918d2367c0808d3b000600cc66c803705e600fc021861300ae09246e986151b8246b429585290b41010e06c8c69005a11646ae8d3b0f46397474d8526807f0bcc69d803319b200dc01680d918d2367c080805b1b8e000c6e686090c5a4d1c02287a90f5a0d9c3bf882f0ca210dc21e8dc100861894210904f08fa147c0df815f030100ce6cf80e31b9a03a43d182f301b231a401f802d0202016c22c847d1aba057c0b28d9306d62eac3d880330fa2176a074c0e31b9a0364634802d1b3e040472e84591aba011401f8d9f005a03a41ac8d93175a3622074c05b09a20a1c07440e3805a03646348d9f0202371c69d86470c1218b401987ad105e19443ba80e31ba500ce69d8245049200cc45d8ca08203016c69d81a7068a134466c803f02ca03a623e80ad05b5038e21b843d10fa370202bcd9f1a7608c480582431b823734927834508c2015a06cc07b1b11035e4449094810301243fa407b9b8e04d403e402d9a7633241738d8905e60204634802d0536035c6e384cd00f60cbc3e387c30f4e20b42eb91ca80f7362466480b700f6038c6cf407b9b8e133409480550d3a000c03d87590eda04141028977111244aa06bccc91b12020463481291a760a6c016805505ce035c0df807b0eb61e9406c80aa81c7000c0e188e119b103666c48cc9010231a4173800305e603cc6e083750d86373206bc003045e3422055c61f046237346d58dc0810336241738d3b0156035c029805f1aba0a148f087b10f4a02041188dc11a1236ac256845b2666113c6e68dd319b20d2c8cc4081807a020206bc0ab05ce00f417980b71b120d7469d80031802057c3618dcd053a03640528ddd037e370446482310f4a1f1418380191a12035c0e88cd881b30a743048003086e142422d91ef0fc2135c6e040d7806e1ea43bf817f068a367a055ccc91b12371c34e82e705e602ac7f6800312ed02ae05b82228103000c1b7407d80061d3a02bc87d19b100ee14d83f2806b2104174402b8c3208fa002c28f00ae190a001c003006a001401d866f0a65000e0018dc1005631a43618dcd0d7636246e88375199205246844035800637040158c69000a019466480350d86373435d81931b1100d6015800500ca36246e38cc900d6000c634803b006a1adc6e88f3300f900d66348dc11b8e10fc6e6846d05520ca2001c081000a00ec00180ab0a65000e0158c69010237346c482a9006a0014001812100a601940358069199203642878e491a760bcc01680d720ae179400982cc81b331a46e68d890552371c0658d3b05e619342ee40cb9c9241ac2db8e868157102401a4081800a00ec33786c3006a01246c486b71ba2371c0158c69000a08ec01d801500ca2ecc664807d899a2a4402cc2a51b3d00d601580050076016401a8dcd26b6055a02cc0030a1e392417340358c8e001401d80351992475436240359faa00ae01581511a1100ae015800500be00ec475402b800a017c01d91f8800b35740158c690e92000c6ae802b18d200146e08f6f1b9a3624148862f007604841738789237603a2002cd5d000a37340158c690076000c6c48291006a332409f8145028e328423a821f1b8e07042498019155d00d614886070c5e00ac634812100b21d8c3da87b70ee220bc328843d1b8e05340a88ca1021e02aa002cd5d005631a40018121000a34ec6c482f305ce0a1448191f7046100163618d5d005631a40908d89000a1d246504005908e371c24980350d6e3744002828d1b3d00168df8309000a3aec3e3402b80560a3c6c4402b8076000c090802b00fa10dc0408dc11c92032c6e684451b8e102417340cb800639249c682e68103048433d843f1b9a1b0c6e3402b80ae00bc016802b1b8234ec66c8e5b0f120d546cf8d931b120dac59c407d80ae00ec090807d0ec220bc0408dcd0cf60a2c49481011b8234ec302804f1ba61e548ce4081824236241e781828077000c09082831b12020469d82e70196373432d865f0d86415c6e38dc10c2a00ec06c8c69087e34240a08cc900aa316c38b875b1006102c28f83371b3e493c86d81a681b3020407140cb81020b9c3a486470196332404082e705e602dc6c4800318d2036432687990a1e37441ba8dc120ae179416640d9819633240408d3b005a362414180d784de402a065c08103d60b9a040c08101b23732040c0d718d2020406584751942362414180030242) (q (ReplayFast.packedGroup 6 0x180c05883ef007635141c38c56816335946c28283196e1d3c26782ad1a8a38c427884fb25f900fe35d800101d202c416c825f007e35ba058c0e90e861aec35b807b05061aac0158001049a01140588ba9099e03540828535076a32ea082c669099647041d18c5c81ab35ac1da8d66816302c46b88cb31a8235bc09690d8816311d40238283000219a40828d590162132c65840b185060354058812d060a0e8c6a64105820a3714663812d10aa394a082c0010cd2180c31782fb06a239f421b848b198a217c1a140e98d5e11d435b802b008e0fbc03d80ad80760aea03dc6af07e601ec8ea803b015a03a4154859081d303a414786b71ab503a635b8c66815b351462b86b7083901ee1f986ab00561adc35d807b1b0e02b46a282951aed02b63558ba90d8d01ee03d80ad0e9d03566588ba9186d02b614884cf015a2ea465840ad825a06e203dccc71b8a00fe096874e8077016c3f6872308e900ae06a807b000200ac06a80ad05ce00fc074860f0076332c65b8c370cca0a6c8e587a3105a259434f84cf0c5a1b0c66340ef92d20064336403b8056035405680e901de31ac01d8d8a81df00ac06a80ad01de040615183f281df03a436184cf01de315c632897712ca138c14484310cdd03be1f9829b053e35da074cd27195e311c094874e815b00ac056805f23f20402056c0ad01d2035468e8cb11a8a0a746ad86b70d8603bc6af89771ab1040690185f701e34c3434840e9805603a41f9407b8d5e01ec06e40e981d21adc07486c305ce00fc06a800101de03c46938d8b1b0a183c044848b09223dbc6c140f1850a32bc69e89771a6d03be173803f007a0354849820681d3465c6c382851a710356056802b01aa1abc8ea82e70fda0a2206ac0ad00560b9c179839101aa0a249ad82a281c7169482640d98e4e08da06ac35d0dba1fb49668bc10d8a245c32c8058815b00ac1f940ab8cca15da044c6650c622e24345407d8cb617ac1df4033825a13343fb830880570b9c01982f30056037403d86b700f901ee26a822d19d232a435d80c51a0a04b4454402b85ce0bcc05b8033005601f403d8aef267e0b442f6928e80fb1fb425f402b8d860bcc173803f06ba02dc32d803300f6016433185f30bd6413401580ab091607141418001066e022403e8d3c80b30b442c78f1680570b9c01f803300b2195432f865b05e602dc03d802b05a2198c14180010d8602b419b80891b9234f418b801900fa203c93a8a4280570b1c0158706815b4ad4728870705a10226000866505e602dc1418337011201f424580ab990a44cc36340899a4e34dc4bb8caf0fda0de4428407d8c1e47245cb405980660b9c01f807b05e602dc02c407b823608b41fe8ca880b30164168930d15de1c1c1bc932d09ba46ca02cc5ed0cfe41349474043939a022201fc2f3016e1e6446280030d7100ce01986af05ce0d74179803f00864c6c02c909b0aba1c0437e92d1265e1534444817a80b30b9c019803f05e61d0435780590b76138a02cc6af016e010c98d8aef0aa2157c2ab843100ce0ae4361822d07ed010e35786810b76138201fc2f3016e424c89940338d5e0b9c059803306ba0bcc01f931b082e010c9668f1702f6163a021d31b00ae010c15c40578e4e46941f192728087105c05986af0cb6163c3618f1725061204078403f85e60b9c05986af0d0200fc49188f327221b0c15c403f80660bcc95d86630bda08dc35782e709920454826828100b2012401e82b900ae1abc1418001007e010c09a874d048d01661ae8709040e07bc08592b31085015e3618c651b9235641a68d8480870d94693403f98d6313c6238c5718c612441c9403385ce00b43f182f2805b02cc3578003250603ba001cf17065a0d6c117400180fa00046e886bb0005002602380ed10420bca001c0011ba236246e38133194204b4664813518d234241ee8db706ba02b40018c2104162324117822d1b3e40241f486b71b9a0a9c13280a109b608d436886a90d5a1b4c2a6825116660df415b400180021a740198c690d8a002401682b307e500ce6c4807b000300240018d89000231a4684807d025e04a46508cc9016600fc0218d5d055e00cc0328d9f1b9a36dc1f4862d00ae0ba427e8d730f8619ac1bf4057801200fc0218d5d055e37340008c691b1201f40948cc9025e32840168003067200dc2458dc11eaa181c2218478808700046348d8900fa04bc65081291992002402380030fea36240008c69001201f40978ca105d235cc016871c807f00b41f940338a961b6c23a40018012362401680331ae6010c6ae8001056637346cf803f0b0609343e18045074613f201fc009006611d401f800300821fd2000c0431aba00fc02d8d89006635cc335847500120104016800305fa0da421b845b1b9a3704303800105f6122c19c4043801208e40198475007e02b4020800318420ab416f92930afe010a01fc0331ae60024020802d00063324058803f1aba0ab49498793086e116c6e68dc10c0e47bc42487b90b3247c201fccc91ae619ac01686310932478a019c03300ae00fc6ae405780120ba465080411b1200b40018c21055a017c16f92930f2615fc21b845b1b9a370430391ef105e1f343198cc908fa010e0d6893a807f002401982e9194236240168631007e2164664403f806600fc72e87c31b12367c01685191c9e) (ReplayFast.packedGroup 6 0x16ac35d84750e7a1ce43f9402183d2224c0d3804f047207040da8747007e008408a84750456247c04d80bd0716391c2e18537031e1ffc0838dad02d6009201fc1b5007e08b41d2403f838200fc1d4800283d306d417341c1836a1e240e084ab05cd07063c481b50382070e17387df0f9d07063c481b505e21d1c0dcc72710a506d625b84b9036a06e469581c10f12070a0e6c23b04f206f42b641c1897212b40e086290c36193417941c38ef20bca0e0c4b9036a12b40e0835d039906e60dc87890c5208e40da81c3039b195447a41c3836a12e425681c18e761b120dcc4b900920dba0dac4b90e26128c0d3c5170096391a04ec09d0305069645683f283170a4c1528d4683030cec0bfc46d030505f636287430b3d0286050818282f709341f941318f06000a015c1f307be3bda013c8a707e5000e0018183004e00ac1f984bd0aea193c09881a5123504c625e8019030615d401583f30756009c00183b1026228ac03d8ae8826312f400c802b07e6060c32785750756000c1e98fc910e221cc78387fd17e647341f681311492148c4af4131830612f42ba802b07e6000c1e983ab15d100ae0138003030600ac1ff8575059605ec09882770df6206c1c085c1147905ee01583ff004e060c2ba8003003205ec896845f145505ee00c8a4f0fce246a08bc2cb225a006451583b3135100ae01583d1004e060c2ba84bd0df20064505817f1435033612682bc80e31b0419d403387620642015c02700060ec401581af00f6009c0448d968057009c00183b10056022403d8d968057000c1d8802700564e9401980cd13c2060c89f908500f64a3c6da8db1049a10f403886c11b6503360018027076200ac03d86a08067060c2ba857d031e09fc3ff818b0116161401986d902fa0d82019c3b1006604c44b9928b147a10ec06380cd030100ce00c803312364a2c515403387a6069a015c4d105061b0c35b86bd022e0bcc015862b00f639fc2d78db31b7236040198cc0822f0934038c07b0b5e02e2013c003076206ec1f2811700e206d40134071963e05ec00183b100e249c431c8f830d2101c60bd83f300e2361c69c82991b3905ee03883890e062c7c325817b032749c45f286390c3a15320bdcc1f07e606ec2b6854503aa23fa08bc07100060ec41ff8023209a05ec0ce86bb0d6e000406e8dc5004239246df8491022e101c896885680e3060c001838907ca06ec1d886470c9e0fcc0138023209a05ec0ce86bb0c56037419d80211c91009e1c481bb07ca0c8403887031caa40dc18f81930372009c6d68255085e23d40ce4027871206ec1f2832100e21c0c72a9037063e064c0dc9115004e1b543248cee8373093430582f2836b0c8432e40af815e21120d3c3971b2d06960578e272529000e25e80191436000c37c412d84b20b9a043c8c11609000e0078a0d08de021c001803f8d6600fa001c3e30005021e2d9800f0b8e060c043936d025a13bc8d5899f106620dc4188f23034a1a74396930d0a4a282c60d8d7e834b204421384ef001e171c93086f30b1203ec44c8f75141504b600783e3157a2852001c8c126822bbc001823d025a19dc176869500b2085436080bd0fca22ca0c9c6eb001615020c1c82b16250606126890c82ff0e5c574417ba09a067401f41619b0a315c21f8d8282bf125c0a9c443193d051e6318497185d04ce62b859118cd04c60da8a3e825b202c429412b85ba071208dc68108e90456173811508e902c617286c31b0e0b9c2878e491b0602c4095801902362902095c0b105ca1b0c6c382e70a1e39246c18b850237110c62b8151074902c6173848b092a02c48af8010822f28dc0078406822b0574423821e821707341669147008a0b9c1a381a5068104160d88e6681df06b40c281dc81d3084c83440d9845a4e1206ac22b270902c624b82e51b0502b61728000802300040088c9c814b327c1728d8681131be4007820c80a70bc425982f280770dec0f6402d8866158c0348644801b4a342a64003801a00fc01d80bd0002045c96680530006362c6a2866501ea15a2001c03f007602f4966811700a6046c2648001000631ac627878f051a0222001c03f007602f4001811700a600ac08d802d00020294058878f015a321a058cca3015b04bc07740a5807e00ec14782a51a9902266d08d771a9a122462e400d805600fc01d800310f60364000904d014a3c5c38387010dfa36b40558045001a396c8e38267057e10049288da10c020222055c0571762096c20040a581b200fc826803b000601ec25e80190cda360410c8ce880af1f6c17a8264807703640329273209a015c14085ed2575000e141803f017a00ac000803b05660294001811b005a02ac056824d086a0112056c6c30255000e000803f050600ac01d82b3014a000c02284350ea602ae36185ca805b0ba40168796814b36846a680ab18b9000e06c803f0cbe00ac15980bd049a094c3f18003111e0f8c38381f3246e154c3618dad026e172c9ab852112f100ee06c803f017a00ac11c86c50576010401d805b259a140c28084d90e1202948268e490a3a07bc2d580ad1b5a059406a87e3049a02c206acf170aa62282058d379257502b65d285c480f70fac125403f8d5e01ec35b803f01620de405640b180561aec01f845707ad00fe35d86b700f61abc015800108ea011c01f8d871b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c247801909de2862055c183014a03d4141800101561b0c35b816105c60b6409d80bb018236f46e18d350cca0abc6ab848f09d213bc59340c1814a10fc625873081770b8c14180b1988e0abc09f8141187902ae05281810286053c35d8384814b029405d800103de0304055818301ae0fe405886c302a6326a06bc0ab0306030405d800103de00440b0843f05ca326a055c0bb05ce030411b81810c3a029423a815701ae197c739826104c611d405e82e7059a1f8c91c85f30dfe02aa06bc82101ad030605281970a1e065c05d82e70f1202940ab865f0181065e05d82e70042392205dc19705e202ec11f923d047e060c0cb82350b1607ec0e68443046108fe05d82378a1e029211ac6bf017508ce3298182846330bc16b8c52839b218c64d40bb8d7a065c1788623039a06048358e490af6087c3c4889308e2157c3ff888b014a055c2db8eff1dbe0a0c0ae869b0ce2059c05d822b13760e6a05dc0bb0422047a10fc59b0ce611ea0e6c0210301065e35e80a50d82065a052c74f04620292097c12f1901029623a80a50e9e044c2e5850106f20732052c23305ce11d4000874f043e044c2e586c3039a02941bc8503046907360e68001043e172c3618167052e029211ac1831c9207ec221812f193508ce3a782318d82172a10fc5cb03de1b0400042178002118c16c91a318a5081e090818119de1c64284800103060b8c16c8207042d08762848182843730f468384431a0507ee62b81fb1b0d081e103875318a5081e3a98d71088635b20f7cc5705ca30ba0e6cc4f1a8a04bc643419782ae22bc060416785760fca09fcc4f18d631942ca8c36827305640cb874e81eb04841f9813f0282052c0a7821b000207bc2a28841006a02e435b813901ea059c62b8cb70462359207acc5d1976015407a416787560a9461b862718a504e66358d8b054a368205cc0b91b09040e1d783ab139503d665d8d670206368205ccc65054a366a025c10b09ea1be201cc13f0282052c0f7804707e61514420803501d6012c07a814f040e086c00081210d6e042c24881390c3a198405c843708ba00e209cc89b0ca60b0442f80191aae370c2bc8c6281730fcc09f814b043600040a781ef0096081c2a2884101d600d40a081210d6e042c248839f06c218741ae8661086e02e409c80398072370a09cc14101c2011c0a5813908a238943718167045649bc2f340b98c3a0874330404b83de04fc0a583f30a8a0e7c1b0884101d600d430e821b06ba053c31c80b90d6e0734025821d8ac2087419941cd827e052c1f9854503de050410d86b706ba02e431c803510821874000814f024215fc22e88f5039a1b9462e8d9b043e36820e6c37b20e5012e42080e1008e012c0e64039843e318c61b8c390c1a124401c83c6843f199410f8223198608c602a8102844718342488805126d087e6b6881d19650876025861d20d63a9c22e8f1105ee163a0f7c13f07e6052c0f7421b91c61af415141ef9f1607bc4e98c5683df0a9414c8c46827f0fcc674813f11c61af40f7413f99d20fcc10d8c3d029a04fc3628d07052247ec66f413f843630f41f986b71a1604fc01a87351a7d04fe0008665029a341409f8ca903c6338c0758e9f1ede1f0468187550ea1086e67483f300de0aa41478d0719be18e43618e6302b5085e2318549088634d210ac79d1ab5083611982f284170a9c14a8d44841336742c68d76840f366c0c58c6483f7110c6c141f585120fca0f7c86719b907ae6cc8d9b087a36720f4cd851b0e10f46c140718d7a01c20e0cc6b1b86110c6e741bd989e355c2218d5a8373143c0c141b58852060a0c9c0210d2d061e896804482fb063c985416ba61605b40c793bb0f7d04ee6b68d6f087e10f46298d71108e1af417940cba23e027c32f850f04120aec15e813b004211cc10b80ca82771eec010911e826f0ddc302854e822b420c0c1410b90fe2c5206cc3b10d210306362882108e902e6157819280f7310c15c83f280db2fe41f9403f830e170c0c4870b1c8500963cc82f2804300842d1859d00da00943c4807b05ce0bcc25680b5007e179435386c524e2103c95980f902160f043d5407b80da00943c4802109721a3401f82f080db0d7425c849c804b00842d485a70b461674012868d0d4e1a0c07c80250d1a1a9c1d48183004216a42d38683018217cc2f285a30b3a07cc1e083bd03ea17d43a285750ac201b44498e4702e208ac1d2875311ba231c48c8d01258222540fd8a7480db0b9c35c80490a2a10841af86ed0ffe195a012c0210b52168c2ce80250d2618a440982f2804b008401f8025009212b425c80b505e6224c03686b71b221d0c05c80d900f60c941e2407b80f605f206cc1bd064101b6010803f004a12e41798893016a12b4024858f0b521b141d4874505660abc32a8e470a9a1b9c33390430ad604dc60085510aaa0874036403f8b52168c2ce8812804b163c01085a908ea0bc425586bd0d66013c3a28025057600fc06c80d5123e019405d813b239e41bc785403f8b52000c826880b03de07c47478e41032100962d180250006086c20d402581b2026c06a4021836a070401086210d661af424e803f004a23d4393873d037224b408a82ad0e0a041a08ac92d057609d4083c07b07b100fe0da8021038606e488a4025834e1f3a010c1b503d2069c01084a9093e) (ReplayFast.packedGroup 6 0x30f209cc4fb0df1024e26980e7012503de17984b905e1024e0ae809f0126134a079c03507e502a61ae88f5251a163a01ac03504121af423a80c704161adc32380510df215c47d58835106e1e444188fc9015200643c08a0b163e27ba054ca0f15ee43ec051d30d010d00d601a8c3d0416337c1478ce8806b00d41058d3e80bb02dc8f54035841600d402e8bd317ae0a345ed40358506082401a92f30082187407b88230bda1b0c09c805b066202f405489cd05a101761418209006a0104979861d014601740c283310d8604e202ec209050602a402e8214814708249798283006a211c0208d9501ea03cc09c805b06620614051810319ce33f467c8c7f19f6183418d878b0032201c1854185830a06b40ed4215a21e208a105c20904160854361820e842b0b54104420f849e056a106c6bd09c9082e1418735041333a467b82a71a0d081e075818304560572102c18d121a03020c9c21d0d8a064c0bf40378e8e00dc34b41ef836a3c2a0e6c7030e29072602f80a68387035c43641238e96158c053812281570f940559072837306340bf41b389ce476c41b88310f6606320bec57d02f9067e075815c82af03140ab412182423392053c121014d028e09080a28233048408c419d824208b20cbc121045d05760ae874e82b305643a7415b82b61d3a094c1290e9d025604a874e831b06e43a7409f813e1d3a04ec09d0e9d03ae075874e830714343a741798a0e1d3a0a4c1490e9d053e0a7874e828305043a7415182a21d3a0a6c14d0e9d024e049874e821b04343a7411182221d3a084c1090e9d0386070874e81cf039c3a7414b82961d3a042c0850e9d05de114874e812302443a74145828a1d3a02cc23d00b105ce1e88362800f003c003417185920baa053c437014d05be21b842082c311c40c1415788d2060a0a9c46b0305050e2818182827f116c0c1413b881e060a09ac413030504a62858182812b02540c1412388a6060a08ac4510305043e32f8182813f027c0c141018822060a07ec659030503de233818281eb11840c140f388ca060a046c08d0305026604c818281a715ec0c140cf885a060a062c42b0305026e268854c808f011c4d840739f9e15cc0d183950ead001e039801915ee001c022848d00a1001e028801914ba07940398af7035223ec39380cf000e27340c7809b0ae24b049928833106e047440888311ff60f4400f80d321361a743578d910012031420c86e90216105408a40d381f615842ae817107e61ecc7e481830c8e1e0c1b980c4800f00640398a5d11fa23e457b83b113963bf441b8f23106220cc3ee87eb035216d479288dd02e61d3c07e800680e7014496088371e4603cc04d801901a62b9c18e8f8d139623747d787eb033e1d3c1e880fb241201cc4da903507e6060c282832681a7006419b88170072272a04dc051000a006447d81e50ae223643f48e690e9e031c069816d11ba043c042809b01222c540a885cd0b8614ec01b81c3277d03ce00c8a5c8107020c34840e38c161b1206fc09b0e9d035e36f805080730114028912d160a014496088350fb20114370820501ae4c3435b86b30072014458c9263141d00e698686a707c21c0c01185170afa350c75b831101be05b40c680e30072058c082874b00f5038e120835281bf15f428b81b3062a301206bc051008a123457b40cb824603060ab874e8177326c69a82e11b0502d6107821104261612056cc9b015a360a058cd87015a327a028c0511435000e00186af01c62192055c3e5037624241908d90814b082410582151b0d025e6208cad19e102062bf818280ff0f6c0b74071857a040202ac9f1003229d2023c0191339009e15b802680870b9c179804308c602dc25d87d4808701bc002403985e61b5c1734037804226fa017c097008500260bc8a14800b02940028009009212e40e484230a2e15ec67788d311a203dc46b80b5005e00dc4fb855f043e227c295852d00720d1c24d9375045606740658584806f02940028009097233bc0e484230af6233407a402f8d820012012cb990032292a004c009000a01c488e81828013001400486bd0301002600287190149001601b8005014a00bc023817703f600940c140058012001405284ad19dd00de052802f008e05dc00480050e9e081c01b84ad01e6097c0948216808f02940028cef014a002425680050e9e122c36180a5040e037a017c009000a1d3c05282f301e600bc3618206805f0bcc052802f0f32362c004800501e6360c69380b708c6128c0008cef11d2238425883f519a632dc02a804703f61524151807f124d011e3618008805f0a2415a83f2804b029400480050a1233ba004c0050e9e0294267802519de1fd400484ff07f5009605280050e9e133c0598183004a233c3984025800a00943a780a5099e02cc09a88cf08c500963a784cf014a02040b04005804a008405280f5223e0012012c0ab014a00bc01286c50cbe03d2012c0a5004a00bc05580a5008e02c48358789112615ec32f88cd0d8a157c3ff857b119a157c3dd88d701ee08ac05a8743044d02c60c0911f108102ae286850f005f029400280491c920832002c183014a03d41418001015614340c081610d6e0b8c058800105c6060c1418121017610fc0178dc90e620abc6cd8d590ece0eb400240bb83060a0c0908dbd1b8634d433282af1aae)) (q (ReplayFast.packedGroup 6 0xd5c8044019847200ac02b808d01ea027409f824d00320bbc3858629009e03340d381ad02461cfc36240198056015c04e813f003218a402780cd049a069c11c82210986120c2428031035a163c0914057803218a4027816f0a6e1b64126802b034e100c1f980510c9e02a407580ef0186015c24282210306130a061c64f0aea01bc36884250896203441b80c281df15d437a870f10e23c1c061d2c10df102a61f98629009e193c2ba80cd034e029c3a586f502a61c3a015c0190c52013c066824d034e08e41108129005605bc06180ef0e1630041c68474805704a4126804f044218a4066802b034e08e410e80a90d6e04540b084750abe033c075871303be02d40ce40a9843a04a4126804f044200640158629034e08e40c9823302361c7c17485fd01523a9a08dc1a70e26046c2d54129809e18a40668239038a04a40b7873b032608cc47a4129831e075c0ee81af0339049e5d28c00822b0ba48ee80ca8033093401584a9096e12d42e1801908ea172c8d686c523ba1f9200cc629009e05bc1f980cd034e027423a8019019647740df81770326045449f83e7020e35546c0828f18c1021623a80bd0195015e314804f019a061402b402b82522734126804f044200ac02b80e5058a11d202bc629009e033411c8c010362077c0188f5d02dd00ae126804f044204a431480cd010a1c9c0d3819d03e61c4c23a802b0952344a015c02b139a058c1988057024d058e0b182190195058e0d781f3246e0772094c085049a0fcc086c197006902161268085021a0514079410d825203ac126804f010a088423a82c503061c9c11c815d021a30044dd8ba6821b04a4042810d040d04a612680eb010a013c1108475058e18a40d38239019a273423e858f07750216393824d009e18a40d3823907e6021409484a9093e073c0b785ab03e61734061822b187a01e40ba40c3809e18a406681b11bf50216075824d009e056406082210e3e17840758727009e18a40d38239013a2734042816f02c630040e885c301860ef20e8c3cd21a60b3a0e7c15101e507160758183006d070e1818098837f475440f935b0d8900e602283a30df200e452e418b980e18dc31a86550c721b441f9818b18b106d663084431b61001e0008c7719861994003401d803a0462003c007089906ce00383b681ff001c07f41a9800e17c206dc00701b5067e00386888053001c014419b800e282a0bac007133d05b60038a1682d7001c4f7414384a20b9a078c5ef0bc613440788d910d8903c62f785ed0caa1adc8538143073e03c40e24143828613020aac19d1a090096278802482a721c478391cd0df1050e72d82e6825b065c682411d9fea17e206bc0070e56065c1db8cf6819b02042be816e8173041436182ba8133001c5074031813200c2048c55f039e0582036c0e7025900c60468c00803302740cf400f833a0272003c00f00322c6c4e580b9162a01b458c857d00a2001c018808680db006425e8a5d1636171c00789cb0a22159c6f08833106e20c40cd804500da15540a1808080db006458d84bd14ba033400789cb00a201b457b8de1106e20c441985670a22171c06b8ecb204e0fcc0a980a080db006458d84bd14ba03346f088350f22003c4e5806d018e488c39b81fc80db014400c8b1b097a02e458a80cd1bc220d4706800f139601b40ce8dee80db066c02280df07e6047401a8091010a037c268815103a20514260806d02aa098c0f3881524161e820aac36705a61b64702808680db178c30b862300d9033600c84bd019a067458d800f139605540e140cd803212f458d8de1106e20c441985670a22171c00789cb14ba03342aa8081033601140a1c0d7123a054c0a18af682a706a437d903f1049050e772808720f60142066c019163602e458a80cd00322c6c2b38b1d107601140028de1106e20c405c800f1396070c0b5816d02862bdc3d983f2819b04a400280eb019a006458e811d8806409a066c697098102e60078019139612f452e8b1b0172139c27c84f509d602740408009036a054c2018861037e2c6481380508173006425e8a5d03ca2c6c2da800f1396174c4198835023a1e4405c83f3019a2c64003857d010e423c9cf906302da037c9858af6819b006425e8a5d03ca2c6c2da85d3106a1e444d380b907e6383400789cb019a3e64022824d05fe02040508c65028605b47b6818c819b01bc00c8b1b01720fcc2da84bd0ba620d43c88a5d033603340224143849a4c2c5c181dc819b147c0f2908f134e05b445580cc8173006458d85b5097a174c41b8831106a1e4452e800f139605d40378143211e05b40df8b190ace02e457b8a7b0366361205cd30b010202e42028179001106fe41a8edb1066047400c8007010e418c57b817d163a43b4022414382ea006458d85b5097a174c4198811023a29740f2819d09da01dc6828143001105d600c84bd02ea067401a41758032003c4e581751a0a0a0c6328c1d039e075449d8d9b1b0a0a346ac417580322c6c2da85d3106e20340c681790012193c352400f8df205d41f9800f037e0806115803482eb1be40df800f04563bf441a87910ae616d4007801914ba07947348e0f040205b40ba8b19018e01140038087163a3e7494586850db20e9446d42158c4623ba0cfc129033d009627d802484170ec448642098956134a097cce9025e) (ReplayFast.packedGroup 6 0x214a075d031010d038e7c6808681ab3dd404340c78cf2021a05dcf17010d02de1d8885a815b161c04340a7876237ca04ac3b103f10246393808680fb07cc043406787620b42031c3cb010d0186195808680b3488c01a4017806e087402680170d32050c1f980770a0201640e1847500fa315a02cc04d002e1a64173804d002e09441f9825d0c3a00dc10e8113003b072405240178a02005c02680370d2e11d4097807d003900b66f586cf00c6046200ecca919d204946404017806e06740cb804d0152005c280801d043a1a5c36186bb122611d4577871b02e61a043a084c50b2e16b401686d1022500b60ce8aef267e11d40cb81af0aa2019c0168061022500b60438051033a17b401680590016024426e80451f0212f2048c3f3014e01dc099401d8b521cf438d40178a0200dc135804d0152005c10e86970d861aec392847520e60efc05d82c7020e025200bc017003901360028091008208e401b80b100de139c05b819d032e06bc02680ad018e071c45d80130b0a0f4409e80990eee1fe41f840b186020262056c6c108e9013601b8091108e06740cb81af015a12bc10a86770c461ad40db804c815b00dc0cb88b70a0201f40108889033a06bc48980ad098a089c2d683d10122211c0588037043a110437c88e7013102ee01b850100f9013644480f90ed20f0c0f984470099024602988b7012102de05b86c1074902de01b81c7016e12cc0f14095836a36d201bc18301c6127401b809b00421304349868d012a1acc1df409581c6026c01084c1017602541f183e501d6214c35e82f1042a037c04481ea80b7016c0a28109228a300205dc09501c6026c01084c1236202ec002821501be08ac06a88af02b10256071809501371a5c04d40eb818208640ae40e9858e021a04ac0e30042130404a86bd05e206e43598853115e0274577822b02b102560718021236202540dc809f0a75038e07580e302960012071c0e301d603a40ad8847041903a607588bb0009038e0758021000a052c07480e3000903a62ea809e8137026c26040e3829603ca05dd18d017610f48c54095812a04d40bf40d3833a083a067c09f018103362c781d88197188430d86c4815f1cb404340a9815e1b0405440c59dc6021a05ec2f307721a4205ac06500f502be024818c809b0ef47b94049801e0784007804d0092024636082e6809b013400784d30c4a0d1a026c04d012202a402680af1ffe024400782e7029a01c2057c00f03c102a600781e100b9026e00782e681231884104405d85ce0bcc024805c80fb02f401fc05b0231003e0078045007e18a40d980911ca2363c03e8707206e021c0d48313022e2bda048c0450366014402286e11b45021602880450d76008c987904d010e08ac896819e80fb08ac67b404f833a02d42d5403f801e024401f849f095212b42558629009e396c0d382390306087423a816f0aea014402286e1004616ac1c6807d0b9a0624600808703424024390819d1202067a03ec08b025e06741088112807f02440078051008a18a402780cd1cb6069c11c808501521b84057816f0b863d4401f808b00fa1b1439f809b07760414075906d012d01f60078e5b012218a402780af02de08e405480851ea200fc04585c301e203340d382c311ea1adc04d82e901d61294389893d033a03a403e409b8136032c37e83ba815f003c72d810f001e396c0508091027602a407880850c52013c06681a704720584067819311ea364478c87430b0202bc98587130396045423a40a98d2e0242042c0910d2e003c3148ea90dde1b343658dad001e024407880a90c52013c0668e5b034e02141dd80cb099e03aa042c239010a03ac072870b023a40240ce408584721c7c0428126815302440078e5b009e069c11c80df01521b4445a83830339026e078809b098502be38f81690e15026e241809a812302bc0078e5b0c52013c26980a100a2011406686e1018a0e8c08780911b46385c0ee4091835e02440ce818c818b003c02880451cb618a402784d30142033411c86f9225a12340438af72616385c39480c5021e0aea062c27304ea1734200856506f607fa057c00f008a28cc04c40a9801e011472d840300de037c05080510152139c37c91cd0ade20dc418880d0892151c7a080988153037c050805782723412015c3ab060635da00cc6f915ee15c443a92c0801f015c00c906b0c52013c269800f0c8e03d40be805101321be42b892c1106e20c4057400f849a03cc0158057003241ac314804f09a6034c12681a7001e05f413c81a4805700648358057031e18a402784d301a609340d38239035e0314373852b0056076c0ee803102ee3dbc8e2812303e202a436286750b1d031600c906b00ae06bc0c78629009e134c06980e3018a03d40ee40e380ae06bc00c906b031e18a402784d301a6076a062c01920d618a402784d301a6015c0d7818f018a47140ee40c580ae05dc00c906b035e063c314804f09a6034c12681a7018a038c369836081c7013c0d3812303b9031611c811b0ac603146c880e2823708e42c7873f0d1e1b12077c3e3010d030e38380868153385431d854c80af00648358629009e134c069824d034e0fcc02b82010152064410040a983760e6202bc24d07e600d411c822b03e60f8c85e8727064a36449a0801f058e016200cc0190bc20934079402ba596))) (q (q (ReplayFast.packedGroup 6 0x1be400983f3002b09340c340138c8e014458f80188017014400086bd0d861adc1158013002a0264028816b07aa1be421c800b02f600e200ac0d905ce121c0a084e0802702640b5800d02161be4004847709d6306c047400780021adc35e8639000e09ec00a83d100250056003800b07e5004e31c823b20e6020c30e88f48017026437c83ab0ae22ba4028400780021af40068001055e002c158810f0252001c17382f301b2039c07085f30cfe134c009801500d609cc0348335025607b428980d90be60cd40f6812b020e000417382f30cfe198c07a80e1002e05dc0e9809504da03d46ff4017829e08ac00b8c4518ba16ac1098da91b4e088c6d24013821e18e43c68281055e08ec32e9073039a08ac0e9803a800f08ec0008179000e050407386bd0d6e13845d98487002a0364157866e80171ac406e40078c72001c73192050181001e15782b100490006000800702960b9c3598007002600040a5800b004d004e000800702960b9c178813f00361274011860b0a86011451690a7067d002e17382f1027e004c34a868f093a17bc28d8281240a037c066801b00161cf4744803b071a0d7c2978194800f01c4000c001001e060400380450043008402840078472008c12685ef07e62ea40524001801e05440c6814f02921b0435d800d0382042c0fd8001000e051c0af8dbf19360aa455c8028804b082c06040238046052c23a868500a21c8440c86f880470494011867d0a9a18fc012824d014a0fca012c6b301b9008e0068023028a054407a86c509c21a1402887210216002404c85bd08ee1ccc43c888124be3c1c0b581770df23f3c0ba4023804a00c4006802f0056008c092806d0d8a134c0bc814f05ce09341f980b702161be40048c31080a01e40b6817d02e900be01783f3049a00c4362814f05cd00c655d91010d820302017c64f005706340dc86c5001e44040a9402380f6047400782eb03721b140a48022804b029c08a80e10d760302011c0ff038206f40b3800721b20a3c6334021a25a1be200bcb9113960e7457b4011801a1fbc8c68171002100360068021002e026a006c00d0056008434b835d004603940768037005e00fc01287430086028401883f31be20162021c1970b7e036c654402f8d5e008a006c0230d5e0084017800f0d2e008c006807b01ba18fc06484a5096e00ac1ae801701ca03b401b80250e86040403f810500ca01f4069402f8056003400b8037027205fa015c0230e86005c01b8155025a008407280ed0d2e0d742ff80230d5e1cec015802101ca003401b810900fa018c01f811905d202d2015c0230d4e1abc0108697001a005c06c800f03ce06043f6871a8047005c00686c50d2e00860068017004200ac0bf80230142020404683f302ae09f40524023804600dc0cb8ce880570084006801703d2008e0588036803b272c3c08046801b00dc00683f3038600dc028800d07e600ac32386f90ae2008c2d985cf106e20c47e48af7021a007400b8d7b0d6e4dfc99f8b1f0316398a011c6f9006e13cc27d81ef162d003601b810f027200dc01181970df2043c028800d0c8e44b48b38045106a20dc76d8831101a00bc27b816c805f15f44414023821e005c02b8036803b005c00e8036801b005c01b800d003b05540ce803507e6043c27d819e801b1adc00680171e8a157405d400d89a2008c35b801d001a005c01b86bd005e0094398402f805e46c4420840d04a6045c45e80ae8047005c04d802305d2044a011c6b7003a1a5c01182f2805f008400780f7004703a4011401d8d6e003403e80170bca187430c86170cb6186c1af847f002e00dc05e839b004a347c1f9400d803a1adc03e859b01f2043c07e8233002e00bc324800d004213044768042805f01f407c80fd0be6008e2c780ba803b1adc07e8233003a1344056401d81fa08cc03e80f900390036097800c803b01f405d85590dfa046a00bc03700460fcc10e80770386315c01b8017009a03b401183f3043a1b0c00e4023802e013425980e5006e14041ae802f00a6017c011804500a2075c2ad81990dde1b8408c80968047017c029802f002e12cc026835d0a02128425880ed01ca021c01b819d0bfe022c15e82b519b6008c0e9804f08aa23dc9c5408b809a005c07684b306ba039401b805f00a600bc25084b1010e336c0ce85ff0046074c027938b03121b2c05c404f8332013a011c1dd0aa61aec011907080bf014c00b804d005e12cc1ae84a1096203b407280370116300428e805f009f008c027405f80a6005c02680e5096603b401784b1010e0d740458c01008a0144370805f277e1bbc9ac405f8ab6059437782f919e9014e01780d7006d00be026824d0b76005c0268037005e03b4126821d0242017c36182b6805f013412685bb009a005c07280ed09660d7412680530962021c3fd802f0116300414392b300cd021e02680a8805b00b404340ab876202aa041c3b10105054e1d88204827f0ec495b413d8a7a021a017c02f010d04ae1d8812a82774c6c04341358762150206ec3b101b904ce1b88086825f1004043407f80fe021a094c3b103ed007e00f8086824f06ac043412587622422091c32d010d04761d88796820f0ec4083411b8d0e021a08bcaef010d04561d891dc82274d0404341099ee6021a082c5fb010d03e691a808681eb0ec434040f18762) (ReplayFast.packedGroup 4 0xb9c17886771146019a004c099000203bc680400580020024002810f01e500160028009000206e4007803519d230f46838cdd23ee187a004c0050002002c01a83f30022004c007800900f5004e00580011a0500460008d03001a012430d815d01ce134a004c00d0002012400780930012056c0ae869504061abc06e80b300ca031408f400b8002100c00586470435002e000800b1a0a1b0c683400b800210fc61e4009801a032c0494007806a34141f984f5013d000604c800d000e05dc37c8571000205ac08588850b62066c2e880e30276028c41b804500a2002434e88310a7e3d02003c00d02161be4115800b00022fcc4198811000e322c84180fb0d3a045a005c0010456004406a814100150046006810b0df2001c2b885b109d64aac41988370fba20c479186f90456022400081750336030c37d81a31e4a2a7c6f186c9062204da005c133018604f405180c700c21acc0a18d90800f002411581110261000600080050296001c17380f105e1001e0008005029605440088145108e001c23a8215019e0034025400781e20d243624001801a000436186bd000e0144005817700260b9c0a581410df2042c04c8175002a4cf46ac8d85198a0a24308401589ea043c0fa40138df2004c028801507e601442b8810315d22c7c083401380a2)) (q (ReplayFast.packedGroup 3 0x1400087210042011437c85711f563b2441f86d90dbe1ff494a84d10216066c0b680d100ea02aa001c0050002065c0048007001a0014000819700120f940dd870300064dfc1128eb5026a1acc29c91eb08e9002600080af0d5e048c0778091003e00b2003c033000b0264000819d10d10006006809900020014037800900a2067c3c085b3017e002c100801d000e0fcc03986c1029a015417383a5049a0212005c57100de027406f8bf309ea0fcc41b83ab0c9e20347988f6680130004002800900160f9407980df0065002e00680050002002c8b7803d09a216fa005c009000a000424e800b0082016c2df400b8002) (q (ReplayFast.packedGroup 2 0x6bc0288007018603bc0848311001201141d186e10df215c47d58835106e1f6476d8831069e1cbc3888f4104821a1432386f50176017417386bb22de0602004c6f9001a042c0288005000e03bc001807d01d6026400080d10ae23eac41b883103361bec1cb92ef1f3e1b64093816c800f003402880030132) (ReplayFast.packedGroup 0 0x1a000400280990006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30938 : (runProg 6 (evenMask 217) (s30938,get4 s30938 0) p30938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  intro h16 h23 h30 h60 h64 h78 h87 h88 h92 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s30938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5078 u78 78) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2522⟩,⟨⟨Z166,Z3878,Z166,Z166⟩,⟨(R Z988 u87 87),(R Z5301 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z321 u23 23),(R (R Z4388 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1215,(R (R (R Z5527 u23 23) u87 87) u112 112),Z1215,Z1215⟩,⟨(R u120 Z2078 120),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z483,(R Z4833 u112 112),Z483,Z483⟩,⟨(R Z1408 u92 92),(R Z5733 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z7652 u30 30) u88 88) u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u111 111),(R (R Z5122 u78 78) u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1781,(R (R Z6586 u30 30) u94 94),Z1781,Z1781⟩,(R u113 Z2554 113)⟩,⟨⟨Z187,Z4076,Z187,Z187⟩,⟨Z1004,(R Z5347 u112 112),Z1004,Z1004⟩,⟨Z1973,(R (R Z7005 u30 30) u94 94),Z1973,Z1973⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z353,(R Z4451 u112 112),Z353,Z353⟩,⟨Z1284,(R (R (R Z5554 u23 23) u87 87) u112 112),Z1284,Z1284⟩,⟨Z2175,Z7406,Z2175,Z2175⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z521 43),(R Z4910 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1425,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z5157 u78 78),Z883,Z883⟩,⟨Z1851,(R Z6777 u16 16),Z1851,Z1851⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z237 65),(R Z4167 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1063 u23 23),(R (R Z5418 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1992,(R (R Z7137 u30 30) u94 94),Z1992,Z1992⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z381,(R Z4632 u112 112),Z381,Z381⟩,⟨Z1316,(R Z5598 u96 96),Z1316,Z1316⟩,⟨(R u43 Z2214 43),(R (R Z7492 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z573,Z4960,Z573,Z573⟩,⟨Z1509,(R Z6130 u92 92),Z1509,Z1509⟩,⟨(R u45 Z2339 45),(R (R Z7778 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,(R (R Z5227 u23 23) u87 87),Z931,Z931⟩,⟨Z1879,(R (R Z6848 u30 30) u94 94),Z1879,Z1879⟩,(R Z2678 u124 124)⟩,⟨⟨Z276,(R (R Z4315 u23 23) u87 87),Z276,Z276⟩,⟨Z1107,(R Z5494 u112 112),Z1107,Z1107⟩,⟨(R Z2046 u111 111),(R (R Z7320 u16 16) u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z414 1),(R (R Z4770 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5663 u96 96),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z7537 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3359⟩,⟨⟨(R Z617 u92 92),(R Z5000 u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u127 Z1611 127),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2505 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z6486 u88 88),Z1754,Z1754⟩,(R u49 Z2526 49)⟩,⟨⟨Z174,(R (R Z3996 u23 23) u87 87),Z174,Z174⟩,⟨Z992,(R (R Z5329 u23 23) u87 87),Z992,Z992⟩,⟨(R u109 Z1931 109),(R Z6961 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2754⟩,⟨⟨Z328,(R (R (R Z4401 u23 23) u87 87) u112 112),Z328,Z328⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5534 u23 23) u87 87),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2087 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u60 Z3061 60)⟩,⟨⟨Z495,(R Z4844 u112 112),Z495,Z495⟩,⟨Z1412,(R Z5755 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R (R Z5133 u78 78) u112 112),Z808,Z808⟩,⟨(R u107 Z1815 107),Z6694,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2558 113)⟩,⟨⟨Z191,(R Z4116 u126 126),Z191,Z191⟩,⟨Z1008,(R Z5358 u112 112),Z1008,Z1008⟩,⟨Z1980,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1980,Z1980⟩,(R u120 Z2816 120)⟩,⟨⟨Z359,(R Z4496 u112 112),Z359,Z359⟩,⟨Z1292,(R (R (R Z5564 u23 23) u87 87) u126 126),Z1292,Z1292⟩,⟨Z2195,(R Z7428 u88 88),Z2195,Z2195⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z531 43),(R (R Z4919 u78 78) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,Z5974,Z1430,Z1430⟩,⟨(R u109 Z2327 109),(R Z7744 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R (R Z5170 u78 78) u126 126),Z907,Z907⟩,⟨Z1859,Z6788,Z1859,Z1859⟩,(R u60 Z2636 60)⟩,⟨⟨Z249,(R (R Z4197 u23 23) u87 87),Z249,Z249⟩,⟨(R Z1089 u87 87),(R (R Z5422 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1996,(R (R Z7141 u30 30) u94 94),Z1996,Z1996⟩,Z2916⟩,⟨⟨Z388,Z4735,Z388,Z388⟩,⟨Z1323,(R Z5609 u96 96),Z1323,Z1323⟩,⟨(R u43 Z2223 43),(R Z7507 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321⟩,⟨⟨(R Z588 u16 16),(R (R Z4968 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1515 u94 94),Z6178,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7784 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R (R (R Z5233 u23 23) u87 87) u126 126),Z936,Z936⟩,⟨Z1884,(R (R Z6852 u30 30) u94 94),Z1884,Z1884⟩,(R u49 Z2688 49)⟩,⟨⟨Z286,(R (R Z4370 u23 23) u87 87),Z286,Z286⟩,⟨Z1127,(R (R Z5512 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2050,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2050,Z2050⟩,Z2992⟩,⟨⟨(R u65 Z449 65),(R Z4789 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R (R Z5667 u96 96) u112 112),Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z7593 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3378⟩,⟨⟨(R u45 Z631 45),(R Z5015 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1630,(R Z6273 u16 16),Z1630,Z1630⟩,(R u113 Z2509 113),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z752,(R (R (R Z5106 u23 23) u78 78) u87 87),Z752,Z752⟩,⟨Z1769,(R (R (R Z6534 u30 30) u92 92) u94 94),Z1769,Z1769⟩,(R u49 Z2530 49)⟩,⟨⟨Z178,(R Z4011 u96 96),Z178,Z178⟩,⟨Z996,(R (R Z5333 u23 23) u87 87),Z996,Z996⟩,⟨Z1955,(R Z6976 u88 88),Z1955,Z1955⟩,Z2770⟩,⟨⟨Z335,(R (R (R Z4414 u23 23) u87 87) u126 126),Z335,Z335⟩,⟨Z1254,(R (R (R Z5540 u23 23) u87 87) u126 126),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7372 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z505,(R Z4859 u96 96),Z505,Z505⟩,⟨(R u60 Z1417 60),(R Z5762 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2310 45),(R (R Z7697 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5143 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),Z6726,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1025,(R Z5375 u96 96),Z1025,Z1025⟩,⟨Z1984,(R (R Z7086 u30 30) u94 94),Z1984,Z1984⟩,(R u120 Z2867 120)⟩,⟨⟨Z366,(R Z4558 u96 96),Z366,Z366⟩,⟨Z1304,(R (R (R Z5572 u23 23) u87 87) u112 112),Z1304,Z1304⟩,⟨Z2201,(R Z7447 u92 92),Z2201,Z2201⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z4927 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z6014,Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R (R Z7769 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨Z922,(R (R Z5194 u23 23) u87 87),Z922,Z922⟩,⟨Z1866,Z6801,Z1866,Z1866⟩,(R Z2651 u56 56)⟩,⟨⟨Z263,Z4262,Z263,Z263⟩,⟨(R Z1094 u87 87),(R (R (R Z5426 u23 23) u87 87) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2018,(R (R Z7206 u30 30) u94 94),Z2018,Z2018⟩,(R u113 Z2930 113)⟩,⟨⟨Z397,Z4740,Z397,Z397⟩,⟨(R Z1330 u30 30),(R (R Z5615 u96 96) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2228 107),(R Z7525 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3325⟩,⟨⟨Z602,(R (R Z4972 u23 23) u87 87),Z602,Z602⟩,⟨Z1572,Z6218,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7791 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3555⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,⟨Z960,(R Z5242 u112 112),Z960,Z960⟩,⟨Z1888,(R Z6885 u16 16),Z1888,Z1888⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4375 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z5516 u23 23) u87 87) u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2056,(R (R Z7341 u16 16) u88 88),Z2056,Z2056⟩,(R Z2996 u124 124)⟩,⟨⟨Z466,(R (R Z4815 u23 23) u87 87),Z466,Z466⟩,⟨Z1372,(R (R Z5700 u112 112) u126 126),Z1372,Z1372⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7600 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3388⟩,⟨⟨(R u109 Z659 109),(R Z5061 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6314 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2513 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z758,Z758⟩,⟨Z1774,(R (R Z6574 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2550 113)⟩,⟨⟨Z182,Z4056,Z182,Z182⟩,⟨Z1000,Z5340,Z1000,Z1000⟩,⟨Z1964,(R (R Z7001 u30 30) u94 94),Z1964,Z1964⟩,Z2779⟩,⟨⟨(R Z349 u87 87),(R Z4429 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7399 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4866 u96 96) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1421,(R (R Z5769 u96 96) u112 112),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5150 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,(R (R Z6755 u30 30) u94 94),Z1840,Z1840⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1038 u88 88),Z5382,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1988,(R Z7112 u88 88),Z1988,Z1988⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z4584 u96 96) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1309,(R Z5588 u96 96),Z1309,Z1309⟩,⟨Z2205,(R (R Z7456 u30 30) u94 94),Z2205,Z2205⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u107 Z556 107),(R Z4942 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,(R (R Z6066 u30 30) u94 94),Z1503,Z1503⟩,⟨(R u45 Z2335 45),(R (R Z7773 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R (R Z5223 u23 23) u87 87),Z926,Z926⟩,⟨Z1875,(R Z6823 u88 88),Z1875,Z1875⟩,(R u120 Z2666 120)⟩,⟨⟨Z270,(R Z4295 u112 112),Z270,Z270⟩,⟨Z1099,Z5437,Z1099,Z1099⟩,⟨Z2026,(R (R Z7261 u30 30) u94 94),Z2026,Z2026⟩,Z2946⟩,⟨⟨(R Z403 u88 88),(R Z4757 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,(R Z5641 u126 126),Z1343,Z1343⟩,⟨(R u107 Z2233 107),(R (R Z7533 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨Z613,Z4979,Z613,Z613⟩,⟨Z1584,(R (R Z6253 u16 16) u92 92),Z1584,Z1584⟩,(R u49 Z2491 49),Z3564⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨(R Z983 u87 87),(R Z5269 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1898 45),Z6895,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4381 u23 23) u87 87) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1146 u94 94),(R (R Z5523 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2064,(R (R Z7355 u16 16) u92 92),Z2064,Z2064⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z475,(R (R Z4820 u23 23) u87 87),Z475,Z475⟩,⟨Z1385,(R (R Z5712 u96 96) u112 112),Z1385,Z1385⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7644 u88 88) u92 92),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3399⟩,⟨⟨(R Z665 u78 78),(R (R Z5068 u78 78) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6382,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2518 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z5079 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1731,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1731,Z1731⟩,(R u49 Z2523 49)⟩,⟨⟨Z167,Z3879,Z167,Z167⟩,⟨Z989,(R (R Z5313 u23 23) u87 87),Z989,Z989⟩,⟨(R u109 Z1924 109),(R Z6926 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731⟩,⟨⟨(R Z323 u23 23),(R (R Z4392 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,(R (R (R Z5530 u23 23) u87 87) u126 126),Z1218,Z1218⟩,⟨(R u120 Z2081 120),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z484,(R Z4836 u126 126),Z484,Z484⟩,⟨(R Z1409 u92 92),(R Z5738 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z774 u111 111),(R (R Z5125 u78 78) u126 126),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1782,(R (R Z6590 u30 30) u94 94),Z1782,Z1782⟩,(R u113 Z2555 113)⟩,⟨⟨Z188,(R Z4084 u96 96),Z188,Z188⟩,⟨Z1005,Z5352,Z1005,Z1005⟩,⟨Z1975,(R (R Z7006 u30 30) u94 94),Z1975,Z1975⟩,(R (R (R Z2811 u23 23) u56 56) u63 63)⟩,⟨⟨Z354,(R Z4452 u112 112),Z354,Z354⟩,⟨Z1286,(R (R (R Z5557 u23 23) u87 87) u126 126),Z1286,Z1286⟩,⟨Z2176,(R (R Z7414 u30 30) u94 94),Z2176,Z2176⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u43 Z522 43),(R (R Z4911 u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 Z1426 60),(R (R Z5830 u112 112) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,(R (R Z5160 u78 78) u112 112),Z904,Z904⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1065 u23 23),(R (R Z5419 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1993,(R (R Z7138 u30 30) u94 94),Z1993,Z1993⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z383,(R Z4676 u112 112),Z383,Z383⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨(R u43 Z2217 43),(R (R Z7502 u88 88) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z579,(R Z4961 u112 112),Z579,Z579⟩,⟨Z1510,(R (R Z6134 u30 30) u94 94),Z1510,Z1510⟩,⟨(R u109 Z2360 109),(R (R Z7779 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R (R Z5228 u23 23) u87 87),Z932,Z932⟩,⟨Z1880,(R (R Z6849 u30 30) u94 94),Z1880,Z1880⟩,Z2681⟩,⟨⟨Z277,(R (R Z4316 u23 23) u87 87),Z277,Z277⟩,⟨Z1108,(R (R Z5509 u23 23) u87 87),Z1108,Z1108⟩,⟨(R Z2047 u111 111),(R (R (R Z7323 u16 16) u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z437 65),(R Z4774 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u92 92),(R Z5664 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7568 u88 88) u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3372⟩,⟨⟨Z618,(R Z5002 u96 96),Z618,Z618⟩,⟨(R u127 Z1614 127),(R Z6262 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2506 113),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R Z6498 u30 30) u94 94),Z1755,Z1755⟩,(R u49 Z2527 49)⟩,⟨⟨Z175,Z4004,Z175,Z175⟩,⟨Z993,(R (R (R Z5330 u23 23) u87 87) u96 96),Z993,Z993⟩,⟨Z1943,(R (R Z6962 u30 30) u94 94),Z1943,Z1943⟩,(R Z2757 u56 56)⟩,⟨⟨Z330,(R (R (R Z4402 u23 23) u87 87) u112 112),Z330,Z330⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5535 u23 23) u87 87),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2088,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2088,Z2088⟩,(R u60 Z3066 60)⟩,⟨⟨Z499,(R Z4847 u126 126),Z499,Z499⟩,⟨Z1414,(R (R Z5756 u96 96) u112 112),Z1414,Z1414⟩,⟨(R u45 Z2307 45),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5136 u78 78) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1818 107),Z6713,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2575⟩,⟨⟨(R u1 Z195 1),(R Z4124 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,(R Z5363 u96 96),Z1009,Z1009⟩,⟨Z1981,(R Z7062 u16 16),Z1981,Z1981⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z360,(R Z4508 u126 126),Z360,Z360⟩,⟨Z1293,(R (R Z5566 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2198,(R Z7429 u88 88),Z2198,Z2198⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z532 43),(R (R Z4923 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u60 Z1431 60),Z5986,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7754 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R (R Z5173 u78 78) u112 112),Z908,Z908⟩,⟨Z1861,(R Z6794 u88 88),Z1861,Z1861⟩,(R u60 Z2637 60)⟩,⟨⟨Z256,(R (R Z4199 u23 23) u87 87),Z256,Z256⟩,⟨(R Z1090 u87 87),(R (R Z5423 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1999,(R (R Z7142 u30 30) u94 94),Z1999,Z1999⟩,(R u113 Z2921 113)⟩,⟨⟨Z390,Z4736,Z390,Z390⟩,⟨Z1327,(R Z5610 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2224 43),(R (R Z7513 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3322⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4969 u23 23) u87 87) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),(R Z6186 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7785 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z957 u23 23),Z5235,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1885,(R (R Z6853 u30 30) u94 94),Z1885,Z1885⟩,(R u49 Z2694 49)⟩,⟨⟨Z289,(R (R Z4372 u23 23) u87 87),Z289,Z289⟩,⟨Z1128,(R (R Z5513 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2051,(R (R Z7337 u16 16) u88 88),Z2051,Z2051⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z455,(R (R Z4799 u23 23) u87 87),Z455,Z455⟩,⟨Z1362,(R (R Z5670 u96 96) u126 126),Z1362,Z1362⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7597 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3380⟩,⟨⟨(R u45 Z633 45),(R (R Z5016 u96 96) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6278 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2510 113),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,(R (R (R Z5107 u23 23) u78 78) u87 87),Z753,Z753⟩,⟨Z1770,(R Z6554 u92 92),Z1770,Z1770⟩,(R u49 Z2531 49)⟩,⟨⟨Z179,(R Z4012 u96 96),Z179,Z179⟩,⟨Z997,(R (R Z5334 u23 23) u87 87),Z997,Z997⟩,⟨Z1956,(R (R (R Z6992 u30 30) u92 92) u94 94),Z1956,Z1956⟩,(R u120 Z2772 120)⟩,⟨⟨Z341,(R (R (R Z4416 u23 23) u87 87) u126 126),Z341,Z341⟩,⟨Z1255,(R (R (R Z5542 u23 23) u87 87) u96 96),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7375 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z506 u78 78),(R Z4860 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1418,(R (R Z5763 u96 96) u112 112),Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R (R Z7701 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5146 u78 78) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R Z6732 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z221 65),(R Z4140 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R Z5376 u96 96),Z1031,Z1031⟩,⟨Z1985,(R (R Z7098 u30 30) u94 94),Z1985,Z1985⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z369,(R Z4566 u96 96),Z369,Z369⟩,⟨Z1305,(R (R (R Z5575 u23 23) u87 87) u126 126),Z1305,Z1305⟩,⟨Z2202,(R Z7448 u92 92),Z2202,Z2202⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R Z4938 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1489 u30 30),Z6018,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z7770 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z923,Z5196,Z923,Z923⟩,⟨Z1867,(R (R Z6809 u30 30) u94 94),Z1867,Z1867⟩,(R u120 Z2660 120)⟩,⟨⟨Z267,Z4268,Z267,Z267⟩,⟨Z1095,(R (R (R Z5429 u23 23) u87 87) u126 126),Z1095,Z1095⟩,⟨Z2020,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2020,Z2020⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z400 u88 88),(R Z4746 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1332 u30 30),Z5619,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2229 107),(R Z7526 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3326⟩,⟨⟨Z604,(R (R Z4973 u23 23) u87 87),Z604,Z604⟩,⟨Z1573,(R Z6238 u16 16),Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7792 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3557⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨Z970,(R Z5245 u126 126),Z970,Z970⟩,⟨Z1889,(R Z6889 u88 88),Z1889,Z1889⟩,(R u113 Z2712 113)⟩,⟨⟨Z296,(R (R Z4376 u23 23) u87 87),Z296,Z296⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5519 u23 23) u87 87) u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2058,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2058,Z2058⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z470,(R (R (R Z4816 u23 23) u87 87) u96 96),Z470,Z470⟩,⟨Z1373,(R Z5708 u96 96),Z1373,Z1373⟩,⟨(R u43 Z2249 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3390⟩,⟨⟨(R u109 Z660 109),(R Z5062 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6358,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2515 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z762,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z762,Z762⟩,⟨Z1775,(R (R Z6577 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2551 113)⟩,⟨⟨Z184,Z4062,Z184,Z184⟩,⟨Z1001,(R Z5342 u96 96),Z1001,Z1001⟩,⟨Z1965,(R (R Z7002 u30 30) u94 94),Z1965,Z1965⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z350 u87 87),(R Z4430 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1279,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7401 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105⟩,⟨⟨(R Z511 u78 78),(R (R Z4896 u112 112) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1422 60),(R (R Z5772 u96 96) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R (R Z6767 u16 16) u88 88),Z1847,Z1847⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4152 u78 78) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5391,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1989,(R (R (R Z7128 u30 30) u92 92) u94 94),Z1989,Z1989⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R Z377 u16 16),Z4592,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1310,Z5592,Z1310,Z1310⟩,⟨Z2206,(R (R Z7457 u30 30) u94 94),Z2206,Z2206⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u107 Z557 107),Z4946,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1504,Z6082,Z1504,Z1504⟩,⟨(R u45 Z2336 45),(R (R Z7774 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z5224 u23 23) u87 87),Z927,Z927⟩,⟨Z1876,(R Z6824 u88 88),Z1876,Z1876⟩,(R u120 Z2667 120)⟩,⟨⟨Z271,(R Z4296 u112 112),Z271,Z271⟩,⟨Z1101,(R Z5438 u112 112),Z1101,Z1101⟩,⟨Z2041,(R (R Z7263 u30 30) u94 94),Z2041,Z2041⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z404 u88 88),(R (R Z4758 u78 78) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1353,(R (R Z5645 u112 112) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R (R Z7534 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3352⟩,⟨⟨(R Z614 u92 92),(R Z4981 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (R Z6254 u16 16) u92 92),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,(R u49 Z2492 49),Z3569⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨(R Z984 u87 87),(R Z5271 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1899 45),(R (R Z6908 u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z300,(R (R (R Z4382 u23 23) u87 87) u96 96),Z300,Z300⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5524 u23 23) u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2067,(R (R Z7356 u16 16) u92 92),Z2067,Z2067⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z477,(R (R (R Z4821 u23 23) u87 87) u112 112),Z477,Z477⟩,⟨Z1397,(R (R Z5715 u96 96) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2270 107),(R (R Z7646 u88 88) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3412⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5071 u78 78) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6390,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2519 113),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,(R (R (R Z5088 u23 23) u78 78) u87 87),Z724,Z724⟩,⟨Z1742,(R (R (R Z6459 u30 30) u88 88) u94 94),Z1742,Z1742⟩,(R u49 Z2524 49)⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z990,(R (R Z5327 u23 23) u87 87),Z990,Z990⟩,⟨(R u109 Z1925 109),(R (R Z6937 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734⟩,⟨⟨(R Z324 u23 23),(R (R Z4396 u23 23) u87 87),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1222 u23 23),(R (R (R Z5532 u23 23) u87 87) u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2082,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2082,Z2082⟩,(R u107 Z3045 107)⟩,⟨⟨Z488,(R Z4839 u96 96),Z488,Z488⟩,⟨(R Z1410 u92 92),(R Z5753 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z775 u111 111),(R (R Z5128 u78 78) u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1784,(R (R Z6594 u30 30) u94 94),Z1784,Z1784⟩,(R u113 Z2556 113)⟩,⟨⟨Z189,Z4089,Z189,Z189⟩,⟨Z1006,(R Z5353 u96 96),Z1006,Z1006⟩,⟨Z1976,(R (R Z7007 u30 30) u94 94),Z1976,Z1976⟩,(R (R (R Z2812 u23 23) u56 56) u63 63)⟩,⟨⟨Z356,Z4492,Z356,Z356⟩,⟨Z1287,(R (R Z5560 u23 23) u87 87),Z1287,Z1287⟩,⟨Z2177,(R (R Z7424 u88 88) u92 92),Z2177,Z2177⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u43 Z525 43),(R Z4915 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1428 60),(R (R Z5855 u112 112) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),(R Z7741 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z905,(R Z5166 u78 78),Z905,Z905⟩,⟨Z1856,(R Z6781 u88 88),Z1856,Z1856⟩,Z2626⟩,⟨⟨Z244,(R (R Z4172 u78 78) u112 112),Z244,Z244⟩,⟨Z1076,(R (R Z5420 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1994,(R (R Z7139 u30 30) u94 94),Z1994,Z1994⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z384,(R (R Z4704 u112 112) u126 126),Z384,Z384⟩,⟨Z1321,(R Z5603 u112 112),Z1321,Z1321⟩,⟨(R u43 Z2218 43),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z586 u16 16),(R (R Z4966 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1513 u94 94),Z6162,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7782 u30 30) u94 94),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,(R (R Z5229 u23 23) u87 87),Z933,Z933⟩,⟨Z1882,(R (R Z6850 u30 30) u94 94),Z1882,Z1882⟩,(R u49 Z2682 49)⟩,⟨⟨Z283,Z4318,Z283,Z283⟩,⟨Z1111,(R (R Z5510 u23 23) u87 87),Z1111,Z1111⟩,⟨(R Z2048 u111 111),(R Z7328 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2965⟩,⟨⟨(R u65 Z440 65),(R (R Z4785 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R Z5665 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u45 Z622 45),(R Z5007 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u127 Z1617 127),(R Z6269 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2507 113),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,Z6522,Z1756,Z1756⟩,(R u49 Z2528 49)⟩,⟨⟨Z176,(R Z4009 u96 96),Z176,Z176⟩,⟨Z994,(R (R Z5331 u23 23) u87 87),Z994,Z994⟩,⟨Z1950,(R (R Z6972 u88 88) u92 92),Z1950,Z1950⟩,(R u120 Z2763 120)⟩,⟨⟨Z331,(R (R (R Z4403 u23 23) u87 87) u112 112),Z331,Z331⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5536 u23 23) u87 87),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z500,(R Z4849 u96 96),Z500,Z500⟩,⟨Z1415,(R (R Z5759 u96 96) u126 126),Z1415,Z1415⟩,⟨(R u45 Z2308 45),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5138 u78 78) u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1819 107),(R Z6719 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z200 1),(R Z4128 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1018,(R Z5373 u96 96),Z1018,Z1018⟩,⟨Z1982,(R Z7066 u16 16),Z1982,Z1982⟩,(R u120 Z2819 120)⟩,⟨⟨Z363,(R Z4514 u96 96),Z363,Z363⟩,⟨Z1299,(R (R (R Z5567 u23 23) u87 87) u112 112),Z1299,Z1299⟩,⟨Z2199,(R (R Z7435 u30 30) u94 94),Z2199,Z2199⟩,Z3163⟩,⟨⟨(R u107 Z542 107),Z4924,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1432 60),(R Z5990 u92 92),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,(R Z7756 u92 92),Z2329,Z2329⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z920,(R (R Z5181 u78 78) u126 126),Z920,Z920⟩,⟨Z1862,(R Z6796 u92 92),Z1862,Z1862⟩,(R u60 Z2642 60)⟩,⟨⟨Z261,(R (R Z4200 u23 23) u87 87),Z261,Z261⟩,⟨(R Z1091 u87 87),(R (R Z5424 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2006,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2006,Z2006⟩,(R u113 Z2924 113)⟩,⟨⟨Z392,(R (R Z4737 u23 23) u87 87),Z392,Z392⟩,⟨(R Z1328 u30 30),(R Z5611 u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2225 43),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3323⟩,⟨⟨(R Z591 u16 16),(R (R Z4970 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),(R Z6194 u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2456 u64 64),(R (R Z7787 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3551⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R Z958 u23 23),Z5236,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1886,Z6864,Z1886,Z1886⟩,(R u49 Z2699 49)⟩,⟨⟨Z292,(R (R Z4373 u23 23) u87 87),Z292,Z292⟩,⟨Z1131,(R (R Z5514 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2053,(R (R Z7338 u16 16) u88 88),Z2053,Z2053⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z459,(R (R Z4813 u23 23) u87 87),Z459,Z459⟩,⟨Z1365,Z5673,Z1365,Z1365⟩,⟨(R u43 Z2246 43),(R (R Z7598 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3382⟩,⟨⟨(R u45 Z634 45),(R Z5042 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6286 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2511 113),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,(R (R (R Z5108 u23 23) u78 78) u87 87),Z755,Z755⟩,⟨Z1771,(R Z6558 u92 92),Z1771,Z1771⟩,(R u49 Z2532 49)⟩,⟨⟨Z180,(R Z4032 u112 112),Z180,Z180⟩,⟨Z998,(R (R (R Z5335 u23 23) u87 87) u112 112),Z998,Z998⟩,⟨Z1959,(R Z6995 u92 92),Z1959,Z1959⟩,(R u120 Z2773 120)⟩,⟨⟨Z344,Z4422,Z344,Z344⟩,⟨Z1257,(R (R (R Z5543 u23 23) u87 87) u96 96),Z1257,Z1257⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7386 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z3076 60)⟩,⟨⟨(R Z507 u78 78),(R Z4861 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,(R (R Z5766 u96 96) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R (R Z7703 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5148 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z6736 u88 88),Z1833,Z1833⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z225 65),(R Z4142 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5377 u96 96) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1986,(R (R Z7108 u88 88) u92 92),Z1986,Z1986⟩,(R u120 Z2869 120)⟩,⟨⟨Z372,(R Z4568 u96 96),Z372,Z372⟩,⟨Z1306,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),Z1306,Z1306⟩,⟨Z2203,(R (R Z7454 u30 30) u94 94),Z2203,Z2203⟩,(R Z3183 u30 30)⟩,⟨⟨(R u107 Z551 107),Z4939,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1490 u30 30),Z6034,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2333 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R (R Z5208 u23 23) u87 87),Z924,Z924⟩,⟨Z1869,(R (R Z6819 u88 88) u92 92),Z1869,Z1869⟩,(R u120 Z2661 120)⟩,⟨⟨Z268,(R Z4273 u96 96),Z268,Z268⟩,⟨Z1096,Z5434,Z1096,Z1096⟩,⟨Z2021,(R (R Z7239 u30 30) u94 94),Z2021,Z2021⟩,(R u113 Z2937 113)⟩,⟨⟨Z401,(R Z4751 u78 78),Z401,Z401⟩,⟨Z1341,Z5626,Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R (R Z7531 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3328⟩,⟨⟨Z609,(R (R (R Z4974 u23 23) u87 87) u112 112),Z609,Z609⟩,⟨Z1575,(R (R Z6245 u16 16) u88 88),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7794 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z971,(R Z5248 u96 96),Z971,Z971⟩,⟨Z1890,(R Z6891 u92 92),Z1890,Z1890⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4378 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1144 u88 88),(R (R Z5521 u23 23) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2060,(R Z7351 u16 16),Z2060,Z2060⟩,Z2999⟩,⟨⟨Z471,(R (R Z4818 u23 23) u87 87),Z471,Z471⟩,⟨Z1383,(R Z5709 u96 96),Z1383,Z1383⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7603 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3392⟩,⟨⟨(R u109 Z663 109),(R Z5065 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6362 u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2516 113),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z764,(R Z5116 u78 78),Z764,Z764⟩,⟨Z1778,(R (R Z6578 u30 30) u94 94),Z1778,Z1778⟩,(R u113 Z2552 113)⟩,⟨⟨Z185,(R (R Z4068 u23 23) u87 87),Z185,Z185⟩,⟨Z1002,Z5343,Z1002,Z1002⟩,⟨Z1967,(R (R Z7003 u30 30) u94 94),Z1967,Z1967⟩,Z2787⟩,⟨⟨(R Z351 u87 87),(R Z4431 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1281,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7402 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z512,(R Z4904 u78 78),Z512,Z512⟩,⟨(R u60 Z1423 60),(R (R Z5774 u96 96) u112 112),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),(R Z4165 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5406 u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1990,(R Z7129 u92 92),Z1990,Z1990⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z379 u16 16),Z4596,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1311,(R Z5593 u112 112),Z1311,Z1311⟩,⟨(R u43 Z2212 43),(R (R Z7458 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z4952 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z6094,Z1506,Z1506⟩,⟨(R u45 Z2337 45),(R (R Z7776 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z928,(R (R (R Z5225 u23 23) u87 87) u96 96),Z928,Z928⟩,⟨Z1877,(R (R (R Z6839 u30 30) u92 92) u94 94),Z1877,Z1877⟩,Z2670⟩,⟨⟨Z272,(R (R Z4313 u23 23) u87 87),Z272,Z272⟩,⟨Z1102,(R Z5449 u112 112),Z1102,Z1102⟩,⟨(R Z2043 u111 111),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z405 u88 88),(R Z4759 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5653 u96 96),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3353⟩,⟨⟨(R Z615 u92 92),(R Z4992 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1598 u23 23) u63 63),(R (R (R Z6257 u16 16) u30 30) u94 94),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,(R u49 Z2495 49),Z3572⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R Z985 u87 87),(R (R Z5272 u96 96) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1904 45),(R (R Z6920 u16 16) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z302,(R (R (R Z4383 u23 23) u87 87) u96 96),Z302,Z302⟩,⟨Z1212,(R (R Z5525 u23 23) u87 87),Z1212,Z1212⟩,⟨(R Z2072 u56 56),(R (R Z7358 u16 16) u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z478,(R (R (R Z4824 u23 23) u87 87) u126 126),Z478,Z478⟩,⟨Z1401,(R Z5723 u126 126),Z1401,Z1401⟩,⟨(R u107 Z2272 107),(R (R Z7647 u88 88) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3415⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6414 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2520 113),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R Z5089 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1745,(R Z6470 u88 88),Z1745,Z1745⟩,(R u49 Z2525 49)⟩,⟨⟨Z173,(R Z3980 u78 78),Z173,Z173⟩,⟨Z991,(R (R Z5328 u23 23) u87 87),Z991,Z991⟩,⟨(R u109 Z1930 109),(R (R Z6950 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2742⟩,⟨⟨(R Z325 u23 23),(R (R Z4400 u23 23) u87 87),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5533 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2085 120),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z489,Z4841,Z489,Z489⟩,⟨(R Z1411 u92 92),(R Z5754 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R Z776 u111 111),(R Z5132 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1789 43),Z6646,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113)⟩,⟨⟨Z190,(R Z4104 u112 112),Z190,Z190⟩,⟨Z1007,Z5354,Z1007,Z1007⟩,⟨Z1979,(R (R Z7056 u16 16) u88 88),Z1979,Z1979⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z357,(R Z4494 u112 112),Z357,Z357⟩,⟨Z1290,(R (R (R Z5561 u23 23) u87 87) u112 112),Z1290,Z1290⟩,⟨Z2178,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2178,Z2178⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u43 Z530 43),(R (R Z4916 u78 78) u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1429 60),Z5962,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),(R Z7742 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,(R (R Z5167 u78 78) u112 112),Z906,Z906⟩,⟨Z1858,(R (R Z6784 u30 30) u94 94),Z1858,Z1858⟩,Z2628⟩,⟨⟨Z247,(R (R Z4184 u78 78) u126 126),Z247,Z247⟩,⟨Z1077,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1077,Z1077⟩,⟨Z1995,(R (R Z7140 u30 30) u94 94),Z1995,Z1995⟩,(R u49 Z2902 49)⟩,⟨⟨Z386,Z4734,Z386,Z386⟩,⟨Z1322,(R Z5608 u96 96),Z1322,Z1322⟩,⟨(R u43 Z2222 43),(R Z7506 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3317⟩,⟨⟨(R Z587 u16 16),(R (R Z4967 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1514 u94 94),Z6174,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7783 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R (R (R Z5230 u23 23) u87 87) u112 112),Z934,Z934⟩,⟨Z1883,(R (R Z6851 u30 30) u94 94),Z1883,Z1883⟩,(R u49 Z2687 49)⟩,⟨⟨Z285,(R Z4352 u112 112),Z285,Z285⟩,⟨Z1114,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1114,Z1114⟩,⟨Z2049,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2049,Z2049⟩,Z2982⟩,⟨⟨(R u65 Z446 65),Z4787,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5666 u96 96),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3375⟩,⟨⟨(R u45 Z628 45),(R Z5013 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6270 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2508 113),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z751,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z751,Z751⟩,⟨Z1768,(R (R (R Z6533 u30 30) u92 92) u94 94),Z1768,Z1768⟩,(R u49 Z2529 49)⟩,⟨⟨Z177,(R Z4010 u96 96),Z177,Z177⟩,⟨Z995,(R (R Z5332 u23 23) u87 87),Z995,Z995⟩,⟨Z1953,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1953,Z1953⟩,(R u120 Z2764 120)⟩,⟨⟨Z333,(R (R (R Z4404 u23 23) u87 87) u112 112),Z333,Z333⟩,⟨(R Z1227 u56 56),(R (R (R Z5537 u23 23) u87 87) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(R Z7371 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z501,(R Z4854 u112 112),Z501,Z501⟩,⟨Z1416,(R Z5761 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2309 45),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z5142 u78 78),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1827 107),(R (R Z6722 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1019,(R Z5374 u96 96),Z1019,Z1019⟩,⟨Z1983,(R (R Z7073 u30 30) u94 94),Z1983,Z1983⟩,(R u127 (R u120 Z2821 120) 127)⟩,⟨⟨Z365,(R Z4554 u96 96),Z365,Z365⟩,⟨Z1302,(R (R (R Z5570 u23 23) u87 87) u126 126),Z1302,Z1302⟩,⟨Z2200,(R (R (R Z7444 u30 30) u92 92) u94 94),Z2200,Z2200⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4926,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1433 60),(R (R Z5994 u30 30) u94 94),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),(R Z7757 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,(R (R (R Z5185 u78 78) u112 112) u126 126),Z921,Z921⟩,⟨Z1863,(R (R Z6797 u30 30) u94 94),Z1863,Z1863⟩,(R u60 Z2648 60)⟩,⟨⟨Z262,(R Z4236 u112 112),Z262,Z262⟩,⟨Z1093,(R (R Z5425 u23 23) u87 87),Z1093,Z1093⟩,⟨Z2017,(R (R Z7193 u30 30) u94 94),Z2017,Z2017⟩,(R u113 Z2928 113)⟩,⟨⟨Z394,Z4739,Z394,Z394⟩,⟨(R Z1329 u30 30),(R (R Z5612 u96 96) u112 112),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2226 107),(R Z7523 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3324⟩,⟨⟨Z596,(R (R Z4971 u23 23) u87 87),Z596,Z596⟩,⟨Z1518,(R (R Z6198 u30 30) u94 94),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R (R Z7788 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z959 u23 23),Z5241,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1887,Z6874,Z1887,Z1887⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4374 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (R Z5515 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2054,(R (R Z7339 u16 16) u88 88),Z2054,Z2054⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z460,(R (R Z4814 u23 23) u87 87),Z460,Z460⟩,⟨Z1371,(R Z5693 u112 112),Z1371,Z1371⟩,⟨(R u43 Z2247 43),(R (R Z7599 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3385⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6306,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2512 113),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z756,(R (R (R Z5109 u23 23) u78 78) u87 87),Z756,Z756⟩,⟨Z1772,(R (R Z6570 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2549 113)⟩,⟨⟨Z181,(R Z4052 u78 78),Z181,Z181⟩,⟨Z999,(R (R (R Z5338 u23 23) u87 87) u126 126),Z999,Z999⟩,⟨Z1962,(R Z6997 u92 92),Z1962,Z1962⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z347 u87 87),Z4424,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1267,(R (R (R Z5544 u23 23) u87 87) u96 96),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7393 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z508 u78 78),(R (R Z4863 u96 96) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1420 60),(R Z5768 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5149 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R (R Z6739 u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z226 65),(R Z4144 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5380 u96 96) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1987,(R (R (R Z7109 u30 30) u88 88) u94 94),Z1987,Z1987⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z374 u16 16),(R (R Z4572 u96 96) u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨Z2204,(R (R Z7455 u30 30) u94 94),Z2204,Z2204⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4940,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1491 u30 30),(R Z6062 u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2334 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,(R (R Z5222 u23 23) u87 87),Z925,Z925⟩,⟨Z1870,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1870,Z1870⟩,Z2664⟩,⟨⟨Z269,(R Z4275 u96 96),Z269,Z269⟩,⟨Z1098,Z5435,Z1098,Z1098⟩,⟨Z2022,(R (R (R Z7248 u30 30) u92 92) u94 94),Z2022,Z2022⟩,Z2942⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1342,(R Z5638 u112 112),Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R (R Z7532 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3339⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4977 u23 23) u87 87) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1578,(R (R Z6246 u16 16) u88 88),Z1578,Z1578⟩,(R u49 Z2490 49),Z3560⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z972,(R Z5253 u112 112),Z972,Z972⟩,⟨(R u45 Z1892 45),(R (R Z6892 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4380 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5522 u23 23) u87 87) u96 96),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2062,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),Z2062,Z2062⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z472,(R (R Z4819 u23 23) u87 87),Z472,Z472⟩,⟨Z1384,(R Z5711 u96 96),Z1384,Z1384⟩,⟨(R u43 Z2251 43),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3395⟩,⟨⟨(R u109 Z664 109),(R Z5067 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6366 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2517 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z772 u111 111),(R (R Z5117 u78 78) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1780,(R (R Z6582 u30 30) u94 94),Z1780,Z1780⟩,(R u113 Z2553 113)⟩,⟨⟨Z186,Z4070,Z186,Z186⟩,⟨Z1003,Z5344,Z1003,Z1003⟩,⟨Z1970,(R (R Z7004 u30 30) u94 94),Z1970,Z1970⟩,(R (R (R Z2809 u23 23) u56 56) u63 63)⟩,⟨⟨(R Z352 u87 87),(R Z4432 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1283,(R (R Z5553 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2155,Z7405,Z2155,Z2155⟩,(R u45 Z3113 45)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1424,(R (R Z5777 u96 96) u126 126),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R Z6773 u16 16),Z1850,Z1850⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),(R Z4166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z5410 u112 112) u126 126),Z1042,Z1042⟩,⟨Z1991,(R Z7131 u92 92),Z1991,Z1991⟩,(R u120 Z2878 120)⟩,⟨⟨Z380,Z4624,Z380,Z380⟩,⟨Z1315,(R Z5596 u126 126),Z1315,Z1315⟩,⟨(R u43 Z2213 43),(R (R Z7459 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨Z1507,(R Z6106 u16 16),Z1507,Z1507⟩,⟨(R u45 Z2338 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R (R Z5226 u23 23) u87 87),Z930,Z930⟩,⟨Z1878,(R Z6843 u92 92),Z1878,Z1878⟩,(R u120 Z2673 120)⟩,⟨⟨Z273,(R (R Z4314 u23 23) u87 87),Z273,Z273⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨(R Z2044 u111 111),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u60 Z2958 60)⟩,⟨⟨Z406,(R (R Z4766 u78 78) u126 126),Z406,Z406⟩,⟨(R (R Z1355 u92 92) u94 94),Z5654,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7536 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨(R Z616 u92 92),(R Z4997 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1610,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1610,Z1610⟩,(R u49 Z2499 49),Z3574⟩⟩,⟨⟨⟨Z165,Z3876,Z165,Z165⟩,⟨Z986,(R (R Z5275 u96 96) u126 126),Z986,Z986⟩,⟨(R u45 Z1905 45),(R (R Z6922 u16 16) u92 92),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2725 113)⟩,⟨⟨Z309,(R (R (R Z4384 u23 23) u87 87) u96 96),Z309,Z309⟩,⟨Z1213,(R (R Z5526 u23 23) u87 87),Z1213,Z1213⟩,⟨Z2076,(R (R Z7360 u16 16) u92 92),Z2076,Z2076⟩,(R u107 Z3041 107)⟩,⟨⟨Z480,(R Z4828 u96 96),Z480,Z480⟩,⟨(R Z1407 u92 92),(R Z5727 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R (R Z7648 u88 88) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3417⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5076 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6454 u88 88) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2521 113),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30938 ok30938)
