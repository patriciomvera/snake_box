import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224768237) (lf 8707709957593427836942) (lf 57349)) (node (lf 2751782921) (lf 131952334995496) (lf 2751782921) (lf 2751782921)) (node (lf 46734412128261) (lf 954876376337989672) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 140751649472524) (lf 1876163) (lf 1876163))) (node (node (lf 4899020807) (lf 3326229) (lf 1098981673909780540) (lf 4899020807)) (node (lf 532521) (lf 1135014320964337722) (lf 532521) (lf 532521)) (node (lf 99740291179273090748661770) (lf 837769590141796398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 1044951123167608870) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46730922074117) (lf 3539273) (lf 936856486041649194) (lf 46730922074117)) (node (lf 135801968418983) (lf 954846689523728408) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178579145) (lf 9150449851752004452406) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 1071986467847127148) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12684894349) (lf 3252619) (lf 1153052362329145452) (lf 12684894349)) (node (lf 12953559227) (lf 9150539907251877609496) (lf 12953559227) (lf 12953559227)) (node (lf 15101272217) (lf 7822338331533634011208) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 936852085713371144) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1335431) (lf 210014640652350) (lf 8707709960891962720276) (lf 1335431)) (node (lf 10994736874783047434250) (lf 116561320181844) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6912811079) (lf 109962706092078) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 116009215361044) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3227943) (lf 140753058922600) (lf 1138699)) (node (lf 8929061901273685835922) (lf 1116999922857476160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12249124504285601103884) (lf 1080966172666970158) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742763) (lf 950360688390766642) (lf 7315742763) (lf 7315742763))) (node (node (lf 1745045) (lf 3424599) (lf 1153025970560024632) (lf 1745045)) (node (lf 66524816023593) (lf 837753097467314200) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327672045637) (lf 9150593966940080570422) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946281) (lf 6789068426640514777096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12751995022) (lf 3383707) (lf 12751995022) (lf 12751995022)) (node (lf 2072765) (lf 123156845821992) (lf 2072765) (lf 2072765)) (node (lf 2056403) (lf 9298113888429124780108) (lf 2056403) (lf 2056403)) (node (lf 974903) (lf 140751448113160) (lf 974903) (lf 974903)))) (node (node (node (lf 4630814725) (lf 1157561459784024256) (lf 1044926383753330726) (lf 4630814725)) (node (lf 130304812884133) (lf 116559171977262) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 900822191598796858) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 116009618112550) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006482449645572) (lf 3227955) (lf 8781496945983028166692) (lf 1207006482449645572)) (node (lf 16443187349) (lf 1117004868713644108) (lf 16443187349) (lf 16443187349)) (node (lf 8117504253868195217548) (lf 1117002666804314158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1071972722139840568) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301641) (lf 3195235) (lf 1153029269363392572) (lf 31337759301641)) (node (lf 34638710399019) (lf 8264961083723387158552) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 9150593969139103825978) (lf 974919) (lf 974919)) (node (lf 1153054011731837160) (lf 6125057697579801018376) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 417827) (lf 864780748853870616) (lf 417827) (lf 417827)) (node (lf 105565935583414) (lf 864791188308672552) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810645) (lf 9298276022413756923988) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 1071944681640542220) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 114361155977266) (lf 2617368583)) (node (lf 4228243471) (lf 927848737836482614) (lf 4228243471) (lf 4228243471)) (node (lf 128106595131529) (lf 1080976072298594380) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 950362886474530852) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739465) (lf 3326271) (lf 1153024869840420902) (lf 1006739465)) (node (lf 34638307581975) (lf 1117015863829921888) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405666967695) (lf 1135030259721961518) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091597) (lf 140751649882174) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094446217) (lf 3309933) (lf 140751448555582) (lf 101715094446217)) (node (lf 105015911276715) (lf 9298023787849274884120) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 9150503900445091135552) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 936842190108573704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88858040197222780681601030) (lf 11543052323) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 869299194305118368) (lf 927847081589604392) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214430625952) (lf 114358336774152) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8389615675) (lf 765699907113009166) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 155655) (lf 141304224653501) (lf 140751448162318) (lf 155655)) (node (lf 3825541157) (lf 138549404860456) (lf 3825541157) (lf 3825541157)) (node (lf 117111747322053) (lf 1080980466318344232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 950350790370050062) (lf 1892547) (lf 1892547))) (node (node (lf 2751668233) (lf 3473689) (lf 1098982773421408318) (lf 2751668233)) (node (lf 1369155863667130408) (lf 900827140743299136) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15772278987) (lf 927841584031383598) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 140751649685542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1243039678253408260) (lf 3457357) (lf 1153049059365027882) (lf 1243039678253408260)) (node (lf 9076653869361651925142) (lf 94568200912920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080978823360118984) (lf 9298059833138968330294) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7449927727) (lf 140753461993582) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832279693) (lf 3449251) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 9298167903037351002136) (lf 16980091067) (lf 16980091067)) (node (lf 9150593986187708924056) (lf 8265096218100487585864) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114405) (lf 1153024867827154952) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597579) (lf 141304224751809) (lf 765702107344224292) (lf 1597579)) (node (lf 129205167038635) (lf 136350985904248) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217785703672605851654) (lf 123156845821998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 950357387842568212) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 3162411) (lf 140753864228980) (lf 5033271307)) (node (lf 16443187379) (lf 927851487487967304) (lf 16443187379) (lf 16443187379)) (node (lf 130305886871749) (lf 918839882200645678) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 116012436832306) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691175943) (lf 3359067) (lf 140751448506424) (lf 3691175943)) (node (lf 11511308769138242404392) (lf 927825091356901400) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762089264516544363790356) (lf 9298276005921082507318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 747685508200841224) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1581217) (lf 3506559) (lf 1581217) (lf 1581217)) (node (lf 4362592315) (lf 100059182383144) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 9298239989218691383372) (lf 6510321749) (lf 6510321749)) (node (lf 16577880247) (lf 1153055654153191432) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 140748629737510) (lf 13221568645)) (node (lf 1062952877763674276) (lf 131952334995502) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12101532535098123517960) (lf 1080966176693944378) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986815079) (lf 116011094507580) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988677) (lf 3359031) (lf 1153049058962374692) (lf 11610988677)) (node (lf 846777896962130068) (lf 1008919579315667022) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8707854109071898083468) (lf 1080976068271767598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722662989) (lf 950367286131720252) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10330428896601853558792) (lf 3342691) (lf 140751448539196) (lf 10330428896601853558792)) (node (lf 67624059232299) (lf 7084387477402337886232) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777875) (lf 9298276008120105762874) (lf 1777875) (lf 1777875)) (node (lf 1153054011597586640) (lf 8560027915313891016712) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1466531) (lf 927848735823216664) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 1080963973643681832) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 950336496316022792) (lf 1843297) (lf 1843297)) (node (lf 141303956185305) (lf 936852085981806604) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 846777895753318456) (lf 9597689991)) (node (lf 25841409253391) (lf 1080971125167358006) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 1080977171810222158) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1044951123033391140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 149534520999944) (lf 3522881) (lf 8560090984400371990570) (lf 149534520999944)) (node (lf 101717107957927) (lf 1117024662070427760) (lf 101717107957927) (lf 101717107957927)) (node (lf 1071971074416656582) (lf 7084387493895012302902) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 130307497500845) (lf 1098994320709419076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6789122479188201341064) (lf 3244399) (lf 9003074065242245660740) (lf 6789122479188201341064)) (node (lf 855787295844221098) (lf 8855337958876459368472) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288969) (lf 8855365002464456196160) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 1153019370268934152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88859811120685952352403462) (lf 107214597963816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620096901280) (lf 1116998268757737512) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 942181) (lf 1071972718918615048) (lf 942181) (lf 942181)) (node (lf 16980599019) (lf 1071944681774759950) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 846764700808478740) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 100067101401142) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 1117015860944044072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 950362884998135822) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 127557308776552) (lf 79791760605869319544422404)) (node (lf 11289920813158002606098) (lf 954868685058244672) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 59928551710789) (lf 1116992771199516718) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 950363986388828202) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408787) (lf 3440975) (lf 1153024870645727282) (lf 14295408787)) (node (lf 1515577) (lf 918828892184739864) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 6936606350433440595976) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896832652) (lf 3219847) (lf 120958896832652) (lf 120958896832652)) (node (lf 12953559213) (lf 11543101480) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 9150666034429723279432) (lf 1007699) (lf 1007699)) (node (lf 16443547861) (lf 8707745983091911983112) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 141303956250849) (lf 1044925284241702948) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 107214597963822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 837769597792239670) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 950367283447365652) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3309867) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 12013838485) (lf 1080973874818842696) (lf 12013838485) (lf 12013838485)) (node (lf 114912724033677) (lf 1080969471201902638) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1098994319501459506) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282175639) (lf 3375457) (lf 1153055657374416952) (lf 12282175639)) (node (lf 136901614297241) (lf 1116976278525034520) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002018649834406084) (lf 8855301948771138011194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 846764700003172360) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15101075617) (lf 107215269134371) (lf 15101075617) (lf 15101075617)) (node (lf 34638576148527) (lf 112155286683688) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 9150593980134220103758) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 1152999579327774732) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 855777398426681386) (lf 11074183301)) (node (lf 1062952877763625100) (lf 138549404860462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035271) (lf 927851485944463432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 129756533358700) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3211577) (lf 8560118003799113007142) (lf 1171471)) (node (lf 1098981675118133396) (lf 1008922877850550356) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1504245711217672206) (lf 1117005965339246638) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13429734148749317144652) (lf 1071972722408276028) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10330573028832560988168) (lf 3260777) (lf 8781713131959281877052) (lf 10330573028832560988168)) (node (lf 32439015923739) (lf 9150422813661565763608) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728711) (lf 8265042170506912530496) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 7010510420318724866056) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348921001831055364) (lf 1080953530968047640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691421857) (lf 918836583665713192) (lf 106115691421857) (lf 106115691421857)) (node (lf 23623114844) (lf 950349690455752712) (lf 23623114844) (lf 23623114844)) (node (lf 9445854497302812360920) (lf 1153024868095590412) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134610055) (lf 3375377) (lf 1062950677867495480) (lf 10134610055)) (node (lf 61027123585063) (lf 878307492936286266) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 1117009267364134996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 140751649669156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1812127763) (lf 3260741) (lf 1153022671085568042) (lf 1812127763)) (node (lf 105015777091735) (lf 1135043458626453624) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071970524325265550) (lf 9150422830154240180278) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8855504637150434525356) (lf 130856045379694) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7969822190145161576584) (lf 3457393) (lf 140753059315816) (lf 7969822190145161576584)) (node (lf 1548349) (lf 9150503878454858579992) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 8855392024062220468288) (lf 5973286937) (lf 5973286937)) (node (lf 13724918087124272316500) (lf 936849886690082824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 126455045701766) (lf 109964249595944) (lf 126455045701766) (lf 126455045701766)) (node (lf 614467) (lf 1080973869248479272) (lf 614467) (lf 614467)) (node (lf 942183) (lf 950352989259120652) (lf 942183) (lf 942183)) (node (lf 1135045111048913082) (lf 8781397854696597929998) (lf 1135045111048913082) (lf 1135045111048913082))))) (node (node (node (node (lf 1335429) (lf 8255299647) (lf 140748226986004) (lf 1335429)) (node (lf 57728185999369) (lf 109962706837576) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 1135043453861691432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1062965520066510862) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3309861) (lf 17181573280) (lf 109960357789828)) (node (lf 16308953267) (lf 1080969474624847936) (lf 16308953267) (lf 16308953267)) (node (lf 12249124504285601153092) (lf 918836583665713198) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1925227) (lf 1062965521945559082) (lf 1925227) (lf 1925227))) (node (node (lf 14295441557) (lf 3391829) (lf 936852088934596664) (lf 14295441557)) (node (lf 31339772715033) (lf 1080958478770372632) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728707) (lf 8265096208204882935862) (lf 1728707) (lf 1728707)) (node (lf 131957436268750) (lf 6789041405042750504968) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12819112079) (lf 3441021) (lf 12819112079) (lf 12819112079)) (node (lf 139101174472877) (lf 109962706092072) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810643) (lf 9150512914241415659596) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 1044949471886901256) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 1157563659344281824) (lf 828753601639153702) (lf 2483134469)) (node (lf 130303739125925) (lf 107215269134382) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 1008906383632629814) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1071972719723921428) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3244337) (lf 1153022670682914852) (lf 13624500363)) (node (lf 12685090965) (lf 927853686511222860) (lf 12685090965) (lf 12685090965)) (node (lf 130306960629957) (lf 927851479636181038) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 950367285863284792) (lf 16040943787) (lf 16040943787))) (node (node (lf 1499287) (lf 3490145) (lf 936856487249608764) (lf 1499287)) (node (lf 136902151184537) (lf 7379517368183718068248) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003002017000365523092) (lf 8855355991966666555450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1062937482117349384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123708011454617) (lf 83567380332568) (lf 123708011454617) (lf 123708011454617)) (node (lf 11732417495893935570990) (lf 131948911902760) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16980386013) (lf 8855446078252865290324) (lf 16980386013) (lf 16980386013)) (node (lf 13872496542763149099064) (lf 846764700271607820) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3350935) (lf 140748898172970) (lf 1105927)) (node (lf 7449468971) (lf 864791194952532022) (lf 7449468971) (lf 7449468971)) (node (lf 128107132035269) (lf 1135017068803883080) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 950350791846445092) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593105863866925062) (lf 3178813) (lf 8560136018197622521894) (lf 9961593105863866925062)) (node (lf 31339772796967) (lf 1117009268907638868) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405666967755) (lf 1117009263874179118) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 116012436930622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520954929289) (lf 3178861) (lf 1153055657642852412) (lf 88520954929289)) (node (lf 94905178124557991190806554) (lf 7822284261949826400280) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 7600977398250670227520) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 1153012773199069192) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284114751620) (lf 1116976278525206552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744801) (lf 1116994970222805032) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 950360685572194312) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302006923448) (lf 1153049057351761932) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 114361827065916) (lf 13356032135)) (node (lf 7583686697) (lf 954870335869190202) (lf 7583686697) (lf 7583686697)) (node (lf 5302231115) (lf 1135030262943416416) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 950362886608748582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3375433) (lf 8707709972986590625834) (lf 12013707411)) (node (lf 105015642841255) (lf 837753097467265048) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573321) (lf 7600923349557583544374) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 1062977069569114216) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982567772170) (lf 3178869) (lf 140753864622196) (lf 1270046982567772170)) (node (lf 173731159187514) (lf 9150512885654113337368) (lf 173731159187514) (lf 173731159187514)) (node (lf 16711885013) (lf 9150593972437638709312) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 9002839845076273135624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31338833174565) (lf 116559171977256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1008918473160097832) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 950367282910494732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 8781478919489890746382) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 90117) (lf 141304224768189) (lf 1153024868229808142) (lf 90117)) (node (lf 7046766631) (lf 131954482479144) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 1117005965339246632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 950340894765252622) (lf 1876131) (lf 1876131))) (node (node (lf 22541666164743) (lf 3375385) (lf 140750106132540) (lf 22541666164743)) (node (lf 7583834153) (lf 900825483422728227) (lf 7583834153) (lf 7583834153)) (node (lf 13893214411) (lf 864791188308672558) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 1062965521677123622) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243006692703223812) (lf 3293515) (lf 8781532978078582079530) (lf 1243006692703223812)) (node (lf 135802505322663) (lf 1008889885857480728) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353741) (lf 9298023804341949300790) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449960527) (lf 1099008065611399276) (lf 7449960527) (lf 7449960527))) (node (node (lf 14832377997) (lf 3375481) (lf 1153055660864077932) (lf 14832377997)) (node (lf 139101174472891) (lf 9298113859841822457880) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711885001) (lf 9298077857433082495048) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 8560136001704948105224) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597575) (lf 1720442135784570942) (lf 1153024868632461332) (lf 1597575)) (node (lf 10994736881380117200906) (lf 123156846370912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 4899528711) (lf 112161729380398) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 950349691261059092) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3260711) (lf 1071986464424575084) (lf 1006739467)) (node (lf 12685090995) (lf 1135012670153392192) (lf 12685090995) (lf 12685090995)) (node (lf 114912724082885) (lf 1116994970222805038) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255299691) (lf 950362887414054962) (lf 8255299691) (lf 8255299691))) (node (node (lf 14295408773) (lf 3473751) (lf 1153029269094957112) (lf 14295408773)) (node (lf 66524816023577) (lf 864774695634190360) (lf 66524816023577) (lf 66524816023577)) (node (lf 64327672045589) (lf 9298167919530025418806) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584211053) (lf 936830095480487944) (lf 7584211053) (lf 7584211053))) (node (node (lf 104464343285902) (lf 3408255) (lf 104464343285902) (lf 104464343285902)) (node (lf 1564735) (lf 131952938975272) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 8855446073854818779212) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 1153049057083326472) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 1062940782262845478) (lf 9463472261)) (node (lf 130303739076749) (lf 116561319460910) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532535098123534404) (lf 927843789363068986) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9003074085041038983332) (lf 116009886548010) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988683) (lf 3277107) (lf 1153024869706203172) (lf 11610988683)) (node (lf 12684927125) (lf 1117004870861127756) (lf 12684927125) (lf 12684927125)) (node (lf 8707800064226900869260) (lf 1135017065582231598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 1098994319904112696) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 31337759285257) (lf 3228003) (lf 1044949475376562236) (lf 31337759285257)) (node (lf 34638710399003) (lf 8855256894083166552088) (lf 34638710399003) (lf 34638710399003)) (node (lf 581655) (lf 9298167921729048674362) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 6789140484234552836104) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351843) (lf 878307490654584856) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 918834384642424872) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 9150666047623862812768) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 140748226920460) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764852231) (lf 3227913) (lf 1044932980823097394) (lf 4764852231)) (node (lf 7449600047) (lf 954870335600754742) (lf 7449600047) (lf 7449600047)) (node (lf 128107668971721) (lf 1117004869317623884) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 950363985986175012) (lf 15503777959) (lf 15503777959))) (node (node (lf 122893) (lf 3350935) (lf 1044949473900167206) (lf 122893)) (node (lf 93696104730989123407855638) (lf 1117015865977405536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 113813078204559) (lf 1117024657037197358) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 116012436979780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715631349897) (lf 3342701) (lf 1153049060707205182) (lf 101715631349897)) (node (lf 138001528610995) (lf 7527172385566955733016) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 9298077853035035983936) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159701) (lf 1153014972222357512) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120685952419553314) (lf 11544059944) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 954868679756480552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214162190496) (lf 116012436488200) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 1007731) (lf 801728704132038670) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 155659) (lf 139104664527037) (lf 8781713106670514438158) (lf 155659)) (node (lf 2751766537) (lf 138551552344104) (lf 2751766537) (lf 2751766537)) (node (lf 125908377215173) (lf 1117009263874179112) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 950352989393338382) (lf 1892515) (lf 1892515))) (node (node (lf 4899151881) (lf 3490073) (lf 140750240350270) (lf 4899151881)) (node (lf 1466419) (lf 918839888039215168) (lf 1466419) (lf 1466419)) (node (lf 13893197963) (lf 954863182198259758) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 950357389318963242) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10268876947) (lf 3490125) (lf 6936804531906789441586) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 819749700382408728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898670284) (lf 7822338321638029361206) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7449731119) (lf 140753864646772) (lf 7449731119) (lf 7449731119))) (node (node (lf 103364831641740) (lf 3473785) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107373) (lf 9150666008041444212760) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 8855392028460266979400) (lf 761931) (lf 761931)) (node (lf 16712114389) (lf 936853185225015304) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597587) (lf 141304224686305) (lf 828752502127525924) (lf 1597587)) (node (lf 837764100167843978) (lf 136352529481848) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 131952938975278) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 950360686377500692) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3195179) (lf 6789149506826970382372) (lf 2885804043)) (node (lf 12685041829) (lf 954873083104755784) (lf 12685041829) (lf 12685041829)) (node (lf 112713566560397) (lf 927847081589604398) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261412394) (lf 1044951123972915250) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268893331) (lf 3391835) (lf 1153049060304551992) (lf 10268893331)) (node (lf 12953526455) (lf 954846689523777560) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 7379562422871689527354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 765699906710355976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1843361) (lf 3539327) (lf 1843361) (lf 1843361)) (node (lf 35738356211759) (lf 102258474074152) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 9298276018015710412876) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 720654015100207116) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 801734202898137130) (lf 10000375941)) (node (lf 1062944631225090188) (lf 131954482479150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614661) (lf 1116994973712973882) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 116011228725310) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472325) (lf 3424567) (lf 6936741474914936373286) (lf 13758472325)) (node (lf 1098981675520901284) (lf 1080977173353726030) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1695823) (lf 1117004865827602478) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 116012436914236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573011789929414664) (lf 3178857) (lf 8707908141265799938108) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 7822257240352062128152) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7527172407557188288576) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 1153011673687425032) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 954852741401444376) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 1116992771199516712) (lf 4362575929) (lf 4362575929)) (node (lf 193520556802136) (lf 950337595827666952) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956185273) (lf 8560136003903971360780) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 855785095008075832) (lf 10134560903)) (node (lf 61026049810471) (lf 1116992774085738550) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 1117005968829251662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 1062965521542905892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3547567) (lf 1153019372550635562) (lf 1543675923)) (node (lf 101717107957911) (lf 1135039058432458864) (lf 101717107957911) (lf 101717107957911)) (node (lf 936862535504150670) (lf 7822257256844736544822) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127393965) (lf 140751649931332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 1153055658179723332) (lf 7969714099905612644488)) (node (lf 1126004373065261234) (lf 7600977376260437671960) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120967257) (lf 9150512907644345892928) (lf 8120967257) (lf 8120967257)) (node (lf 66528306045013) (lf 6936804508817045258248) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 127005875298439) (lf 107214866432040) (lf 127005875298439) (lf 127005875298439)) (node (lf 1597507) (lf 1135012667535654952) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 1098994316682887176) (lf 827459) (lf 827459)) (node (lf 16980598971) (lf 140748226936846) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1106053) (lf 9445872513899808129212) (lf 114359947919380) (lf 1106053)) (node (lf 3825541129) (lf 107214598930486) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172896167502018) (lf 1135030259721961512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 950363984509779982) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3195173) (lf 129756332032108) (lf 110511187370119)) (node (lf 11289920815357025861650) (lf 954870336271843392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 42336231399437) (lf 1135007169977434158) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 950367284923760682) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295408787) (lf 3457359) (lf 1153025970157371442) (lf 14295408787)) (node (lf 35737953558569) (lf 927836091439497240) (lf 35737953558569) (lf 35737953558569)) (node (lf 696403) (lf 7822347328837284118582) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 936825697433911304) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 120958896734348) (lf 3375485) (lf 120958896734348) (lf 120958896734348)) (node (lf 1581245) (lf 100067101294632) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 9298239987019668127816) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 8781532959386884407304) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483101701) (lf 141303956250817) (lf 140748495519780) (lf 2483101701)) (node (lf 1053944578863022218) (lf 107214866432046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 900819992575541302) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 116012436586516) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3326251) (lf 1153012775078117412) (lf 13624254603)) (node (lf 16443138213) (lf 1117002671837872200) (lf 16443138213) (lf 16443138213)) (node (lf 130306960662733) (lf 1116998268757737518) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 140751649783858) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237139) (lf 3408225) (lf 8560145037491505184828) (lf 1237139)) (node (lf 12953526425) (lf 1134990677302951960) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 9150449853951027707962) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 882793497022201864) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12953329817) (lf 113262784528419) (lf 12953329817) (lf 12953329817)) (node (lf 4228341815) (lf 113254932529192) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9150666037728258162766) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164312) (lf 747685508469276684) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 114360619106346) (lf 13221666949)) (node (lf 3154468903) (lf 138546787147822) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614601) (lf 1008916279237279816) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 130856044986478) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239495) (lf 3227961) (lf 1153022670817132582) (lf 3154239495)) (node (lf 1098981675520786580) (lf 1080980469741125716) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1504262753983479822) (lf 1135020364117164078) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13429788191944845590604) (lf 1098994320172548156) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330573028832560971784) (lf 3309929) (lf 9003074060844199149628) (lf 10330573028832560971784)) (node (lf 94902964506261946789871642) (lf 7379562404179991855128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023635) (lf 8855337980866691924032) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 936839991085285384) (lf 16846332147) (lf 16846332147))) (node (node (lf 1315106069256880132) (lf 1080971123154092056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744829) (lf 954865381221548072) (lf 141300197744829) (lf 141300197744829)) (node (lf 23623114840) (lf 950350789967396872) (lf 23623114840) (lf 23623114840)) (node (lf 9445854497302812360888) (lf 936853185493450764) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208351879) (lf 3440913) (lf 140749837697080) (lf 11208351879)) (node (lf 61026049777679) (lf 900827140340645946) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 1135023665873649748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 950352991003951142) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422740499) (lf 3293509) (lf 7231970447087142141994) (lf 3422740499)) (node (lf 135802505339063) (lf 94568200863768) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 9297996782744185028662) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368015970476) (lf 134154580263028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 1071986467645800556) (lf 7969822190145161560200)) (node (lf 68723839311931) (lf 9298077831044803428376) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901657) (lf 9150539929242110165056) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 8560117987306438590472) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1035927981061849222) (lf 112161125400616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 1117002666804314152) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 950357387305697292) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 6936741461720796839950) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 210014909153390) (lf 6936723450620822208532) (lf 1597573)) (node (lf 1400875) (lf 109964250415176) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 100067101294638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1071972719321268238) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3326245) (lf 1062977066146562152) (lf 900803497552822404)) (node (lf 12550824083) (lf 1080969471201927232) (lf 12550824083) (lf 12550824083)) (node (lf 12249052438445024641036) (lf 927843783054671918) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449976939) (lf 1071972721200316458) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295441557) (lf 3473749) (lf 8560136028093227171896) (lf 14295441557)) (node (lf 66524279136297) (lf 1116987275789402136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990867) (lf 8855392018564662329398) (lf 1990867) (lf 1990867)) (node (lf 131957436235982) (lf 6936615357632695353352) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12819030159) (lf 3506557) (lf 12819030159) (lf 12819030159)) (node (lf 16980123837) (lf 112161729380392) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 8265096220299510841420) (lf 1810635) (lf 1810635)) (node (lf 974963) (lf 1062963870396416008) (lf 974963) (lf 974963)))) (node (node (node (lf 4630618117) (lf 1157563659344281792) (lf 846768000148668454) (lf 4630618117)) (node (lf 130304812884139) (lf 109964249595950) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259987013) (lf 1080963977670688822) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1098994317488193556) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 3326257) (lf 936852087592419364) (lf 909820592747806859)) (node (lf 16443220153) (lf 954875282128011340) (lf 16443220153) (lf 16443220153)) (node (lf 130305886822541) (lf 954873077803057198) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 116012436881464) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159239) (lf 3514795) (lf 8560172059089269456956) (lf 12282159239)) (node (lf 1116998273120780440) (lf 7527091320773662916632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 729159) (lf 9150503897146556252218) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 1071944681372106760) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 303139) (lf 107212584632344) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 136347495284776) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 9150593983432754987092) (lf 1843421) (lf 1843421)) (node (lf 141303956300021) (lf 114359947853836) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 828760198708920370) (lf 1006706695)) (node (lf 4228243495) (lf 878307492667850806) (lf 4228243495) (lf 4228243495)) (node (lf 114912455598217) (lf 927853684967718988) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 950352990869733412) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3195197) (lf 8707709970787567370278) (lf 13892706443)) (node (lf 34638441930791) (lf 1135023667417153620) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858300559) (lf 1135023662652096558) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 1062965523287736382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715631349911) (lf 3195245) (lf 936856487383826494) (lf 101715631349911)) (node (lf 105016045559987) (lf 8265006119719660945432) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 7822338327135587500096) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 6789167505832317108232) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368103) (lf 1116999920173121560) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1135009369000722472) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214430691536) (lf 950362884595482632) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9445854496202495295672) (lf 1153052355886694412) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 7305658333200028598407) (lf 3227925) (lf 1044938478381236284) (lf 7305658333200028598407)) (node (lf 532527) (lf 1008913531397734458) (lf 532527) (lf 532527)) (node (lf 7181279307) (lf 1117024660526923888) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 950363986120392742) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 945853788350218387) (lf 3408201) (lf 8781496949281563050026) (lf 945853788350218387)) (node (lf 105015642841239) (lf 864774695634141208) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595529) (lf 7822284278442500816950) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856929871) (lf 1071984268823871592) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805747853) (lf 3228021) (lf 1153051262549065832) (lf 10805747853)) (node (lf 173731159212093) (lf 9298086838244058185752) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564368537) (lf 9298167925027583557696) (lf 14564368537) (lf 14564368537)) (node (lf 16712114419) (lf 1153022668803866632) (lf 16712114419) (lf 16712114419))) (node (node (lf 22542605918217) (lf 116561319460904) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1080976068271767592) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 116012436520972) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 1153022669206519822) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 1153025967741452302) (lf 155653)) (node (lf 57728185999399) (lf 136350381572136) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 1135020364117164072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 116009215311886) (lf 1925351) (lf 1925351))) (node (node (lf 1677795333) (lf 3408153) (lf 114361961283646) (lf 1677795333)) (node (lf 925737) (lf 900825489529700416) (lf 925737) (lf 925737)) (node (lf 15772262603) (lf 900819985864507438) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1071972720931880998) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182981044251920580612) (lf 3375437) (lf 1044949474168602666) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 1116976278524985368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 7822320307239519846454) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449960495) (lf 140753327775852) (lf 7449960495) (lf 7449960495))) (node (node (lf 14832607393) (lf 3408249) (lf 1153055660998295662) (lf 14832607393)) (node (lf 12685107373) (lf 8855446045267516456984) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 7822347338732888768584) (lf 14564270233) (lf 14564270233)) (node (lf 16980582645) (lf 8707709954294892953608) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204363) (lf 141304224751857) (lf 1153049057888632852) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 123158389948512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6912860231) (lf 113261241024558) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 950350790772703252) (lf 7315693637) (lf 7315693637))) (node (node (lf 1812045835) (lf 3309863) (lf 140753327358060) (lf 1812045835)) (node (lf 12416606373) (lf 1135014321366990912) (lf 12416606373) (lf 12416606373)) (node (lf 130306155323595) (lf 1135009369000722478) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 950363986925699122) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 3490135) (lf 1062963873617641528) (lf 1237015)) (node (lf 66524279021593) (lf 900803493190025240) (lf 66524279021593) (lf 66524279021593)) (node (lf 64327135043605) (lf 9150666024534118629430) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1153002877594271752) (lf 7584211049) (lf 7584211049))) (node (node (lf 12751913102) (lf 3441023) (lf 12751913102) (lf 12751913102)) (node (lf 35738356244535) (lf 136350985551912) (lf 35738356244535) (lf 35738356244535)) (node (lf 137453719142602) (lf 9150593979034708475980) (lf 137453719142602) (lf 137453719142602)) (node (lf 16712130791) (lf 1153051256106614792) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 1071947981517602854) (lf 10000343173)) (node (lf 130304812884109) (lf 123156241842222) (lf 130304812884109) (lf 130304812884109)) (node (lf 12101460469257547055112) (lf 954865387127341114) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 116010423418930) (lf 1892455) (lf 1892455))) (node (node (lf 13758472331) (lf 3309875) (lf 1044949473765949476) (lf 13758472331)) (node (lf 16443220133) (lf 1135019269370642508) (lf 16443220133) (lf 16443220133)) (node (lf 8707854109071898132620) (lf 954875276826345518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 140751649833016) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 48932092846101) (lf 3260771) (lf 1062963873886076988) (lf 48932092846101)) (node (lf 33539064487979) (lf 9150404799263056248856) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 9150666026733141884986) (lf 974871) (lf 974871)) (node (lf 1153054011731837136) (lf 6936714436824497684488) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1368227) (lf 900827138058944536) (lf 1368227) (lf 1368227)) (node (lf 35738356260921) (lf 954863182198259752) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810637) (lf 9298240000213807661152) (lf 1810637) (lf 1810637)) (node (lf 141303956283577) (lf 6936723446222775697420) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 1071954578587369522) (lf 2617434119)) (node (lf 7449468943) (lf 1008913531129298998) (lf 7449468943) (lf 7449468943)) (node (lf 119311039013001) (lf 1135019267827138636) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 950367284521107492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122889) (lf 3375425) (lf 140751448358950) (lf 122889)) (node (lf 93696104730989123407757334) (lf 1135030264486920288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131405532717199) (lf 1135039055815114798) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1044951125180874820) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307817394313) (lf 3162479) (lf 140751448604740) (lf 119307817394313)) (node (lf 138001528610987) (lf 7822320290746845429784) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 7822347334334842257472) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 6789203534629336137736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811084653856798556166) (lf 13087637544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9445602264933595545760) (lf 1008911876090232872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 1044951121154342920) (lf 843877) (lf 843877)) (node (lf 1007675) (lf 846764700405825550) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548875) (lf 9445872513900345131228) (lf 1153055654555844622) (lf 548875)) (node (lf 7046766629) (lf 11544059950) (lf 7046766629) (lf 7046766629)) (node (lf 117111478853765) (lf 1135023662652096552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 950357387439915022) (lf 1990891) (lf 1990891))) (node (node (lf 4899282953) (lf 3522841) (lf 114362363936836) (lf 4899282953)) (node (lf 11289668611578869858322) (lf 918841539252813888) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8634004080183119200394) (lf 1008906378532012078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 950360687853895722) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876947) (lf 3359055) (lf 7010591508201761865778) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 837764098891923480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898670280) (lf 8855355989767643299894) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110620845065368920025317422) (lf 720652915320127496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120957017686156) (lf 3506553) (lf 120957017686156) (lf 120957017686156)) (node (lf 139100906021037) (lf 9298239960631389061144) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007709) (lf 9150539933640156676168) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 1153025967338799112) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7158066364012550996100) (lf 141304224686273) (lf 846766900637040676) (lf 7158066364012550996100)) (node (lf 1053944578930204834) (lf 138550009159804) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 136350985551918) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 950362885400789012) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3244331) (lf 6936723459416915230756) (lf 5033517067)) (node (lf 12685041813) (lf 954873085252239432) (lf 12685041813) (lf 12685041813)) (node (lf 130305886871693) (lf 954868679756480558) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1062965522482430002) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253527) (lf 3440987) (lf 1153051259327840312) (lf 1253527)) (node (lf 12416639129) (lf 1008889885857529880) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 7527136375461634375738) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 801728703729385480) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12953329817) (lf 13086605347) (lf 12953329817) (lf 12953329817)) (node (lf 4362592311) (lf 105557411610664) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 8855392031758801862734) (lf 8389402717) (lf 8389402717)) (node (lf 1117028513516142774) (lf 6936615359831718608908) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 828755800662409258) (lf 11074117765)) (node (lf 1062952877763674252) (lf 136350381572142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147973) (lf 1135009372222488634) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 116011631378500) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758734477) (lf 3506487) (lf 6936804525309719674918) (lf 13758734477)) (node (lf 1098981675520901268) (lf 1117005970372755534) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 61028197523471) (lf 1135019264605519918) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 1044951124644003900) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10330573028832560988180) (lf 3211625) (lf 8781695117560772362300) (lf 10330573028832560988180)) (node (lf 34638576050203) (lf 8264979098121896673304) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023641) (lf 7600959383852160712768) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 6789149491433807593480) (lf 7852679219) (lf 7852679219))) (node (node (lf 1315073083908046852) (lf 954870333587488792) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1441187619047702584) (lf 1135007169977434152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 950340894362599432) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956054201) (lf 8707709956493916209164) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 114361558630456) (lf 11208302727)) (node (lf 61027123585067) (lf 1116999922186387510) (lf 61027123585067) (lf 61027123585067)) (node (lf 7969930299079227113608) (lf 1135020367338766414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1071972720797663268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3178821) (lf 7010591503803715354666) (lf 1812111379)) (node (lf 135802102669491) (lf 1135039060579942512) (lf 135802102669491) (lf 135802102669491)) (node (lf 1071971074416656526) (lf 8264979114614571089974) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298240007368016167116) (lf 127557510496360) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 1062977069367787624) (lf 7969822190145161576596)) (node (lf 1126004373065261226) (lf 7822338305145354944536) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6510288921) (lf 9298086860234290741312) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300565) (lf 7010591485112017682440) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 100066766635142) (lf 105564055535656) (lf 100066766635142) (lf 100066766635142)) (node (lf 565315) (lf 954873077803057192) (lf 565315) (lf 565315)) (node (lf 827427) (lf 140751649439752) (lf 827427) (lf 827427)) (node (lf 16846315707) (lf 6936723447322287325198) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 9335178535360133824700) (lf 1044923084413141012) (lf 1138821)) (node (lf 7046897705) (lf 102266125443130) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 1117024657037197352) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 950367283044712462) (lf 1990819) (lf 1990819))) (node (node (lf 83572078723204) (lf 3227941) (lf 130855843659886) (lf 83572078723204)) (node (lf 12550856883) (lf 1008913531800387648) (lf 12550856883) (lf 12550856883)) (node (lf 59929625468997) (lf 864793387331960878) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621465800) (lf 116012436766762) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10268876933) (lf 3490127) (lf 1153049059901898802) (lf 10268876933)) (node (lf 35737953558553) (lf 954857689203769368) (lf 35737953558553) (lf 35737953558553)) (node (lf 942163) (lf 8855364996966898057270) (lf 942163) (lf 942163)) (node (lf 131957436268774) (lf 1152998479547695112) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10805764239) (lf 3391869) (lf 10805764239) (lf 10805764239)) (node (lf 16980123837) (lf 102266124582952) (lf 16980123837) (lf 16980123837)) (node (lf 1007643) (lf 9298276015816687157320) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 141303956119745) (lf 765703206855852070) (lf 4630585349)) (node (lf 103915460059301) (lf 105557411610659) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503777927) (lf 918834391085056054) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1044951121959649300) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3178801) (lf 6936804524210208047140) (lf 11476787339)) (node (lf 16443138197) (lf 1135017068199903304) (lf 16443138197) (lf 16443138197)) (node (lf 121510062301325) (lf 1135012667535654958) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 950362887816708152) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159251) (lf 3440993) (lf 8707718990081450033212) (lf 12282159251)) (node (lf 16711688377) (lf 6863008534118911098904) (lf 16711688377) (lf 16711688377)) (node (lf 9003002018649834406036) (lf 9298023806540972556346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 114359947821064) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15100813465) (lf 123158389325859) (lf 15100813465) (lf 15100813465)) (node (lf 4228341807) (lf 116553870065704) (lf 4228341807) (lf 4228341807)) (node (lf 15101305045) (lf 9298239990318203011150) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466033208) (lf 765699906978791436) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1044928582776586282) (lf 13221798021)) (node (lf 4228243499) (lf 138551552344110) (lf 4228243499) (lf 4228243499)) (node (lf 128106595147913) (lf 1080973873275338824) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 134154579869812) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723143) (lf 3277113) (lf 7231970444888118886438) (lf 5301723143)) (node (lf 1499191) (lf 1080980471888609364) (lf 1499191) (lf 1499191)) (node (lf 1504262753983447054) (lf 1008922871206674478) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13429788193594314358860) (lf 140750105501756) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 88520954929301) (lf 3342697) (lf 1153051259596275772) (lf 88520954929301)) (node (lf 94905178124558541550665770) (lf 7527136356769936703512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728663) (lf 9150485886046581620800) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 1116976278524944408) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 1008908577555300392) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345474257) (lf 950352988990685192) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445854497302812229816) (lf 1153025967607234572) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 855787294031331388) (lf 13355835527)) (node (lf 4362461225) (lf 918841538850160698) (lf 4362461225) (lf 4362461225)) (node (lf 8560262142083443753096) (lf 1080987067414872160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 950357389050527782) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422773267) (lf 3342661) (lf 936852087995072554) (lf 3422773267)) (node (lf 101717107859607) (lf 83565971046424) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573325) (lf 7379562420672666271798) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298226494919463764140) (lf 17181573203) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3959644179) (lf 3359091) (lf 140753327751276) (lf 3959644179)) (node (lf 173727132655674) (lf 7822347312344609701912) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101272277) (lf 9298113881832055013440) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 8707691939896383438856) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1035927981061849222) (lf 112163272884264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 1135017065582231592) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 950360685840629772) (lf 876611) (lf 876611)) (node (lf 68727329366077) (lf 8781451897892126474254) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138823) (lf 210014909153342) (lf 1153022669609173012) (lf 1138823)) (node (lf 10994520702000933650442) (lf 113261241720910) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1630279) (lf 102266124582958) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1098994317085540366) (lf 7852597349) (lf 7852597349))) (node (node (lf 109961364447366) (lf 3162407) (lf 1071984265401319528) (lf 109961364447366)) (node (lf 16308986035) (lf 1080971125838446656) (lf 16308986035) (lf 16308986035)) (node (lf 12249124496039062568972) (lf 954865381221548078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8255283307) (lf 1098994318964588586) (lf 8255283307) (lf 8255283307))) (node (node (lf 1220741) (lf 3490133) (lf 8707709980683172020280) (lf 1220741)) (node (lf 66524279136281) (lf 1135001674298916888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728659) (lf 9298113876334496874550) (lf 1728659) (lf 1728659)) (node (lf 131407344877774) (lf 936826796945555464) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10738647182) (lf 3539325) (lf 10738647182) (lf 10738647182)) (node (lf 1548461) (lf 113261241024552) (lf 1548461) (lf 1548461)) (node (lf 2056413) (lf 8855392030659290234956) (lf 2056413) (lf 2056413)) (node (lf 7986896951) (lf 1071971069651173384) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483200005) (lf 1157563659344150720) (lf 882796797167697958) (lf 2483200005)) (node (lf 130303739125901) (lf 112163272884270) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1116992774689718326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 140751649538068) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3162419) (lf 8560136017098110894116) (lf 1155085)) (node (lf 12416491669) (lf 954875284275494988) (lf 12416491669) (lf 12416491669)) (node (lf 130306960629901) (lf 1008916274136809518) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 1044951124375568440) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3539297) (lf 8707746011679214305340) (lf 1253401)) (node (lf 1531963) (lf 7600878297068635340824) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 9298077849736501100602) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 1098966279136378888) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 319523) (lf 878301993096364056) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 138546786975784) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9150666041026793046100) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 1044923083876270092) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 846774597218435122) (lf 2617319431)) (node (lf 3154436111) (lf 900827140072210486) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906181) (lf 954875282731991116) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 950357388916310052) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892706439) (lf 3244349) (lf 8781496947082539794470) (lf 13892706439)) (node (lf 34638307680295) (lf 1080987066810892384) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405666967751) (lf 1080987063388209198) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 1071972722542493758) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094462601) (lf 3244397) (lf 1153029269497610302) (lf 101715094462601)) (node (lf 105016045559979) (lf 8855301930079440338968) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108004269683425430) (lf 8265060184905422045248) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9224480056519836713138) (lf 6936741458422261956616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724216359) (lf 1134996726496591896) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728417) (lf 900825483422728232) (lf 141300197728417) (lf 141300197728417)) (node (lf 1013430876934635680) (lf 950363984107126792) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 2056315) (lf 1153055654421626892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3277077) (lf 1062952876890751036) (lf 1122313)) (node (lf 7583834159) (lf 1080971125435793466) (lf 7583834159) (lf 7583834159)) (node (lf 5167996939) (lf 1135039059036438640) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205487591464) (lf 950367284655325222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3424585) (lf 1153024870108856362) (lf 1220629)) (node (lf 135802505322675) (lf 918817891967893528) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353743) (lf 8265006136212335362102) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 1099005866588143720) (lf 7584211023) (lf 7584211023))) (node (node (lf 12684894357) (lf 3277173) (lf 1153052362060709992) (lf 12684894357)) (node (lf 12953559227) (lf 8265096191712208519192) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 9298239982621621616704) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 7010609499510527197192) (lf 16980549875) (lf 16980549875))) (node (node (lf 57727112241189) (lf 123156241842216) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734143692805) (lf 1117004865827602472) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 1044951121422778380) (lf 1925349) (lf 1925349)) (node (lf 14020088509751603462204) (lf 936852086116024334) (lf 14020088509751603462204) (lf 14020088509751603462204)))))) (node (node (node (node (node (lf 90119) (lf 141304224719037) (lf 1071971070053826574) (lf 90119)) (node (lf 57727112241161) (lf 136352529055784) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1008922871206674472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 950349690858405902) (lf 1990887) (lf 1990887))) (node (node (lf 4899020805) (lf 3424537) (lf 1044939577892864062) (lf 4899020805)) (node (lf 925761) (lf 900825483422752832) (lf 925761) (lf 925761)) (node (lf 13758980235) (lf 918834384642424878) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 1098994318696153126) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1243039678052057092) (lf 3391821) (lf 140751448391722) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 1134990677302902808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322191048) (lf 8855337975369133785142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449927759) (lf 1099009165123027054) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684796045) (lf 3424633) (lf 12684796045) (lf 12684796045)) (node (lf 1548475) (lf 9150593950447406153752) (lf 1548475) (lf 1548475)) (node (lf 16711884953) (lf 9298086864632337252424) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205973) (lf 8781496930589865377800) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1335435) (lf 141304224751841) (lf 747687708834709540) (lf 1335435)) (node (lf 102815948431499) (lf 131954482970736) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302181895) (lf 116559775957038) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 950352989795991572) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3326247) (lf 140753461575790) (lf 2885787659)) (node (lf 12416606357) (lf 918844288233209928) (lf 12416606357) (lf 12416606357)) (node (lf 114912724082829) (lf 900825483422728238) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266859) (lf 950367285460631602) (lf 8255266859) (lf 8255266859))) (node (node (lf 3691192343) (lf 3539287) (lf 1098992670636671032) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 918817891967942680) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 102762974726248130400632900) (lf 9298239977124063477814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 738678308946083848) (lf 7584194665) (lf 7584194665))) (node (node (lf 1319065) (lf 3473791) (lf 1319065) (lf 1319065)) (node (lf 35738356244527) (lf 138550008840232) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 9150666036628746534988) (lf 1810525) (lf 1810525)) (node (lf 16712130743) (lf 1153052355618258952) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1098969579281874982) (lf 11074084997)) (node (lf 846771849111306380) (lf 123158389325870) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532535098123534344) (lf 1008908582655885370) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449944167) (lf 116010826072120) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3326259) (lf 140751448342564) (lf 112711552835723)) (node (lf 16443023509) (lf 954876383787122766) (lf 16443023509) (lf 16443023509)) (node (lf 8707854107422429315212) (lf 1008918473160097838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 950363987596787772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 48932092846089) (lf 3309923) (lf 1098992670905106492) (lf 48932092846089)) (node (lf 33539064422427) (lf 9297978751853001097240) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104419557378146326) (lf 9298239979323086733370) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1153054011731804368) (lf 936838891573641224) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1400995) (lf 918841536568459288) (lf 1400995) (lf 1400995)) (node (lf 4362592317) (lf 1008906378532012072) (lf 4362592317) (lf 4362592317)) (node (lf 2072797) (lf 9298276029010826690656) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 1153019370537369612) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 140749435043890) (lf 4765048839)) (node (lf 34637770743847) (lf 1080963977066709046) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035209) (lf 954876382243618894) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 116012436717604) (lf 1908841) (lf 1908841))) (node (node (lf 106505) (lf 3506497) (lf 8781713119864653971494) (lf 106505)) (node (lf 105015777091763) (lf 1117024659922944112) (lf 105015777091763) (lf 105015777091763)) (node (lf 131405532684431) (lf 1135043453861691438) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 1062965523690389572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119309428007049) (lf 3211631) (lf 1153049061109858372) (lf 119309428007049)) (node (lf 138001260109995) (lf 8265042148516679974936) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 8265069192104676802624) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867109) (lf 936846588155150344) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88859811120682653817520134) (lf 13086605352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151776) (lf 1080969471201902632) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876645) (lf 1062965519663857672) (lf 876645) (lf 876645)) (node (lf 16980599027) (lf 114359947870222) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 548883) (lf 9445872513900345131196) (lf 747685509006147604) (lf 548883)) (node (lf 57728185999397) (lf 13087637550) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 1080987063388209192) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 950360685974847502) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3244315) (lf 140750643003460) (lf 40134926082057)) (node (lf 11289920815357227327522) (lf 927848738507571264) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1679437) (lf 1080963973643681838) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 950362886877184042) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220755) (lf 3408207) (lf 1153022671622438962) (lf 1220755)) (node (lf 9076653868811560468630) (lf 900814493675225112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 9150503894947532996662) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090831) (lf 6789032397843495747592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120958896832660) (lf 3187075) (lf 120958896832660) (lf 120958896832660)) (node (lf 16980091067) (lf 9298275989428408090648) (lf 16980091067) (lf 16980091067)) (node (lf 680011) (lf 8855446071655795523656) (lf 680011) (lf 680011)) (node (lf 16980549845) (lf 936856483759947784) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 141304224555201) (lf 114360216453156) (lf 1089541)) (node (lf 1053936882281627786) (lf 138551552737404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 138550008840238) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 950363984912433172) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3260715) (lf 936839992964333604) (lf 9597722763)) (node (lf 16443220147) (lf 1008916280780783688) (lf 16443220147) (lf 16443220147)) (node (lf 130306155323589) (lf 1008911876090232878) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1071972721737187378) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3318163) (lf 1153052358839484472) (lf 10268893319)) (node (lf 16711622839) (lf 1080947480969199640) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 7822284280641524072506) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 828750301493657608) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15100813465) (lf 107214597963811) (lf 15100813465) (lf 15100813465)) (node (lf 4362592303) (lf 109955994992680) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 9150539936938691559502) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 936826797213990924) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 846770199171924010) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 136352529055790) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 918844286689706056) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 127557510103144) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3522871) (lf 936849888703348774) (lf 918828891447050372)) (node (lf 1098979476094877844) (lf 1135020368882270286) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1504262753983479878) (lf 954876376337989678) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13429788193594314408036) (lf 1062965523153518652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 84628054252196339615170568) (lf 3228009) (lf 1153049060572987452) (lf 84628054252196339615170568)) (node (lf 67624193450027) (lf 8855274908481676066840) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777815) (lf 7822320312737077985344) (lf 1777815) (lf 1777815)) (node (lf 111830139851395719213236274) (lf 6936723444023752441864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1315106069458231330) (lf 1008913529116033048) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691421881) (lf 864793387331960872) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556802136) (lf 116009215262728) (lf 193520556802136) (lf 193520556802136)) (node (lf 136904835801273) (lf 8781496932788888633356) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13355786375) (lf 3293455) (lf 1044936279357980728) (lf 13355786375)) (node (lf 61026049810447) (lf 1135014320695902262) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 1080980470345105492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1098994318561935396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3227973) (lf 936849888971784234) (lf 3422724115)) (node (lf 105015777091751) (lf 1135043456478969976) (lf 105015777091751) (lf 105015777091751)) (node (lf 1071971074416623758) (lf 8855274924974350483510) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298240007368016167084) (lf 129756533751916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 1071984268622545000) (lf 7969822186296669536392)) (node (lf 1126003273486450858) (lf 8855355973274968883224) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8120901705) (lf 8265096213702441074752) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250681444) (lf 7231952413996934955016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 126456052375714) (lf 107215269134376) (lf 126456052375714) (lf 126456052375714)) (node (lf 581699) (lf 1008916274136809512) (lf 581699) (lf 581699)) (node (lf 876647) (lf 950340894631034892) (lf 876647) (lf 876647)) (node (lf 16846250171) (lf 8707610878401625505806) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 9445872510601273245884) (lf 1062937482922655764) (lf 1204357)) (node (lf 7046766601) (lf 107214867365946) (lf 7046766601) (lf 7046766601)) (node (lf 8412634141899923931268) (lf 1135039055815114792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1044951121556996110) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3260709) (lf 134154378543220) (lf 900803497552822404)) (node (lf 12282388627) (lf 1080969471201902627) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 900822184887795758) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621449416) (lf 1044951123436044330) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1253525) (lf 3375445) (lf 7010609525898806263864) (lf 1253525)) (node (lf 66524816023607) (lf 1008900884732313624) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 9298086854736732602422) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 720654014831771656) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12819112087) (lf 3416479) (lf 12819112087) (lf 12819112087)) (node (lf 12953559213) (lf 105564659515432) (lf 12953559213) (lf 12953559213)) (node (lf 12765696388744587329562) (lf 7822347340931912024140) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 991351) (lf 1153029265873731592) (lf 991351) (lf 991351)))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 801732003874881574) (lf 1409392645)) (node (lf 95119232770189) (lf 105557613084718) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486430125394151096454) (lf 927841590339813430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1062965520469164052) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3211569) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 12685090981) (lf 1135017070347386952) (lf 12685090981) (lf 12685090981)) (node (lf 130306155323533) (lf 918844280247222318) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 950363987328352312) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237127) (lf 3473761) (lf 1153025970828460092) (lf 1237127)) (node (lf 16711622809) (lf 7084369463003828371480) (lf 16711622809) (lf 16711622809)) (node (lf 9002984002601856041108) (lf 7822338323837052616762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 1044923083607834632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15101075617) (lf 89620398538776) (lf 15101075617) (lf 15101075617)) (node (lf 4228309039) (lf 123151745138728) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 9298276019115222040654) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543862660726840) (lf 828750301762093068) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 1071950180540858410) (lf 7231862348606289805445)) (node (lf 3154468879) (lf 878304194132918326) (lf 3154468879) (lf 3154468879)) (node (lf 119311039013061) (lf 1117002670294368328) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 17181597856) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3391803) (lf 936852087726637094) (lf 5301985295)) (node (lf 34638441930803) (lf 1117009266760155220) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858300615) (lf 1080980466318344238) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091627) (lf 140751649865788) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84122774184073) (lf 3457387) (lf 1153052359107919932) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 7600923333064909127704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 9298059838636526469184) (lf 2023623) (lf 2023623)) (node (lf 16846348531) (lf 9002758780282980319240) (lf 16846348531) (lf 16846348531))) (node (node (lf 15369347237) (lf 1116982327987077144) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744825) (lf 1080966172666970152) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 950357387037261832) (lf 141302345441441) (lf 141302345441441)) (node (lf 9187586568371679461560) (lf 140751448145932) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 882808891795603516) (lf 11208417415)) (node (lf 385065) (lf 927848738104918074) (lf 385065) (lf 385065)) (node (lf 1663051) (lf 1117015864433901664) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 950360687585460262) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10134659219) (lf 3293511) (lf 8560136020396645777450) (lf 10134659219)) (node (lf 135802102669479) (lf 819738698689347608) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595533) (lf 7527136373262611120182) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 17181597904) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3959644171) (lf 3391859) (lf 140753461969006) (lf 3959644171)) (node (lf 1423205656265465914) (lf 8855364980474223640600) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14564368585) (lf 8855446067257749012544) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 8781478916191355863048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2751782949) (lf 113262784528424) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 954875276826345512) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 950362884863918092) (lf 942147) (lf 942147)) (node (lf 14020088513050675347548) (lf 1153019370671587342) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204359) (lf 210014909087806) (lf 936852086518677524) (lf 1204359)) (node (lf 10994736881380318601250) (lf 113262785298510) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302198343) (lf 105564659515438) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 140751649488910) (lf 7047258181) (lf 7047258181))) (node (node (lf 109961364447364) (lf 3211559) (lf 1099005863165591656) (lf 109961364447364)) (node (lf 16308920467) (lf 1116998271643877440) (lf 16308920467) (lf 16308920467)) (node (lf 12249124504285601153036) (lf 1008908577555300398) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315742795) (lf 140751649718314) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295408773) (lf 3359063) (lf 1153024871048380472) (lf 14295408773)) (node (lf 35737953443865) (lf 819738698689396760) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 8855446061760190873654) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1152999579059339272) (lf 1974385) (lf 1974385))) (node (node (lf 12751995030) (lf 3359103) (lf 12751995030) (lf 12751995030)) (node (lf 16980091053) (lf 116559775957032) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 9150539935839179931724) (lf 1728715) (lf 1728715)) (node (lf 974951) (lf 1098992667415445512) (lf 974951) (lf 974951)))) (node (node (node (lf 4630683653) (lf 1157563658807279808) (lf 114360350670886) (lf 4630683653)) (node (lf 103915460010125) (lf 113262784528430) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 1135007173199233078) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 116009483894820) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167489035) (lf 3195187) (lf 8707709969688055742500) (lf 5167489035)) (node (lf 16443187365) (lf 1008918479804039244) (lf 16443187365) (lf 16443187365)) (node (lf 8707854109071898132676) (lf 1080973869248479278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1062965522885083192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 3162467) (lf 8781532987974186729532) (lf 31337759301653)) (node (lf 34638710399027) (lf 7822239225953552613400) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 8855446063959214129210) (lf 729111) (lf 729111)) (node (lf 9445818464107210014928) (lf 140748226887688) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 352291) (lf 878304192119652376) (lf 352291) (lf 352291)) (node (lf 12819325111) (lf 837769590141796392) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 9298239993616737894484) (lf 16980353237) (lf 16980353237)) (node (lf 141303956299961) (lf 1062937482385784844) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 855781796473192498) (lf 4764803079)) (node (lf 7449468967) (lf 918841538581725238) (lf 7449468967) (lf 7449468967)) (node (lf 119310502109321) (lf 1008918478260535372) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 950360687451242532) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3277117) (lf 9002857875967457067046) (lf 113259295359110)) (node (lf 30239992635415) (lf 1080987068958376032) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858267791) (lf 1117015860944044078) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 1098994320306765886) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954912905) (lf 3260781) (lf 1044949475510779966) (lf 88520954912905)) (node (lf 103916399648939) (lf 9150449835259330035736) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 8855355995265201438784) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7231889363602151653384) (lf 2007157) (lf 2007157))) (node (node (lf 30239724199943) (lf 1135014318682636312) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197695649) (lf 918839882200645672) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214430691488) (lf 950367282642059272) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 1024123) (lf 747685508603494414) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1677795335) (lf 3293461) (lf 1071960076145508412) (lf 1677795335)) (node (lf 925743) (lf 1116999922454822970) (lf 925743) (lf 925743)) (node (lf 7181295691) (lf 1135043457082949752) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205353373736) (lf 116012436733990) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 46730922074131) (lf 3457353) (lf 1153025969620500522) (lf 46730922074131)) (node (lf 100617327796375) (lf 927825091356852248) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 8855301946572114755638) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 140753059340392) (lf 7584210991) (lf 7584210991))) (node (node (lf 14832378005) (lf 3309941) (lf 1153055660595642472) (lf 14832378005)) (node (lf 106115557187757) (lf 8855392002071987912728) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711950553) (lf 9298276011418640646208) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 7231970428395444469768) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825541159) (lf 123158389325864) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1135019264605519912) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1098994316951322636) (lf 1990885) (lf 1990885)) (node (lf 141304224768245) (lf 8560136005003482988558) (lf 141304224768245) (lf 141304224768245)))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c4248f9f1f361fd40eb8623046e3d8435081bf246e02f46f081050a3e14942918f8f07e6106c24786d312b2211c454921b04420d1c1a480ad0156165c494886110e203a2082c6f51f020f2c02691db048621247cf8f9b0fea075c31182371ec21a840df9237242a08540ff8f991ea648cc367895912ba211c42688a910f625ec11087750006002c1928104a467196c4248f9f0dea3e047cd87f50c461a840df81c30e3e1a3c3d7877512f2211c45482210156478478e521590923e7c37a8f811f361fd431186a124021c7c39391911f32195434787af0eea48464bd884d11ba0dea900c6cf051249144ad51db8dea3e041e588491f3e070c0ec86350c763e647cd8727042a1fd45d18b97174e20b43a446f590923e7c0e18de305860adc7918f710dea013411f81d923ce18d47c78f990a4a08543d8887f973e21fc5d246f5856e3dc41558f6705863c8c4248f9f03863c4c01b91db23ce3e3c1f686290a4a47fc203848f2402125c7cd863b0d66076437a8015071208c2900cf1323b6479c7c788491f3e0b0c79180370a4a0aac7b380ef03863d8491b92010c7607640099211014e0b0c79182ab1ece03bc4248f9f0e9a070415b8f71038622a445e822105221a9416c8f9d1ea6197c0f851ff81de1d340e088ed11e2211c42888bd10fa25f48ff8290a4033e3c7898f9b0986125c61151db85863c8c01b82ab1ece03bc4248f9f0e9a070415b8f71046a09040ea81d707223d8491b8f9b0d42029c3118221115222b4423884d10f225644bc88c10522476c24784971f1e0fcc20d851f23ff1dc418e8104a3b73e6c3688287050a2eb245cc6a1037e029c24b91da909348048ff863f242a08e411b92331e26490445c82c7057e0acc7918f711ece00dc1e581c101de0dd446c88db11ba211c424884d117a22dc43d920905120c6408148b9867a490431f91ff242a08e491982370386492405a871904663e7430291e11ea606f432782bf05663dc47b383cb03fe490c45c52499e26038c78e5245932222da920d1ff0386490419e92491ea649140f8801d00e61c6478e82651f3949260e1825f04ba491e7ce8f1d016a1c62922c1c30c0a197c1198f9d016a099478e524385aa0b647a981ed03de00743028232a48347fc90a82371e2618fc11c923303860b1c15f82b31e463dc47b3803707960704077837511b2236c46e88471092213445e894d10f64824149810305aa0b642f485f106320c747a98677247f07bc91ec65b1f3148568ff863f0386076416382bf056600547918f711ece0f2c0e0923b06ea23644239215117a3d4c16c9208a477070c19e822aa3ff18fc0e18f61037e48dc8ff81d9057e0acc162804d1ee23d9c7c08f1307960d1490351ffa46e3d840df82c51f0247fc90d88a9057e211c7b888d924730f2c1ba51dba3b608828ffcf61068a47fa91bcf61238e095c91b80731e3948de7b081c3238e09644b1c1f10cbe3e7242cc85912c522e645c8288a46b263c44e52339f361c7c39391911f323e84918c6550f861a3a917c48f018148b63968fa0917322e40f188a1909a22824a4c5f910b22522915c6a1043d48a638f8714a44f1bb4912c6af0d621692911c6ad0e2948867b091c704aa0be47c5521f851222744c788b4a43b185c01681eb0c2e00b43d5813b0619486e90d821f1e261a841218f9aa437029c10e5219913e485e4c888aaa42b004c00a81f10c0a08ba909c8bd131e25e2908c84710f2041a907c8bd108e483646c8374a4171acc117520981de0a32461c8511185481e0538375043a48168fa88d8a407070c0ec5201858a3e028ffc2b31ecd219e8fa8866a3fb0fcc02a8641082d47ee1f980550c8210628fcc3610e3121fe2bc853690ab215443f51f79e263e3c6f18f9b0986125c62e85c10a7147d64c788a8a3e7227c45fc991117d47c60e0800900b20a4416a81f28993007411744c38992166c261486d925e21b28f7c57723db170429a51eb90d247a64c088eea3cf070c02a864103b147964ae91e3930222528f0c07303e1477e313803d03a5250e42689430bf1477635c822ea3b71b44454898f12b11bde2da85750bb9091612286f38de617f437b51d9837e018413481e4a3af0c8418b832315ed475618d8325166d474e8949149078a45828e8c05d0c9a07928e7cc17182a1da460451cd873a075408e82d2a39702e42d2498b8eaa18c43c948ff8a9202dc2d2485d816a1acc119485b9316263442d885d11fe222c2238543029d47264b988fea38f3d4c1298f608d2f1cf434ac6970bf61a528e2c287238709ec59751c1840607dc7a451bf8afe20c42ef51bd89ea120c275445d88ba11342ae51bb8d721c5a8dcc3610542183411951b78d6e1c4a8dac36f08eb1fbc3f6861688df11d42a5846e8d6f1adc35a85a4a36712242d286b509e146c62c2816ea35f16140b851ad926619fe4cb89188cfb19fc2f2867ca357265c49951a988f2126a8d3c48b09e1245642e8914a34b151440e51a389f2468621584ee8e371fac40a47198d7208ca0b9c71b0c0a1c620b4c1730a9e05a28cfc6a10d9d467632386a50e19466e09981a48db71b6c3738616a33315cc18e87b4a32f15842d485cea32b16ac2e851938b56126a8c8cf9d0e463e6a8c7c56d0ba546362d5918b8ada172a8c4c0b30b4909b60df826d0682087a8c3c1bb03a1) (ReplayFast.packedGroup 6 0x227444f898f1322224445581cf0bce495a20dc1cf11de07343138f9f08363e6a92dcba9052a2eaa92cc0710ab9237e4b588dea4af02ac134822083d30b6c0f4525583920be40f75253837607e413881e2a4a302d4117524f87da125c203524da3ea2242925c92f11e549163f986ed0bf61c52920d2351121074e0dd81d2897b12b425e85a4895712ac2d241e984ce0d0410f821d0bde001c0f4523f8cae185a90dc721248117b639085eca40f10bc0164f2387da14942024851820a3d1c42881f71ea60ba40e4820d247d2146428924505d207240f6833d020a3d1c0398f1d05463e047918891112a263c4c088a911ba486c7b082570156481a922c85105d20724922860703dd49160e482e90542007c0f652438392181430681f5003e0a8291dcf9d1f1609b6352826ca40b224c9228288a3f3072400e802503ea181c150485183923d4c428825d238e097c12d8f1d1f3a3e2c05a91f890a321444c788911e4704147a388ef05523e7a20dc637020a3d1c0178041007a00e47c78f231e260fcc297841a91df06ec31581ce90a33d4c0e481051e8e06ec90282a705460aa47918f811f3e48ec4778f61246e0d047c588511f4123be0828f4703763e0401e81cd112a26044ae862b24961ae435988ef2485492e9258f1301c63c7405a8232a49702c411952439f363e748c892418d361b3a91dc1051e8e06ec791803d039a22544c088dd1ea60cf491b921b1ec14816454889d039204147a381bb05aa481417381e10c8a17942f7864f1f16000400380611f3a3c740e8822111263d844c886b9016a22dc119835f1f020f1c9148288a46f22a444e821f043a17bc00381e4a4370cf41b08f8b242b0f1c1ba5211912a260446e8374a40f06ec10e5205820a3d1c0dd82d505d23d4c0fb81e28fb706ec31081d283e701e40f947d38fa615343ed494f9302253a8edcf1d0cbe25fe03981f492fb0f2c14449798b862042478c8ad11424762477c7f51f3521164228010917b038c789488d9f421954398871490ff06f416c828e90f318ec37748498c8e211e39286768ee31aec2d246f583023cd225cc3f3083712ec20d44a987da18a42928406869312e425485a4820b21247cf81051ee21dc41a480511e4621247cf80551f1e149437a8f81005e00540828f7103aa0a947b381c101de041c43c8847117a0a4c1a2923b1ec121ae4c788bc90bf054442ac85f11190d267d088491f3e04147b883490ee31d343b84349820a3dc41a48771854a3d9a1a4c6f51f020d2479181051ee207040778771108e22f41498291067a0cfc16a8f8b10a30f5c1e0484d8b461312407c773020e21544bf477190923e7c37a8f810ee23e6c3fa862306923c8c4ac89790ee6147c2928f8f07e6190420d848f24291dc61a48f23020a3dc437a8f8110923e7c0e1863b03b208e41528f61246e3d9c0df83450e9a03bc149921b0e9723044c088ac8bdb1a6c32386cf0bf225644c7893e8693041415e8f70868f203c2ce8816820b1bd47c088491f3e0f2c0828349068e17b43148f8f23ce08e47b092371e2621ac7c04347869221247cf8de31f42476c02a80511f1e3c8c292887f1f321cdc6f188491f3e476c0288f2300aa3e3c292887f1f321bd47c083ed005e006c1a38fa10fe60d2431d83cb0386481c0ff8f53240a196c348868f08721ebc20288ef11e247fc42688511ece23744be82f906ea1dc47c5874b0682185c3598f60a40f014402a81d5173e1bcc2de853890ff014402a82150f62075443f52058cb607cc347807700f21f243de855ca3b70414789834923b608e47b081bf246e1bd47c083cb10d7481c1a08f8b01c6148e79a81991e390d1e1a4863b020a3c4c37a8f81079621247cf83470a46476c11c82b11ec248dc79181bf014e00dc1bd88d911ba237c423884d10a222a44bd886b044203042f9848f0ee6147c2928f8f0da70fcc20d452386921bd47c083cb10923e7c017805500a23e3c79183ed0a4a0dec46e884d11de25ec202877508721ebc3d88f991f421cdc34a434786221bd44248f67068e476c02882cc868f07041a486f51f020f2c11c8f61246e0d1a1a4c52300aa0fcc37a8f81079621247cf8f9b0fea0d240eb86230da6123c20d91fd0a3e15dc90282b11ece1d349088772a40b378c8f646d38dea3e041e588491f3e3e6c3fa834903ae188c1bd88dd11be2134428897b12be1b4c36a85f3240948ce4af885111be0dea90ac8491f3e1bd47c08f9b0fea188c36986d50d321c7c39391911f32195438a45238dea3e041e588491f3e3e6c3fa834903ae188c0828f131f1e0fb401d84970a463c8c1588f670e9a48542018439246621444af86d50e3e1c9c8c88f990caa1a42919cf8f07da0414789803b1f36125c4248f9f0c461bd47c083cb0fea0d240eb85231e460ac47b3874d242a100c21c84c311be25f41bb876f067e1ebc3d88f8b1e6a3e647d0869307b2196c5ef81ff1ea548564248f9f0dea3e047cd87f50c4623bc478884d10a225744be86d5240b1dbc38f872723221ebc7cc91f78caa1a3a430c8f112d625f2291c49700760fb43fa86230a4a0dec20391e911b90d2608288491f3e479c8ed8f8f00a23c8c29291f6820b1bd47c083cb10923e7c02691db046e090c7b092371f3606fc3fa81051e460ac47b38347868a486c9028376820b1bd47c0804d23b6)) (q (ReplayFast.packedGroup 6 0x2e7c2d8875f095a2e5c8d58ba10ac21f947a987f9066a1fdc2898931126626844cb8929133e2464295852701fa063c2e28b9b07f612443658b990b2e2e8c2c1868b068620cc40e87950fb13d4e3af9223172a1e2c5cf84ad172e46ac7a98ba0895b16c41d48373111a37844ca853d132e24cc25685cf24d912b62d8888d132a265c49984ad232e2e8293ac1b524e716ec0c748858ace144c44248cf91d6233a938c5830d161f624b1c963123146ae2bf91aaa4df24c492fc9a1133d488e911925f03522e5a92fd22324be49b60d58ba0a4bf1e2c5cf9197126226844cf8785174e1f7c92f9263172649ae3d3813924cf0a541978308a4c71e841d6881ca4471e2c5cf8f9b0ebe488c9318ba711522e842e38f1d24cb03f40c752638f162e7c3ef926324ca497c4cf89a11262465c2dd8ba0a4c71e2c5cf92231f361d7c931926590a22bcc0cf8139172649945cb87a10fbe1e2c5cf926724d30edc5c85267903a422c4cf883513422e844989196a4cb0c541d6908b0f8a41aa931c7df0a260e8c1df8b930f4220744cf89a1031e245c07e81170a56159c5795261822e063a92fc3a3077e20743d08b92a4bb04640c75253877e2e72923c3af172146ae0db91aa9f373e6c3c58b9ea48b207491bc99f134223941e641159266173a085c115021600b2256d2230b7615fc2ee85df11522e9c25683a3075a2e4c5cec139033d12b6446899b127624744ca89971346144c6f084ad0a7a2e7429384f909ea2e641fd8b9aa44716c42d48ba711522e827cdd22307262e5c3af8f9b174216ec8df922d974609f45c852298b76177a911c75f03563e6c5d05221885611ca7cdc5a906e20e841c38f9aa38f265c4ca51ab8b7620d42ef519188923e7e48c8f9d932e23ea7cdcba7172a1f843fc8f53917a465a7a3c785174d3c7628985610a563c4e8d691969bc31f7c446881d132a258e4cb89a2910b14ac0a68919132e2212454c57f115123ce096816c91a31fe42e788bda3562652455c29506111e1e28b87870d6e185a3c0c7770f02185a454c5b9104e177a44ec7b5112b24e449d898c911b1f7c3fc488b972209ec5cb4851825a067a0e8c04103a11bd62bb85c10a65198e2de84090a65148e191857302a112b6418882717462e9c37e84958fbe207a20dc0b123b90d3e33186610ab90d3635c871483e7071433181f285ff263449d888a84db21ac44842458c5e1a3a112c63308ba1a4a0f4c48f0da1000e082885100063d4c20d8891131e22a444e8f711e8e08240dd82451ec2471c1128f8b079207a44b18f80844b08942914261809600b2122c2251e3a000c7a98895083622444c7889d10a23dc40828f47041207240dd8261016a3e2c38c8f9d04be193c91081e3078622aa112c0031ea6106c448898f113a21447b881051e8e08240dd825d04d201847b081e50c9e19347ce8f990d722232001c895083622444c788a9039204147a381bb00063e2c17c924323f209141198f1d1ec248ec7ce865f03dd000e0e4800305aa089478980e31e3a091603981ec844b1bd41308f6100060b5420d8891131e22a4112400390a23dc41e481051e8e08240dd82611ec2095420d88911126263c4c888a911a222dc19482890f5e1c7c45e80031f3a4644352826d24761c941108f811e3a3e647d080a700e6037c32d862f10123c4c3468245085612b4274400390a23dc40828f47041209847b082550792106c4498991116e0a2438f88d106521ebc44c892f11e622444c788a9039206ec6f18de10df2197c7cf8f9b0c4e1c9c350922b1f3208841a6834f0006003405680ab1e3a25fc17f83010f2e1c5440d85fd13461a344cb843908ba24ac7c78597092a100a7cfc65f04c23d8412a88511ee20f240828f470412106c4498991116e0a2438f922292c72e441c88bac917b09847b08255020a3d1c20d8891131e22a40e481bb003a028411086a512c509864288f71079209849108f1d1f3e02c445e4f9f912a21447b881051e8e08240e4871904661acc7cf5221912a21447b881051e8e08240e480b510ba1c647cfd191240a106a130c8950392098c1309246912b21447b8833d1f3e3e2c1e488951ec20d7c7c092110835476e16d864f24a525fe32d897e912b21447b88f9f1f160f2419e81051e8e08240dd8255112a106c4488893131e26444549237116e087c7a982890d32197c91448959f3e3e2c12a81051e8e0cf40dd8f9d0d4a087c4568981112a106e4288f71020a3d1c104841a9f3f0cf44288f71020a3d1c10481bb06c20d6c1b18f61083622444c788a91f3e3e7412c86a5043d3e7e4288f71020a3d1c7c08f610796082420d8895130223741bb87f3112626444a68891131e22a46f191db0d321a847cd922d248a3e7c25e8246a3b704147a38f61039206ec111821f0156471c91091da9f3f21447b881051e8e082434c85e70bde1a847cd86ef0bf618dc3178f9f1f321ec491486768deb1bd47c0523d80e601dc0d244c98cbe1ae426481f491570b541e04225839204147a381bb115607bc00f80730c0e197c1508f1d1f3a0cf405586a504de089291dc6a504de02ac11048ab9156106c448898f115207240f881ed0cbe0be491d48ef8cb64782455c8511ee207240828f47041e48f40f8441b820a3d1c0dd841a84d3018413481bb115607942f285ef039e493492b48ab8376) (q (ReplayFast.packedGroup 6 0x4ae2173c3a3095a2e945d0856b07061e5c96a8ba725a22e543f2881d133e268449891970b9e2e7c2d3851702421e3c29c91e705a60b9c16852d58b5a4b4e3ef9280a5a30efc1c149198b622462967c14d259b0bfc3da4307932e2612182c3050ab60c1a48cc7df0f2e144c2b287691231222e4458f9b07054b2e2bd816ca59316741b552c78a261da429552c58f1e14d2961c37307994b063cb83a924894afe1d483cca57b1e5c3f2881ca4bb0c8c8f7c7970f6924662958919123a265c49d89851346266c5cdc7b310361c843fb4b998cfe26121c1c88b07260e0a5c9c56b11a316b4468480d8a2e47ba1c1c88b03520e0c4068ba08707222c0d48383174e12b45d28b930f3215ac2d685cf127224ec4c68b99031e497408b919915e52e662568ba50ad60e0c5d385ad0b9e24e449d898d1266265c48c888b03522e4c3cc85c10b8a2e7c5cd85130ed2149c29587b523320fec07e831115e62e64096858502d9235e4cb88d693cb144c1fd852693c7010c06748c993422322406c9e513c6222c2e58af30b760e0c5d387df095a2e945c98799031e49748cc880d130549761c18ba7095a2e943b48121173d172e2dd812d0b02067c0ce85df07a60f5c0c885cb031d3d8e2e0925c8707222c0d4888b07062e844178f62870712b45d2856b11160e6c2e38b9313c6279495e8191031e2bcc02580fd024e0c740a68883110e26844c488c9133e24d41c1919707462e7c0cf81a1022204dc057802c9ec72e4c2568ba5111648b42c08af3063a15f45cc854f0b8e0e6c4f19299033a06440c78b95015e0274115808b1ec63dec7c48345054e3da295ec88b0736171c93052bba4be260a48fc9a1123e151a8f6c51723d94ae608c857b0a694ade28292978afa176a932c3ad0fbe4a5c47248e991d623a2472c8e511060f340a6837124c94ad608b92b38b8e0e840c752b1934e244e4b98912a55f022c0a852ad8f1e16fc40852ab866605a2954c48309d14a9e3cc92a58fca4a861d99281903a49f693785ce901b26844cf880c870712b45d28799103a1f743ef87e5174e2e541c1929907760494096836b15e60a2c18e82e2a45b20bc850c5b90bbd205e2b7866d0f6d12b62568ba123562e5c8508816895b12b440b888b10522e9c2d69281126226844cf87df035220347cd8b92a033022c79a49e1a31200b240bc8170352205c4f08e5787260fa2343c6810d0e1f9c4084817902e2e845c8c57f115716ec0d585de902f2e5c2568817172a2e8c5d38e57172612b44f087a70faa153c1df88aa902f0ea43f28b91095a27843e98667034e2bcc2b6881717261e9c3ea858324fa2e644988935011626844c4899f11fa20742a08446902f0c5440b4b91895a278483992a115e60c545c987a70faa15e45cf9197126226844cf92a517222e9a0ecc11d03b12e463ef84ad13c241cc9508af3062a2e4c3d387d50a9e1f4c4f19019033a0e8c40f8b91245a1a048f0825f20914a964f0907307424a8e1e59082a543278425685870faa156c08b816c8daf16dc28185da8d0f1a1c36b8616a53f150c0a552698116052a406c7a124d11b5e36b87e910194a762b485cca537156c94cc3bb033d4a5e4d0899f24c549a6934881c93c30cd44f048cb9312232a94ac14d252724d491bc989110d460e3659182a4531e943d18616a15316ec94449e193c22e5c18881ab034e2e84579881724514226088802c9747171c3f5838f1021205e1d690a9079a0dc41438ba31cae2e9c41288169caf12b43ef85ad24c649bc9404817895a171c40b88110dc21f745cd926324de46324f0cb972112278472b8ba1214320c491650898622153c2af85870af215fc0cf8af3173e2e841d185a90b9e24c44d088c9133e4a4c94a5087875a48dc9314e5793c21f2c5cb8311095a1ebc19b8af31cae067c09c8b93075a42848549089210e1f7c3f187e5079a18741bc876f11ba25ee4c0897a9caf0c441d18e57252b2e543f290a124530cbc5c94e5787460efc5c88b9321421f7c5d3827d1cad42a625688e511ce268449d899f1272498c2c692809caf20945d149e193c248a45d049e1972e0c4419b8af320320e8c4f08b950fca42845c98139245a1e9c72b84ad0fa2157432c868b252d42862b684ad024e498c4cf89a111ca220c49883cd029a4a041b880fd0b4e063a80cd295033d27865cb8e57095a42a43d789e313c20efc916871f25321f043d290a103de1874824864d0cee2554471889b039e40cc8f382bd211e406429b8525173d4a665c884ad13c61f44345868103de412494b819b04ba3faa94bce5713ca06742ae8075086e137c84c5295a11604e41d68b92a5270e8c1df8b9317221e84093882104be0b92948c4e10e2d4a3e3178690a51b145c2de8534a5170e1c0c952898a2e14d2298c4090a614a068cb85cf173e157c2b685170b824a02943c9310ba141ae1e5906aa50b145c2985283927624e2940caf3023214d293fc137013f10bc2ae409d813a004c04f527d8b0e15e42bf8af3173e2e842d4918aa4f7022c22252798ef61e2430b5277852a0da2936c7e106e61fe2911c29506d53d1e2c3816c895b12b47a34f538dfe207a2e5c171015e01a408544ada4462e543af878b173e12b45cb81a90ebe488c5ca878b173e12b45cb91ab174216c42b08f530b953e6e1de8b9c9ea73e6c9118b950f16) (ReplayFast.packedGroup 6 0x4ee09d89888bb715fc41885daa6b70e3c40a53598b521da48d6d197235a149a9abd2b1099d4d56484891aa6a71354958881e822b14a433f8114a6a304843c9534f826600b29a6c79726971f7c40e53498a9e067214bc29701f54d1e31e8416a68b16ec2ee443d8f32159c28987690b6246644c18985123e19fc21e8526a68711e426853418c42461a99fc5a90ed24cf62e691ad0a554c8609980fa9f3f3e7c22253178cbe07d2988c53923fa0b4a953c8531249495e00181050595493e1368290a45718cc20b51f1a3e21eca8efc66d08911ee649791df0f720fe43af8538a4371da48cc520982a248dc98b51f18a82110a3dcc66d0f71477e47e892f0cda110c2a087b6a3ab11e426751d180a6105a8e0c6ff076e20828dcc4a50b493c76215846a973f0c6499049a1808a0124299499780de15724c8c75f01fa14da4c7c5b50bb5262609a802c920b1264267890d1209261e3f993108f0f1de43c34687904a1a1a42dc57110b526060e291f092ef1e845cf49758b523c724b9c56b254d172e0d985ca92db07248dc41d18c5a07424b5c61b243525960de925692b7189492744c9838e13224abc32123a9255610091c0928f07049044945840e47424a0c1bf245524ee0dd91de83c306f40f0429183820a42147c1c1051d0a4e0e08292851b070414641e5837a07920f1c1bd03c508860df8220843b06fc10e4223837e088a10fc1bf043d100e1f68402880b0fb4202440787da101a0e7c1bb039d14ae289852a8a4f144c29341cd8376073242bc93b10ad212e4c0884a90f7260443d48639302218a469c98111a5248e4c8892291b7264446d48939322224a49fc99112b51aae4b986aa921325cc484487592e621d2447c989111d24be4c489869253265c4944903932e240a483c997120d1d3e4d0874e9243268449048e391c625b2496c8e312a923d647188f4890324bc2404429925e10a2437c92f10dd2196497886491ab25ac46a487d92d621f2493c98f124d21164c788449257263c4b2474f92ea1d3a494c9770e9d1aae4ab86aa8bf325142fc4927927e17e2492c9470bf1248e4a085f88b2f24b42cb49219252165a481c92b0b2d151e491854691ef249c2a3488f9242151a42bc9250a8d12064818480885323dc2144179911e05e2008c8570021213e42780109097212c008533b8c9a079e0de81e68a6315dc2de8530a673069c42851998f32466237ac5170de912a601f84a892ff07144bf523b837e48ea928c1c724a147860e291e08837071c20d485d838e217238cc1c70e31104e1f9841288330fcc20c475d8a361d7207dc51d01f507d60e281f48457071c11541f1838a07c20f7c1c503dd07b60e281ec8a73145c29c45338a2e14ca29bc5170a6d12361fb848c882b0fcc20a441787e6105a21bc3f5086d08ce0e38232845b071c1164231838e08c2117c1c7045d3d9e0018f6685430724150530b8afa4c2a99bc3bf05cd4cd60d48f9a91df07144775333805a042c095816aa66316ec2be850503561772997c5830d161f5a996c0fd03194cae2d685ce983f307c0c246878b8e1e141d086870fa514d62bc85c10a2e048429a5329885a1572993c3fb08894c960448184a64711e424c45358f1614d2990c127110f15b4443815090bf15b442f9196a63f120c262531d8292221e4438989126a462a42fc85f12794c6e95d87b4a633010c04a5317926a174a98ac6310f26181c34752c58b82145c09092c4a62710ac2ae53118fbe20fc3fc868b0ebe1f5a987c4550ab94c361df81390611221618c812711094c2e2db84ff0bb94c2628285e2921724ec485530791d6266a7cec41f235211147ce8906a60b18d43484c1f84ee307a96fc1dd21c124e68c58939126a24ec4c4898d110e15cc192808f0ce64b7a981c31b0f321ed2980c3070ff14bfe2b98325011e19cc0a882ff0f6d4bf62db84f5097d4bee07e8148a5f303f494452f781fa05b297ac7e90fce185a47ec98911f942262dc9088a5bf4b7c0a852c18fca4b02979c5b91056177a4cfc7b7130626844cf881c9183260446052f1912a1eda977c7e507661e8440e52ed8df213c2975c31b25d31e643db52e7817a127a972c90d11f114a62898528a5c716e4970c581035e177a96fc5450f6d21c64868870a5bb070c16552db87f6110a0ecc2cb03b20b3296cc8cb05c9214e008892f10a547760e391dca5af18bc30b491d81120542444d1c9111123ae49d891c90ef23ac43b4873829248dc439490d93422432967c7eb07121e1440852bf8caa1c4a911c7eb0712488a905c089011a2c3a0a9c1c7241505260a9853f0291422641592b6973f0edc5cf496fa4be25ba298c5170a61198e28b8662974f107c223497192e625c25d2c54f0ab61f525d0c7a50d021f425cfc1dd05c92e5e27d91a0972b1b842e18814932b1ed4183c3071329222e2b992ce830b06140d5888a95e72e643da4185830a06a444544ad82464222173c139034906162568ba5174215ac4458b9705ce0dc40c2817d07422e9c2d685cf126624e44cb893b132a239c95f8b9524da1d7c3b48b9f0a2e14d42bd8af2a57f0e1c1734af395e60c8c95f42e7895a2e945d08b970ad61e5c1738b950fca0ea440e9247933e26841c1c9310ba50b9e1738ba1172e491c2568ba50f2e15ac1c192d5174e1fac91152d18196064a95cc5170b82)))) (q (q (ReplayFast.packedGroup 6 0x14ec2e6422d845a08cc0588250aa131d3443f5507809218cc2308416a13b428c393909ca9871e5ca615505823214caa81c6390c7a0d1a7a0c20d0406085c7a0550181f20a82a7fc1fd039d53f62b59456a9f71cac12254f995c619b455754f782be0252a7ac04729e718ec90154f1868a43faa77c1ad033d53b60dc922ca9d71ae411654e985ba434a978d2f10b9d539e32f93dea9cb16d42ba85dea8eb1e5ca3a54e38ff60dc4a70c1a90321537e2b585cea9bb06a41cd83e6a9b716ac2e654d981ba036c0164feb81ca3faa9b3c56d0116174c9499366a9af0fbc325842912a619e2a6ac50729a71d2427087408e2f18243078716a9a3170494252f9925e48dc97c46638aee14c4331875f01fa222aa21c5772885533e43e8106a99b15cc0a654218ae6508297cc57325f246629e0c5b32781532e2c984cea993156427852f9a5f205329e0c7df0d9615d42da84792722268c48391c709324f043fb490b88f21bf424f890b1035222e3cc888aa98f16741b654c58fbe530e3da92bb103553061a781f4a337466c0d294bf8ab204dc27594bd891600b2358c6b1091952ee2bb8472a97303ec01654b784ba4112a5ac04b009e14ca9abc70b083e11e49ab8822a9671f843fc54b1815e037a02fc58f08f211ec48f892500be10a2a57c0e71fad52b61c083e6a957461ca54c679294f24b444d54a58fca4a02a51c54f0ab211c2a50c621230e49040f2545d87460f3ca2e549f8f424b5299ec5a9267952761d88b30a93706a4a4953b78b5215849db5499a816100aa4bc3bb03411ff63da83070ff9524e2e39492a92b04cc0cf54938736063aa48c5c30dd6204a44ec75f1139523e270850aa91b11e4269548b8dc6204a9a7c137269d52262b2856f16c9521e3858fe895e71da457954498b6e5122a42c6cb0fc21fea984c57d2611520e2b9808b26cd52061fd908e95e72bcc293547f8c1a1bc2a3ec381031d51ee123885d04a151be2b5946ea8f3014c36954778116221aa3ac7a1168951ce2c685cea8e349f4410546f8aca15cc5be546d8b5e14aaa35c46308a2157232cc6590cae15726ddcb810ada36ea9aac5af093e4d54295407f8c6201faa34c4f30981519e0df81d0a8cb16a494054638dc21b8c06754618f424a0294ad2952319517e093814ca8bb41d41eb9082a8b71e5ca25545987f614a2983d30711194c6e3ef931b1039515e9fc87b4a8ab15cc49792370f6e15140a654538156095c10e545189fa17820a9c23d02a5513e1148616a89b233c4d5544b8aca1da42d893b89117049c44554498a061782a23c57d0bbd51168cc8faba5764bba78bcfab01ce3c5aa21c42b09f611caa20c40d023e1bd2a15d42b08d550fe42c86d0a87b1be43a0543b8b861b8425f54398ed21ed2a1bc5830d1611aaa1ac015012d50ce37f8820a86302d4016407f8c5e0d1a008c94900fe0042a17c4e10a1921e63598878a85b1f941da881c87c720b41ca83e2923b0c9448e52cf8b8e4b3aa15c0490da550a61fb85a4a84f18fc3c94895a43622548cb54258b8e20a496754238ed24ddaa10c08b0cda0bfaa0fc6550c62185a7a9c3b51ea54ff69fe8374a83b2354194541b85520daaa0cc637282f1ab430b5415912a4662a09c089064a221a5cdc7df0f2e2e6aa08c1a9183d503e0448b9ea81b074ca05c8f51135502631c8416a80f036c0ce54058b5e46a49aa85269217242c4d44b9997321ecaa01c7a12803223c4d253ff80d202629fec94311b94fee24384c6a7f326349fbd2830b9d4fd69da8192a7e7155c23953f1885613a29f7d2830ba14fb623c8920a7d71e8c3ae53e9809e10529f3c63d08314f9620f91d4a7c716a42b083fb02294f8620c863909894f7e03981f4a7bb19cc97553db8b8a063a9ecd39d10294d6e3f5935aa7af039426a53d58f424d2a9e9c76927994f4632086d293170b244c582d2a79f24d449793cd8f2e1eca9e5c913126d4f260968170a787045c9e15333825e4cca9e3c42b0a154f1635686f0a7870cdc0b453c187f21d7c94253bf819e02bc0ce53bd87f2126a9ddc913134e20828c8c3fb0b5e464429453b995e614aa9dbd2950b994ed60278416a65b02f49964857824e1e8442b89a910354ece9c189a6a763133c958881aa75f03740ce53ad815e033a9d5c5bb03214ea61d1819ea74f14142dd857d0bb94e9609b806903394a7e22484470a4a4a7a9d1c49f0b261fda9d0c2c10576063a9bac5710ebe14e41fc844926ea11129cfc54302a14e762d184c6a73701f423853998f0a1f4a9cbc069012d4e463ef87972721027e038809ea72b1f7c40d53938a8a1ed29c8c6fd10354e3e3d482990eb94e362c9881aa71715d4962498f8aea263a9c4c6170913122438784e88fdf0a5499b836b06d21fbc92853878d36186c33c86d1270b24fc4a653839226134a9c0c7df26ff1e5c40d537d86ce169217fd36705fe4ba29bdc045012d0a5e3038792826b04d414b5369818a4da29bcc0b523b94dde9b382ff23314dd62a187b102a14dce2a18444a6e3010c067801d012d4dbe3cb881ca5f31d7c97c44e58d6e139424652e9863a4ba2803c57725891c0638080d7200d4db61d0881497432e8497a8810a6d71f7c3fb5369890e13029b3c127063a05429b2c79725a94d8e20f84d0a6c319dc491894ca6bf012420a535d8c6e1bba4c4c4850b49) (q (ReplayFast.packedGroup 6 0x593e99a81a90726063c07e812116fe346c445c31d1115560e2e08b7f2b06346a974c56b0b564ba4a4d80fd0a5619fc49994daa5d34cd49748b8d1a4e560e8cc898d25064632a51ca6714d200b2974c56b0b564cd40d485cf25d224cc1fc867f258e03f4b278137026616ac2b585cf126a24bc1c9818b0ad659443cc91990f6627444e9866729462c640219582aca3299c5348c3b2c62560ab27c93124be06a40cf83a326994f1e23893c708dd58263b496090af635c2b04c75f0ed258246b852ab8366045c955564d8c7251e2b25cd1b235a341ab24c3fb22c9591e0368098ac7b471c33f85b30aca1da4293963d2c3146b61fd91aca8af1e5ca2b564581fa0484a258db8ac87497c9a6564181164dd2b1fc3f90a712fc60458bf0ac7b12443fb563ba3fa14e2b1cc1c305914c462e381210f1e4c42b17d3e92c5e1052b1bc57d09f24882b1ac28103091b26b1a907c8d8b1b243628922ac6b45542ec9144abd716ec2ba95ea860f0c1c3fb53b188f2107c9d856339df21c94780563181920e74b17c11d031558b60618190ac570fd428c855cac5354142bd93472c114cce2a79332ac4f0a6cb12c12b01f5588e2a4855502d958860e481c50615200e2e38803031d448e898901d0a4a448ab0fc6330da5587603480430131586e707855cac33144c2d78902ac2f19b48c856158f2e584e37e96119042583e958948cac1b0b4c16487550541582e097809302d549861c39260ac1304648f64de187520dcc6f0426187424acc08782610321581e2e083872c0b04840c753b18f2e1f9437e93b09bc31e5c2d787691bc1580e2be84f90bb958062d983fb15e557fe2dd857502424a22afed25f123e16449b755fb8b5e5162ab3c13701ee00b2aacc1c52ab153fe0e29566a9530834a5454c58f2e5312a42c5b3290924762b9891ca6ef15cc9bb42ff8ae60bfa272c59b09c946462b19190a46318c491854f7808a53da8e0c7a123814d6631094fe9b7751bc6dd43e3866a0f8a974c56126b11d3e2b992e88a2b14543a749298a2a24a2240c3f1090110a61f78428abcf0e54af343558c7a0d52afcc7df24c553ee32a94faa9df04b4a77551589165452a8ec5c72a3952262b99488a6d317149b45223877e488a0e8c1bb03a1256e01d895a822b15842d48114abeb04b4afa452f8aea14baad7c1b52b5d53b62c094eca9971f941d4936ea97b1bf4a65881e89db13bc2768433297957de0d3818eabeb06b494c44e5816e13924cac797132a2232479c1a711e5241623c8904abe70b4c16487550f2557c63f585c30b4957be1f995ed8b8257ae0908532a6c711e49b1550b8fca542aaf4c373290941ae1e3906aabcf20a4af2c785068d578e2b6856715a1578641983e8abbf171c0c855dd8af25342aedc0cd098d54162e09504a5fb0fcc1fb92fcabb30e8c1f055d78aea16d494255d58ed245fa513ca1f0dfa289aae9c3f32a0957463f885a4a2df045c0c5516da2da1c8c8b755cf8f2e52924e2c9db0cda2712ae6c6fd0e16292aa7cc5ab29f93d06a7c8ade92ab3d044aa90b104163d52ae5c089110d08b61168248ab93171cae3c3f70a3257163f585a4ab8713dca1dc3f307ee50eaa82c57b2a095706371839f068d50de1f983f5286d56fe2e08532ab7b15e429955bb8b0e14641fa87a702621572adcc3391e8d56de0a9836eab6b2a341fd8a92ab670c8ca664f1d89f63c722cac6670e8114be2da853286ab14bc20c435386aa16541a955b18caa1ad430b55af8b7654c299fc56b267d56b693792ee9f5715cc7d592e8ab57004c00e80ce8973013c31c84b8ab532fa45f1876917d5569e5288a550c2d5696158836aab47054c1b655a18392071c1b741538162054aacfc6bf0c2d25160de8944901f1d34407426d84da0a4aaced4a70ced53ce02694f2ab3717f4901422b816208aaaccc635009a480aacbd24d2a695656352821eab27196c0f755918e9a0a4aac7c20d0309563632d82ef03dd562e31a8047240555d63159574ab13196c122c7370489561e2338098ab0b196c0fa5583818600b2ac0d24d03a522e631288b8aaff196cabec06d03e955ee3508220aaf31d34077924f03a555de0368094aaeb00e40e95573913621643675571996a1c2c6b6556f8cbe07baab6d23312d555ae03981ecaad31a6c36855678cb65562ab2c06d03e1558e03681ecaac301b432d81f0aabf1c94144555d8f861e4aaadc5691a9d55660f880230c2d555e0f5830aaaab0acc185555380ba5502aa8c06d2a9f197c0f8554d85b6078aaa5c6a5044152a631087250c8e52a40e755498e4a551e323867884e701841399540aa8b01b401655438526003c4a455418c9e0792a9fc6dd0c2d54f632681e4aa7702d438c5539925a229aa9bc65f23c154d601c81ccaa67493411055318b02177aa97c2cb0a5e0b22a96c033230d54ae313952923ca1b42948c6ad0cbe1cbc94855298072461aa93c45b23f954962f285ef0da1548e0538253044154860d9818aaa3f1c2c40f551d871e06420dcc581037205b2a8dc6ad0dd9055e035815726f554662bc85bf0f064a12a8bc711086213a2a8ac0db0175544e2308633009210629d3c1b5274d54462b4932aaa1f15a42e945ed8c3617b27a9c7e51ea554362e280cd0325542e37e853b103614f42a085cd099f4f2c267453b934e26a44899283099e) (ReplayFast.packedGroup 6 0x53f280bc6f3202d5b5e034802ca8731594a1c51f18ed247c29eec56f27b94c0e2b2876926055b5613d8c2eada751cc9b753e1a7c21302b48c27b2d21566e25893e8845f013405882372b3608bab68c0fd28a95b3e2db85030bb95b3614985e903a55b2e1b8818aad930e1c0c75189a3121232b63c0fd28955b162b5932aa58f16c496356bb87165aeab61c5b124d95b0627a85dcad7f16042ee56bd8b8a5aee0668190ad731b9406684c4899f164c20f84cea727238c44d453f8a7e4e4ab5ac3fb2d6947c62d783fb0cda47c2b5bc27b19795ad62b285af0a4d59ae48b891b24be2424b35881cad671eac99456b1846e36e2b57c27b05022edab56c8431e155aae31c8412ad53171cb5451f18ade47c2b54c38f03255a9e3c6877d0c2d5a9641584fd131d5a8e1d08812a5cf092412386c125cd47c6293891b0cfe47244c291f0ad430db4b4fc6bd09195a7607e8192ad3719b43a742eb85d61572b4cc54123a95a5e2be842b09f211b2903c3f5240d522e415948aa747241c8e393a2ad2b0fe424e56378d821272854c575296a42a2a15c4f9085615f4a159636ad2718e4317846aad230a1c6724c17850e305ab47c0c302755a36371935aad1721f408156858f320c5c3da4523864624bc91b88cb0e9e4664ad9852305c60b943a680ef2d095a2663a827d18515a1eb438cdd05062edab43c27504fa303ab42c29323e62512b3ec1212cf95a0e2ce8192ad030b4c31b95f2acff1da43fc567d8f2247b2b3dc6010c121a3ab1dc5fb2c7559e630486130f5a58aaae8c6130c1e0fdcae856778c02182434656758c1207c2b39c4710e7211b2b38c08d0ce64642b37c6030c161a3a9dcc565277159b6278873509d559ae2c9849aacd3023458053d180aa4f42b33c08b1e7d59960db839b105e0fa2b31c4670d290d660df81c106b159864b1946ca7eb170429c880d25d24fd2b2fc5fb0f5959763ac87aca68f07b40f78077069d42a62ba90a9268e14ba4d0c45b1342105ab2dd25f238159661a290f0a8ff02e411945ff8bfe51fa250c1c3038e091a24ec49d0b161282b2bd25f26dd59562a6854f0615594e95d8816a457116491552c78aca4b1ab28c34506e9592e020862d080a492c44c9186ac8b1acc376563b8c0a1bb2b04c6b304653fae7f58f3e97db022c0448becac0320dc1f455cf8fea45eaac1c54d0a9e0c22838c0690129405e80b90708c1b17f43068792a02f405c0a18f38a9270be415054598c7a510602786d285f70bf417d855ca76f170415f8d8aa6d7590c4c9936aa62344bc392912aa5d318dc31c85389b1315942b78d88a32711e4385853b1041371638580d7291936e605880ce9b1f089c1b64d8b901a58ea6bec31d0f3224bc465919905c61d7c14582cc9ad34aec9a64d3f8b8214e244ec797113934c60458d0895bb1c743a34a9b876a4a0254cc6d90c2d2a5e03e888680bf017c4ca8d77267216ac54b8cff0ad6173449a892f034e4ad46be960926062f9a54bc3bf1531265608b81a7025a06741c983332556548447980690086161404c405f932a35dc5ae805f152d2a6656e8d30952f16ac6a9893917cd27461d0931080bf26546bb856b16ba274467f831d00be03f4b28405f824e0c743cc84390ad616ac54b8a9b0b9e24c449989352ca2241c49788870e9e466430e875f101a35c428988950ec6149448f8d7d0c96171c1d0805f032602f48c949d1932a35dc2d5856b0b9e24cc33f893124be274407e81211ae24b1c6be92231a6232c43cb942c93a326546bb856b13a235c428b85c12882203437a90070efe0fe409a85ab153a2a642e78933120e307c1ce8193017a030c8d4849b005a35a423b842f01ba16948d993370fe1274609c89951aee15ac2d58b5d13a235f42e383a12446064c69880bd0b9e24f443b8add034a0344074808917cd2b762b583a32b9d27464ca87691aee15ac2d58b5d0b9e24d449791ef064a2f9a4cad335132a27445c28d1f1b1e15cc18e8d8b01fa4cd468f879915ba2b7c0d483930242591408e8db91b8a16bca2c85c7122e538492f964f07764bbc69f4d8ba66a347c3cc81a929263714b008d931b7127469db92e913a204846c553b7a5d22744ac152e98726274497481a9031e17046c5cb7f26ce362a974c1a9266a346c6c9c5c11a4f0e4c0c749d1a66a274407e93e316d24edc68349d18ad616ac99a81a92926274469391ad0ed24d9c5c64d27a66a06a4a4989d11b2622545b449d18a3e15ac2d5964b0ed2349a4cad33513a22e1468f8573063a4ba46dc81210b8206a4a49880d031e37143af83710b662652974d3351a3e1e64093831d15ba2b7c0d4839325d2591408e8dc50b8e5384b2783bb19ba34fc97789a5119625dc60752e9a66a347c0d494931b8a1da48cc898324be37149a683b719b927464e892e92b0603f42b5812116fe0c74b28c1272529560e99a81211a354ba64e892e90ebe4cd44068b7f1a361d7c40681a9292616ac3d7940f239d274697487690726560c07e811d2ca2594c2e394e101fa15ac2d581a90b9a24c492f93b713a259541dd89d32c9d59569778b4eaca72e349dbc31d024e4edab28c56b0b564cd40d48a6714d2349c2e394e10f2e593c1d183bb294a33bab27d651033d560e9748769266a06a4a498d27171a16aca078c16a5d34cd497495832c9d59460d080af2acd))) (q (ReplayFast.packedGroup 6 0x5ede1e09338af6b04e496151af825e024c8d757b3824e0c740a656e7862a421ab34c79706464912acfc32325814bee42988b0a5d3536c97d8930a0d75b9c83583c920d123c6478896484db179c2f9826d03a54a269748539251212ec2bb93b497db146428d859f0b42567a3bac6290ee92d965f6966916c95ec6319841890c347d44a047758a4a3c8c430877483df0ba40f757af9c961572bd6d05120ea0cfc1a5904ead9b22b48f188c12d995eae09e9782a88318cca205051867e0d1482857a98d42088abc9c469261d52de23097929fbf3f7ca5b8fe89fbf099412f8fdeaf4f007400a8094af4b1c8cab457a385ee55fabd0c16708d20272a67d4cf112d5e7e3e784630d295e763a68290af3718ac01e9186af3307e48c35797914e22ccbcac1e5000e088247dc31511f5517e18a945eaf2718cc34952af8ae24ababc8c397019a5382bc7c83728a1126e24d84d0921f24c492f8f528937243c483867f09355e36247851f07f658bc799578b90565142bc4c11d0192064abc3c4b103155e1611f9598af0703bc081577baef65e069e3850eaeff3e242209140aefb18f49da577b8b0615fc2874cb185020a146584025803e009406f51818e4a1c9c8c0577997fe2fec5fe891917ed5d4612488150e361fa411952f18ad64bc2ba7d74f2ea14cb6392917089370feca3f932d09355dde95884d4ad73171424184f72d71593e0bd964eaeeb058c04a57739126461abb8c0b504655dbe00a80deaedb0a1c64755a585865692bb2c1a92c1505062b885430282111a850c1b1214230ac41b9764aed704b4a9092ab0726045c0ce804327b64eb2b05c5c10242349a850d60b184e1594bb58919185e16e441790a1288e153c610866d253230743f29335033e306c1d1831d133d5dae07e839324e5582e38f87af29ca5dac617883b141a582c584576ba9ca5da64179767850e307ab05d4e50e3e1ebc3f9883b2c165d9c610560b8dee4c2c27c960aaecf508499a8c1aaecb5124299554d83fe5532adbc39b2b6e5472bb1d75f2ec349bca65575f8ad6174a269c90d24be134abaec57306461ed26c9c1190366364abadc1b72c0d4efe9df94e0aeb3497c486870b2d335a6440d5529841a54a2babc06104ba0792baac06d01355d4e85b820321555d46815821520615d3e106820920dd57963d082e4871f171c3f5838f10254e361cf95e4a5f716ac9f644d389aa134c2a0938c8a4724c492f94cb119224d41918797024e0eb4172882104be148a966c5bb036e177a961c1ab033d3e7e17781ec9bc311042014c2586c21c62480cb9f238123ee1d292c28a671e5c2b98c230b7614cc9799089105615d46109451184e0fec0458c250a2616bcb71841f11f223ec48f867f28fe04fc48045338f2e15cc61785b31bc2309c37b94e50aea141427e88371842309460f808b064624041fc85332bae03f43af92cd0291240620f808b1f3a111405e890110aa4bec0c64de1985e15cc3b48de1183e20dc9849451184230941fd96b50116107c7cf4de1985e1da42b28de1183a494cb888c1aae9b0a1c615574b8d664942ba4c1172935509ea1382ccae8f16b4b95c56b0f2e4a02b88d685141f4aecafc4a0d941e28342e5560b98464f0461255fb8b5a1742255c4ab2e55550e2b097109b1315ac6c4547f8ac657ea921c5852c1548c639892308d7b1af4a3f51f985f20d848fc924304654be618e92f8a53f15c494f54bf8382550a21ec1270879198e18e8662826704cca5f54238aca508aaf4c5b32bd15d1632f834cae87045c94557418dca131ab9fc6e50a0213121c5c38b2a195cf6949814aae770fdc1f984c6ae731f7c3fd4faf81ce3ebaa5ec8210a8252f2b9bd28326555cd618c8976ae6716b42d48dc0ae630224b984987a4e2160c4c3528d8af24a329f7c68b08dd2e7e9f789a8811f023c5cf573186320542b97c56d26555b4e2b596d2ac6f02f4b1b572d8cba1eb2b95c3a10b8e04843c793f526b55c963449724a3bf0fec8ef5729809a5ac2b93c7690fed5c963418616ae47121c05d54298a3250a2b90c5ad0ff55c7e37284c4a84f509c164571d8cda1ca2b8dc5ad11195c663708501097d58e60e49638ae2f1bac40a5715873a5432b89c7e1117b16b499588bd0ff55c462d48526ae1f147428d82a0ae1b0dc40c9570b8a021d0a208c4110a6548260459208ada3027434a89548f7315ac33685d3126a5b443dc5175a2921fd48ba44ab8fd61e3c2555709862247bab83c55700f55bf646d889e8957171428b96fd024212ac29c5705821e04d2b81c5c5019a1ba41288641098d59060909640ae031da43d956ff890613cc9f856fd82424a2ab7dc3a10f1e04849fa8346adf31a0c2374b99973214aa4f0c555025e27829ddc4310ab9475637e93bb23a95bde32c868ea32716ac8c956f59a5650b465356f3868a4152b78c66f25d55bbe31c86d2a06740cc0fb9048a5474a8c83956ed8c4e073a1aac05306a95b4e4c196d313195bae1bc88df12bd4fe647188a687fb0ff495353f7a7ee239a3dbc797133e1edc2c693f8933f1e5c4cf5627821a589ab69d25f25065b4ab74c2012aa55b9e8359074adcb07240e38368adc7107c22256e18c7218dc94256df907a41ca444c14f11122e9a9dec4792779548608b83932a415b769a68963258d496603a9258adb71dfc9c756d98f2e) (q (ReplayFast.packedGroup 6 0x530c3af87692bfe3172634c3c3106e60b2589d39108f21bf448589a701c64e0a50ec57d245a17242dd91ab2662580c50e8a2d145e31fc6368797294611e462687e5162528768d585c9143a31a463d879718cf1f7c23c8b13a76614ca50ec5b3266a46ac3658a1d145228ac61e8c6b0fbe528c3d08c4b12160ecc0719612943b4cd42dd8d27143a287c589983f186e528c2b98c4307664c6cbb28c669a4f1e5c3ef86cb0b664e4448589a3017a471ca714b0f961e46ac62b85bb1432286c99a94a318663104977831d024e269491b8d272999610e37e94c2b0831e841db9356a4d315c4934583f986e0c74589583d8f4e1572c1dc4670a1d60e60939734aa030edc1d98c1c910b16a44424979aa020a841698017240517fe3f389790bfd378601a8de09a4f03f46935837841a43427cec3fb1f3960d6813820d208160ce1059026b0630bbcab7582f80a61052c16d41126115fee09681a7033a5fec0b54ba18ada049cb984783aa321e0c2df9503174152b60d494acb05755ac0d0582989f64fc29dfd4e1277e012c0c758278362494ac12c0fd28bd608e317872b0ddd6086258922ab03f13ac38e5539828600c404854c18aba0bdca6051d98c9a19e4a9c91d8b03b24ac386581b867a0a82791c03f1e450576035815d0129606616a82a0ab2303bcac85817809e105c40686d2b02b1934bf558138a4a00ec8ff895ab0230124a04580f8872025ac06c94f1159203e292803f01de203ac05c57d266220ec4555809ac521052bdfc1b52f7d502ea0581d0b00f15dc04e408580e6037a008c085002160169bd809700860632c01c08b01d160069a7855c89ab107c26a53538e164d4abffc7e5103d5ff638593b31042163429d45938ad61e5c2c9858b25015feeb0e818cafa30674bc8c0230052037ab7dc56526371da43cb931aa55b171c3c781210a720e8495696fb068e12ecb415415a82a537aad9c3230a7e56ca946c78b2519532641785e0a6eb15fc0d888350bc54c4e0d8922ca48720d42bf85de82834dd407e814902961ec40a04fbb88720fec7dd93e92119349632c86909a3f0fecb714d1b875e464a67fca67275233fa68ac1a7256934360d397bc9a0f045cafb4cef836a4ad2647c12123d930ee4979438979318dc3764b4387464ce2534c83b2b5d299e5348a67191e06a40cf8b43269e58c461d4b43991e0e4c0d4819f024a068468d9243168602bca70818b0b8a2f22647d2431686346c68f856d03520f0c1d183bb19de323c3f297911a1a16ac8c68931127a497c43b805f2f9a4a0440f8d251a2a1e542a286f9179230ec1cb818f031616642cd80bd299203440cd80e90116341c2c193129793347c686918d126a48dc2b680fd029602245e457cd8b565f3268dcd1b1a1a5e469998c3a9a3729a453394a319de1f948d58d250f2e16ec0d48c8f1a36580c68a84792765528e1c083bb2fa1346e2dd81a91a4e341c8d58d25035203f4a51960b1a35528eb388bc8a487299c53492430b96347a921cd931a365e4468692431a0e0fec2e4850f03664234bfd962ea487045c2c281b324865fec0c58c3b01860324a51812b066605b2bfdc39718755e46999976b83665daa999c5c52f2105c69998170aff30ed438587e510454f662e186eb27b15fde2708172ad771714b5d57f58b8a0642b7bc6352ded5fce0e481c50609378630f8de0afe3002c00382d905225fbe2f881e6af2b193c352826b2f29259691a91f523b217bc4b257ed834e0672bf5c1e52a7219da880c79710413d8688084411ec10c8619086730f2e4bc2bf4c62f0dd95f4e8ab90fd04d64382a64d4c903395db609793aeaed320a41f45087862e421ab65c021004f009c06f47fd8ffa02f42d786cb28721da49d189848ffb16bc2b286cb0ed2512c3fe80fd2d9558d6096819ca75309ecbb64d5f850a357a935c0b701bd47ae8f580c0a14304bc4cb4d69a3121692133c34b04ce0b7464049e182562782614c6b709b21232299cc29035614ca32bc3bf24d514ce32b8b090a6616dc6b48c2b2752177c2bf8c2d21425d9a9d4cd6918564ea461688352ecd4ea66b48c2b2ed21ebc32b8b09214220ea6b4c5330b6e195c58496cf28925f4c8df854f0aea20ac60f8c2d184e30bc191879728724ea46b44533ac6a14cc616974d8b7646fa299d6350cae14cc58456358cae2c24b1a8c2d2e9a428460f56359856308c4548c2f0de61b2cba68c1f106a429232bc6570b0216ec2ef8837141b58d460f4657941a5d3460f445d8cae196422e84190af21a52bebd7d725655f9e18c8089029d5f9607e949aab9f573c8bf57e387760ef41504d8f9b1e00b24a8c8d512a15f860229070afbf097c38654978362525abeec12d035e06729d9c70b01ae4ecc40d57778dfa5ddc9c85699921a497cb4c57db8d9631babe8c1b10b765f42b27c56d25a9559e2db96c0a98f067c0d0811d2c9e559c0c880b5298d5f661dd81a907c95f5e41487eb071e2e8c15a95b6ae6f5cdc4cd57d5863a205abe9c83728915f460c794e12f9f0474b2757cd8e1611e429d951ea71b1b8c412938ca6cb15ac9b243a786e60e9c1e657cb849a0b0c12552678f4e499abe4c57f104e22aabe3c83111555f1603c81f0af8716b42b693f711f55f0628d855caf7f16049a257bd825a3d1e08b83371e8d1a1e1978686af7715acbdcd27d2995) (ReplayFast.packedGroup 6 0x20bc2dc8c91163e178495e866d0116269449788fd23be2e9c64384f518fd0206370849b25de269491b80810372339445494ed192e338a0dcc49b0102292c52486e125de26944978a412356338c3b49199015b172c59740818dc24bbc4d2892f0f420204bea91ab0b92268c52085330cfe0e442dd818f266603f4a3f8cca81031b8497789a511fa24bc4d1867f0f4229042b197650746020405687af0cda205c9ee831115ea04b4a76858103724f2407e807d28fe4a4c5d385b72d82334a056c0ad166222a459940ad825a53b467392432b7216dc07e947f1999020637092ef134a24bc3d08a41010e02048d58b30810329044d1867f025a0204a3f80fd066606e2040c08106e2045c93a40878ac619b4b8040818b0204b41d186e11482268c8e385b1134a23f446b87e50ac6144c3fd87f90c461b0c3b280ad02ea05dc0ce80d101020d4c0e08727010e111c22483ef084610841fe408780fa51749e44081934619fc2b181bf044222b4458886d01021c9c1ab408190f6158c04080870206212c1f6852886af269c43a89a511fa03a4224803b018102b64d38913134a23f44d188d70fca0d64481835707e202b411088ad1162250c24084210e0e19ac64cd3d7174d2906bb286e109360ef466b8c8b1486290464c85cb165532663d092ef134a24bcbea91ab19b1325ea418b2e8dc3126c1dd83bd0746320465087a10dc20f5c4178835194a328c9a589a5125e326464b866d0ade1d3c3d98b210ed204b49658c9c99334c2c64c86cb0b664dac3b48c9d0dee4f0427c8c9a8dc30eec1de8c810936328496685810afe15f45908ca32842325a24dc6e10362126c2dd978e9767038c786449b8dc220dc0d8849b033a153c9664995857e1f42444c1f704d1126e6c9819b01a21b8441b91af079e0c440d894e528924c241de83a3235616ec45593bf031e126c2af93a101fa570494989951cae2ecc6458cbb199e2ed4093867311112ece5d996dd19852ece59291910ce62eca9c8cf2b1e5a0d1479853838ea2597c3c952e580265dba949cccb198a5b746664e579982336466885631649364e37081b1106e51242dd88ab0a9e331c1c993be998f0e5cb004b29a7d260bc0c64b25883e0fec23c96e325ca134224dcb25164e2cac59485af08f2107c24d4995932a2bd40458bae932b02240468b248dc306a41dd8e570dc2327cbb283bb19460ef41d18c9d132a32f62d483bb077a3204a4d80fd022e2c84093831d299a4a4ca6f4995993a16a4651856b19021e849698ca48dc3265437048f3877a32343d08d9319aa0e8c1c981172a420ccc95a818f11e64f6c05e8ce10b4e16146638769197a0fecb3596b4a597046c9654c7b8fca5caa370c3931cae0ef41d186e1111631ec5998b3128ea1f942d6856b250131ee1de8c7b19ce324c4b985a92eca336a63dc3bd0746464c63d8c90a3270e8c9b2488b877a0e8c6468cdf165a464c67046e1905a395c2e386e107d24e84ae085328dc31f94a4d80fd077a0e8cbb286e1163e3244645856d26de16a493e46e18fca1e843708b31165622162b594648dc31b843af888b19b222145dd46e1905a57041a386e1270616ac2d48cc4a70725cc61647838f060fcca8c52ff9066316296ed32b0a7a4d2a72bc833066a395a8c9c573063a4c6cbb28cd4a20346ac6714c89aeca32ea63fcc892d3632e23c1c5790f0531f61d1949e98f715b4a4f4c79a5ba0762639c3d72b5d31b60de864f129131967a282012159316619a83e8989b15849404c3f81a2067261ac3b7232530be4d3891327c92c762a79298945f0bfc517882f186928be17f8663183e06dc989854f0b7228bc1cd93be945f16e42f0839b29c212dc1a393a12cc928b61d68127255e57f444148f783562862331c5c9161d16463cb83232ca64402198d7f7214d0bfe17f96d5183d0bfe17f9335187d0bfe1988b1d05fe31e42c88c7f0a6a31cc8cb8935246e17565d081848b230cc458e82ff18f2049c9b38c590b2231cc331857718ca463449a85c125f116461988b1d05fe31e418e8127264a217a17fc5d5183e06ac1988b1d18f631fc18e85730f32049c50c92af2842022c441885518fa0bfc92f859111ee107c63684fd145916462c89262945b1bdc21c841d08763cd4846935f00924e5c8de45d586622c7463d8c7f0f32049c0d88a1925fe0612198d6d5183e57d46268331187e175463c93832b5a465a198d33927220cc42c393830baa31e48cb893124be04b45178a2d07460efc62687e5185e547c0d3819d11e631b4bb680db02154e462ea8c79266a307c63f9339077e5d8c626538398e649ee2e08119257215ec0d393a111e514de08d8536a4cb1e8468d45d5836a160450c8439268a56bc2ea81172ff546be2c08837259933be1fd927a98f706ac8d58c1f0b7646fc1438c7c98cf497c48686fd297931562bc91ec9433287450c8c55274e56bc67797bd107531562dd95af261604b499c83d3277d314609697ec94d346bca584a199432286c50e8a690b96307a534cc7b18ae28743cb97bf0b0217245348c552d9e4bcc27e8c4f18b2319c6284a698786287463d871f19de29a263dd7bd143931a6093926498b71e844104a1d943a30d62e48b11983e2c3e13d8532943b2c3c634857d245a4c2c2dd91ab266a2874b018c63186a2c446328c6118b615cc18e87df0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x266467f49b38b060fcc1fa88250d16174c238893100fa497c40e91a50f2a0544188927093331f9437e881e92070ea440e46d781162c92361c27d14851aae2dd94288a53240c36b8acf0a525f2456645298d5627243618a8f0dae2b3c48185b92b8e29dc1d4899914c20c5409385290ae606ac4724999920600a401181390356248e06f819c8a53240c36b8acf0b721b0c547925f2b8e29dc3f283a929964bbc40e8acd14c21e5429446d792061aac4e486c3151e26cc56386d71326266492f892f2bf22a645308acd0f4e14a62bf85288daf26cc56387df0b6227dc36b87f70ed22b343618a8f0d562724481837314ee16ec2b389230cae06ac6348a608daf1b0c54786ab139226cc56385671246240c36b8acd26360e8c1d697b514c127de4d98ac70b622234b9c8769159a1b5e481857f0d5627241f9801b004616ec4fb8acb10624adc36b8aa9012e2ae404583fb1f2d27de48185bb0d821b2c50f8ab9019a5cea4d9c3f32bd6240a491c6ab13921b0c4fb8a8e92071aac4e486c3151e26cc1f5860f0c262b242b68903159e16b499587df126224cc49a893d24be471c49788fd11d257e45308a3f158e2a6456687a70cae14a453b87f10b060ea41b9926d15524b5440f83cd2e721db43b285410f3e0c7c34d8723124650a44a685c50cee4b6c55c4a9986461e5ca1c4a3f8d862a3c4818acf0d562724564856d265624c492f95f914c21f7c09c8a49159a4dbc1d78a3e949315e43d3962a92071b0c54795c914ee1aac4e48ac912062b1c2d497bb159a1f941d491971262497c40e879525de298429485831552469449a9237149227de18f89f694931aac95789c892071b0c54795c914ee0ea43f286ab13922b241f99519159a59a4bdd83710b56287c55c81212a1923ce281943a8d571aac56481af835e222e09697d08df7471cb6146ab8d56345456746ab8d562b348c993388d571bec56786ab2b762982355c3f32a0a2b1c2b086aa8df70fcca828ac70b5215842e39339285256ec1d187dd28c22982361c6fb0d86572456746c391e60c4448186c3159a2b1c4458ac914831da42d696d8920706a437d8b1d2bdd23ce4458ac90d862b340d486fb0702235e2d6856b0fbe1e5caec928091171fcc37d86c3159a0fcc3098601070206dc2dd947d01fa4d443cb95d7158e512cb6e891906220e8c565883707c91fe62da95d28df706a4b0587f9159e1b0c5668ac70ed2184c3008793266a298401582a11116272400d8609004627dc0fa809501121bec7ab488b87260fcc30983332a0a045ca1347f98ff22b242dc882f072a008c96688858a9e21d60db94e1296206723fcd33514c229dc3618acd12e616a4bb28ac68a6f15ec29b46fb83ba28fa370c0df2fd91b0e3618acf0d8b06a40dc46c38d8629dc8d58ac90cae57d453089c90f42593c1db8a3e8d8714d456391ab159216a42b087e1266a29843d092a08d5728fc335c3b7293d19a63d38529827258aa24dc5a10ab912062b48ba688ff1a6c31386cf23ca54b2224c6df153110a647188b288471e9c42043fd81de5a2a1f8c6a12a450d662589808810f06a4043435781c6400a043c49b077a021c67f82851751021e1d1808706ae5d941a893d50f4226a494183f106b25ef48cb8cd887e30d5c04383ef8746593a1acd19716550d5e040849b19ba0a145db43518102021c3d787f306a223cc4454351810e0eec1de83a30ad616b41a88c810f424b4a1a8c0870fc20e8cba34087aeca020424d83bb077a021c66e8cff1942335c67283510372338a1a8c5a912e5021e1dd83bd0746021c1a88359194a324c1ab8cda86b30eec1de8359037232421acc35925de06e4651435993524a0c8cb81b919b10d5e3f287a106a71584a324351810e02046708cdf037320a4056c39518b1021e04083bb077a0e8c04381b9015a0d446468c9f063a1f944cf866f176d0d461dd83a306a2327495e926f231d0d463cb83a30b52529465e40ad810206e41dd80ad193e32f464e41b98ad6159466a40ad87464af44d49283010202b42e98cd4815b0e8c95e89a9250602048cb97491659021e3cb8ca519c2336c3f288848103126c1de83a30dc2021c040857d245a02b46728c93257a269449781b919b61594b788bbc85c74af44d2892f0aca5bc428988cb134e268c3f28127063a46643a795e505c6223c3b587630cd2019c0f2889f114a248c362842908fe1bec35583512c3106e61d186e1010e126c040857d245a02b467292bd134a0ef464981b9199a1e5c37b94e50b6a13e41eb8cd306a64754599854325f102b6bb280ac86a704b496540ad810e126c1de83a306a633fc5248a4b19ae159498d831d01590d4e04386e10fc202040dc83a3269a268c33f91c706a64b1c2d8876901fa1fe41b8927286a733142dd8d272c06333a040c1b9010e020424d83a3197e32dc1a98cc30d9616cc9b5876919110d4e1d186e10102021c24d8cbf257a269449783bd190a4c4c2af96f1175d06e62e493330a65021e04080870b6e4c2c9218cc0810f021c8d5976519b1021e040808723563304673857d2625021e24d85b12202021c8d58cca810f1b843f28081077a1b2c8d585bb19823244a2396030f420f4c6688191017a242a040ca410dc2126c1de83a3010233fc0dc8c93010e46ac6484087a69a1e5c95d80868373158c21c88a929da) (ReplayFast.packedGroup 6 0x1b0a29bcae915be2bb456a91970ed21bec49943a786a60fcc3dc8ab115d22b7c57685ad2a2224cc49e91c711d249b43af853713a60c8c1d38a4a8f730d4c1f983f70f722b8c5598af12a221f841b985ad1266471caf487fb15861b042de850d097d1ee62e087b906a659dcae989c50a1a45c23dcc51f06a659dc1f983230b821ee43f08373024214e43af898711e644aa4c3cb931e811ee61918ae50f722ada479c8f307e6459c309860126a20aa415f9025222a432401f80ef299e074a479c3f322ce18a4316917f057e432240ec58f05c60a1c1a98ab10daf2ba43cb856f0a52107c0d5885519fe0c5c516888b13a5163e1718a1b143a16ec19e860f0c26163c415881c8b1f16ec19e85190b1e23ccae8458f86a614a42c795af083e271c4ed84792996269c48981ab115613442a78c3e8b1f15c41a985290356215445594e50a9e0674068858f15861b5c56c458f8ae2107c54784d10b1e11e44c34a8f9226269ca654a1d94360b8c1a98ab30356215450e8a5c9247153c4914a1d862e16ec0d5833d0a32574441592e320e628749d095c094370b8c1a98a8f15662abc2b594cb13524a0ca6d8aa70d8a286a547ca8f159614a417183530ad2536c498890d26c62b3c58ec0d7149d2b3e2b4976129b52b3692f94ca95972a3c171835315965d8c5614acb951e0b8c36283532ec628aa564c75f07e62b0c3b48abd158f048469f4a8f951e2afc3628a24951f0d4c247850715c6006c304860100461a4c4ff80990ce602347cc49ad812a11b2171c353154214a41718a952ebe24c492f89ac947f05dc95342e393de0d4c550833d07e61464304860105c616ec0d593312ba24bcc544869311e620ac2ba86732b6a459a4e4c5772bdd26c63b48a92935b28e43f287970e16206a467c5752bdd0b8e2948a9d06a62a843f286fd26fe26a494182e32ebe2a52171ca9d0b7614a41a98aa10dfa1f949bf89a511fa269c48988cf151206aca14980b10aa4c2c52d82e31519233e2b7866d083e3262171c3b30f2e1f944d883f307d611e49d8961527662a240689447033a1ffc09695d713860b8c549481d8fe250a2362c5c507e60fdc06697408903008c0148a1e87c7037c0d2435387c60d4c547833d0d8a183c30987f113922b121f1c3e30b5a0d4c5478481266a26b452f44818c260cf430787f309010d4e547881d067a183c3098a8d06a612063f889c886a70f8c1a9881d138614a446783f30036008ca8c87851526465c498893524be23f49778a5b065e19a42c180971512022c240866707421f4c51f9256951f0f8c29485ab06a6207454789c3231624c43f28ab9aeb228e2547c3e30a520d4c2d584792a162a3c4e9918b1262497c9778a67a66a299a547c833091e233c547850703524262554c56123592a3e1a983f300360fd401185830d1602542384a77872a4e34a0892fe87c7207446786130056180454a833514ee2b94af38785072a20a45478aa915be0f8c9c697e318f12aa6294860f0c121c7c37e87130a1645da547c6eb144929de4678613067a183c3f987f1103a2a5419a852900560e4ca149335035217141508a65157e1e841d989af03420f9406888332c262b7a530d07520a2417a4d7c5290c1e00a43048023010e035c385871d01be07d44d74a1f835227de06f81a093931714a1449af9fea3fe416c8ff09357420c82c834520cd1b8609686e086a704b41a981b31e8d1b8601480230dc10d4e4d588cf103a0fcc54a87e50f420ecca828353152526b65cf92ee935720744d595bb14b5068e0148023035a04b406f81a2935706b444549879366297a467c33d135520764c3881d067a233c4e789ab8a3216ecbe495d093330ea44cc4987903a0cf4294860f0c26261c3f987e10fe234341d494290b8a271cbe689ba930f207419e860f0c26261c4ef87f12b7629bc97789a9250617442d39428930f207429483f32a32233c4e687e50752465c498925f2a3e26ea467c3c3067a56ecbdb485582725f4240ec5290c260cf4307881d0fe61fc4a1485c10b7617141b987e110aa2b4455f96e714ca19a42c18aaf083e0fec52383a90fc20cf429483f30c1e00a4304870b26a61c741198257220521561d48613067a183c3f987f1285217042dd95e30b8a169c1b987e107861ebc1f5932b2f864b544988933126a24f43ca85450a821e7c3cd890d24be471c47e923711d2207ca8f8999079a1c0c1888855135e272452f898708f2297426880e5143d215649e88e9079a24d491b88fd0f5e0fac3348583135a28ec51e8a1f02864f8c521481d8a520cf430786130fca0ea440e87f1285216ec2e28ae5158a5f3452a481d87521f94294881d135624f4a8f83f32a325f24af185d32f92291a40ec8550a520fcca8c83a90fca233c4fb881d155a465c498925f2a3e28ea40ec3f32a3214a4be495e307521f943d783eb0ba624c449a925f11fa207ca8f881d1332469438387030f3626b40458a1f883e12040a884450c3e0c7c9b049f7919e14a4be48aaf011627dc2a28a1f148d28fe412850c943f171c1d487e507e60fdc9ab8a25157e1bacaed49f790ee21541f995192f92578c2e3814b01fa0e840c98a47017a035cc0149b3824e500c97748cf919e21541f995192f92578c1d485830cd226cc5328127062a0544af2820113fd26ce1d487e50a5226cc92389c9a5de)) (q (ReplayFast.packedGroup 6 0x59e4096856b0b9e24d4497888b14de2a644de488b9262497cafc852313bd1c0655e8d1b14850d461a88aac8ce346644c897b28a7b0fdc28c85b92b8900ae29e802b0ce206ac29e88e90afe19a4445828711521c04ba68aec8e030f0c3ef85bb237e33fc4e989f7075a0c54093925f11ca14d42b38ad48a7b23a429e91ab0e0206bc294860f0c1218045388a9d035622a455287130dfa307cb5d8a8d0dda1b2c85147018afe5f1a29ec02b152a06a401581af0e0229ea29dc4d3250d12062d584790a765a6440d89310a7a17320d1c72f0e5a038c7eb4187927a21dc074402b91d2061c0d186c50055068e4748187005612040d195c91549068e474818700565724474818700561204294860f0c2618243008ac506a629bc93295a6805712040d78a81124600ac53b8a70805706bc53a85ab005626fc8c5893124be12045408923104a0fcca8c8a790b92068c52b86690b0629cc28396488347498c3ee85c7285100ae0d78a750a52184c01595bb0542295c0d18a7124ca28ca0d1d5bb067226bc0d14923835e29f414289ea8e0300a401189ac8903120429485ad0ba224c43808a8d0fbe2ae2380c529035e120438085ad0ba224c41a9925f130e248a4ccc58308e1261e2d685d11262497c3ef97592bf228c2491d5f914bd1c0653a8a71133224c449a925f11fa48dc3808a790ac257e452b86692b76160c4df8a730116347a380c3f30af254142e08669137e56f452b856d3049120636281af266a1b8452b89bf0f42593c1d184808d8b00a401183bb143d061e37088e90d8a1c041fb85192be21c044c389cd0b52267432b81871246271c4e1499d8352195c49189c2930f0fcc4c346c591d20fcc4ce86c5130f04844c346c58e02008c01489ab05c614a420f8701138a1b14a8749c58e0227140c346c58ada1b144e38a13126a48dc4988127255e27c418a8513152527c609387a1123d271e1c08833066a5f624d5c56d155a465c49a92370cae2974093973113e1267647487010b06267433489ab138b15b429485c5285206a43ee85d3126224d492f9237138a0e2c4e389f799fe498c54e49c78e2e284a4e2c0fd138a1c5c1438a5a938b33fca2f8a9c935726743809607030f17141fb85190e0257c4300860f2d761bbcb9d86090e2626ac0c380fd144e0bfc510907f21461fd44ba49ad877627da4d5c5c52d911c060d789ab0e0229cc4cc8935246e26b44df85830cd2295c5d089ea935b14a40d789ab14fa26644988b4318cd1c5e37e87a110351c062e484390a1a06bc53e85290052008c51980df0e2e1c024d5c1af0d8a285a4ccc3f32bf626624cec501286d26668cb8a812a3229e24c3c5bd2b79248e4ef85d1137a23ee498925f2bf123a647488f3036e14a430780290c12008c52780df0e3a035ca4348f3954209ec52748e98a522c74014802301be23a44ed8ae30a5206bc53f95c915e216b48c5893124be23cc37c84d291e75724578933714da23cc0d495f9154123ce7f4870b149d23a6014802311d22b8c06f97dc91d306bc53f95f5154204b44748a6d2cf20eb42af949f2b922bc2474c1af14fe0d4e014802305c7037c99b41af8dc20b8c1a981af0a52276c99a8a6d149e049c3d097f9134a232cb9a8a06910b144c2b092e890eb1464ae848558ed22b4240ec7970ff715ac3dcc7e515351bee0458f328d871b0c336867314051b0e558866f13e1164e56a876915d90d463b48ab685c70b8c0d78353067a14a428c802900464cd40d486e10b261b0c06f819d0342153c1a895ef2ba217143f286fb0f2e5fe41da89a5135224bc94187b914ca5f3452f47b9a8de1ee4a6d89cf24362b423dcc9c71592466237dc7e514de2b9456283b32f991b0e0d7839b105a00a40d493350c1e0cf4119802b0c260a844d54593835e0cf428c80230b7620dc45595d10a9e0e6c43a43a7aba20e6c442922c85c706bc0d48029004627dc30781af03524cd41a98609004607d417196790e260d440cd8fde874b1e5c2c997fc85c706bc0d480290046248a0a7d39b029d06be0d7885503561b0c1d382e3050e2b7a0d7c3a705c64ea436183a7035e0b8c18b83a50df62b7c2dd81ab0dc2274c2b98127159a239237dc28705c50e9e1d386c385c65d8c0d743a785c61b0c1d385370ce11b0e1d382e3274e19c614089fe8b7f15dca68453787e6006c1fa80230afa14144d641af86a60b8c0d78ae30a520e9c4e48ad9232e24c492f87e50752547c52741af86a614dc0d789da8a6f0b8c1a983a70a6e42241438ae88a6f0b8c1a983a715e214dc4ce88e90356215447d8a6c8a6f2bc41b981ab26624c2c574948515850e9e1d385370b1f04842df83f30f1e14e229bc2e30b1e207429b83532cee14a430786090d862ab456a866d0ce11b0e40e82e30b1e14dc6c486c30b525ee2361c81d06a6163cb3b8f410c1e182456f85290ce31c4c42086fd22f914de1a9852915c62ba456c91971262497c4cc43a7903a0d4c2c7967705c6210c1d385370d862acc5788a2b0df619c450346fb86e60e748a746c38c26180440e835305c6163c42183a70f2659dc3618f4115ca575456846c38c26180440e835305c6163c42183a70a6e1e4cb3b83f30d862adc56d866d232e459c8bf89350a4a409408b89df06465152361c35305c6163c40e8843074e14dc6c485ad0b9a24cc8e3926d0ed2) (q (ReplayFast.packedGroup 6 0xfdc27e84e90df229549c089a5246e24bc1f9898f2bae14bc3fc88370ebe03f44dd95b31471283e3b496b4810328745078a39235600ac50e83f507ee183c304871509d213e451d80811376022c011801b012e283c51c81b114961804527868d0cda3cda040ca1d141e28e404094ee944357245194a1fab7657d451892ef146528764fb8a47010e4cd499c8a311376463c49a92371742279a50dc087267119c62b583f3077653bc99a81a9033e26ec518854f243619c45214a0f94960a0c4f349f793ee2a7413f8a3893ef0a1c13d8a4a86ef0ca41bb89f185aa606a042c0af09c202124f5c61b0c8e25ac9c286788eeb00fc3ba47b78ad61eda4e9c571241116f602085bc93a315ccbd94783904a1e0a4e4c1b7198d203e314880e938b16aca0749bf877652b24dad00713a126be2d58aa8880f18b42034879847221e2040c1b1010114de9d38536935b1ab4c1149ab834e5db24cec6291e4526460239754930f16e4bc544e58b3e1392491c24329e502e605c969e91d34bf401548e5ab8600aa454c27b183d22368f0860524a1222e0938d7c90af5fcc90e42618b8e098242ac5651731200e2b692948f6b1e5cafe471782425c52380c5b9291516d62da90a88dc304849db44078082101a36bd2b109a91b16310803d29551aae2e285c10da516f6316949903a1164604383c08a7b013c25c84bb2976502229cc627230d14a612b80ab2af510462de84108a2b14540fb820321891456871820d215d10f621e8515042a084c7aa4515887a3d3410b90d0887b07fc10082031ee5109621281f703fe5d4a212c425041260da212d0ab042a42c21f5c0b503410f8e313952c874f4274391872521350e361c690e704ca3fba1c6c25f04ba402a1a9c353208a096481a435384be094c82b4339a076097c83f42e384b21a941a2821e83eb0ce42c381ad279106be42a8ae4829f16e43f5838d291505062be92cc805700ac37081af03ea26fc1718a710646050453d85bb28521f740d585730a520fcc28c83f52ba20d4c2a78125027222ac9798a57100629f41d6926301fa1bf44cf89a50b22199c91b814f14e50d4e0d781f505c629c401587970a32050453d85bb2ba21b844df832328521f740d58529258606741d180d126de26944978353105629f440b961514e64c2c53a4353835e05040fa8a7b035616ec28c95d100561b844df82e314e20c8ca1487dd25860e8c9b789a5125e15cc3cb87b50ebe0e840c8899f0f5e006c0149447068e29cca31866d0dad0b8e0d7814103ea29ec0d585bb0a32008c1d341f58dc2050401581f5139e572457282e303524cd494c8a650a9e1e6418e95ef15a25b1c0a081f50056572417181a92532153caf78ad1266a29941c083bb07862b9437089cf136a06bc29483eb28fa4f6c9648abf05161da418e8573298a1c0c3ef85b10a261e64a1c8af3130626141ff8531238e1094446851527f90b8e0fa81412b922b9401586e1139e15cc54a832306a629943cc82e307c62b44507943887c7572457283f30b8214e43af971085c7273c5328799152a0c8c57280fd2896048456841f58052008c171853d0dc200ac3d7852907c6153c0d581f50b7622ac35595ef0fba20eca4b947d01a203f421e89df14de2bb456d85730dfa1c5c28989a710ae244c20f948d156e4c2c562443d887a1c04362891913991c0648c8a628d8b15cc2dd8799063a512c37e97771a4e530c20f8abd26160d4221ec79719fe164c56a89d3063a16c49dc41f583ea00ac37083e30356153c29e96cf0f5e0fcc3098601004616ec45585372bde20dc54487931526270c5528a5b2b6a60143b4843d1f2907d601586e107c606ac2a7853d0c1e184c304860100461b1438088ab0b7614dcaf785dd29121cd4bc881f503423f7c1d195a72636290a380c02b0a7a0f0c29481ab0f5e183c30487131076573485346c586460c5c4de43e383565f420a0c3e3028116fe18892f687c71b8401581af07c61b144df8a73266a4d9c52b45318f32049c48f43e38d8a00ac0d789bf07c614c454089c914f24cd444a8a568a6314c48038a788a6315acbf2933c87c706bc01583e314f21da454097e5035e29e48cb8935246e00ac4df856b2f664cd452b43e38ebe0fcc2df41418dc20f8c0d78a71137e14a401581410ad60c8c29885cf1262497c38045318ad60fcc1fb85a70b1a16ac2d485ad14ea29e454085312e321d7cc218a7c828329c44df832314e6543c49a923711fa24bc20f856b0116482422281490a7e149453c85c102811c063cb888b14650f8e1f185c128521f7401595ef0a9e15ac014802301be174c0d289310746595a1f1c02b0ad6183c30986090c020f8cae394290fba1e5c454870115b616a447295a68e0300ac3cb94290fba15ac2d68701148623961d792808e0350a43ee8700915300ac1f186130f5e1804ae387930b9220f45498aa50ed222a451c470180561da42d687970ad6173c9b28b93126a0f1461d43e3ab9200ac294879711ca0f8c5528d1b14a90f8e015856b11ca536c498925f0e02153c0148023269a0e8c1f148e58c2600ac3d786012b921e4c2e4883d0b8a2b1455e8769147a22a6294860f0c121c2c38e918491171c2c1d788208e031714015856b0a5257243808a8d154a536c3ef8ab912611c0601587970a521c0401595c90b4e00a401182e30f5e) (ReplayFast.packedGroup 6 0x64a195c1631c8506ee0c08e8d03760cac15d8e9c86570cac0dd83a105fd0cae31581bb03023a3419583db05460ae410681f704163a2c7138e971ce637543a6803d01de55fc0e982d5249d0f6e31581811d1a073c448889710d621f415c8e27007a0f6c1518e8a87b73a3415c8e271d3e0f6c60f80ef2b225e74bc181072f861da463b8a398356390a195c1811d1a3a7c3e5832a837706ec195d58f1d2d06ee0dd8e7303ee06120ddce8f03023a340c2820b1baa55fc1778e91078e0cac60f4181837639cc51c8180947b146c28c862f282d0f661ec8e9e947326b44778e0a935b038c0728df11baa3a540f3c04300da561a0c0c1811d1e0f2c0e581e704920ab6a088e4283cf390c1568dd504123a5c31081cf113624b442c81e7135a21fe22d8e9483cf0ab46ea81811d1e3a5c1e581cb1d2621fc0dd8e73038a28c40bd8e27147210e474a84b703ce3a7a51cc2090c42073c44c924b037639cc0e2851b0a3252a44ce8e9b1d3a197ca0c42ad9d2e08240c081cb0a2e061451c8247088212e474941819c8606041564a3b88721104749959b1d2928e60dd8e732952039474d95371c1528ce39d850e935b012428b93e726be106474e848f0c721ec474c87272a4a19da2f2cdf101ce3752156cdf101c6382c1ce94110792066474841e78b3e15442ec85072cda143a0ddc2ad0a2e06ec31686270c423a4c74c8e970972544c51c8df08377179415681bb05b23a2c28d82d50a3a0a841ad8e8f067a079c44b41bb837637c42f2889110d648d415681f91466375402e89ad03c128ce4d681e303c217c400480610522382c74581c9146126b612e89ac90ff091ca0841e791be48e20ddc1cb03f20ab42f28891246a21ac44c887f1d26010451981bb112e21f40f380bd06e216640c88247079650422a3c0bd0b325a720f3ce8f1c8601f41f6924b0a36144428e817d1c4e28ec1ad82af05423a7416a85250212041c09f81450012079c99d86530ca2151c8e48447133928ee74597f101de214c03081991c1528ce51c82ac90ff21fc6f88a3b113624b40fc85171d2a28cc6ea951308b64d7c74b93e7083212bc3268e9d0bf617f474c87b10cee1c7c39087151d3528ce51982ac94770ab40248a399baa28ce07089ad9c160664721487f913624b40fc8e95009e145cc1084b11d2e516420a864d1d3a10e43d8867a8bcb17940fc851713590ab60fc8517055a227c449887f135b18b43138e931d3212e4a9a8df090ff0ab444f88930bcb5e6401e80391c4e37c41c4c17b1c850ab674882db03f2145c156886b11220e2499d81e71d2e1794bcc804100663a4ca898dd4871307e428b800100ba5e649a08dd50c5a3a5ca898e92855b3a4416d81f9055a096c0f142ad94663a3c74882db03f217c41568e8b052221fc00483b503c10ab63268e971d22476c74d82db0aa60c442aa81db061a07e428d851d03920a8415682af07120e147138e9d135a5e6c74c8899249628e412d81e09473145c030805d1c163754a898a311d2637c424b84a894673a4416d8553062215540ed830d03f2168428d851d06e20db41508e8b067e0a3414780092fdd28c602185190a3a02bcb6b4a2d9c5a050c6ed4a218c9e09cc9fc870c943f075c1654a1d892e3b8a4f3c5fb0bfa1c524f2c56313c9138e2a884e30b4926ee2ec850e84d710e4a04421f8d4a09ac10f498f83c248644a047f98d4a09acaa99219044119c61b285a486431ea491f41158b76511a040c7f9148e045452789bb14aa263c2d68081005613ec51d867114720c844f34671810200ac4c784fb147626ec52a84f7147a045452787f9148e15ac2d685cd126619fc5078a43126a48dc49786710b8221d24ddc7f9148e26ec51c8115149e5724bb18a3293770204015898f09f628ec011882d010e06a42e39339300a3cfc04589ba822b1fe4523898f07e62874a8c8a43010200ac27d8a3b09ee28f41fd8a1f14725f9408a4a1f8056020450e898f09f628ec27b8a3d07e6546452183fb104a1fe4523801b0046543c847893124be287c51895bb1376025c0458f96943f00ac1f983f707ea1e841d6915d104206649764a1d94aa287451c808110661fe4523802b131e13ec51d856909ee28f4a6d893124be006c0118a1f1376025c04581a91e7d28763fc8a47010200ac4c784fb147615a427b8a3d29b624d447e893124be1f7c2d595f9146256ec4dd808b0272292452183fb088a150c2a0947707924a024c7c0810ff2291c50e8a390c1e184c3048601145a569ca1d8a3d0b56263c527856b0b9a24c492f94cb1441263e04086130c02183c3048a2d2b4e50ec51e83f32a322094a1b898e945b02043fc8a47143a28e401583f507ee13a437c87df144e293ca1b8a3b2a2224c492f95f9103e28c41d183a90272499c5194a278b5a15ac93e9380943b020450e8a3b286e293c3fc8a47035200ac1fa83f709d21be484c975f105a24c452a925f270128763fc8a470352020401583f507ee13a437c950f213224c4416883324be29549c08a4e8ff302043fc85db805613f42dd85da8ff300ac04084fd07e61fe4a1d96a51056422451e898f9486592451d47f980560204527879707ea0fdc27e84e90df2180452a87df2702268c4d2867f238e24bc3fc8a430ed216c43fb86c111d215943d98a3d0cce283ca158a3a8ff300ac0408a4f07ea)))) (q (q (ReplayFast.packedGroup 6 0x37647508ec1010603bc97d89ac835b02f42cc81ad2d3a1dd40d6862907da0a0c247875f018e029c0df880f0d4a26b445683771c5a3b2c15884671d46295c3a6864512850dde06380a7135a22bc46f88ad11a6011c28d851d10260ac47158e330796119c39c966314ae1ebc32d963b1c4a1fcc0ff83769027031c0539561135a22b445088b30d4a09640df88130be21d347508e751d5207fc23381e500b20262409c94318da191473f846714ad203e0e18a3d018e16842a985550a9238e47608ef11da20ac41e584670e72295cb31836f1d5e196cb1d87d5068a0c2c742882905b233a2141c1c30eea28f4ac581ad008e18a401d83f9018e029c05e859f0b32203c40982830982119c43f49ad84b2552a43fc09d0132057c03480e31c09204e01d80a71c7209643528221115a47a4201843901c602640348e028507070c3ba8a3d2b1606b4314803b018e029c31a85a105620dbc14183451d5e09643528221115a47a42018439013a057c72242838c521d7c01d80a710260a0c21c8467080623b48fa82230d4a3bc2409c5171a6e1d7c2a985490e6e1b8c3ea8d3d0ed234ea141cbd10aa6152434a8d390d221f54b1d8829050634b2407c1c3147a18a41f68635037e146c28c8e2d1da20ac412c86a51d4608843a688ad23d2250c2018645087211243484775835a562c05e824c8657057c72441adab160fe405e859f0a2e166416182ab04820e442639561035a3a847568e291cea125c29281ff17ed06b62a985552ac20c2c05e859907f2167c26381ad0a4a38ac71b84971c4a07fc16c8bc2835b02f42cc83f90b3e131c01d80c7014e145c0d68bf71ab6042471b8275050622e20d6c5170aa6155424b8ebf2ac20c2c74181ff05b22f12084c6290a2e2fdc2548d5b11da47fc8fa8ebf04ea55ea063c5170212396c06381ad0656562ca89823f04820b1415b82c305563a4c6f88e991d3a3a347138e8b0c52604a2f2c0472ee90cae0638e4302fa389c1958e931d2e042472d85170aa6152416282b71d3a3a343eb8525071308543d88c0a8657042472d81ad0a2e21fa0d6c0c70212396c0d682b71d190ab6925896112a6549433c41ad835a3a5c6ea81091cb6031c18882c31c4e050c2a4855502de084c2a982c51d3a1f5c3d88b04835b375452f81091cb65e14063c0c707121792063c5e51d1e042472d85a10a2e389c06381ad07960dcc74682a5057e0dbc74e87f51d32090c25c8c450a4a3a4a0d6c0c70fe606b40848e5b0bca013474781c30b3e146c28c85170a3a15444918e990fea307c74e8e9f03ae0afc15987931d1a293c3e18e97042a1c9c5f3883101860334016806d00e63a54195966d0a0d031e0d685e51d1e042472d81c30b4216641568e990eea3a341e58c1f03ae203c40a88130566293c4d68e97042a1c9c5f380c70656375451d8bdc818f3a5c39381091cb601340e185190a2e14742a8854900da00b404c80c70872516423589eb0e6a3a6a4d6d2310cb62fb2407c1091cb6070c5f5821503fe084c74b8e731baa28c44d68e0a8eeb389c15681091cb60a9474585a1057e3a742cc881505fe1794084880f1cb50f6624793d0855b179408489231cb506b60848e5b0bca248c71381091cb60f641598e9d14e60ab43ba8a771d2614942d085170b3220545c181ad2c4529de0848e5b0bca145c9e884b11d291dd674681091cb6145c0a18dd50eea3a4c43fc87f23f51dd62f281431baa04f474e81091cb601342d085170b3214943ba8815012a303403681ff1ce51dd60848e5b0bca050c6ea8e95027a090c25b958b26e23a5c21c87b10ee90ab674e83c30bca3a3c0848e5b0fea3a6412182ac87b33a3c71383c314e63a3474583d905af0b5c19f920f128d29ce2f281091cb616842cc82a5057e3a2c74e8923102a3a3c2f281091cb6248c74c87f505fe203e28b880f1d2603349e845e58212396c2f280471be20f6c721815f20e2038c70543d99c860f647484a4f9d1a3a2c2a985551ce60c2c51cc1ff05b22f02195c5170aa21524238847309624f420ddc0bd07b5060615b81928213042471381811d1a0ae40dd81cb0712091a084ce4303023a3451c816314e6382c0848e9d007a0cac74b81bb0396293c1068043039a224491a8a752aee39ca53ac64d2ead29ce0848e9d147206ec0c08e8d039601a472181632632293e15d8246948f0124b774109807a0cac74b862103a6224491a81091d26291c739832b1d2e19340fe8a4f2eae382a527ca39009206045278e8c948f28e402481811d1a01b45234a5d8c4207f43268678821300f41958e970c42074c44c924b112e21f451c8525133a10e404e813d02110cae51c81811d1a3a54233832b0139293e1959070949710e404e4a399d2a375451c80e51c1528e66ea8a5d14963a5c5278733087228e4a174a4f9baa297452580e5149e382a52ecdd514ba297e0738df094bb375410580e51c1628e452f8e9714ba293c531c733291d293e74b8dd50066082c0e68891246a3a6c52a8a4e94bf082c01981cd01ca382c44d892d112248d431095491d360214739864d128a09fc33c4a4b8376072c51d8a4b0495297624784b10b7a3a4a52bc62f0e721a4252ac25f2dd1293e4778e729497145c21c84411d2612bcb554a3d8caa28f251dc51714752926292849718b9291ebba8e4294870bbcab143db8b32) (q (ReplayFast.packedGroup 6 0xfc445688c111420a442f8831687fb0b640ff81c30516146c28c863b07fa218c35686170c8a0c5c44f88bf242e548c2f9829101de38b41628e3a90c73b441628f0687fb0c443af82cd048206121ecc1c30aa6152474283771cf239ec3af83d91d0628f43eb88631d110f6610d85170c460f643938e7f1d02020c73e845923f50f66053957b11662164350851707b107a62fb80050696029c28b82590d4a26b445688b3115e2304450885903d2264471283771cf239ec01b80ef2f3a39041e883fd1d06188c39183d991721b441ec8e7c87fb090460f831507f926460ff82d91303193c0f1431783fe0b640f141e9814e26b445886f90516293c0eb81d514ae196c18b82c504820e7c1c88991014e26b44598859116222b4352851713023bf477c93d10c461c8c0f449918a920c442a987d70df2085439280e714e620f441d87430a0a297cb1189911b9d29ce28b8f0b0e82473a52fc5d910790c5e05389ad23ea22d412c8311043602f41668ecd049a0c5c72483c31dae3b2c40285d90e7620fa52bc1c3014e086c0df851b0a32145c30b8bed0dba0904b778e2d1d9200dc07783ed10a601640f84a4f814e26b445888ad0d4a0c4410d818523ce085410989812b16376c6ef82c5010637aa4c0c0a7037e38d47668ee5006e03bc16289811df917de05381bf0bee293c52b86a5135a22b445888b310b2297c7158eb5006e03bc1628ec30a2e260475c93d123ce123c1208ebf0c461c8c3684a5f814e086c0df80bd0a2e0adc15f8e2d1da600dc07789811d924f448f3824d095e3b2a4c0c74d11820fb43148853128619144c04a57800a0d2c52b82b71d8e60c47684a579d8254dc0074a4f8bee00141a5833d1cbe398473182ef079f0f3c1e045f7800a0d2c2fb8e631c7e28ee0cc897f81c6381a43fc2031cd117de002834b067a029c2fb82b7057e38b473c8ed301de094c43f82d5065e5e7446188a3115e55ec4d695231d9e3b442f794fb03c6080c766487f856e39e412985911d8d17de2fb8eb690c70f4c396884b901220ea2fbce470332003e0718e0e800b029c00285f7001e212c4318e2b1d6a39dc16282530e963b0a431c2b7057e38b473c8ed304a61d2eac8874b0439212e72c8e5f1cc2388c12982bb043a39bc136c8ad11825642007c005014e072c01c826d01de003c71545f7800a029c2fb884b1c56397c01b80ef04d9212e2fb80a7001e00dc077826d1096398445682bb11825644737484ba8a6381ca9b89ad1cd909b613696cd0445003e0538e2d1c460aec01c8e3b0c56074c44891f5001e26b471c45f7800a17dc71582b71c5917de00280a7037e00dc07785f7118a230c4578223043a17d412a885300b207b442582b705de3b1a425c8c3115e26b44318ec08bef03bc01b80a7037e0a4c4a385f70be6088c456884b05aa01640f648079bb20adc6ed4005814e06fc002800f11221dd4403803701de218cac88293128e17dc2f982d505b2088c456884b00b24c5c1bb4863837e231446188af04460874a2985f504a6095442980592a9e204e7208e7b101f06647044807814e001400788910eea146c28c8e2d1c46070c1628807118622bcbd48223043a38dc34c82530c76389432f8616900f38ec3a69509051e389416a94e70507038c701400fa3ea21ac111821d28a617cc129828f05260b540778e0329ce3892002c005014e38e476880ef001e39b43ba889123ea21ac11185f30525003e053851b0a32070c1628f072b22231c461892d115e5ea4111821d1ca63c0434c85e70bde094c12a863b0482185c7428edd0cb60f4477d8c1f042a1ec413e8676800b0c44053821b017a167c28b8599135a22b48f18005001e38b43ba8e23058a38ec0418e3127a247eca898459050613123bac03904120732007c8c123c6029c0df803701de56444a3829305aa0b642f485f703a6212c02c800e86ef39e474382c51cb1003e07183771c0e25fc72c400584b2029c4d691f5116a001418b88ad1182478c35281bf001e38d47668efd006e03bc16282931cd217a41049186862f0854aaf400f8e9a56441498e35001e085439286470c3a1ec49b04005814e26b445688c123c622cc352821b062e38b40028e35042a191ca9a8e23058a38ec30e874d297d001671e886311820c4414585170a8e38ec16780830e9a38c4147829323f6544c1898315000a002421c80911b99151e28d85170ee90c5e05389ad115a253c46091e306220a2c0df851b0a2e00dc0779591128e0a4c16a82d906260c5c2f485f70be2461c4258059108e151c7348e61059e39c43bac631100e55722a3c3771d9a0b1477e4377ab0a39e41628e86835b02f42cc83f90b3e131c28b8525162a31740a184971d7d042605e859907f2167c26385171bce29246e64083835a0fe405e86350b3e145c2cc8083098e039c6f384970212480c62e80510a4a3732084cde7092e02f42cc83f90b3e131c01d80c7014e0934be582ab072237346eb852502110b0e3fa8dda810706b404180e71bb1020e0d680c7038628f404182830586039c06385a11bd237346ed825905620dbc6eb834517550b0e0e18a3d014e084c6f48dcd1bb626b415883cb115e375c46f965085070b0c1208e2b1b9a084c0c2408380760fb405385170aaa152407e852502de151c1558241162a06140418213063e50446e74083837e) (ReplayFast.packedGroup 6 0x39c6f183891dc618e40c680490c2e4f8432284390cf50e26292839d18e1063628b85510a9206321adce770bce3ada148c51b0a3a39bc76f87db06b6179c44882a11d0e48d416a82530c9a078a134c6210c3a39ba120c3d310750636b7796ab009211ca041ceef0fea3bca002c009000a02f42cc8e29032600dc053821b01063974134889910da038c0608e451c1a123c754818d0482523a134c2910eea3a82120c5d91d65063639a8eb28107145c2a98549056e0b147508eb1031a3a9c04185250fae0e24755418d8a2e47ec0738ea908b6375a004c005014e063412081bb05560adc1628eaf1c5239d47508eb104b226b40ff88ad1162228443d886d2a82002401b85170182041c247852527a23a9a120c18d000a02f42cc82690482064a134c0a71d5e39d472e89ad03ee565a120c0a70a36147415182411cda397c72c8259135a07fc32788ad114255340f18e6305aa0d6c1504241807209044488775039a07dc73b4241814e146c28e923523ea26b47608e850412094ca91821d0bde0cf4c0c81e2831b0014053828b031a38b47148e3904d20aac4d685e91c4506361458005014e00dc120818d054a0aa41518ed11cc23b4c4d6862b2b010636002828b006e0904053818d07b217d41578f071d8617c473745f5814e3b4475a8e610be326b42f4d24d0ee90f6615982ab1da50636002828b006e09040e2821b0a36146428b83d9031a0aac766865b0c6a020c5f686171d924f4436e91e6831b001414583d90ebe00dc12080a705a606344d688ad23c6234c8f485e903d2397a2f4c5e7038a086c05e851b0a3a1dd471f8e690cb6398c1e485eb04960e14c0c85e88bd7307c1ee8e708bd317a43d78e7107ba1cdc42545e98c5e146c28c85170652084c6e894112a2611247328691087226722f3c51b0a3a0d6ca49418d838a029c28d85191d8239b477d87750cb622448fa818d0d321a8430b862f1e010f663af80370482029c2a985490cce1f5c2f382ab07b23b0473682150f621dd4448889b23ea24b472985e90bde06361118221067a09540c645e98c3a199c33b8f090e3e1c9cb1983dd10123bc42ec884287b318744d688ad23c6253c0e983d91cbd179e30e8ed11d6a26b4c0683d88483029c10d8eaf1d4626b445691e3129e0a4475087751cba0b1475882411d560f3e323861d079d09061628eb1038a196c31a808317da3a9c12091e687b3191c1e7c2150f62211a148c2b7057639740f48eb0851702f42cc970c84d300140538e291c7238ac4d682a5055222b47118e3b23c655d20f4c62b03a5063628d851d1d5e524c76e4005817a1664b8680a7000a0cf41a581e9007206347168e2f04d20aec71d862b03a6224491a91f5135a38e4c188e2503ee094ca9185ef03c60b541e74269800a0d2c0c68e2f1c5a07a40e5828b014e086c05e8e2b059e1dd4448923523ea26b471c82691c4a071432f83fd049638dcabd8e3d07a622a2134c25310c506360f48039014e06fc077818d04d226b445688b123c623040e681d3041a07dc2f485eb0c560a4442982d500b2179c1ec8e772b0a3af21ecc2bb07b1179e73c95851d990f6677e95851d0d09a60c681e9000a0d2c1ec85e71dba3a140fb82691146386a2f3c34b067a038c2f38eb71c8e066470745e78bce072c10d80bd0be2091c0c245f1857617c476f8e55033238722f8c0392a6a2264436889110d647d4077979d05aa204c1f883cf1c26392c76d80a71dc21cb476c85d9245e523a2f3c1f710250f660c680ef03d200e4002834b07b23adc76382bb1dbe18ac0e9889110d65e7416a80e311710f660e2818d03d2072c14583d90cbe179ca9a889123ea60c40538eb5059e391c1fe8ebf07a255ea2f3c65f041660c4ab28dd887b3394c0cc831781c6386a0c6c0ef03d200e40e5800506960a2c05381bf0a36146428b831104121dd416482cf1122226c91a91f510d624b44d68317038a0634abd82210d32179c2fa85ef0be62114148805905aa4c5c780863710161e4c30b87af0cb63bec33b871f073a4d720c6c005069607a414583110eea224491a91f5014e0c5c4d685530aaa095c0c683091171063605e859907b206321fec51b0a3250621ecc1e903960a2c18882c907a30f441ce88a8862f0ff405382210bde0c5c73d8e4101c6203a0f4c1e9000a0d2c73180bd0b3228ec0c641e98bee0c44145821b017a146c28c85550a92070c0f483d9117e17c41668ed10c7e197c30b95650d5a05bc516824d161117c607185f703d20f64002834b0be254dc4518edc8be30b141a5833d014e06fc7018e1b1c26387401b80ef0cbe17c416a884e917f00141a5833d014e06fc12b88bf05aa06ec16288c71c06386c70e803701de197c427d79d1186380c18885550a9207c4ab2805902de372c4278213028626e2463c2c50516154c2aa831106120b54a9b8e391e0e03bcbce88c7125a394c1e888a90482478478086450cb6188c77d82150f621c9c33b48bf917217c476894e71c2122e670994e71db917c62f894e71147066472945f19c0a0f441e043d9800a0d2c1ec83fd84a6095c40943d98bee0c4414585530aaa0c2c0f4800506960f640ff82d907fa17c445188c32f3a002407781e11c6e227c90b83f09147228c4578863862e17bca9145f187fa0b6410d80bd0be20b141268c1a8be30b6471d8f0301de))) (q (ReplayFast.packedGroup 6 0x2f42cc84a91d0e06b615d819282131c8c34d84970da1003e0048005018e145c1208037021206ec0d688ef0cb6003c0e082090416092cabf951305aa0a44141831685233afc77382a3057618b475695791e050a0e28b95130c4e24ec391869b1136216436884971d723b8c196827d88ce0272125c0e31b950706477897e801f071c28d8519001d06b608481bb04820014063839d035a22344bf41ad806e08241068ebd05460aec75583d91dfa03bc448886b2f3a038c16a956b1c2d06060c0820d041637920c0cdd1042e39a2084c1812aca0a2c00280c70302092c13e81ad1bb637ac11a91e70212377a0d6c28b04fa00140638181049609042aa85490426085c0e08235056e479c761816f035a3ae20e0c037017a3b3c7698eb51d9a0a94477825b1d46384476481c101de028c02d83ed0a4a2114476895a84fb0b1415f8ddb04263ad2134c7f51df9096e2cf85170b324f448fd84590989092e0e3851b0a321acc31d8616830302f42cc865b0496084c10b81811d79092e32d80bd0b32092c6f282152e1a201a125c5fb000a031c05e8599008e480c11a81928483002400280c7038e168428c851d0b3238e412081cb049617ec32d8e35042a085c71585e91b9a0afc15b8e29008e01b471d8e2d03821d34901802d047202d471b88151c061fd41328a530bd9092e00280c70482072c0048e39038e168428d85190b3255946e68213042e38ac2f48e35057e0adc71488ef0c6a38ec7168e030c2e09943598e37102a1fd417f82292b1a329419f8e2e8483388c1068e3511de0a0a007c6b325ad00260078283001e00247158e2104820f7c71e424184d2003c7118005018e4de4a9d83851c5a0cf41c495371c4a07dc0e6889711be4854134800f001238ac00280c726f202f4a9d838504a238bc1b082d11c7a1cb43e288051075003e00280c7017a1664007928b2a7507be0fb887e801f0a2c00741db840629d2007c269071200240ed81ef001e25fc0fb81cd112221ac0718e11070a0e4415182bb1c1a3874077979d05aa0b741e08e1283df076c1348009000a031c05e81ef070a09040718e088483197c125871883df071c75a8e7904a2197c1fe81ef05a1076e13483890012001406381db0482096c73c424184820a8c15d825b1d0e39d472c862b04fa074a12dc65f23ba092e00e81f0848339dc120825a83b709a40048005018e076c1488eb50482092c16785471d890a460e380bd0b3e145c2cc818503ee08041018e611cd2374415d8a3d2a2639bc73584c71492399213ec89110d6564419e94ea84d309a415b81ba84d3001406381c70d7209f40048e2b1d7a09a475b828b1d6a08d415582c526f2096c7508ec31c1e39dc07782dd040629d48f9979c84d3001406380bd0b32064c11a826884fb146c28c86550c6a185a004c0090622001406381bb046a0aac162937904b653ac18885530aaa0c2c00280c7067a0d741be8c1f079239ec7098e2f1dbe3a940de80a300c200dca8482d901de2314508885284b7154c2aa827c828b096caa6400983760e741888005018e1ae40e385530aaa051412082cf001209f6264830904d30d74a75400980120c44125424186be53aa0a2c005018e1ae40e382c905a653ac14a84c90496002628d8519283d001605e8599032605141ad831104d2001400480bd05560e2413e82db064e090412587331855092e212818484830abc15581c90436146c28b851d0aa615542a4824b070a0e7c3978a3d05421f5c212830d239e09041488efe864f0c4428d851d0aa615541d183c9061a0a841be8385183d0b6e10d80bd05b60f2407183270eea082490243279c0e38fc948824b0bd50b6e2f385f701c60b6a13ec0050012095c12a827d0cbe179c8f08e1284fb09541298e7b07a239020a2c35b04d20014004871f03760aac15785f104fa0514129825704aa0b6cbfb8e0885b74a442f38e12828b152415783110aa6072451e87d705561c7c0a28e6f1cd208543d88e711012090416d929112fd0b6e73183110aa615541868e5905b62f2a0a2c6c1014e146c28e87750412224444b91f511aa0874110833d0d4e0a840a2839d2ecd051616a837107860e441ca832705fe051445e853284fb00141ad81bb0556029c10d80bd049609f41e985f70792307c33d85eb07ba1dd42fa8f048cf719ec3ba8e3e8cf7029c44891f52af639422fbc0a71cc63b6c3ba85f5a49a55ea1e9c21b017a092c2f385f507a65d9a2face711d123c143ba924d07e109f610d80bd0496094c12a827d183e17d42f383d31d1117d62a885530aaa152477083dd2f5d17c60538e230eea0824448889723ea23542f88e3707e255ec71282550bce38ba2f8ce3b0e3e0c440e4851b0a3a154c2a48a3d0fae38d43d88e3d1012090471783c904aa0ca44f8821c86b7001405e859906b6064c15582a31cbd17a671182a51c550f663ed81d30c563bf21adc005039200241ad81bb05463afc51e8ebd073a563a1adc039000a029c05e85990c4e074c44891f507e255ec12a819305460d6a134c00503760aac15182691cce3aec3ba889123ea3bbc053851b0a3a0fc4bd4957b067a09541508ed905f239fa1c4c039006e388a134c00503760a8c15782ab0392002405e859f0a36146428b85530b3215243568a3d0fae38cc01b8eed1cce3aec7798269041a1f6c3d8889b125a) (q (ReplayFast.packedGroup 6 0x29fe28f8fba88bb17ec22e4a7dadca531a53dc4392f1929e62cd8c2894ef1facadb45318ae614c22ffc5ff068d0c5e323831694eb3c5c0728bb28f531eac3d44a73a40e11ca530c7ed2db51ea62ab87a92711295e0718f1e94a70a6c990441182461042527c0e3200921c69b188713005292614a930c89ab1c2c26a4a3b8f564eea26fc4df0ab9287e38589808bc30fd41fb85e0943b5f6c17f424184f6090215cc2a705720da2508c089063e05424f8c27b165926263d2922908ea26224c0c981291927963858c2f2a3d26e63d3832f0fad264628b96e1244d26069e585d0908f13ac01545b78b6e211a2f5c29524ee0c14ac185eb04520d3caac497f8452089c30b802d0f56555a4b7c78d143d256e3d287a30891243e1d783ad191923563458f1c91a71a2c2c18f1c917b0ebc45e48c78e061c1c4a448c5917e0c2a1c4c315071113d627a92a8917f15741a797c4917b0ea464f48b992c651fa458c3af075a2c7a454d3070a55228e374953e911b44dc1e4911e911709ec616487fa02241dc292908090e754ec0ce4863894e12d42d2484fab3a073a16ed10b219a0b7488b484ba80e0374016414f8fe6053c51748478a065c7a41ac70b106921163a185d90e8120d6b079380902721cc07444d581ae1352184c7a906110fa61cc83e8901f1e5c36587df0b662c4a1e9c6ff07a5202e3d08c34900f4d9413193808ff7168c1b546d7aff2178e38580d70dad1786278802a874b12c41284389875a15b41e685e32dcd0cc6487918e83eb15b492392628373202c0d485e11a6e0cc46cd81b916da4cd450d8d0b0f4207d46d085ad07121fec6cf43898372204a0fac1b916da4ce41d18c51143604b41988d9b157a2aeca4d839b0b8e4efcb16810b01ba01a46cb81f5074a367a0dcc5e11a6e0cc46cd93351a161e841d981b91b3e4af44d29237100e0e24a4d41b98bc234dc99a8d0b07661e841988d9b0372201eb278da08bc3202c1988d9b101e367c4038abd1576494c68588351b4217849b2483587760e04a63949a901f203c4054813af7a2db2407c80f2bea2db2407c335100e0cc46cd856d101e24c492f865706be342c4198d9d23823312407c3311b364caca128da0900f33140d4827b1ab5178e2c693f686630cc455e8abb100e356c41a88371b3e36742e5933529462db46858d371f5619bc5fb45e1876e3312198c33110150ef62dd81ab0bc10cc6ad78b6d101e36740d8833126ea178c6cf854f0afa4a646c08f9b1a6e19b47d58d0a866333144078d9d036256bc5b68331292e068469b83bd1ea6342c4d288cb30722fda198c1b1101e367437f8330901f06ac9848d810b7656bc4558b6d0a9e022c0ce8f3f00d26012405c8071ab520260d39082900f09ec66245b98b725322271c0750aa21694271926a8fb7502c20347c78ea21eb23bac54b0a9a1992394c7eb06dd13a61fa83f709d200aa378c29b06d51a4e35c871c8cf70cd49cc462b8b5e27922fbc7450caa1d222fac5a32a2e4bd22f8c25d219517b632c86928bd715542a983088bd352bc7d045e781ca3eba14bc5fb052d170e1a795648a8f017c5fd44c9a4de4702254c0db234d11162e1971685472984bd682a30682412a1fec3fd17520ecc5d543fd876a0edc5df43e5853a1d721eec213041642da1ecc0d726a505ae09681a702d5061e0c3919687a74e544b7872887a316c43ef83230f2e1da49809438872b497c94192dc872348dc445838981fa27421bec2db23ae0c7c1898b4486ef171c9ad4261a69e4ebc130435f87760df41f2435d8ae223f491b939f08890d6e03484e105e10d2e3909568864f189401d8402862f1c849c342f1816a037a16dc2db15f6475c58242db85b62f0418e8be885b70c548eb8bca859f18841089186858b15e420c429f853e1d7215dc5790ab90ade178855c855f18d434742ab9b7651bc2b08567170d0a8ebd6905c851744dc1459110852348dc4e8428b869643f211dc23b1e9d0a0e0e1864123f65acc30b426784ce4122125c0610c9a0974bf5423b84764362120c281177908ee10890ac846b287477742318a36145caae41c184be26020ddc45b26bd06b630291e0800b00140dd839d030900de2d494fc801f38dc78185251dcd00263128108800b001406380bd0b32003c0ff8201001206b411c970d006d06b6004800f040207dc0ff8005018e145c71181ef1cbe3744a898e650516398415d823b1cde149473882850e6e31ba004c00f040207dc0ff8009017a145c2cc81c11c4607bc72f8e6d1ba239aca898e650c4a125c084895d23d212a40d68e6e838302f42cc970d0381072e23386968383003c101820103fe06f40048005018e02f440381c11c5a3ad47678ed11d9a0a9415f869b0c9e096c7518ed31d921d34311852507da2494925895a838308d415b958b1d7900dea7a8806801f00dc00780bd0b3e145c2cc81c103964f448fd825b098a3a0422d82171ba5072e00781c11d0600dc0e58e2500123a1405e85991cfa189424b810912ba47a4254970d06ed070601b8005018e02f42cc86b3047218ec9018015251608c201bc00f1c4a00dc0048e85000a031c2d085170b323964104820d041639dc7408dd32a2639f431681d3113621640848e830d6618bc0e0848f1cfe1ce4b3197e90de21f2c3e3823b1021070672c8e25006e18b40e988992496) (ReplayFast.packedGroup 6 0x194c2e48035013602fc8a44107880600fc81140bf80863b5cb5890fd017e453c101821521c2447c03680eb82ba02642298465298102fe35084670122143c283961d00da1c7c39984cb200643848ab8529085229e204dc5c92292010c8aa952722821894b5890fd013610e423388a7229e400c393852923b222b4870894f0cf21914ab2409b80865ac487e91550a1e141c26584212006026c294914f0e8222b438888a1017d026e38f958b01221ccc11b806d22ae5f4c51040358062029476b90c3006a082410681f7223e453c870806d2afe5e8c17a979300860cb404d40918086561a01ad155218600c40528653006a452421c86271daa116c2339141229e01040e8964b0e4e225c44d8561232e21f442c892d126224d433c867d125e17bc324864b0d9e247c99f9439027e03ac0814035a292455486180430b92143c28384cb006a024480181071b724dc487e98092a0a095c8a08c2718420fec61141078b92143c28391550086430c26580350e821c3c26c871101223b5c124822d020e450420a98090b82025c338806b0349041e801914f218607444489235017f076cab290e0806b1c7ca8387332282455c0e8869b112224ac53c964721c100c605280bf1f12194c01a82170426453c88f8635057a0a9415f902322224564c0b803101de45042928107011a220447a899c806b172401a91491f121c8421c8b67114f45548a7861b0e4e013405780cf046e43f4350876321c202148ab87412a92191c12c850b1296132cc0e476384a6193433c892d2f2d1c863908f88812353542874035a2aa45247c48b670b923e245a184391502450401a862507da01340578a63019e455c11b90fd0ec609640df869b0e46017452a864f113e22944539235129224fc90b8865116a1e6c367894101220a241d4964e96872d9c287850714c61c7c26591570d361d8c4b2ca5527f229e205fcf8922aa029432990c30c4e082c1f1889b125a02fc21c80e5200625948a787272a9229748ab90e1010a45224b2d14901ca400c2e48a6322ae082c1f180e52006224491a8a550ec723bc87040bf9f12194c2e49149017e1c86287850729a62d9a05fc6532186082c8aa83e32292224491a85c90a1e1ccc8ab8a5521c2039405f41798e42551a052c0a502f245045a1845b229105e60528b43087205e47e8810922aa4524233914f0c3e00ec1f686530b92259487e81bf014e101c2d580e320061a8c8ab87250d4a191c4d688ad129e47a44a195490cea10143cd82150ec653f24b2c63b008e223e11c9202821310e45e18625064e492c20380e312c245240539003021243f20bccb431fa2029421c86530b92430c316817922aa4524233914f151e083444d892d01c62026aa4900322ae1a8e397948e8927259444881d0880f00ec5fb4179a18618b401d8439281a0c9a084c46706b6453c1a5915681e3478480140bf91de400a052cfd1168602948a0935f009258a40719397200502965a18fd1185e0292054c0e3200620249cb40a596da1c7c0848fd10ca61724861862d03a6224444c889b1126478c495886d249624b445b91490e721cbc283914f22ae132c10686472a9219dc21d856901c6400c76a950f210624c449a80a50b56124c05f8199226e098c14497630f2e2064447892101e205e2052c03b01c6400c76a80c1080e029405485a912420664351913704c61c320e9d0c30c5a00ec0e941099fa22d0c0848c2f86ae108602393fe82132db47e88b4300fa194c861825122aa125c62785690e3e452431285c90a0e038ca8784cb200624d427094d311fa455c333869b0212111ca958959084209dcc0e4c298caa4c125a1cb431fa12fde8f5840296db194c2e48b6c97e318e49da4bc3892e45245d9c45b22812e668ab835b20052d9e072900295532aa48e2809d16ce3e22554c3c3155122ae2be88aa972f039c7e84b67850e2fc2510d0e10d362882329cbb30ca526fe44f889326b1194e5fb8652917b10e42834653917a26fc32996af19fa32bc5e18be5200631440ee80d716ce43846b3956f172d213e310884e8ca722f44df8b9880cf194c03381e4981f010c0c94bfb89c246ea5ccd6871aee0a145f248bd976622f25b3cb67013a3e240448b98917b22f45fbd3352d5e32bc13b8be497df010c8384bd18b0649fa5b3c09d16062d9c7c44bc399fa32bcab592df17c92ee6bbf914e976706ac8414ac98d765dc245ecbb3078244dc45e8ac9195d2ece0d49082974f0cec88f4b9f84063eaa5ccc08b17dd2d9e0468b6697271af42d24b6d8a1e45225a1c0e71f112c966af8bde943b28741fd8a188ee31af43b84b1d963a0bfa433c86713592c7663a86cb18bd2c5635d87f096272aec6b64ac3811615c447e923715852bce6978d330ed234d2576c20121652b661db93d4959f09fc13b8c0e959b2edc13f8c0e9597022c0448bdc8dfb1bfc37e8caa954f11d45534ac9876a0edc6764ac3a6e649a255ecf53194d2aee38580d72c212ae63cb943325765bc2559c6e52e15077ea0482508253077c09482e4956309ec5dc4aa984ea32c2553d44f06d927ae39089ea86b3013c1ac4a798c9e5f7a4b7c59f14f113b627484ec873f0e7c4b74a9b873a5e221a5c61b06950df61e1837c859f00cc1674327892e0c9a1f2c7ed07c908c63188230953301cc7cf4a8f8c4254a2540c04f3041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e31082112b3a0b3a36ac09f29611a8e85e8f8303f6436215dc51705751a7e86c90ad041e433234ec6b70a710a5e30682970e391a460b281590ab90d3632a834c8cef0a943ae46538ca609dc658465395622f9a328c9950fb1192e31a91f68837190420d46498a6a4f422f8d34f033917be9a781a48b0f197438e45398306462401c44d9a3d2267225ac4b51fe6094c7f644b584ae17c2032c0651f01074e0e98fe485430d9c3ad82a0887f116420c443b808e55da214c13b061510863f986ce8837015429a8418880700146fb43f1a1be4354292901a86970d2c78880e31e350d2e07280e71f590cb626d86712ee10c5e0738fcc85ef159c2d7808b1f390506ad7814101390b8604c809d0b0e428216fced31d92149471642ada3ea5e5212ecacb15f5078652a825f243d074e0728f3081d701b402180ea838307047a2821721790706106820b1f05055e632820b03ee3d3a084c4cb08721422083c19920f9040e12f954081e3191c32790d8818310e420b40a9a94e5522032c0e51ff900e60c185a48063452401c806501e2011c01884b71fa212bc8a0803b0966123c05491570e5e02848a7861f020643f405380c1080e21a421c88a12aa243840ed900309c24e5c970850c820703c40549157007200c425b81031fa102a601c80650c7603c40238031096e3f4425791410076123c052888f21f9029605388670181019601c8031096e3f44257914100ca21a48f181d280cb01948ab8039006212dc7e884af228200ec078848f01c6030480180a706b643f2032c039006212dc8618fd1095e450401d80f1091e01948a7820d0e4a2a3c2de8899112610e443688b701c6030480180a7210643f40cc86b3226e098c144888d24a2058c3728aa880cb00e401884b721863f4425791410076123c0e98891113248d443680e30182400c0039083033244dc13188ef21c207dcaa04039a2924554052914f0c361c9c01c80f10062123c0328fd10152455caa890e10406193403390fd02070d6c1ab40a9a2aa00c40788039014a01947e880a9229e1c9c247869b0c8e0d2c4ac923523ea24ac07690e10406097c0ed979514f2079480190fd0996016417840ed808e591a054c0f102122eca032d155229e123c25880650c361c9c247955121c2080c326806721fa08dc20d4065a28245548a78ed522ae02a4870825f040606f4323869b07da186c3938317069610fc21d895912ba216491a8927129e22ec0e081e50f3a1f8c33b8289075a0194a00936e8153011c8aa806d0132025421c861b062e0d2c10a895d223e47a40b08106814b00e40e180f1006218d4ac580a5049a02a432a80a10d72130c1f99513296e185c3bc928d0af248a415e87d48153029401c80f10c6a011c0188ed701521d14261951308c21a4434a845d02ae4a32054c0a51fa203c401c804708ce02a2052c0f100720cb4ac540a188ce029201cc0392291019e3508253287e5e5a01cd155218600c424780671fa2094401c80ed21c2040c8a78727041a2a3ca9588990d361a84436915721fa030405091dc81db00e431380f10062123c0fb85391122226c8fa885907e203b2081d56101e103b607197a5173243f2033d1552186189c0788031091e3b5402184b122820104033914f0e4e083429c85bd0fb6224444b889b087248d443e8859125a0d2ca9286d50da2455c33b85b10d421a7434f90fd2cfe0d6c4c9899b2006248447581db258e4384076810300da04f404b4067a18601048aa86270cce079c87081f70a7216f43ed88911136158c91a88592f4a455c03382490309019e03e8ed501620d6c801825d00c25d5c03381e10ca2111c47c891f05c20b7c89b8c25222103c60788f89229200c425b8b9681e33e245cb914922aa0bdc7c48031091e12c48a0862501e2453c39382172efe0ab46f040f1a2aa03c48ab87330caa12d476b80e5200613848db40f189624504312848f2f4a25644ae923523ea47a452a8de121c2453c32d9599046e43f429480f085ef3e2401882f7172e12dc8a442f79f122e5c8a48031091e455486186271f1200cc105853911362164bd291571132492c44891f5096245042018de10872453c17b832d0842400c294841b21f910869bc84e1010a43f428690e10b92094c299432d819a00c217bc71f0e661b4434d9156814b1ccc614409b80e60bc2018c653014a00c4491809a817f132c45e409b813602fc8a44243841a094c110c6210c9a29744a5894d246a224c0f28001230d02fe86180430d8202f42e480bf229e083417b8db9019e43f405080af0486400c8ab82570e5e4f1428786f32a0610e411042f78b9202fc8a7820d0d8202f411e90fd0486455c397948f0a1e400c21c845b04ae02ac110d14128ce592c2de88910b52465c8fa89330442241c354849e848702fc8a78621041a090c21c845b2a9245044a6889328cd090e12c80bf229e1c9410685073022132c8a0919d2726519a05fc7393075026e04d804d04863e2406780af16cd026e8a48f892186172404d914f017e10e416786210416226c49680e5101102fe86186211f12082c287872f22ae2fc48a0977f2a92253444981d08137430c54091410c5a172439c850f0872082c36080bd2a5a592c2de88910b52465c8fa893301ca241c801849f0d4611f48ab89ad02a643f201ac2f70ab900c6052803122aa) (ReplayFast.packedGroup 6 0x2ae45a041b1836208f41bf83d707aa526c1c782b514ed0dfe11e81b10fd60dfca0d423d83621fac1bf837717460f5c1ef836d047a5472455c2bd1b151a3e13b828519b90c1e8078203202907764ff820b15d906c60ee837f0622609cafa83bb03625b9494d92990a9e15548d594a32eb616ec999818f259a1804304801b01020af441b868f132e282c50389f513f616ccb7d8307076e22aa5b3cf8d01ce3f52532cfa91f2e149479249ff9e9607dc7ac485f960a5bec58343a5895e0e920eec335266a0eec5b381a9253257d442f9765190258c4300861313fe29944e78ae3010206bc3c981dd02ba02247ab49e9970e2e24b7d8b7c932f4d1c4aa815d132e02524dec08901d1217e188933303524a64092885f137a32045628c7f141526f6afa89df1901217e19a89bd266a06a494c812526660c44bb28c8110be27364f489fb112a281a42fc08918fe217c0dc49bd866a4cd4afa83112eca320404089cd137a0edcb7d89da990306a4b1892990ab215542a7929b06fe0eecb7283873002030c4404c7f8b56572a63cc9c5199931c64e28cca98df017c5b743078f2e1f7c3b48307287131a6c1c83b7289a4f52633d839076e232c4d2934c90af08341058f36870b18d4a7f4123adca363a089c295060a044c011967482272f0c1148227052a29841c282c90596048c089879110ad0e165e1822707265b940ea81d702760e12378c3930de125e638594708bff0ffc3b5954283b307642ff8978988b0a146224c658f120b4a630c3bf2dc92406653890119e9317637f947098b30a6453e4c5787465b72627c5690cd514ee06b853a934326840b44c4584fe2eb261fd1610682441a61dc1c903860b2a61ac7bd261d0fa641683e89327264c6a449a182da161404c8017008e2682617c1c90c06070c30a8793059530a63d29328918f3cfc0738fc28a771c2c29d47ef86760b320efd1fd03bd0c261df83930fdd0a6614c83088ecf0e4c2fe81d70dbe08b23b0c7670ec2231a612c0fd2c7d308ea4e8b4483c308040f0480984022022110c1fd044126861c9960c908f26840dd46c986e21b22099c84702653086423919a97ef0e4c92b485b863e216a0bcc61b02f102b641680ac97e30e4ca97467b905219ea5e1c39324ed1c061b8870085a30e4c16842cd87260b32169c39305a50b2e1c982ca85930e4c1644bb389762fc24bfc3932c7117ae0e3897e870b0e142f549898aa62622141c3f305050e461c9839083b30e4c0ec4b9987263d8a50fc5ab143d0b5e1e282d694ff123c53f4a7d8726509a1c3c38714f92e5e1c9968093170e4c4c54b91872657ca4c0c5ab130120d606b88348497080c1254ab9876e2ae25bbc27f16652da624f8bb096cf55ac0f6813703492d0e6188b359ea6306a41cc39307c20f9c19a883895970edc597435d86ba24d24cdd27d25dd264e651866b19e10e761db8b3487270e741c98a0c872b264c1ca899a95530ecc1da8b1e951f1584aad4a57838e50c40d249058b5a5cdca59425d84ba2b2c54743a187f616bc1d048ab8d9633fa1e8ca571e290dc65a183708743107c482437187260e84ad78aa906e22d9c1ce837107420f444554b498ae233ba455c5bb035623ac79f808b18ad0f461d088aa86e30dc41ce827b16110dc61d08371035653921b8c387073a0dc419192c1145e0f446224b4387422e42594c0e320192ac607190088daf1e5c36b4a1d8b622d0a21bd6212a8a10a21d0c3a1086d198e2d285530fad10de21b83930cc6343441d4437886e16ec0d588eb08720e7450c48eb91d6008cc0248ebb00a23ac009802100d217c2418cb5d10622d7a4abccf706322f7a42dc13d12ae0c6468048178b0206d49e446fb96924bbc59b46f381ce3f4a303cf2f01ce3eda21bc393086e2aa22bfc66d0116216c40b443795621fcc1e1866310760a1c3038ab10cc606ac1c387df0afe0e741b893c32616559c21b8b4f16d22ddc1d4841f07b22cba21bc7f30fbe10dcb738cfe886f15fc2dd81390f4e067421b855d1b9e022c50c4607850e2ac433181ab073a4f0c58c839d0a6a181c21c8a188c0f1fcc1ce86f30b762ca46308a19172e1fcc50e86fa89c704e4b10884b033910de03a84e3086e181430387f0972f022c79c42b785e60ada589c4fd196a0e8c5894663873a198c41b8c1e96db279466c4b67873a2c6a5a1c5b3037122a62b287690b6222a2331c39d0cc52ac61ce8a2e95530e7460f4a8f811a2d4a531c95705b529762d8967e945b16ec0d593490bb9288611c91e693c71ab427092be811f16ac047499584725d2a17ac0c302f652e201ac2f50069252625b850e911f08f444748f9a2863e04220913891eb027498c858300de11aa423c3f507ee211a475c01d286922de26d80b8914f171cae248998b8a064a447c0b113c522361298944910306a40c547778aaa05ba2ffc7770bfd08ae11b822a81db119c076484d8e66213243ec55b2e0d21b60458f3090d3066489a48678872143a426c65517f5202639181e08f9f01ac4cb41e5af42057432c4001800207923e0c7c10f9e057498782e08fb71674426479d8b3a4e72389c6b70cba1c4a3bcc2c70fa51c8696481908d3f28b475a4205885e52c20fcc69f040a446c0fc90bc8d470cbc3e94205840a1a7a067c0af019e012ca4d4205840a07f485a423b84761a8c0fe82071e89)) (q (ReplayFast.packedGroup 6 0x13560d4839707bd0fbe86995631ef50f9e09397e6863705041cb811506360fbc0d493332bc214d40ee83e707fb021c1ef43e78f4215b41db83df07760f9a1f7c31b02820e5c08a81a92666578468685351666277c0ee8b83076e32043d0856107cf3174a528d46863705041cb81150a6a1e840d48d0d2bc20c6cb2783a307bd0c6e3ef87a10b5a0f4418d83b3294a1584595827f16fd0f460d4839707cd0e465a7827f16410c6e3d08b2116960edc62641b3842a3e8a0d8c3d101ca039c7d84141aeca06cc1c881411a42371c5c38cdf18d230420a0c39103660e5c0d483e7028233b46918d19168206c4b7d8325178d05061cb81a907ce0c6c18e812702820fbc6708d43257a2694465897718250fbe18e81412df633546348c0687cf04541dd83e08637273c640814113d20c6c581439187220f9c648827717950f9e0d982ab07225ccc1f38af11902266c4c943e783660aac08a81a9072e31f41f04391a66607741c883e714de3204649881d19e50f9e0d48115072e235a1c8c3e7266607740d481b305560e5c08a85cf07be24d41d1839087cf4ccc0ee81a903660e5c08a83e10776021c13b881d15f10f7e08a83e0836706cc08a92ab2bea045c628812d00d226821ebd64312610f563b88232871f0b4c07c82ca86670ccc2ac81a48667469c2f7423d8b0630a20d8c3b3076a32320a0c3b70766327a092cc351a49045619a81b1072e06a42e38115105a1b8c9d08346822b06c4a4d83970352577c06485c72c5a4ccc99a8125057a08f4a6e8087159e48b42dc81150282153cbcf8509033a55ac4aa827f1402280c130423d866604941cb81a90362577c06485c72c5a526c1eb882f071e067ca1489ff13fa4d3a092c397035206c4aef80c926660f0c2e48333047a04941c794dd010e09dc13f8c1504ee09fc2a34125a9360b0407e81a92bbe171c1889429102227fc1eb819f2f9e049440189f2847b0ccc2e481b1072e06a4aef80c926660f0c11e838f29ba021c1ea827716090f5613f8c6e871f06c4a4d82bd05820e5c0d485c72c5a2004ba8423da9360b040d495df0b8e50a440883d713fe26dcbe741dd8b5616a40dc41b1866a08f40d49333266a06c4bb281dd071e30645ed8bcd17fe30343f285af177a25cc60985bb2f1e4cc4602984117e90e3e0ee81a9266a06c41cb823d26660ccc1ea838f1b562e3c6948ce7138a60e46e388cd0b765e3c99889151b6e13546ca438fa66a0cccbb281a90f2e0e3c5a38d1d1a22324c3f285730b5e0ed4a528d230b765e3c9988d1726ae34221c7c1a906660e3c1ef883707ce09dc04343df84ee33821c7c27718f22cca0eed33503620e5c11e933306665d9418881dd071e0f7c5e58bc507fa5bea1efc7e1266a0ff41ef81a907de2eec5fe87a12c9e30442dd978f2662300cc208bf287df06a41f796fb180e06e45da85bb2f1e20d460043ef87be1e64b2743df90be2c021c7c1b1072e08f499981a9266a0ccc0ee83df071e09dc043866f19190e3e0d88397047a06a499983332c6207741ef838f03520fbc13b808719be19be41b83e687df06a41d99335011209dc04381a1305641c45cf8f50871f4cd4bb2838e87bf1f8499a9765143a06a418885c905560e3c1ef83ef1a1e324463f83b50a8a4a021f7d6c5126a48dc48e81250a8a0fbc0cf43df8cde31a4638438f86220e3c5a28b3f15525bea1c7c3b304f20c4413b96fb1655077699a83332eca06a4188838f0b7620dc2ef8141031e0f9c2a780fd057a0e8c0ce956b03ba2f64b6e8bd2871f0e3c42b87fd07bd215e5058bd88ffb1ff467889c51a751ff63378a4119d50e3e1c78b4a8cdf22544e281b8847b0cd41cb81b1266a06a4999823d0ffa16eca70962d031e21d4bb29631017a043c15e866f18162ff460c8c15140a2f2c2d886cb0fbe17c49a7884b0f42242c601466f8cde16ec0d49335140d1ff611e933503625d9419982ab0ffa302c6088c1917b22f2c2d8899a8ffb0ccc11e9333050a299c5c58dc3138a369a1decb87184651d4940427984ee2cc211ed33303524cd41cb81b1047a1ff42dd94e12c5a063c3cb88750192043c13c8bcd17b628245ff934f0be2212c1d98bbd1576301213cc66f0b7606a44ff83bd0bbe04542a78509033e0674425808704f22baa3fec23d03621ff4bb28c0d18262f6c2d4881d17791ff611e933307860a144fd423da66606a41cb81b1062208f43fe85bb29c258b40c78875019203f4bb2810f0f2e5de4a2581a9181227e401685f11a4e037460047fd835258c4bb29333047a0ccc99a83110786151c42b87fd139a09fc04347fd978e2fe460387990ff927360d4819f026e0494a4a81b1266a282c15583970622174c4e68935246e533407e8881018600b40e481c70545282e5df8bd5112a2f4a42bcaf71606215c580423d83524cd41cb81b1047a16eca70818f10ea032433782bd140f27fc2ef81150a9e0674ab596d093ff0af40d483d703425f3c83881c52cde2552337cc73267108f611e93332eca0f0c1428a6700be06e40449422847b4ccc19983c318de4cd499983332eca0aac50e83110cde1e5c978823d165927ee02f8da893eb017c69c49978ed2511242bc5ad0f321da4a7e43df9a822d346768c67193d0e76a789112871f0e3c1ce8b2087ab09dc652438fadf62d421bfc8571e4e085c818423d970a) (q (ReplayFast.packedGroup 6 0x5d941fe40ada66a30e4bb58b1702a2311c97789a5246e14d417283fd01fa159c1f3818480ff4cd41cd815114460a443c2867b015a0cd4414807f03b105460a88b172bea2c42148c5c70522311c9308151162d0a4663b976b266a526c58b8c3901fa4bbc14889a485cb054462381a925660bfc3f0839311024f6cad58c5f031e169cbb283fd0ace144c99a8c39027a4bbc4d989a3083a19fc8e3899718ee0b943af94590c561fdc6298b1d0b061a2c98c847085cb0cd40d4839327b62204169804d275a14cc0ce827f174a20cc63a415182a20c2461c415185ca307c2c58c7702a215fc412968885cb0614512859109a60bfa0a8c393144a054460f9411066a0eec1c381a106be22049ed93ad1066010c58e901682a314d41fe8567024e0bfc18a95f9075a1e844d292371196054417282010309162e2c58c390b6a0bfc2c683fd0b735d9458845b5944a2c442c8c3bb03520e1ca4d458da64a508a2c5d335162115fe96782ff0cae30e40c284d398d214ca1c4c56d293e049c18a83892bca4bbc0a883792dfa29521c1c56d09a60e0a2a3c3af0a7616342c583d90a824eca297c1210a5e1d7c563880d07f20c242a38c1e8a5f048460f852f158e20341fc83090a8f2c442a38b0d18820c8c1aec08b06ba543a2a3d763183d14be60f878f05fe0c242978c47162e14fe1b9959e8a5f15ac2d696c5126624d48e3892f24da497458645098a120ff20dac371036a046450c818b0a5e10e42da450991ee10e40d585088a5f1bdc1b897870a5d142637b8371024257ac0c584b10b6913563398184899307742e743fd984e09dc0c243bd877a45b21f4c44f08be15721efc1192bed0f4e0e3944e87a34cb48bb43bd8e4a45ca1ccc7df09010e5610b8f2e86631f7c468431b8b5a1f7c1ca87f684c3166c0c841418b42196497a41158d1e2b3202fc1a900bd044626485d280bf017c0a08399022a5da202fc1150282017c08896650732171cb168ae315c24cd499995df29365f3c6908da501921dc41d187a1157609846d841118282017c08a83e9022259941e19333063504460a081152cca050402f8399266a577ca4d83d104fe291404083d280bf05041cc85c72c5a04541f493332bbe526c1e880c900be0ef41988a6715ce2ba46d38d450f420edc2f885ab101652946d9856129b204446de433182820e64aef949b022a0fa42e383d100be0ef40649333266a58b426a8330877b02043b843318662276c1de4331a31e0cc4498965b19e10ef62e48b5113ae2dc45a287e50be216ac40583bd16f20aac08894d880bf03f499985c907861e5c1ef8a6700be27d4664942d134a48dc08b89d118dd0f7e99a83fd0b220f7a1fec7970ad64ccc1ef83a318ba5d940ee43d38b225f3a1e8d5c91901050699a814087670324b474397817e1c321c8c3250a7e247218dc05f1b45050608a81412356272418d8cff072209fc6484391822a05044e48397036e16ec18d933329c2063c0648391076603f467f976507a234246988d112c2e34721e8c797123234140dc8c8b0cda1b2c1e943b3822a05044e48397036e16ec18d9333031e03f467f960307fa0ecc6498d110f2e345c67983b515750ece48c97650372203c6894391a3560e445368a6b0b962d121c8ccff072216e459c9765168e2cec8f88b3e872316ec0db96030a8e2cf45a38d2716750c6e0a093330b760e5ca7080c9063606dc0c7962d23560e445778af119ce36ac2f883b70f422aec3088db6872304540a089c9266616ec1cb94e101920c6c1c8813d036e063c07e962d0f320c741d988eb2eca58bc1e8808b0afe3dbc6d483fb1b7d0f463cc8ab71b062ad466185f10a1218446c343b38f320e5c0db85bb031e538499981151392580c01583b307a2142413f8db487a3021c52897ce876736a413f8ccc87230e448d58aef15e2172c5c74391836e1e641c885b916ee2e321c8c5bb2c06151c5998b7b0a122dca18dc397028206dc2dd818f01fa53849998115139246ac18d839107665d9433783d110ea1dc41db827f27aa364445c8dbc8ee3021c52697ce8cdf369c13f8cca87670e442dd839729c202f408a89c9235606dcb0187df0f420ecc3378ce30a1236ca337c5b30f421b2c485827f19a10ece8d59333199631a45fe4391872e06dc2dd818f01fa538406493332c5a04544e48799063a512c1c8976503721dc456a83b315a619ba3b8c0fd2896349c2bf8aad1b0a2aac337c5f10c23043ca6c4391872e06dc2dd818f01fa1e6418e944b266604544e496030c220e44bb283b399ae20d46d643918b76349cbb2827f199d0c6e0a085bb072e53840648115139246ac0db831b076616e41c843b38b76580c2a38391971609fc598431b872e05040db85bb031e03f4a7080c9017a4ccc08a89c90cde16e41e8831b15965b74bb28b7e86371dc42d989190d960e441d992ef26d6268c3af8907063609fc595477196de09fc593466f872e06dc2dd818f01fa538499981151392580c1fe854707220eccb6e86110cde349c41a8b2e8cdf5d945ba4611aeca06e22dccc5127fe205a2a3ca6918a10ff60db85bb2c0600ac999811513920e5c1fe94a28a130edc55d43fd8c06070c0e386110dda092218dc5752d2a4a120a0c31b072e04540a081a92bc233fc13f83fc89ab09fc50d431b863605041cb81150352578426a8acf010d) (ReplayFast.packedGroup 6 0x170446789df0aee2b94191918d156e274c49a8545125e23f491b96412eb902060fa801b119e02040d7827b152906be0408023066a16b400d95ef0aee0fcca8281f500462a244e1893913dd03361ef824e814b033403f405f83ea20f2011c02303ea23ca015c58f0037020413d805f003607d4552401b83ea006c01189b11541006e00d80a5005606bc474835f8dca01fa015c0a5005606be0fa8a8c8057006c015860f07ea182438a84f4814b180424780a50036008c01581f5035e59eca1541af80462a845498a8923e22a72052c01b004600ac27e84e90df202940d7883715422a4c544938106a3258c50741af8056006c27e86130046180402f879322f1029629b801b80be008c01583f703ea06bc00d8387154a2a845498a8d0ed226bc5448351014a60a21a8c05f03ea0e1c552802315422a4c3b4801b151a184c30087930c1e1bb4421918315390cd62b5932b1262497c184432d834e0b92184c3af2699029637c8a27035d006e1ef860f0c02017c18486ef0d82123c011801b07ee1714066833527c2029419683bb15d10cb630980230c02017c3c986090d1a07d442186c322fd0296300860900461a340fa805f108606bc1f0802b07e6183c28c835f07260eec2b5839b06a2453c8b38fd90076173449b89712e3a1be405285e122120cb48b183c713622a921f0c05f0b5216b456d43bb804607d41438aa0835f0eec0d78309861201fa0d7c02300be07d41f08ae3035e184c300879310860eec30786ef066a1a547a0917e87c30eec1efc02b07875ae403f43bb8046017c0fa8ad115c606bc30986010f262afc1dd883d00560fcc8b583fb22f213ec55743bb957e008c571805f035e2b940fa86130c021e4c3078adf0dda210c8c1439b80be19b41a8435f80be008c2c98ae880bf01fc1af805f005606ac4c3824e80bf01fc02f808104f6171ca1487dd2b92008c5508a71152a1e5c1da856b03ba4a021c4cb291fb908ce1c995de805306ac14840238052008c0fa8387152900a62ed824e8047008c3f981f5071215b41278029265624c449a925f11fa0e1c54480810cd6296c33485791526195c43a8a710b8a50b4546854119dd008e1c38022805300ac1f988d280470e242b6824f03ea34341f9860f00522a94a8c88e501022a4c54685c72b92536ca148a71046624c449a87dd076a497c47e80230df2208c2a087a114b619a42c18cef1511008e01583f300360fdc0119829012e2a2404583fb1ebe09647c943899a1a07d44e1838784f602021c0d38d00fd0d7e3758309819a0c2219ac02b07e60fdc2e280cd28d10c262e2973a85ff0e4c12642e5872645ba148c37127550936126807e847f07742e84237846e08fc1b4424f93ee07d602f807e83b3093c03f41b781fa4c720dad3d128b20b4a0d4c5c1010f0e4cb02407f810e0ff42e0807f0b9206a40da8c1f072614d41ef8b1b0ad614bc58583ad293e0bfc2559763161906d604381d88353021c1fe85352eca307c445808707fa5d9460f812100fe15b409e85c9064614bc0d481b5186212ac17f932b126a24bc8f7875f158e20341fc835d186506d62b681f50a4651ca0d4d76300fd06162e396a92c6e1c6a067c5610b52173c49a92371262497c46483ad0f420e244104087941a0f0ca089335010e033c17f95c90b21033e04395f5030a24c492f80cf15b22c2406781851262497c56c8087077624d44978381243630b419a83e0830b465c03f40cf80fe465c04380cf2bea2c2a067ca13010e164403f80870b920bfc06783bb1071033e49a892f010e271c61e879728720c940c24087810e06a40db87a1036a31246208291188613eca80807f0ac216a496a947105fe1be41cd95df2dfe033c8d042918f4201fc2b085a9183a0edc4bc41b5836a06de043807f19fe30c48cb87e5035230cc28f893124be306ca1683b52a3e1e5c40f8c37187a1be427d88330b061a2c46a96ff0e7e291c910408780fe15842d4808718621734498925f1669021e04382ff0f4201fc2b0950125a9021e0da8a15142e01fc2b085a90b8e0e6c2e6893124be4704a70949b010e5f3a0dac7a100fe15842d492a4835306d499a807f0b5206a494e893124be2d0c8e092ef183906d60d481b507761fcc38f807f0b9220e20dad33500fe16a40d4929d126e25c4499867f1262497c2b082ff2fae4acc07e852b0ebe0ddc36081b5010e470437f971d187906d61c082ff2bbe1d7c1bb87eb2b4506a60d4976b00fe15842d48f9b036a2c2c2e68935125e4f740c241b5835201fc2d48939030906a621c81a92ed606d44198185013a482c79f41b5aed601fc2d48b1b231624d491b807f1f36175461e41a980fe15842d481a901fa299c3d081b5163257d450d87b9189106d6533807f0ac216a4093808b2e7a462a0d4c07f0b5215842e6893124be299ca4d82ff15b230aa03fc07f145e2c3c60f81b7143206a428487690b6206d407e879709aa21520dac07f161e307c0db837124e506a62dc83fd0a2601fc5878c1f235628ac51481a9036e28642dd83710b9653847cd94a3031e2c6c61e8c4b01fa012c4d992ef083a107c4d1810f18d619fca6c947f237a318a0d4c07f161e307c0db8a192356158c2b7857107fa06d458d41518b760dc468340ad8726062a03fca0d035202b463b9335187201fc17f976b162e0544623899703b3)))) (q (q (ReplayFast.packedGroup 6 0x315c36b8d8316c6093c308834706461f743af899f214a530c14089ea8daf06ac2dd85df0a9e067c1d1855f28a200ac07e93310f2e1b5c381cd871576330a36bc371049e18441a387dd0ebe59849b745b789a206ac2dd8261005600a402593312a6223aca728415290206ac2dd85df0a9e067c1d1802b01fa5b740d585bb0bbe153c0cf83a3033a0344a98945104c2599c5b58b73083e18443ee9353164d134613093310b7606ac8df81f5029e514401480bd035653942dd95310bbe153c0ce80d102ea23ac01580fd06e213442b2c27b19811346223966716e1111ea3f8917121a4d8c5bc82f7811629ea0bacb811b1a06e44388dae829f00a405e85bb035646fc998814f1aaa0bdc0ba8d7e85ef09846b0882b25c6261ca728b5f1ad60bdc6b94175805200ac2dd81ab237e053c54f84d307464cc46aa82611ac21f7c0ba8d730dee13f46b589e5196505d62dd81ab237e09840a78d610b664cc46aa8a9f005600a402580bd01fa1c7c28f947f07f6105448d89092352030c6b5859109fa514406e97bf106260140458f8e829f00ac07e85bb035646fc014814f0fe605d428f96dd28b60e8c1888c2f09a505d6015802900964cc40d58261080206e454884d307464d344d3891302ea359427e8a2d015e109e06e8786880306ac0d44175906a030c2c880d126c6329a0a7c029005606ac130814f0f2e05d46b18aa31aea134c58986f682eb4cc40d5826110564bcc971898729ca153c2af8b59037235946a7819d033e022c20f847901a20e8c268824f0c22244448987dd11fa269c22388230cce50f20a7c5650a2600ac01480bd01fa4cc40d582610e3e0dc42db8d4b1aae2a1c54185af10564bcc4c3854f1a9a067423c80d1049e053c30883471a561f743af946d280a4d5448b840107fe24349f69343291a05d40bb84270e06214c4b086ce8b6f1e5c2db8029017a00ac07e82611056358c55185af28fe0fec26983a32cd516de01580fd035616ec13094510b6e3564b388be08b6f06ac2dd85df0a9e067c1d18029005602f407e826106fa358c0a78d2d0dae32a21bec7970b5e51fc1fd966a85b7298c1be82db10b62d7a281c07b00590986416857d0aea140c1b882610bae0f0c05285b706be182424284c300a65ec420c873f0bf61c72130c371014a09842db482d83565b3a414c75126a1205e1b38b148ecf3a0c74387f51cf109a62d0859f0ece09a476648119cde39ac3fa8e60901f3e247d487f51f49200e03480228ffb3f9c0728f348f73179c082435186a24d323d4c47507c916feb7d85bf2db9025e9bd8c0f012d1e1e08e810f00591e06b82833a8be70a5419d428d821e047401142239e5207dc793400ba3ea21ac146828f001617cc1114777815e01cc01647719b9216923b3cef90b491c6e2a487768e2f1994224426784ce4162259c4b3237115e610b83dc8823145c2bc84110b250fd62e0857907ea47b21fbc0fb0059047e08f851707ee19e62c880750b250cc62b58330840f186c32682070cf104d6529813507810ef61de872722d90aee29182ba8e2b19941ef4701858e0acc99046ff9e26550a0c8c39303211bbe1c98eca8197032cbfa46ed872641f2375c37103561a32374c1f523862d72373d2ad0a6a2102372c7a30f4a12841f08814846f0e4c018407f846e01fa00dc01b00fd0f4e1e9807e8dc75cfc03f46dfa8f601fa1d2c3a500fd048e091807e8227044c03f41df83be01fa36ec76700fd0bd617a807e8b1b163403f46db956601fa36cd68d00fd15fe2bf807e8ae315c403f456f8ade01fa1cfc39f00fd16de2db807e8d87524403f468f953601fa346d6bd00fd1126224807e845b08b403f4687a5ce01fa33dd3d900fd19bebe5807e8cdb5aec03f4669aea201fa1c5c38b00fd185e38b807e8c275c0c03f46118e0201fa307d63100fd1826a86807e8c03473403f43e187c201fa2fac6dd00fd07560ea807e8193032403f4239847201fa114c22900fd030e061807e8be31b6403f425184a201fa2f7c6e900fd17ae373807e8bc31b7c03f41d783ae01fa123c24700fd089e113807e888b111403f45db8dd601fa19bc1c90386045c19b82c88bab18dc1ef418f8726063a1eccabb0a820f622e8c5230fad172e32d82ae8b73152c2ac855711890ab691a82ac8b6b14948a943b38312169200dc01b0765050600d814087a7006c1e9433380360cca2d8c01b29b1048e00d81228b4f006c52b4437803610da271c01b09c50bd600d82f48853006c2144593803660022c8c01b0be1163e00d85ee8b1b006c553458b80361ea22bfc01b0bd515c600d895a8adf006c451453780362622299c01b109514be00d85f48a47006c914432180360c82224c01b089105c600d81708a33006cb53450980364d3a27ac01b13c113a600d868689ab006cb9244d380365f3a09dc01b027512b600d95b08943006c97a4475803649e2085c01b02150ff600d878087ef006c25643f580361e1a1f9c01b08e90f9e00d91b487c3006c36d43df8036185a016c01b0059032e06280cb0775099e845826720cd0eee00d934f033d0e6e1c990b4870f0e4c87b43358f4e0f02127c6e300fd092609c830e82fb05f40bd81af894201fa066c24900fd0206b16807e805716ec1b881ab031d008e00d81c72861006e015802300360fcc0fa80cd01022b1455295052bde) (q (ReplayFast.packedGroup 6 0x70c518803f097e38d47158e29068a100a25fc1c3146212fc2818ea71d563ab473a861f0d421c9c1b8450383ea15442a985550a920d142818e170806586a281c34503ea514c45688c11142251c281840303b639da281cebd05b23a0225fc1c3008e14743aa4403879608545e7403f9c5a3b247668ea31c223b3c01f87270c3614a43508371115a39e443d97ab0875016e1c985990d7e064a002c005001e0afc2d0859f0aaa16648d8805b0d7e37d42018def0ee2084c1e58143055f07d457d405b801e15242a8846d08e2016c1c982bf000a37dc31f81c312461b5c25f92311dad016e2d0800f05660e4c1b780c7057e15548d880050b3e166402d8df31bea37bc3b883450426050c57c405b818e07540fa85a1001e0acc1c9836f057e15548d885490aa211b4238863f079e070c28e855312461b5c02d80af088e00b42148059055e184410983cb0a062bec0a18e368c2307d473b8ea104020d1434e450384260f2c16d8be7164a1e143658762855f375c6f38dd91ba60d1412981ff05b2263a02dc00f0a921544238846d038618fc49186d703aa030c281865b055e1f0c6f680e51c3d003e00783db0d7e0e4c76989231e06075c0fa8ee907da38ec01f804d038615442aa85490c2211c42368deb0dae016c15291b11d86084c0a183cb15f5016e0638ed303ea168428e836f1d620d14077805b1c3a111c74382010d3b2f3c1438bd680b706fc055852900b64bea308c00f1dd20f6c35f80c707263b4c4918f030c4a38ec01f8439038628c470e82570a5222b48fa91e9116a101477984671dfa1c9c34e843b09823b0c0b18610898308544be400f87b61afc063804d0726070c2d085510b3215240078ec903ea248c0eb88151dce188c3fa8763233e25648fa85291c2a28c4260846c8ec70a1c381c28517d5130628e85510a9228c422384711bbe39f436b8702801f0f6c1c98439001e38b416f899d11da47d41c98ecb0d7e031c1c981c30a2e15442a481f51246075c76786f70a521b5c7088a3108e1003e31483db0d7e031c0268393038616842cc81f51246075c2608815001e14943fa86a10ec628c470185291166216436787271c66119c71a47638a3a15442a4847108da373436b80e51c06111c71287038402305c5f546bf879e5ca2260c3db009a0e4c21c81c30a2e14740fa8923045e075c3818a310dee1afc23384c10eab01b439fc0c30059130606385510aa6130438dc66517d9130638f87351e0a130470f46bf8b42167c28d85510a9211ac26a86bf0e623bda381c1f50a2e15442a4847108da1b5c37bc6f705020a146b846f797c60a1c60444038726100a1edc39307b51ba637384971dd21fd476446e79bee1fd46ff46d78e661a0c5f6469f8726064a34ecee91e06189478187271c3a130635085990a5222cc42c86cf0ece09a410191d8897f1c6c767869f1da21c8c37443cf879e13fc28081c30b3e146c2a885530aaa16642a481f5014a131c2ed83930ade182408b82bd058e0ac426084710fae10ec25f44c18aa6155432d8685097f0c2c42182db1d890f3e2cf8599097e248c26043298f620f3c4a8832885fb0bf43d643eb833e0fac28446119c9a38842928e548ba31f3c04a418b80a201340c545038aaa154428e850285c3119cb3187bd05c116de269802a87071c2c1c1458d81721ac4066409780d2025a2b2d2472a3d158e30a87a88a674e2c37344fd98761742268c75b102d111e0e28776883f07243aa83de868f0e4c1a3437d83061a721b8c2030ec50bd606482f485ef5b942c6417581724df20a7c59d06dd047e08f85bb035646fc998817503ea15940a7417582ea047c20081f5029e4cc417b827b19750bde01580fd2dba22a41e2945a82eb047c20084d1105607d40158029009616ec0d591bf266209846ca8ab51b06134c3cb83a3021e045c1be85b10e05047e0158117023e1004268882b03ea053c2dd81ab237e4cc4130837111d605d45c78dab05ee37020bac02b105600a405e80fd04c20df406881750b6e2e0a1bec82b005600a402585bb035646fc061853282eb02f407e80d102ea16dc4ee417581a202f407e84d307460df42db8b72823f1004268882b005600a407e85bb035646fc08f856302ea1da4963867f130a107cb848c2e883f03f462b84d282eb047c20084d103ea4cc4014802b035616ec08b88eb083e05d41d181a12d96134a20fc02b021e00a402580bd0b7606ac8df826109fa28b42d88a7f158105d60ba802b022e20ac014804b01fa16ec0d591bf04c20dc429980d1088e366420f87df26a6332a299c19d0b2204e419d8c2e82eb030c014411f8052030c0158029009616ec0d591bf266209843088175023e5efcb14933909fa06e41d18daf0fbe2db208fc02b005216ec0d591bf04c22dc45c089d70aea1bdc269811f0fbe13f41d1879516f24d5c59841758c2200ac014804b017a16ec0d591bf2662098409e840115ae14242c8810f01a214cc0ba461183ea053c01580fd0b7606ac998837102a223ac308886d0646022c0a4888324be0f1c9a64611805600a40d582610352012c0dc89cb09a614242c88797074603449a589a7021e244c299936316e916de0458323102513460d594e509a216ec998953111d62d9479f44d189a207d40a785b7035616ec2ef854f033e0e8c2af9531005603f4998826106e2) (ReplayFast.packedGroup 6 0xe4c128435588720d52314c3932289184609093d08b970e4c10082170b6f436c477914a812f0e4c04b43838aa60e0a2bcc39320f509561c9825487c315e41f045979eea3dbc24b8f0e8adf10e48e845298cba5972007c043015e003a290d18122fa1c8c8bd44a7894e25ba288c54d27e512fe058803910c65a7a005c00b04990f961f283de895b18c425644bd9f16456c220915e888b452c3929150886f0e4c83c44058d420dc21c1c5510a361c5206bc0d70705100e51d83de87c33dcc1068f42879f077463d430f83ea2eb202dc5c500b504ee09d830e86571b0c2ed879c863b1abc3f8430b80f201dcc1e934685b3045c4bf42c38386071c066428fad42169212dc5c525a1064e2dd819284ab171c40a42358306489425e853882bf1ffc3f840f5ad060daa01bc797006d028e30f861d0c3645a202dc0a5098d00c62db8028801f01a4016400b8d721d02002c00b0726028c002400b80161fcc00280550a2e4f440e185530aaa15240fa8393006212e42578a2106be031c007846101ea0b1c15887d702be016c18584be82bf1474036802d2e4641c42cc815f2d7e210c77b400f800a00c451080c70a2e4f440e1851b0ade12bc25c83930aa215242398a3d0cb618242a9855505620c2c0074031800a145c9e880a5000a0e4c0fa800b0fe6145c9e886410b3e154c2cc854904b6131437184ff01ea0b1c3eb884304aa08d401840f5800a0e4c07a42698aa2154c38d42558a36145c3c996ac846b1fd4782421d8b320642005c393001500fe30d864d00cd002e00580050a2e0b1c01f40f58a2e00fa005c0050016028e28b93d1057a182201fc60927a100ee681831d16c1002e28b800527a2002c1af85a1088a07d4b4887030ca5002e28b800527a2168422281f50b3e154c2cc85490016096c26286e30fae116c27f88431bda039c700400b8a2e001405293d0800b0f3c1c98005057a0b1c158800b007e03d436085990076028c10a821303fe09a43b3865b2aca0b0c6f540a38076002c01f81f5000a0ac416382bd07260f3c2d085170aa6028c5ef86cb0dd22f9c117932f018e0dbcad48bcf1da60d1475840a3807610e41e78393000a0af416382b1001600fc07a83cb07923b247248ec70c4a08d437486e7080e028c0cc8e1080770f3c1c98005057a0b1c158800b007e03d40fa821d045e031c01d823517d500ee0fa821d042a084c11a825500763aac6eb84671d5109562018ddb08ce3b2a11ac3cb02f6392210ec21d07963b246fb849701e508763608d6317d60854109821d1bf23b946ef84670469087624b8dfb1bfa119c6e440f583ea3ad475c8ec31d421fd401d80c7045e37d424b8d6301e70a045ff403b83ea168410d834506de34d45ed837904ea218446c400b800a0ac416382bd072610e40e185a10a3614442cc87f3102a0f8411c89230c8a031c0df828f1d6a3ae47618ea11bea0fb4314874d068a029c01d837911ba236446091e912f6250c8fa800b052610143b786a90d4e087407980f50a421e642cb825504a64b62147c5a1000a0ac41c982c70b3220540e1851b07c20af414785530aaa0c2c0fa82d90d0a12fa16cc1f50aa615243eb84be851f16840028393058e166440a81c30a360f842a885490cb614a201fc1f5000a0ac416382bd0726145c2a98555007e0c2c14780c704723b3c7818ebf07960b6499795a9042a084c77c95611bcd0b6614780c70472001415e8ebf07263b3c1e582c71e06154c2aa82b1007e0c2c0fa85172e8a3c0416c95a9042a172c77c42d9851e031c11c8005057a3afc1c98ecf07960ac401f85530aaa0c2c0fa82c70a921f5c34288ef2aca38646f3826504262eb2147c5530aaa001415e82b1007e0c2c16a82c70726070c16c8eb51d863afc750874d068a19bc1478a3d11863b0445782e285b3001415883930aa6155415e803f06160b1c02885510a920b647678923086e11c4195843a886f086c2a985550616167c28e865b23c202ec21b861088073b4c28b85530a921f5c31f8ecc85b3154c16a81f500a2145c2a483cb05b23ac4756892308061f5c755863f842a56a2201c21b0aa61554185859f0a3a196c8f080bb086e18fa16cc3cb068a002c906403f83ae07d400282b1058e0af41c981c30b42145c34e80c706de00fc4918ecf1e063afc75683cb068a100c5798d3519d23be434282d917da55bc3b3469d83ea001415882bd072608e47678ebf1d5a0f2c34e8a391d051a762a885492b26558c238466f8aa21524238806d29ee391a01fc1c3000a0af416382b1007e15442a495930a5118fe6eb80e51c1918466ed80e51c2114a62388117087500fe1c981f50aa6152401f87d700b612fe08b82da80b7154c2a487d70b42086c1b785171d6a3b0c75e8ea11cee0d141018bd317b61da45ec403f843619bc0fa8a3d001e119c01f8df51d723b0c7508e771d82029c1f686290e9a1a9463688b3135900fe1c98ecb1cfe0f2c12981ff1759003e1c9805b001e37dc73c8ddb007e3b4202dcdf51cee3764760803f814e08043fc400f83ea00fc0078df2807f16841c9821b06de0d141e58bcf19d20b641098dd2801f039c6eb4005801e0afc159839308721684002805b018e0dbc1ed803f08ce3b2c06382b3097e140e1a28ea8897f0e4c0fa85a105660dbc15f84bf07963aea25fcbcf04ee325201fc92303ea))) (q (ReplayFast.packedGroup 6 0x21a60fa8bab177a0dcc5d6400b8be2002a431c1f5178209ec5d4486183ea55c20aac1550d3d217e2ce819090b705ec3ce95a487270e4c47c400b8726002a42bc3932545096e1c9825a85870e4c161428f87260a3a195c3930655064e1c9819281eb0e4c07a41f9872607e2407c393101d20461c988108b1b0e4c2c6418b8726062a0a7c393029d1c861c9872090ab0e4c5dc46e587261b92065c393019502061c980808cf70e4c33d418587260612429c39318c106be1c981ae90970e4c5ca46df87261b7a1d2c3930749048e1c9812283bf0e4c0ef41c1872607021a5c393069520e61c9889881e30e4c0784065872601921f8c39307e120de1c9887e85bf0e4c16f42f787260bda3fdc3930ff50b761c982dc8e530e4c394428b87260a2a19cc39306711e0e1c9878285470e4c151483587264e4225ac39309691a1e1c9868690670e4cbfa4669872619a2418c3932d0520be1c991748c270e4c309482d872641aa415c3932dc9208e1c995a0902f0e4c9fa4815872657da116c3930459091e1c9824690270e4c8e943e787260f9a3fcc3931f891f061c990ac8f630e4c73c47ad87263f2a3d4c39321b11e661c990bc8eef0e4c8a34771872644ca3b7c3931efd1d9e1c990f28ec70e4c83b4755872644ea38dc39321a91c561c991388e070e4c76446ed872644fa374c3931f0d1b9e1c9914c8dc70e4c7e746d7872641fa364c39321b91b0e1c98e608d7f0e4c86146af872643020ecc39303b11aa61c9902c8d4f0e4c7a240cd87260332352c39320b91a361c990228cdf0e4c80f464f87263922314c3931dad0db61c9836c86d70e4c1b5460987263df22f6c393228517961c98f828b970e4c7e445c387263c422dec3931f7116de1c990ba8b6b0e4c7c0450f872640ea26ec3931e9d136e1c9901a89b30e4c79844458726446221dc39320d110d61c98ffe86df0e4c1b7436987260da2211c39321f50f261c990f487430e4c827435b8726432a1acc3931eb90d5e1c98fe4862f0e4c7b5427387264522128c393229d09361c9911e84770e4c88842118aa60c34b8741fb87260d5c7e841e59ec244120edc4870b49074e1c98247096e03320b3c1c905a1058621a855d00ee19920aec3930d19055e1c98608800319348f188a100024d020a2cbdd17be2f8c1d08be082170cb416d41078af6601a076c393040607dc85e40d98726435a055c39302ad02863c993512b7d026e1c981d2810b042cb12406187260b6c5d340418726021480080e31f9a02941c980852002038c7e6809b045e43e405582570c5203947c2804122a202848a5907d0d92455439a81f51d9e142c26584dd01da436c03081db114a21bc06c40ed8cbe10ecabe84230d21026e1c9804122a2021480080e31f9a18a406680b1094e42fc83e80e51f0a1b248aa873503ea3b3c04d850f0872119c22d817b0072452c89e9021041a20fcb2587ff0b69026e1c980852002038c0528fcc810b0e4c02091510c521b248aa873509c2523c286848f087203b485f80cd04a20214426835b096208ec04d40ed872618a4020915101da0d6c7c2822f062d03b61c9804122a21b2431491550e6a523c052824c813716f489e40858726197c0428bfb03b101061c99145072603b47c2810721b6295444f921704be039480080e71f9a1bb40fa809b00822eb411790f9043e0ea44344107872601040768f8501ce3f3402680e52002111cb82956a81db0e4c0a290db01da01a408390f90d4a093402080470df24ffc048843908b6452c222913d0c3e0dc20a2c3930082070c083824d01da003c0238ecf0876591c2c2815c81db0e4c08390f90082011c04d90010156051486d964701da10e422d914b227a187caa4894b23ea26b20a2c393200243e4352809b0c9e23c2083c393008208bc7e6816121b6041c0a2839300d208420b0c393008208bc7e680471d9e01b421d96470b0a038c800802302bb04ac2e14107872601041178fcd020e05160719000820f0e4c0208145246a22d412f911d008e026c37c8069020e44d41e482892b0e1112083c393020d05161c9864f223a026c0a28273226a041c800409b8726026c800866f072601040ae843b013a436c101914b08ce45120aec04103f608bc1c98359223a059c02081fb009a057476790f902c2452c10185c321b505861c98359223a05848108167008207ec026815d057e454c04d90011d9e18d40f287c1247652dc2f688ad227a10e426c43598726085410981ff22963e14ab090da8423179483e41fb8726026c80080e31f99026e1c9809b0b963e120f3d705088d026e31483930082011c838806901321614767846708a6452c10a8203223a436c01a956a80830e4c85f80410c52026c0fd8f8500d209441c98ecf0122452c0fe820f03ce436a0fdc393042207ec2db409b8726026c86d86ed0082094406682c30c523b3c0ca80a506b222dc7c280690d4d026e1c986ed0082094406682c30c523b3c039809b032a136c353c03915920d9c17a43598726094431490bf14aa49041ac469d816a19c41ea404187264004020866f81ca3e121acc393059e07448a58a812279079e075911c80830e4c8a283930c7e400485f804121b601840fb8103113e224c0e8913d08b60d6404e4041872618fc02190bf03ce591c8a5843908b618841069549227a253402097728c7f) (q (ReplayFast.packedGroup 6 0x10c056491b814a0bfa48cc51d0b25245e37082d0922b0cbcb10480d901a0042489c42b00211b6e2e382bf057a20c49b6457d8afa004235cd2970021106e31187f52dd61b3a208cb03189e2c1a1e1c5c5014a18fc17f80b507861a2c20d81571066016c0cc859f10b60f521e1c0a50c7e0bfc1e1815d0332055c20886db0836016c3ce95a50d79104631f82c703320bfc05a80df00ea004c0d787190d721c742c385fb08220af442d932f0831244617987bf0675242e1e581ff061d068e0d19008921315f4235429b85360b42480c33d045907d639f829b05e905160fa814480c307d4030410b83ea042a47cc1f518891bde0fa86f685b707d416d478183ea1e022f9c1f50be509760fa825c826b07d409a433583ea0cd247bc1f52dbd1fbe0fa87ee91e707d44ab46fb83ea1bea37ec1f50df9194e0fa865291e307d452f48ed83ea56a2475c1f5146d23a60fa8a3491cb07d45f248d783ea27b246ac1f5153d234e0fa89c091a307d468148cf83ea2962466c1f517bd232e0fa8d58918b07d46b048c383ea33da460c1f51ab922e60fa8a8a916707d46b548af83ea3592456c1f5195522a60fa8b56914b07d45f048a383ea33e2450c1f51acd22660fa8b58911707d467d488383ea35ba43fc1f51ae5210e0fa884290ab07d46b6484183ea35ea41fc1f51ae920f60fa8d7e907707d46b1482f83ea2f8a412c1f517d1207e0fa8bea8f3f07d45aa478583ea2d7a3c1c1f516c11db60fa8b5a8ed707d459b476583ea2f3a366c1f5107518560fa883e8bf307d442045d383ea32d22e5c1f5192916560fa8ca88ad307d4656456583ea32ba299c1f5190514c60fa8b2289e307d468044e983ea35e2160c02d00e613b214ec29d06dd0a7e14f82c101f7107c07d44e3905e45e2267c35f014a18fa162c5830589001628b800523f512d623a89b8882f0afcaaa43c188de00421dac337071b180c0e186150f26059a193c5c1200e1e3c563868f082d0c6e2b48565099e174a173d30b0021096e1df829506d508ae9f88010829b16d47c5833f1ecd044642a873b0725034e0fa8cb2812f07d41e04011802209ec1408bae8097039c2e5401183ea00446ab804b1a9e14cc0fa8a850096353c93d8b530022355c44c88830f0635543cb918f1262497c25596f4809707d40088d57009635543c281f50096355444c88830b5200446ab80971a562e8c4128d53120207d40088d57012e488c695409783ea012c6aa88991106465c498925f0ac216a44cd8cf503ea00446ab8a8509d22af46a9404b83ea22644419197126a48dc2d480111aae012c68a8b5313a233d491180d2809707d444c8883232e24d491b892f126215842d485130022355c2e38a8501fa205434f8b530096352c062825b012e34ac9118a5319ea00b48cc874f0a622e8465380590ed6044429d94d6812f07d444c88830b52025a025c1f51132220c2d4804b01a734ac04bc81d194d012e0fa80111aae171c07e8899102a2d4c4419197126a24bc4998907244633d48cc875f0a4a0612008c1f51132220c5438a830b5a1f7c02585c10b8a353c5478d4b232e24c4499893524be19fc8e3892f002235549b2879727024cfc3b485ff14ba47bcb1e87f70f660b5c1a186c70c8e24a49fe401183ea2264441804b0b82353c8cb893d10ee24cc8e3867f1262497c2e28d4b151e166c3ef85ad150e2a0c5428d0d16a6025c695899b19ea5c1419787a7194e14ec44583b5285a21fc6a9881f0f3e1e6c37c8705029a00443af86010b6213b4278854b13721cf43ea4011924a492c289852b0a4e1fdc08080ff09220c9c4908177254e004406980e8829b1b343b6831a812f07d444c888300961704547865709c633d2025c1f51132220c02581a716a615b427181f5012e353c44c88830096069c5a9856d265624d491b893124be1f7c5438a8319ea08ac07e933f12ea35543b2876d194e195c69583b5285a207c2a2879f0e0a05340a585f901125072115c1f52e0a025c6a788991106012c0d38b530ada4cac498925f0fbe16b4542869f0b2a1d7c3b48d550cae0cbc69582cd05a60134653822b0a760ed443f881f0b621be417382f9096a1fd4491838c8b2b07d405e9705012e353c28988991106012c0d38b530ada4cac49991c70cfe24c492f87df0b5a2a1c5418a850a56149c3fb810101fe18942ca86571a56029439f8d4b00b2329c3638491285a24843cf879b147d16560fa8899110616b402581a716a615b49958933012e353c33f852b126a24bc6aa936523de0e8c0a182e701a2061a04bc1f51132220c02581a716a615b49958935125e24cc8e3893124be1f7c2d687f30a6a04846aa883d0d3e4d943cb938107461be44508cf505ce025c451875f17361fdc3d98d530d821652451c1f52512097440748a183ea226402581a711062d4c2b684e38cd6329a025c1f5150a06440c7804b09a60e8c0fa889911064d946aa87df0a6a043c6a78a8f232e527c96a893119ea1e5492f832f09c6207c653870b10fd22660fa811f1aa609fc653488b83ea47047a98d2b0cae33d2441c1f52d6e354239fc0c90e7d22063b483c5a6ca0cc62b585ad06620f14a2b487f83ea353413d8cb8807707d401d487b8aa216e243ac7370e7209ca438c043008e18fa437c0ed041a1f0219dc1f5067507ae0fa81eb067521b63ad875305a1) (ReplayFast.packedGroup 6 0x2b408b809f008a06bcbd38590813f027c0c8859914ea217c0d780ad022e0af408e863f048e217405a828d07d6096c03a833b118e24443e6859281571cec30a409f8c0e0c4404f81250c7d027e04f814514ea02b408e810f035e0a34114811710be096c16d88330b62087414881d70a462f4428384370796097479a409f862203ec53a809f033603b4055887310ba039c2de8fbf1f823ecc1e58808815729d4056831101f603b410986df03ae20cc08b823305220bfc36080ab022a546c1a9886915ea2eac5de81472e2503ee4198a75015a08cc03991e1051a03ea0a2c0ad048e0ac40a240fb85fe02acb1d40ed94ea1364794890b04be094c79d953b1e5502ae0568125056208e4163811d022e048442f81af06be5bbc07693eb015603ec224868107260f2c30340ed815a049415882c7043a045c090809f14ea0a440d780ed0b12181c16d938f0b7211243d5819b0ab903b60568121023a0d7cb7785f1024a0ac41638233052203f40d7814f0eba112426a96f90e7603b43038151042606ca0a8c825103e239499f882e829f15342ab9672828b053c0c84125815a047410e8117021e048404f8a75046606bc12380b5051a01cc03a807110ba0d8433682cb0c6e0494414842905b6181a092c24714ea21741b082cb0c6e249435986c1035e11d42918681047a19942d8843d0df21cb442b814482134f8c46640ed80be215a04fc0ed05fe091c0ae809f046621e405682b10e422e741488a752c764f7c30a8266813f181c41680ad0242045c07682ff048e0d7c9e880fb173a027a07dc247058e02ac9f7825d17ed03b6056811d14ea06bc05a83ba81570bfc123873b0e721de204fc2e505b502760fe89bf2a79026e02e864d03fa5282015c09b02f6060c015809d013e18bc39b8923014a030c0a99227100a209c2c6981729f61a54b4b81252345027e39b851709721bdc16f88050f864c5204ec09b00561cdc0c1817b124602744a48a810dea1bdc06480c3013e0b7c4028230813f1cdc4a484b70c5e489c102880528d6059c284409d813600ac39b862f030605ec05286ef0cde489c4029289302e1ddc37b85250e2900ae04e809b030605ec055802b013e03b4052888f079103b625b894908ca114c44780c70381027e01580ab013a026c04f80ed01f6160c2fc40ed82a60f22015c09b02f600aa055c0ed023e02aa076c73b0136027c49480650a2212ec29e818d0a9610ac36a40ab813602ac0764107804225fc0b1931881571cec055815102f6248c083816302b20b2408482d282a3154428b84b908d5042631b88050306489420f823d00bd041e05580430e7605ec98c97a7085e01aca31846b2d2612ec0c683e90222605a055c0430e76041c0b284b92f4e23d40a8409d8136042402180ab0bae0594bd3809d0b0617e40a8d46300bd02ae084809b015603b60d3809c8157042403e8923015603b404d818302f602f40a8873b0bb2116c22986f503821ec438186c3022a1bdc24981868383010c49181c1040b185440281670bd61b942fc41518136060c0bd820502a210acb49846b09760634c0b8805244d05460528923040a042410d809b0306082c0a893192f4e10bc4849693031a09162c692268417248c10d809b0306030c377858d0c29081608480430136060c0bd8923040a1bd42358f1d0aae154421682350ba24894400886d02c60ed42ea82d2840b0424021809b02f612ec0c68a47089e205c40281c10f76047c02f41c18d221742088c7bb00bd042604d809f021203ec032847324420812084c09b013e248c05580ed02f6175c2bb84b9072612dc39d810912721bdc129880507e103ee0c1817b096e1cec2ec93c7022212e2055c09b015601b40d393188157026c04f80ab030605ec07d873b021209fc32940fb838a01941c986ef015e01cc06480a50a7a12e431c9225005a156421680fb102d04260c1817b096e1cec2ec8115021212e422b81119322201440b4109896e1cec2ec817b0d8202f437a89392f0208fc0ee88010a9224cc01c890708ee2da204fc011176604441c984b71375026e49186a90382026c05584d9086e00cc25b873b02a60e8404f85790c424d04448889b246a24ac496888d0a1e4a4436b872504b25524084919c813f070421b81530742032425b80ab0136248c354922b0ec60744448820b0872118c228964b013e53ecac486d7055a143a04fc64f0f961f0c3de88371876027c2ae80f70e7d082e39d928f126e1a5a0e0c64f0086070439b82e1086d049639b8043024a41c20e0c1c1013a10dc0a884b7146507060e0876312461aa42bc862110ea10e405280c32c96074444d892d2a921b5c356872d041620dc4028bc884171cb43278189086e129c1d988012c761854b0191b683832ecc22d843682ab1cc432540ab924602ac0e095890f96055410982090d4d055618b820b073503b6076886f0f510496b0e858500860544317812510860914b37880102aa1962092d61d0b0a049419b812b001d24e6bbd8842926f12dc4a488272c7524a608883c090eb1aa41068578822321d4088471b8dd21bb422086e68db3137438d84410f5111be2ce818e872711bc1c980108b1b03342c688010b4906168cb8933120e4f8c07e818489eb171c5d186d90bf106164d783fb0ebe06120aac5c709ea055411949258c7e5914123491d823a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4023836f0b4602ec01696270129031e1de82a2810b55ac04282f5018e0d5c1a28fe0818f021417a80c701ca20d2063c2f52afe031cb798578818f0bd410a820d018e41341a2843a818f55fcab782f504ae031c1a2864f01d610da063d029018e415c49180eb0e4a0a8e3a1865284af095c0718fb484af0bd41a280e30b7907b615181ad86d20bd2042c08520960bd415181ad1fc607b4ab2844e83db095c352865f0cb64194831923b0e4a47d445a809709820bbc82d41ad8d4a01cca9b91e120ca196c0f6825920c60bbc82d83cb042a0c3a042c085035a5dc2042c1c508a201b404f8043016200b4042809488a33f8c227c0e51e591026118840888830b943294413855a104a17ac44f05ea1102227c281088311043b2444d94961134489804500860f6c2ae444d9496244c838809509d6167c3e7444b850a194a220c2770b9510e62cd869e886b0d7c3ed40658b820192217c11f0ca510b60f186b8885708cc647442989060fc2207c2210ab907be2f181ee82330464207412f825604bc39f4423a7a2319436944218ca60b9420c43e9888200aa17ac27b1755024e08c92b90566024c1f4815905e9024e2e0857b296a5414049841f814a030220cc35912260e5a20ac11702ad104e1108396881f170434f440d922613ba1eec21f122600420cdc8fb2e5d04d60cd81350e7e0e341ee8823012d102e09a873e88130044b0f8386880b19e401643f1922613aa1f5c5b327450f0e1af83c286371c2c18d4329842a0ca201fc727007d0b060e282c087d317040c741ef876e07ba0edc5c503b5057e3a9815e87cb16ac99142fd8eb20bf21f1c7a30ac506f602781bc818b0314b9143e18ea612b21eec7a71229059e0e18166813310e404c43c9887214321dac4390b110eb621c8412874310e420c439b88721052008c47300210e5e2358010870f11b40084371881a00421adc4f300210d6627d801086a71164008434b88b6004219cc40900210cde22980108617113c00842ed889a0042175c44b00210b96345801085c31a0c00842df8816004216cc40f00210b3e3448010855b1a14008429188aa0042144c46900210a0e230801084cf119c008426188ae004212ec465002108f622f80108127024c00842338aee0042118c42f002108862168010843f160c008417185b205c210ec3230ae617248cb889d09e906fe0df8fa084171ebc3f9933f26ca03f41d18c58840f0c2c0f842058a0a00420f7c70b18b5078e27f801083bf0bb417541c1895e5bba0dfd171088245920dec4b10da506ce27c8010831b128412a418783de3a220bcc1b91106222c457880b0ad105967b480e71f8d05462c28010829f070c31a868108ea148c1f2414787c208541ee82091e9105168498723212903c625e83c081672664008409d8bb6185204dc7870d3d019e002938f2caa0a0a02ec2f92ad5010626c82170af100ce05984a6805711c4008400da3fa401c9e840098a020042003c28711f10006004802b0e6a001c006817b02ae00ac39a873b000e002400685d900821c7c01984dd0bca1a9c374864d0d36097c000822112d20e5a019c04100661ea4373879914aa49041f140338bb2010401986c90f8203c423f870f0fe61ebc47840338306033405880410c9a00cc02e82cf0e1e226c3d78859125a017c10387f30cd210e4220896b2efa1bb202ec25f0d5d00ce02e814f013a1aba006c6a90a1e136419c85790066026a003c02b000e09842ec8505002247f40334007801200ac003800d09621404008806789b215e42208762801b00ac00380090e76010439a871f2e52051c21c81510a1e0ce42bc814f0dad001e0158009000e12c42808011001a019c117835880cf08bc1c384410ecd0036004802b0962140400886d90e6a1c6c12f80f1091e1cec020871f0436019c0a2814f0c4a1d52003c00900561cec02087350e3e5ca40a3843902a2059436487a906b61a6c07881790c3606fc12c817b1296254c49684db23ea219445d957b2b2a0a2400680070fca0ea449395390f3649120b2c0e5030e1a840b24187870e108c12f814e82cb00fc373843514aa078444f9217043e0ea40cc877082a313742f283590c3610120a3c01123fa141c36c871b09961a6c078896506b2097c53c88e32f2d0026015873b00821cd438f863f028e0544004414f8d36186c02e814f1289054602e80e70b7a1eb437185d90c361a6c12f8a55029f605444f87af127e108402f400986961c7c2f286e904be186c32684d9001201540a781df087255240cc894b125a182491a88bb03c60eb4144414f89b21a6c326861b04be1c7c24786d1033225644ae88590c1248d44a788bb1032053a004c6e90d36193430d825f037a1dbc00483ed12b2257442c8927246a253c45d87e3029f078c4249087051100263b785c300121ba20a3c4dd01ce1fe206cc05527a21aac032c1210d3d00fe30d837080570e4c032804b009e02bc01581c3007e47f49e894430aee0094539403f8096248c020871f091e08bc06c85ed007e0f220a2c4dd0bca00fc1ac402b8096047c38f802b0e860294025802b019a0194a9d84e50b6a1bbc06c85ed0b6e229c326870f0f5e017a025c04b0b69049615f88aa822b136479588351e6e3cf479c86a10e4e106a076c30f0e16229204fc0ad013e011408b907101d903ee291805e81db) (ReplayFast.packedGroup 6 0x5d40128fdb2fee3f5a012c35f016a109c01281731006039c7d341e1834a067c0bd817f01f20bd40b2c1e106d103e619e80f90c5205940f0828a81f30cf407c81f121fe0d140f0911283e33b840b2c0b507a903e619e81f1016a03e40b283d481f302d407c85a7054e01cc10883d483e30cfc1a090eb03c30ac412341758392071c41582f5051605d40e5c341067e43aa0bac1c9038e20ac17a839d05150596759833f1dc1042e0d2810b01b603740cf817f02f6026c0be819e8217067c0bf817b034a059415382b50562091c146817500e615242a98ec5061a1f540854165834a067c0e581e102424ce40bf817b258605f40f8836b06d21fb4146880300e601d45b381650c7e5bbc22485e9117a1ce43978775005505960b281d7057a0b1c11c83d30afe17dc45e82e1087a1f4c431810b29d107c617a81f1051641c45b3833f02c907c617a80b510060f545b38165067e18a20f0c0250349072e0d280252586142c0e581d182e645da0e5d2c30a16458413986530396441c1a086fd05ea0ae440941cb834a4b0c285819f02f6200c2f4419d84420bac56e4175816a05d41ea418b923200b20b8c57d0aea0e820b6c1510af60e820aac5d909060f24242859f0d7a1fec2ec81970bf205543dd840f07f9056639a84e10791055610f8145801217e2098c55902b20042095c5b10851045604a8010821b22b41b98cd281df088400840eb8e5e18ec257800d2a3502ee29087410ca502a62a78559072d02661a082f4812308c43e78010810f189c3fa957303d102163f5805e807f1d24329400f801e010404f80bd014a021413d803e810b2ec453f8bb51732292c80c8af4801f003c020809f0132029404280cd000e021c04882f5008210dc817909306e6189cb76889b10b21b3c34c822c812309ec19e8bb1176e465421b902f2126426449a83c7079624bc842906d06c24184b7696071122225c5da886b11be15841bc87f5212e25d43e289472d0a2eea043c00f010a0b0c020809f0192030c0528099017a23944669195205e424c49e862710ee024419e80a9010e03a2054c041086e4844a96409180820264472800f013e02944669195127a21dc0038085019a0b0c06480c3017a021c7f380e92a76031c84a88ef03c240fa043c0d10b210216020809f014a003c04c80bd0d82054c0428653050e09fc47288cd232a16ac81790531266241c343849d08f611f4a9981d0810b010404f80c9001e178404284b90d56021a042d02f2132423439b872d03a218b484880a92129003e04f892321260244020809f001e02f421b906d0796029401fc8cd14fe20bc5cc82af14964062007c03f2122027c061818b03861644020809f014a10dc04881c3013241b41e588cd11ca465449e8877126619fc84c80850d42030c491818b017a034400780e901761f240a8823302aa2094157882f028a42542ff814304b24cfc90040bba0da05c4157814320261e1c0908408813316ec2be85dc801f0a2400780eb17dd00fe01f809f010b08bc829403f813e248c33380c7007e40fca9b865f010902461528090807f1a8401f4091886e027c11782bd08de0dbc17a9053068a4182020c0bb01220104100903e8083024408680bb040201040f89042808302ec0208091021a026415e900f01de40d428786c105fe0afc1528a81208e40dc81e86230fea14941a2874d0ee6484cac84099812202ec10082132071024622580911e6a0244077804102561cdc17f887101322fbc08a8094813301040778737019a18d443882c30e6204c417287c90f7a1a045f687cf013104c609892b500bd04c6020934505121604525412ba132024607780410e721cf417f8f3f274a024208ac06b033903be05d804101de04541178a75025608e479c8f35109a3cec39186530e7a3cfa095c0ef01760454117820101ce3eca08ac223021b080405d983281df010408a8257021a03bc3e581cb03ee40ba077c0ef03ee40aa08ac257017640ca086c257017640cc12b80ef017640e402087cb039640fa077c0bb03fe082481340eb821a04ac0b640bb80825584020865b23c201043fe844b0e7a3faa042d5650ff90106098804106fe0214c1a80bb10e201b40e280cd0c7e02c4016851d2a9e03aa05dc2e900820dfc04298350262290c0208085306a08340f64085840607dc818404182620e540778041047207b41778a9901760212020c0ef072a04c402083a70cbe60c4a9b81ed045e559453a404181de0e540988041013e08bc52181ec808303bc1ca81310082045417f8a752ad6478430292532ee1045611782bf022a085c84d909f20c609b482a40ef82620e5407782bf06ae0d3c15e830704a6080c81b90430e4e09b412b903484db0d14350841a84a7426c8209063013e08bc82a8253068a09b44a040ef857e0d5c1a78923057a0c1c11c80ef04063ef482a9063014e094c1a2874a81df40dc81a874d01de0d14149886b11b20a041ba4395854a04c21abd0470406427a1a7c50f040615e2174c153013d03ae31f80eb018d095e117809e841b04c417482a52ac60dfa098d74f026207c6491809e82635d3c0f88215072a011c101903900da391c04a809902a204c40f88215040640e4ab2839483e35d3c837821303fe3cdc820806d03e2011c32f80c700da393c04a809904ba04c61a781312ac502ee0e2892314ea)) (q (ReplayFast.packedGroup 6 0x21e7ba8317078e3cbc7b680871e1e038c0cc8f18810f09ec39386531ef61cd47bb861b062e08bc0528f5b010e25344b39549017e4672043c93f242e467c1b9959480f33dcc18b8f43028e01e47ba80cd0c7e1c9c05286531ef61cd47bb869b013a021c1e38f2f1eda05ec79082c9127647e4a5488911e9a22f449584cb14f1021e3298f7b0e6a3ddc34d8647014a0c5c6ec88cd11ca16ac05b82af263a221c01e8545010e53e442740b7834e31444288169116e062434e409d9ee63dd43938653108a3cba03cc0070ca6017639d8f7a80673cbc02e8f7100f200cc6ec803902f625fc1f082d280f33dc4399865300ba248c7ba8f7b0c6a070c03c8655050a0a1c91888cd0d96063440f40998bb23cba03cc0a500bb3c3c02e82ff1ee219543998bfb00ef038c78c405d80ee017478c407781c63c3a02ec72b13c63dc2029c73d1ef501467fd80e51ef50136ab58051009a079a028c199013d012e029805d00a2152c0298923018e54dc117804b2ade197c17c80990b461ad4c0f404b80a6248c063822f018654dc32f804d00a215240e2804b3062001c3298749023e16440bd8183059a1adc23a851900bd01460eb80511246031c029822f2ade031c04e807900ee0f040f2865f0726071405b855d0936026417c83e70a060bd205bc3030602012a04ec1c50e7e5c1498b4053838a015400286410d56014c49180a5018e4f4432f81211b161dfc35b83de80a7190402a87b900a254dc06c8171058a05b430b83b500a5014602882ff0c761ee402e80550d561a7c09083a101de478202ec0510f72027c05b8831013a017404cc3c103ca0e4c078836d013102de158809d8332012e1b4804b05e9014e06383c1043e15f49e8835f0bb6194c42183d080a301443dc806d2a9e558411c80c680a354dc4ca88ef018d00c63ab8b14804b009c17a8053038e00942ad85590aaa153c08e80c4804f014c0128137051a0cf404e8053038e134c013863f056202d2013c027004a15642aa81a102fe46cc04e8053038e134c018855b0a9e071c31f80510b26308419991cb0e6a057c2fc834d057a1f5a04ec053038e134c0138025026e156499c86b32ee2027405b81b10e5a1cec27740b7808a603c1ac8c20813b009402986b32ee206840bf81c70062134c04e40b583f602dc19f80e6813b1accbb8813901ee156c2ac85550a9e2e4c150809d0c2a02d204ec8010169014e029811d004e0094a8a81af0a11026e0138025026e05d426995150f0d014e0bd84d3039207b2013c025026e014c0bd84d3004e0682029c09b00a6009409b93390052091c028809d0a16032c0ca809e8197032c123409d8136091c17f8051004a04dc99c809f032a0ac404e873b019702543dc409d813a07ea04dc025026e0bc40e384d300a602e4012813901ee156c2ac85550a9e06840bf85a50542026c05a40c5844e164a05ac1c703f606c405b80e7008a0cfc08485928137009409b9339016a03140128053038e00c426985590a9e026c45e873b0e7a00ac308863e813706840bf81c709a6009409b85e70136089c0a682f4818b009402981c709a600c409b93390a16179c92480b5808a0252029c025026e04e407b855500a6072406581950f0e076c15080c480a7014c11b802500a605d4065819509a602d406280b701ce0cfc084c22705e9039e5278fd4816f3fdc0718fc6816b05d428480450361027607381ac80a700942ad85590aaa153c05a81a102f605f408480530b26121c0ed809d086a184c00481210741027605a81a103560274012854f0ab602d40d0817b035604242aa855902fa014c2c981db018a1aec31f80b70c820f241a982c7057a13f42fc4109816a06840d5817b0b8a00942aa810903b64fec9b488010155042605a81a102fa06ac0bd80250a12014431f835f013902de2e280250ab615642aa854f09861f6c02981db06d6164c1ea81c303b102d601281950196071c0f64025834a009499c97e080eb104457a404b878203c41c98341067e3d848744025834a067c0e58025024205fc0bd92c302fa01d405a824705fe059415882bd058e1cec39b824f0096042491e805f0f0e02dc47f866282130bd41278305087a218c434835f07624f4407840b580ea04740d2810f033e05f42d881cb004a05fc0bd92c3016a0a3403981090e5a1cdc2f0835f0d6658241c1828e821318fc15882bd058e56949b682f507aa15242a9805f0fae1cf402581090de63772084c33f1d5101d608e81a5021e067c0be85b103960094090817b258603f40e886bb15920a3404287ed24ce01cc03a83c303c218fc15e82c703ae053c9e884fd07e6148c21e821f0cca00040ac80f1078e05e408488e483c31cb439b85710e2d074617f81650e761cdc17a804b086a5bbc1e080f1068207920e5c0070ca506fe172835907b9042e0df83c081f303e41ea828a81f30bd41ea80e783960e72012c11d033e05ec0bf810b004a07840f880e7263e0742073c1f1004a06940cf817b02fe048408580f905ea5fdc07341f1804a06940cf817b02fe048408580f905ea07c40fb885b0c7d07de00484a30c260e820f8c7db2b4a133a0f0c025034a067c0bd817f0242042c07c82f50df2039e31f80bb056218d41b587db087e1e72012c1a502ea042c0f080b506be194c0128287084e1bf2012c10b06be06940cf817b03c2) (q (ReplayFast.packedGroup 6 0x4072039c3d50199016638f8614800301c405b809d06a60bac1a58261004e02fc0048359019617ec2fe86030c3218f416c800100b208b416882cb0e3e1c7403990c904a2573c8bd8fa308fe45f2039c117004a2444066863f044e05ec727859280b301cc0e78891112e48d446f805904a2573c480837880b31cd4066863f045a039c05c80b106ce1bc41dd858f0246111c01c80591d02040c77d40739cd2033431f822d01ce02c41b385390775000603880270c7e009c04e826106960bac1a980b700e202fc065863d05b2036430c86030bfa17ec1ac80090e3e030c24680df00e60334116833d06ee03bc073836505a20ecc38e80bb0002017c3d7867d01d62532077c33d01861c7c012933907760b4416985f303064df43d785530cfa1f444a6800101d7224c46d81cf10220de206cc6030bf618fc06185090b22163c0bd80d905a1039e06683610459036692a807b0815032e0388027019502fe01380bf074a142a05fc071004e02fc065c1bd0c7d02fe4f3809d06a601c405d809d06b601c41758027017e18f406586150b8e19a2065c9e7095102fea3c81bd017d02be66d83ab1a3901c605784af2c9a12e404e807106b218e4013869f0b8e2492057c09d00e20d64257863904c2170428b92c5244d01c6257809d0696142c39d80d90382145c04e834b095e142c39d80d903821cbc1a982eb04c2009c07380710dbe027c0cc80ca80e3009c04e826106960bac1a98639095e142c397873b01b2070407385f10e3e054c05785c124f6037c6b4802100e601c492c82bb0eae11243d5833b05b6434c89590b9048643c2073c1b11fd6039c0bd8021046a21b422481610cc221f2073c1b1018606c47f5817b102e3fac0d8817b046a21b4073855d0b2625fc29a815b06760adc0ba40e782f617c4127855b0a6a1fc40fa860b105625fc17987c681b3004c00a804f01be06c2060c0cd0972091a05bc09d06a60d2c01380b712a902fe34f85c70c2902de013809d04c20d2c1758353028e060401ac035268d029e28b947907b5027604e8027016e02fc45e80990b82030406c804f014e180c2f0863d019a04848f682d10536153c1b085b103490366013863f251618e42b74099804e02641d685e10c7d030605b80270182029c2fe85e10459030605f80b7004e18fc12386390be21cec06080492ee206c2065c5c1004a4a2a062c7810e7d02fe01383a4816f027401383a510cd027604e83550c7a064c053c04f083d0276aff80290133013c052839a81271e9c02f408787a2194a03fc72d03450156329861502e61482018c55d0b4a19c4018404d86b2194a013c04d004e4f44320807f004e4f44026811b0c820154060823303861aac370869f025e05ba03fc1c301260462026c0270c920014013840127a1001601393d10c8201540608233191e1dfc355800d000a070c380806512461cfc06181370462164c026806700be02ec3a296f680cf1adc32e83de809b009c9e8864100aa030411980050386323c38080650e7e08c40618593026e248c09086ab031e1dfc15986e1001a2a04a93804d034a01ec08883032e5a02ea026c22f0332111c03f8305087a0bd416d886305ba21a402683b121d9014e1df8112804f1bac02a864100ce0b1402982f5000a057429a83a102ae0af41638027032e0cd43eb82ed0ab9019e052806700aa190404f861702ae0e840128199036205143dc406782ae1054525834b00aa0254034842900d6001411e87cf003a0a0c19c957700a60bd432081c3057a0b1c15886ab01321f6c262936d090a03ec033806105b6021cb2c910e81330d7c2fa85db0ca6210c2c383d081230afc33b40878e32031a029c05300aa190405286ab2e85014e043805300aa190400280a50d560e2c41995a50b4a128c0cc87b8810f292c1a58055012a01a42148005047a0a0c048808700a600141a48173018d021e1af87430cba1a4c48d4053810e014c052843480a7021c32081c307e6014c11087eb0b3a0154002809905ce15f421686cd0a6e0ab4048855d0262045204cc08700a6015404c80870c82070c1f9859d00aa001422e80a5071606443ed82b10472065c1b440998fd6185432981c30716043c095817307a1021e02987eb0b3a12c400481e3069618541c5819100f300940cc81b080a7015432086170741013610d836905ea0d141a0910c806701340198f771ee201e47ba872300a6194a03cc04d1ee21ce40e5405d8c461fd4919919e809b3dc47b98079009a017432982390e4a3d6c4918f771ef63c3c30380eb01c6029c2ec8f6f1e32187c27081590a16123c203404d80f23dcc026808705023dd43938653062e3dec39a8f7701320024ab686471eea186c39383170fe61fd47bc809d0f5e19d44a5894d23ea24fcbd280b705663d9205bc2c7062e0b8c7ad81d50f1608bc2118596813b017c7bd40999eea1c9c3298f7b0e6a3ddc34d8647050209dc30d8673013222f4265870d12ce24fc36780d31eea0c5c3fa8f79127e5e9490b86490b2e0acc1178f6505c63d6a04ccf750d363dec3298317091e1b444af88df06f61fcc02f8077814a0f0c03b8f0e810f02647bd404d9ee63dd4393865300f2013404e87351ef501367ba87270ca63dec39a8f77010e01347ad8259061d013639386531ef61cd47bb822f1e1e038c78c830f04c6097c7b6804d1e99) (ReplayFast.packedGroup 6 0x11403283db172e0cec525813902ba22fc05b81c080ff020403f81950aba139c972406d81323434525821f088201b404a80190092011c041809d072e030406680b50f4203e419781f30a2a218a07cc7d70ef6053a066c0991a1a01b44388094816b00240968d0d0132292c0368095009214d4220809d018208fc498925f0032087c081814f096a05cc3f2890302bd027604180991a1a01b404a8043008a0f6c418891d1496110410f83370aba065c0ca887101f21f643e882a9016a05f2041c0991a1a01b404a80190f4a1e8c0a7887080db002429a80991a1a292c10f812d0026007c010813700d206941d1806d009a13b422686f90f2a20844d49283047d01b60048137013201a40d283a30a6a34340a3812d047e24c492f806d0f2a4d2c0e5878280db0024686809900da01bc09b80130a6a292c220821f028e157406680590dde3bb477b8649148e1b4c7338789013a020c58340cd801204dc04c8d0d1496087c037855d004201a429a8123034a01b422087af0376070c0e780cd030e3bac70f8e891dfe2bf458083ff049503363e280f901e2190c06683830062032a0e7c06d00420af432883db01f203c411781d704d1070e09b80991a1a292c10f806f0aba01b40108441025a1f5c3ec878901f203c413481c3058e08bc1ed4123813201b4034806f026e34345258441043e04b43d389b9065e157420b87d90b3e048c0e1c425038102666868098808301040e141cb85022c1a0e3c28110c5026604c8281038709ec57a4099828e02640d088a9038614c204cc009025a1e7c15781470f06023429a8899135e0fec04c8f971f1e07163b780f90fea3e420e1c009025a151c385879f07321e0a0e0c2af15ea151c57f418b9226087c0d080d90092062a096c42f025a27c43b6412d9a1a04b40dfc42f2d5d06be08b816b18a201a440a85c7034e11bc056933924f604d4628412d885e13a4004927b085e220c46093390746045c40a812d0b8e05441a88840825b49ec217888326720e8c09681a7102a171c2df884082bb064402689130326021c098815d035d06f600485ad0b5620ea0d9c8712aed06bebe083de835b002413541639266241c498890d13024d0c37c841d05460e5c36083f907c9036610f8420817f171c25096a2814b058c19d40599496025411883968013029400480d9017e1bac02c80a500123f5c0d680a50012003c0d58838835b002455840e785860b2c1c780e70b6230820d5c199004902fe00485db014a02fa004c0a50011036606c865281330264329405380a60bd20d1c21d05e906860df8652833b0674329419f94920bd2042c08505e9064e1678652832310643294185830a0bd203fc07f0ca5002e0058652831f0cf44344189853a0bd20c0c25b05e905fe19e83d481eb03d417a417d86d60bd20bcc5f305e905ce1f182f482e3093c329416f94a60bd20b6c85305e905a637882f482cb194c19e86dc82c3298417a415f867a1bea0aec58b0ca5056e3fd82f482b31ca417a41578a5e194a0aac33d2ee1053e2248652829b195c17a41478702194a0a2d35b05e904ee25582f482631224329412f90560bd2095d6c905e9048eb368652823f208c17a411b867a1af208cd5170ca5045691182f482274cdc17a41098fda0bd2081c5f10ca503ee39e865281f31cec32940f18e6a194a077c72f0ca5038e396865281571c4432940978bc2194a03bc7390ca501d61b682f480b70d8c17a4055852a0bd2018c33d012d00a61df82f4802b007400a80db2c6a603a004c029106601c40ab805b00aa01d400480250332185403b8075001206bc018805b082a055c012819703321714055825d066e099c03880550c2a194c1ad855d05fe17bc2fa84b3057a148c3ab871326220c741df82da815706c403880550012185202dc03103a50156163867a8063055c0d7807506b600242e28071106600940cb81990062016c35e836100aa19ec0aa832a80ab185402a8267036100c62ed84a5015606c412e833700ee00c203cc1d500ad01d620a8a4b00e901de70080e31c3d01d60ae85c500e201d41e48483098e176c055807902ad01d60ab811709ee01c41af81570f3a20cc02d82ff0d7a03bc31f802507460efc52582bd058e212c02f80f100ee01d407c80fb062614c43b6831b115103ee58f8b4106362cf207cc31f063203de13b853280eb218c03a8315114a07bc18740f18116023403a886281df069c0128199149606c2075c8e50dfe20ba06fcbc305e903661af80be819708a417a40bf817e130a060c21f082502fe013863e816f431c87281fd22e101ae035812d012902c60ef833a813b083c0fe8e7f219e1efc3e7408785c2194a040c747010d01ce31c85170972029a038c0010356027413080010b76177c04081b3040a078c01380710d6201cc0c884b90a2e229c4c840738c7258240608517048901c604e8001040a194c0d9835302e60e9a01ad25305e90006038809d05d60984000851705be0dc49628c8f0a6a1dfc93d806500e60aa401a833b056e0b0c049c0c30b82145c09d80930f560bdc07c82f480e7000404e826106960bac05b8371067249ec0328c8f0efe14d409092c50b820b7c28b807106a6009c5f881a912fe030c28480b1052a01ca058c97f01864d1c16d807314a61cfc03d80dd0332142c17b871f00be191485c912b0d8a)))) (q (q (ReplayFast.packedGroup 6 0xfc0a984d1045e0b443c982970c6202ea01fc42f0f5e0214084800b0646008c010824d14fa016c016c3c72241008e01480de8043002c09e833a802f10bc042800b027a41cc01a833a802b1ebc005813d002a004c617816d0675004e21780850212002c09e801302f600640b785b10226005c02d833b14f9005e061858e802b047c0c0800b06461ebc217805f002605ec0b780190b6200540268913184204cc1f8848b005a005c0bd800b027a0084144833b007e248c5cb402180f60144ac6803f0a7a0f0200cc1830d1d005e276800b027a00b421984eb0b3e164c9c185290fdd0056005813d0f5e022c0c083231496002c09e833b0065004e005813d001e0134b3380150086164406e980e80170024005801302a249ec6289339034e10bc00788bd1356045c40a80ad08de171c09a401380da005c00480130b8e05c4036812d0f2e00643cf85ab0a6220740a281150ebe0b6ca7c4019802600640b8813b00fd0066bb1812c8027004c599801304f61e0a009c0090026002c2af812d00321e7ca6d893124be201c2984019825a16b4009800b0a9a537cbdd93651262497c00483310ebe0e8c01288b1008e015448b819e802701b400b400b801201b4096842f001601e40ee81af0556008c499867f002603f401283a3003205c42e3802111321e142958c7b0ebe0512010c009025a01b40b8807f13ae2e045b893e312ea064c043875f031900660118935125e10bc03682ab0cce013c010401380f206bc0098019008100863c1889927a61e1200cc00b00f206bc00c866700da09e40048171004624d4497842f00da0aac09681dd00fe4bac3b58531103a045200cc17100da0abc03f8b04802700240058079002606bc03e8023127a21dc49a892f085e01b4155812d03ba199c525809500d641c413e8193010e00840d283a3003205c42e384a10d3e095405e875f01d201cc3cb801680e751c43d9826516610066004801300d606941d181af012a01e4217806d055604b40ee800b0cce017c00c8ef722521f3c16d879500af5294089401986221edc00bc0730f09004e08e8013034e24740b54013823a005c00c80130106023439f81d51496015a046c091023a005c00c80130106002c39f81d500ae0a44046811d00da1a3c0ea86010b3202c416840918b8e1a3a046c00b032601e4036811d0106028428d87510aba04e419d81d51721020e0048079001601b4a20961f27a218cc19680a7003204741d6869f010e0bb42e3898b067604e40ef822505a2183419040798016199c036812d24f64b14647875f00f206f43c294df0ad64f3a03cc06d010604b2005c06d025a06bc00592c5191e1d7c03c808384f62ccc1e28b3080f301b409687830f0a289c9b282630a61002e0d780830a62002409681af01061e7c0368785113201e42e3868f004624c448681dd001620746e2814511521d7c3c689af0119020e00480790b8e1a3c0d78023126a23f4498925f085e01b4155812d03ba002c03f8b3117022dc42a383af16f2020c0a281850f1a0236369819081070024096806d16e227644ea89d713365ffca168b450df21c2438285410f365c142d884ed00e2013499389af07f6110c046875f01464d8203fc009025a171c0118935125e10bc03682ab03ba5eec0a281150ebe0b6c8f74079835e013c011893124be01b43c187850a624e04131934c809f01b4027404180da0104027c04f00e72cc413a8b04809f008c498925f025a072c023c30911022caa020c00900da10bc02f8023126a24bc49991c70cfe24c492f82ab025a07743c182af11321e1429887df26061da43cb92c7269a297440e876b006e1ecc16b805504323da2011c009085e01b415584c90259002e0d78009025a01b40b8802301061b040ee842f0556173449991c7008e002c3ca81cb001201b43608171025a077421782ab0b9a24cc8e38041008f1e0c44c87850fbe5c9a020c7df25aa0f1cb9040238016155c036842f02e2017c011804114960e5a020c00900da10bc0b8805f0016155c01185530092291c31c86ab035204840328c8f01021dfc08380668047002408580110c7214f403283ac80170024036842f02e2017c023800b021601cc011804f00fe183a011c10300da10bc0b8805f008e002c08581ad0022244c0ce400b808e01b4217817100be0274011800b023a043c02081b10356027a020c17b0186101402088d2801701b4217817100be011c04e800b004715446f68eeb07d23bfa005c00902e2020c036800b12462e5c1c680c30192142404e8047085e017c2c980231fd601e445e843109ae053c436803880f303240618191044208c411a814f0eb60fda011c06d24b20312005c00900da020c0b8838d013a04b40ee842f05561734498925f008e017c00581b107b602b4418809700f249640ca81990aba137c5b388bd0442053c01182390122062414c83a902bd008e1238b97053e008a04ec42f0001020e09080712b7d011e0048083008e1704090967d108e56fa023c08302e201b404e8047008a2e5c021804507b62474052855d14960cda052c06d0272029204ec08301de040c04b80950042026604a957707061f3a041c00901060264004806d085e05c402f8083018601640d68a4700e60c2c0d485930aba065c0ba409980ca5bbc02c408380da10bc0b8805f025a00640218049008e) (q (ReplayFast.packedGroup 6 0x24c492f8023117220ec00b83f10456036c06e86f9144e206c46287950315008e002800f00460fc408c8913045606ac0cc813102ce00b48bc827300620dd40b788dd0b62478c01781d503d2431a018c27302aa30fa016c00902ce244c09880dd01b60034217805f01c606840c580d907ea21c43df93d101cd008e0028023115a001413b88a48047002c217856d000a00340de85cf126a24bc498925f0a7612042e988eb11d21be4011805f004245e41398ef501024dbc3b092e90cce0d0c470874f0771008e005856d000a00340de85cf1266241c2e98479126a48dc8e3821f0882031c0b186c10206025c3fb83e5093e13f41fc80e1062257740a485250ad1007e430969910a9005e0048005119614ec2ca4013800a00340de800b0f2a15143eb83112b9500360b885c7028a0954009801f002e003200cc009000a10bc00c400d80121fa43f38171058624040068023007a00b4018803f0083064c04383de807f002c09e80a9078221c404a8069034900b643d802c807b002c09e83850366012a016d655072e04e40c98140804705c43f4890105861f9c3ee8147001604f419d87810db6075c39f83df02ae07ac3d5802300520024002842f0059005e0b882550fd21f9c1a385c7028a051c005813d01f603c41618901002e0cec3c086db03ae1cfc1ef81eb0f5600f200bc17104aa1fa42e38145068e007c02680f101f601c400987e7059a005c018802480670024002800b085e022407288e5119a229450f830e802f002443d8171058610bc0a385c7000a002c09e868f136a0e7c1ef87ab007a55dc01595830746005c044802911c9005e0a380170065007e004817104aa1fa43f385a10b8e05142178147001604f40458a4b007e22f416189010082007c0194041801210bc0a385c702e2002c09e833b024a1b6c00d81d7076a100a01fc00b027a292c045817104aa1fa42e38145020a240201ec009085e0a8c3328221086222f2016c56511820f6445040298016463c498925f257a0082011c3a304910086002800b0046034a009c1710b8e051401080128047035c459402180120c440a3801f936a005e00b8005001610bc472832509d1005e004800b03ba001400b8325003b09dc0694017802e209200cc82511ca077400b4013801205c42e38145085e051c002800b0026022441288e5119a16ac00bc81d061d004e00b803302e209542d085c7028a002c09e80130d3e0ac402281d9012a00740bf4013802e00cc005813d1496004c0e4817104aa168400280c90186006c5f7809500de006416981a5045e0bec12e9127224a43bc02e8444803305ec2c8401782e2171c153869f01860a94334401382e209543f385c7028a606c3478009003e10bc0a38005001604f43c0809505b626d40198089104a20bc47288cd10c616bc4b94005801604f4002814700260cec08a83a900120014005813d028e004c19d81150502005c0b28326802f00242178005028e09ecb5783cf1775004e0048005136a002c2178147050209ecb578bbb176a5d8c0d14005804200141b98240800b10bc0098535002e1704005813d025600640298023005a06640028029300e57b2016c42f002614d402f800b002e006409e82c900aa0b6c85c85c1025605bc03280c3004606644b68ffb21e200a403e888907dd00a621780130a6a017c005813d05b60142011c00b027a10bc00980170a6a0b6c02f8019005a008200cc009001604f421785c1025605bc03280190a6a1b8419d81790272008c014816102da0b442d3923d0f22024a010c28100120084009803f0dc21afc188800b027a14d403080170d1a00f413d8bbc807b002c16a842f007a239c941972f04f62eda01ec03d079a073413d889110d60ea44a3925b047500fe0058013004214d41268323063e0102010c0130a6a00fa00bc1210025005603888bd046657b2009c009002603cc0098281181a0a0400980151832002400580210502004c00b87a7027215b40ee85cf126a23f409e814d075252942a08b49177a087c06b8c05009a11340d04017802e071a010c42f0026008200bc013085e0084004800b0026049c2b681dd0b9e24d491b8a11181a033c00540138026002c0cd81be8027071c21796af002e0dcc0a68009002e0dcc00a804304ea2ff450287df075e5f340c080350026300a021c2811775005e00a80170502010613d8bba802f005c0df82810012002c2b3832f2e5e24d447e87a7033e241413d83a90ebe2ec4b2785411692087c22087d6802f0a0413d8bb4802b005c00a853f0015005e217801700430a0460940178012002c2b981dd0b9e24c492f94cb002b00544c692831306497c005842f00425cbc9a683a3025e243c3d7801680430054217802104f65b4c6704021802a263494187af074604bc0108017830200d40098016804310bc0579197121d005600a80350f5e002c09e833b004100d602080348043005400583230f5e10bc47b804105020082020c055022600a40d580f4807f10bc02f40218016218c13d8bb524362ef200ac00b06461ebc2178015002e017c0108181007e002405c8181001604f401c833b1d8900860048181085e01d402f803f02f60664010824d1d8a06d48788ffb046a0df429c912d225e1834137913122461fd466d403f801604f419d9072802f002c3d78323085e021400b817b0212) (ReplayFast.packedGroup 6 0x1bfc1fc877d0022005400b80c30f1a05c409e802b17de55dc2c783a30042154c2d096a301e20264134802901950086004800b000600043af800d012225d407e85c70d3e030c09e8bef0b1e0e8c3be92b30f1a05c42c9806701761ffc29c84bf0c0a0bf40148158803f154411084a10071005e005800300021d7c37f83f9027a01641e04015800600348cb89350cce0084497800b000615b4000875f2799003e004800b00021d7c002800f118900460268913032204c4020400d800a003400888af000a000c00580d70ad10046000806502421e443bf878f0352032400a8009017a001400181bd002e170428b800b085e000409e8011020e292c04a82330f9e56fc03381112a0e020200bc0090016000c002918f1266241c04580890466233445293bd2b7d0056004842f00290046217805f1f410036004800b000615b4000875f000a003446281b90f1e06f42e78935125e48dc007c39111990036005800300021d7c00285ab232a24d4497800d00ca21fc8cc888b006a20742b4400d80120004002800b001a01f40458089009a244c098800f28b214b43bf801111ae0102007c005070e08cc417400d817a000c0059195127a21dc2d5856d00021d7c00280e901a2030c064800d02e21e3c161887f0b1e4ddc3cb83a300ae222a006c003232a24d40068003017a465449e887701d2034406180c900021d7c49983eb0d820b0c2c783a31262497c002800f01a6099424a400f80060f5c8ca400da46e24bc00580010ebe001441e8391103d00060008003800a10bc47282770ac900060068005001606f4007808b00021704001931d184a0d72001c00100060c4409082d28003000c006800f0002002c002856d037a173c49a801706220b4c07e801e802f0024005808b000a005a001c009001a003c000800b011600140de8027158e000c00bc88706ba049c00b88c280070024005856d000a00340de85cf126a003c0008027158e007c07e80030116041491b88fd126619fc4798023011e207c41783fb14ca071431540238012001400588f30116218c445862b042a4a7a00fc0090016022c91b856d000a2b0c0a58149024e23cc00bc3fb1115000e012800e8003003c00b842f004a000c00f8001135e2b1c0114025801604f4525401f803e000e005800f0116001400681bd00062fdc08282d1062206da00fc01f001a003c00b82d50016022c21780050ada06f42e78935246e23f400080f1158e008c1fd929f1f260ca41ae4023800a15a413b882e803f003400780170016022c2178005027a292c7d080011f2e0fec563801f107e01dc407401f8016022c09e8a4b1f463ea40068005158e1a8c476867310fd006e06880e9017a217c0d58830802f0024002859504ee2332009c00b0ada00140de85cf126a48dc5d0892f103e209490d882e801f003c002800d037a002c2178013002e1ebc02f801b26ca0e8c00f8533112a00944068568803f002c9b283a30ada173c498925f27021be42d1859b000a19ac06b881d04e2228c0b4804d09161a3c16090e480371e5c005856d000a06f42e78935125e24c4464813d0ba6234401d80d7024e60e41db94150e9e04a43da861d29ad005e009800f001615b4002800d037a173c49888c9002e174c4689839103d005e004800b000a005c0178594802f002423b859f001615b4002800d037a173c499867f120e19ac06b88cf1186228c278804d1226122c0d0821f0882036429a83f900924f4452386d311161264293859309c617ec3fa87bf040e07e44314013801e168c2cd8005001a10bcb82938f0026017c00b883d11aa008402684e30d1e16c40a780ab0819005e00785a3000a00340de80170ba620740c04017801600349b2800f0746005c09c81a5085e004c02f811b013610e40ba97050b3604f43478bef0b62001400681bd103a10ac2b4876900663ea200bc05502b5004e10f84411371003e006842f0026006c00b83f1003e017c00781990fba00143ef87e50ba645841db818111a1007e005813d0342036403480490129005e009800d002d006e009800d009a005e002800b0fbe174c06b88548027008c0268013003e0034217805f000a06f400b800b0ada173c498925f00421e5c40d8861003622b4335881d0226228a00dc00b0ada001400681bd0b9e24d4497893124be4dbc1d181750f2e24cc8e3853b00e22b1c2b4921b0ed250e44428a5d0a660e24188834300360154105401f800a00340de804d002e002c2b685cf1262087c220801f001615b4002800d037a173c498925f006222b433588a3022600b4a1640318016001400681bd0a7626e4017c533138a0c3a009c04d0062002401787950aae110402692e5000a00340de800b0ada04f400992810746009462a82d327a241c40594031800a00340de800b0ada173c498925f00421e5c9b7881b0062098c4564031801600842b68005001a06f42e780d1002e24c448693430a86504c076402f843e11043eb80138622110410f804d01a2001400681bd002e00bc009886108820134068800b0ada173c498925f121a00c49a18071083a150c54b80b28063002c2b68005115a19aca16814d1145004e005856d000a00340de85cf126224342a0801326862292017c00b0ada001400681bd0b9e24c492f890d291a206c016c0131149008e004800b0ada001400681bd0b9e))) (q (ReplayFast.packedGroup 4 0x14008800f0ada19ac1874011801e002c001856d000a00340a381bd0b9e24d491b8ba101ee0024002801104ee1652008c011000a003400082770f1615a2008c003001a002c2b68005028e06f42e7893d10ee24cc8e3893100021d7c28989750dfe26bc07f810107da0fe41ff814d01b21f8448287f70d8e124424b8921137a05dc1a1827711d20434b4c80d525021c1c3cd92a6801f00140068147103e09dc2e9400d8006003428f9197001e24d44979237001600043af800500320e4400e400f800600348cb8935125e48dc007851f00260044000875f12ea03f41c6893d10ee05bc0c08113006a006c06485b10065004600580010ebe0014431839109e1003e0068015085e003428f800b027a003c1da8005002200744124011800600043af897501fa171c34f80c3017a0244005800300021d7c8cb8935246e24bc1c8893d10ee24c437f89750b52144c2b680370f2e050c09f87b301d2247c30f80d100c6163ca6b83a3099a51c2007c00300021d7c0069197126a48dc4978015002226bc0074015800600043af897501fa001446a897f062200da008c009000600043af800d0dfe0fe43be897501fa171c34f80c325661e340b88011002a15441108231003e02fc39f80b90e02163200ac00d0016000c000875f012225d407e85c70d3e) (q (ReplayFast.packedGroup 1 0x2c001856d000a10bc0068147037a173c49991c700021d7c00780110026218cb8d88cd0a6a0534075882f07f20fec0c780d90a762292009c00b0006) (ReplayFast.packedGroup 0 0x70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h40 h63 h64 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3186,Z7141,(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R Z4298 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1749,(R Z5397 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6098 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3420,(R Z7368 u16 16),(R u8 Z148 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4548,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1913,(R Z5521 u87 87),Z1913,Z1913⟩,⟨Z2659,Z6382,Z2659,Z2659⟩⟩,⟨⟨Z474,Z3660,(R Z7612 u40 40),Z474⟩,⟨Z1401,(R Z4946 u84 84),Z1401,Z1401⟩,⟨Z2087,Z5669,Z2087,Z2087⟩,⟨Z2797,Z6690,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z711 78),Z3854,(R Z7850 u64 64),(R u78 Z711 78)⟩,⟨(R u78 Z1548 78),Z5044,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2275 107),Z5790,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,(R Z6850 u40 40),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7261,(R u65 Z26 65)⟩,⟨(R Z1065 u22 22),(R Z4348 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u43 Z1792 43),(R (R Z5422 u22 22) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z6170 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3501,(R (R Z7391 u16 16) u64 64),Z194⟩,⟨Z1306,Z4580,Z1306,Z1306⟩,⟨(R Z1969 u40 40),(R Z5538 u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u49 Z2688 49),Z6494,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3719,(R Z7747 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1431,(R Z4968 u87 87),Z1431,Z1431⟩,⟨Z2172,Z5699,Z2172,Z2172⟩,⟨Z2841,Z6754,Z2841,Z2841⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z3881,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5322 u22 22) u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2323 109),Z5826,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z6873 u40 40) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3315 u127 127),(R Z7315 u16 16),(R u1 Z45 1)⟩,⟨Z1139,(R Z4398 u87 87),Z1139,Z1139⟩,⟨Z1853,(R Z5455 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z6238 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3557,Z7458,(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1349 90),Z4638,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z1991,(R Z5556 u87 87),Z1991,Z1991⟩,⟨Z2734,Z6558,Z2734,Z2734⟩⟩,⟨⟨Z573,Z3767,(R Z7781 u64 64),Z573⟩,⟨Z1468,Z4997,Z1468,Z1468⟩,⟨(R u43 Z2222 43),Z5744,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u88 88),Z6779,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4082,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5353 u84 84),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5860,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3087,(R Z6929 u16 16),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R (R Z7347 u16 16) u40 40),(R u1 Z100 1)⟩,⟨(R u24 Z1156 24),Z4488,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1879,(R Z5484 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6314,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3612,(R Z7538 u64 64),(R u8 Z354 8)⟩,⟨Z1377,Z4698,Z1377,Z1377⟩,⟨Z2032,(R Z5579 u87 87),Z2032,Z2032⟩,⟨Z2774,(R Z6626 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z605,Z3816,(R (R Z7807 u40 40) u64 64),Z605⟩,⟨Z1503,Z5019,Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z5765,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2947,(R Z6812 u40 40),Z2947,Z2947⟩⟩,⟨⟨Z957,(R (R Z4253 u22 22) u84 84),Z957,Z957⟩,⟨(R Z1672 u88 88),(R Z5375 u84 84),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R Z2485 u111 111),(R Z6005 u40 40),(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨(R u45 Z3115 45),(R Z7055 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3199,(R (R Z7162 u40 40) u64 64),(R u1 Z9 1)⟩,⟨(R u24 Z1000 24),(R Z4306 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1768,(R Z5404 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z158 8),Z3436,(R Z7375 u16 16),(R u8 Z158 8)⟩,⟨(R u24 (R Z1223 u22 22) 24),Z4556,(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R u109 Z1930 109),(R Z5525 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R Z6398 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3675,(R Z7626 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨Z1409,(R (R Z4952 u22 22) u87 87),Z1409,Z1409⟩,⟨(R Z2098 u72 72),Z5678,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u63 Z2805 63),(R Z6706 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u78 Z715 78),Z3861,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u90 Z1552 90),Z5049,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨Z2294,Z5802,Z2294,Z2294⟩,⟨(R u90 Z2987 90),(R Z6855 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3303,(R Z7294 u16 16),(R u65 Z30 65)⟩,⟨Z1077,(R Z4358 u22 22),Z1077,Z1077⟩,⟨Z1807,(R (R Z5426 u22 22) u87 87),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z6190,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R (R Z7397 u16 16) u64 64),(R u1 Z201 1)⟩,⟨(R u90 Z1337 90),Z4596,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1975,(R Z5543 u87 87),Z1975,Z1975⟩,⟨(R u49 Z2700 49),(R Z6510 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3733,(R (R Z7758 u40 40) u64 64),(R u43 Z532 43)⟩,⟨(R Z1435 u26 26),(R Z4972 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2177,Z5705,Z2177,Z2177⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6765 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z3885,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u63 Z1576 63),(R (R Z5328 u84 84) u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2330 45),Z5833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3041 107),(R Z6883 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,(R (R Z7319 u16 16) u64 64),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R Z4406 u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1863 u40 40),(R Z5460 u22 22),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2577 49),(R Z6258 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3572,(R Z7482 u64 64),(R u78 Z290 78)⟩,⟨(R u90 Z1354 90),Z4656,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z1995,(R Z5562 u87 87),Z1995,Z1995⟩,⟨Z2746,Z6574,Z2746,Z2746⟩⟩,⟨⟨(R Z586 u16 16),Z3774,(R (R Z7786 u40 40) u64 64),(R Z586 u16 16)⟩,⟨Z1475,Z5002,Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z5750,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u88 88),Z6788,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4096,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1630 24),(R Z5359 u84 84),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3095,(R Z7003 u40 40),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R Z7353 u16 16),(R u65 Z115 65)⟩,⟨Z1160,Z4500,Z1160,Z1160⟩,⟨Z1883,(R Z5490 u22 22),Z1883,Z1883⟩,⟨Z2633,Z6330,Z2633,Z2633⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3619,Z7583,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1388,Z4712,Z1388,Z1388⟩,⟨(R Z2043 u111 111),Z5653,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2779,Z6646,Z2779,Z2779⟩⟩,⟨⟨Z612,Z3821,Z7828,Z612⟩,⟨(R Z1513 u77 77),Z5025,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u43 Z2247 43),Z5770,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,(R Z6838 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z962,(R Z4268 u84 84),Z962,Z962⟩,⟨(R Z1677 u88 88),(R Z5379 u84 84),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3139 109),(R Z7065 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3207,(R Z7179 u16 16),(R u1 Z18 1)⟩,⟨Z1005,(R Z4323 u22 22),Z1005,Z1005⟩,⟨Z1775,(R Z5409 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z6134,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z165,Z3488,(R (R Z7383 u16 16) u40 40),Z165⟩,⟨(R Z1278 u26 26),Z4566,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1949,(R Z5529 u87 87),Z1949,Z1949⟩,⟨(R Z2677 u84 84),Z6418,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u78 Z492 78),Z3683,(R Z7704 u64 64),(R u78 Z492 78)⟩,⟨Z1413,(R Z4958 u22 22),Z1413,Z1413⟩,⟨Z2102,Z5685,Z2102,Z2102⟩,⟨Z2819,Z6722,Z2819,Z2819⟩⟩,⟨⟨(R u78 (R Z721 u77 77) 78),Z3868,(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨(R u90 Z1556 90),(R (R (R Z5313 u22 22) u84 84) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2307 45),Z5811,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2992 90),Z6865,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3307,(R Z7302 u16 16),(R u1 Z37 1)⟩,⟨Z1093,(R Z4376 u87 87),Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z5443 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6206,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z7406,(R u65 Z226 65)⟩,⟨(R u90 Z1341 90),Z4608,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1982,(R Z5547 u87 87),Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6526,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3758,(R Z7768 u64 64),(R u107 Z548 107)⟩,⟨Z1449,(R Z4976 u87 87),Z1449,Z1449⟩,⟨Z2202,Z5713,Z2202,Z2202⟩,⟨Z2871,(R Z6770 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z813 79),Z3934,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1583,(R (R Z5332 u84 84) u87 87),Z1583,Z1583⟩,⟨(R u45 Z2335 45),Z5844,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,(R Z6900 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R Z7324 u16 16),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R Z4414 u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1869,(R Z5474 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R Z6278 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3582,Z7526,Z300⟩,⟨(R u90 Z1358 90),Z4676,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z5569 u87 87),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R Z2757 u22 22),Z6590,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z590 u16 16),Z3797,Z7791,(R Z590 u16 16)⟩,⟨Z1483,Z5009,Z1483,Z1483⟩,⟨(R u107 Z2232 107),Z5756,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z6798,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u22 22),Z4106,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1654,(R Z5365 u84 84),Z1654,Z1654⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z5970,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3099,(R Z7008 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,(R Z7358 u16 16),(R u65 Z125 65)⟩,⟨Z1166,Z4516,Z1166,Z1166⟩,⟨Z1887,(R Z5496 u22 22),Z1887,Z1887⟩,⟨Z2647,(R Z6346 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z417 1),Z3637,(R Z7596 u64 64),(R u1 Z417 1)⟩,⟨Z1392,Z4724,Z1392,Z1392⟩,⟨(R Z2048 u111 111),Z5660,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2783,(R Z6662 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z616,Z3829,(R (R Z7836 u40 40) u64 64),Z616⟩,⟨Z1519,Z5033,Z1519,Z1519⟩,⟨(R u43 Z2251 43),Z5775,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u26 26),(R Z6842 u40 40),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4280 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5386 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3153 u127 127),Z7092,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3226 63),(R (R Z7187 u16 16) u64 64),(R u65 Z22 65)⟩,⟨Z1009,(R Z4334 u22 22),Z1009,Z1009⟩,⟨Z1781,(R Z5415 u84 84),Z1781,Z1781⟩,⟨Z2522,Z6154,Z2522,Z2522⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3495,(R (R (R Z7387 u16 16) u40 40) u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),Z4574,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z1964 u40 40),(R Z5534 u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2681,Z6434,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z498 78),Z3708,(R Z7735 u40 40),(R u78 Z498 78)⟩,⟨Z1421,(R Z4962 u22 22),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5693,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6738,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u79 Z758 79),Z3876,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1560,(R (R Z5318 u22 22) u84 84),Z1560,Z1560⟩,⟨(R u109 Z2314 109),Z5820,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),(R Z6869 u40 40),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3311 u127 127),(R Z7310 u16 16),(R u1 Z41 1)⟩,⟨Z1128,(R Z4384 u87 87),Z1128,Z1128⟩,⟨Z1837,(R Z5449 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6222,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,(R Z7452 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1345 90),Z4624,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1986,(R Z5552 u87 87),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z6542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3762,(R Z7776 u40 40),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1458,Z4993,Z1458,Z1458⟩,⟨Z2206,Z5728,Z2206,Z2206⟩,⟨Z2878,(R Z6775 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z822,(R Z4059 u84 84),Z822,Z822⟩,⟨(R Z1593 u15 15),(R (R Z5336 u84 84) u87 87),(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u109 Z2358 109),Z5853,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3078 u64 64),(R Z6923 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R (R Z7331 u16 16) u64 64),Z88⟩,⟨(R u24 Z1152 24),Z4474,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1875,(R Z5479 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6294,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z326 u15 15),Z3598,Z7534,(R Z326 u15 15)⟩,⟨Z1362,Z4684,Z1362,Z1362⟩,⟨Z2025,(R Z5574 u87 87),Z2025,Z2025⟩,⟨Z2764,(R Z6606 u40 40),Z2764,Z2764⟩⟩,⟨⟨Z596,Z3810,(R Z7796 u64 64),Z596⟩,⟨Z1492,Z5015,Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z5761,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R Z6805 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z932 u84 84),Z4111,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1661,(R Z5370 u84 84),Z1661,Z1661⟩,⟨Z2481,Z5990,Z2481,Z2481⟩,⟨Z3103,(R Z7030 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,(R (R Z7364 u16 16) u40 40),(R u65 Z130 65)⟩,⟨(R u24 Z1208 24),Z4532,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z1892 45),(R Z5501 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z6366,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z3652,Z7601,(R u65 Z440 65)⟩,⟨Z1397,(R Z4941 u84 84),Z1397,Z1397⟩,⟨Z2080,Z5665,Z2080,Z2080⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z3842,(R (R Z7842 u40 40) u64 64),(R (R Z639 u14 14) u15 15)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5039,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2271 107),Z5780,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,Z6846,Z2975,Z2975⟩⟩,⟨⟨Z991,(R Z4290 u84 84),Z991,Z991⟩,⟨Z1731,(R Z5392 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6074,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),Z7134,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3188,(R Z7144 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),(R Z4300 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1754,(R Z5400 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6102,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z149,Z3432,(R (R Z7369 u16 16) u64 64),Z149⟩,⟨(R u24 Z1219 24),Z4553,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z1918 109),(R Z5522 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,Z6386,Z2660,Z2660⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3668,Z7615,(R (R Z480 u14 14) u26 26)⟩,⟨Z1404,(R Z4947 u84 84),Z1404,Z1404⟩,⟨Z2089,Z5670,Z2089,Z2089⟩,⟨(R u63 Z2801 63),Z6694,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z712 78),Z3858,(R Z7851 u64 64),(R u78 Z712 78)⟩,⟨Z1549,Z5045,Z1549,Z1549⟩,⟨(R u107 Z2276 107),Z5794,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,Z6851,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R Z3237 u47 47) 63),(R Z7264 u64 64),(R u65 Z27 65)⟩,⟨(R Z1067 u22 22),(R Z4350 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u43 Z1793 43),(R (R Z5423 u22 22) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),Z6174,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R Z7392 u16 16),(R u1 Z195 1)⟩,⟨(R u90 Z1334 90),Z4582,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1970,(R Z5539 u87 87),Z1970,Z1970⟩,⟨(R u49 Z2692 49),Z6498,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3721,(R Z7753 u64 64),(R u90 Z505 90)⟩,⟨Z1432,(R Z4969 u87 87),Z1432,Z1432⟩,⟨Z2174,Z5700,Z2174,Z2174⟩,⟨(R u24 Z2844 24),(R Z6758 u40 40),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z3882,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨Z1572,(R (R Z5323 u22 22) u84 84),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5828,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R Z6877 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,(R Z7316 u16 16),(R u65 Z62 65)⟩,⟨Z1140,(R Z4400 u87 87),Z1140,Z1140⟩,⟨(R Z1858 u40 40),(R Z5457 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2574,(R Z6242 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z281 78),Z3559,(R Z7460 u64 64),(R u78 Z281 78)⟩,⟨(R u90 Z1350 90),Z4640,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z1992,(R Z5557 u87 87),Z1992,Z1992⟩,⟨Z2736,Z6562,Z2736,Z2736⟩⟩,⟨⟨Z579,Z3769,(R Z7782 u40 40),Z579⟩,⟨Z1469,Z4998,Z1469,Z1469⟩,⟨(R u43 Z2223 43),Z5745,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2889 u88 88),Z6783,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4084,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z5355 u84 84),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z5863,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,(R (R Z6931 u16 16) u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3353,(R Z7348 u16 16),(R u1 Z101 1)⟩,⟨(R u24 Z1157 24),Z4492,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1880,(R Z5485 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6318,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3613,(R Z7552 u40 40),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1383,Z4700,Z1383,Z1383⟩,⟨Z2035,(R Z5581 u87 87),Z2035,Z2035⟩,⟨Z2775,(R Z6630 u40 40),Z2775,Z2775⟩⟩,⟨⟨Z608,Z3817,(R Z7811 u64 64),Z608⟩,⟨Z1505,Z5021,Z1505,Z1505⟩,⟨(R u43 Z2244 43),Z5766,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2949,(R Z6817 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z958,(R (R Z4254 u22 22) u84 84),Z958,Z958⟩,⟨(R Z1673 u88 88),(R Z5376 u84 84),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2486 u111 111),(R Z6006 u40 40),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7057 u16 16),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3202,Z7167,(R u1 Z12 1)⟩,⟨(R u24 Z1001 24),(R Z4308 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1771,(R Z5405 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3437,(R (R Z7376 u16 16) u64 64),(R u8 Z159 8)⟩,⟨Z1254,Z4558,Z1254,Z1254⟩,⟨(R u109 Z1931 109),(R Z5526 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,Z6406,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z486 78),Z3677,Z7688,(R u78 Z486 78)⟩,⟨Z1410,(R Z4954 u22 22),Z1410,Z1410⟩,⟨(R Z2099 u72 72),Z5681,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u63 Z2807 63),(R Z6710 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),Z3862,(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u78 Z1553 78),Z5051,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2988 90),(R Z6857 u40 40),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3304,(R Z7297 u16 16),(R u65 Z32 65)⟩,⟨(R Z1089 u87 87),(R Z4360 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5427 u22 22) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6194,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7401,(R u1 Z206 1)⟩,⟨(R u90 Z1338 90),Z4598,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1976,(R Z5544 u87 87),Z1976,Z1976⟩,⟨Z2705,Z6514,Z2705,Z2705⟩⟩,⟨⟨(R u107 Z542 107),Z3735,(R Z7762 u64 64),(R u107 Z542 107)⟩,⟨(R u90 Z1440 90),(R Z4973 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2178,Z5708,Z2178,Z2178⟩,⟨Z2867,(R Z6766 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z3886,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1577,(R (R Z5329 u84 84) u87 87),Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z5835,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),(R Z6885 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R Z7321 u16 16),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R Z4408 u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,(R Z5461 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2578 49),(R Z6262 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3575,Z7492,(R u78 Z291 78)⟩,⟨(R u90 Z1355 90),Z4660,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z1996,(R Z5563 u87 87),Z1996,Z1996⟩,⟨Z2748,(R Z6578 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R Z587 u16 16),Z3793,Z7787,(R Z587 u16 16)⟩,⟨Z1477,Z5006,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z5753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R Z6792 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z883,Z4098,Z883,Z883⟩,⟨(R u24 Z1636 24),(R Z5360 u84 84),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z5958,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3096,Z7004,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R Z7354 u16 16),(R u65 Z116 65)⟩,⟨Z1161,Z4502,Z1161,Z1161⟩,⟨Z1884,(R Z5491 u22 22),Z1884,Z1884⟩,⟨Z2634,Z6334,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z408 1),Z3620,(R Z7587 u64 64),(R u1 Z408 1)⟩,⟨Z1389,Z4714,Z1389,Z1389⟩,⟨(R Z2044 u111 111),Z5657,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2780,(R Z6650 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z613,Z3823,(R Z7832 u64 64),Z613⟩,⟨(R Z1515 u77 77),Z5029,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u43 Z2248 43),Z5771,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2960,Z6839,Z2960,Z2960⟩⟩,⟨⟨Z982,(R Z4272 u84 84),Z982,Z982⟩,⟨Z1678,(R Z5380 u84 84),Z1678,Z1678⟩,⟨(R u49 Z2493 49),Z6022,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 Z3141 109),(R (R Z7067 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3208,(R (R Z7182 u16 16) u40 40),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R Z4324 u22 22),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1778,(R Z5410 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6138,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3489,(R (R Z7384 u16 16) u40 40),Z176⟩,⟨(R Z1279 u26 26),Z4568,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1950,(R Z5530 u87 87),Z1950,Z1950⟩,⟨(R Z2678 u84 84),Z6422,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u90 Z495 90),Z3684,(R Z7711 u64 64),(R u90 Z495 90)⟩,⟨Z1418,(R Z4959 u22 22),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5687,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2834 u127 127),(R Z6725 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3873,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5315 u22 22) u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2309 45),Z5812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,Z6866,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3308,(R (R Z7306 u16 16) u64 64),(R u1 Z38 1)⟩,⟨(R Z1094 u87 87),(R Z4380 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5445 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6210 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3525,(R Z7410 u64 64),(R u65 Z227 65)⟩,⟨(R u90 Z1342 90),Z4612,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1983,(R Z5548 u87 87),Z1983,Z1983⟩,⟨(R u113 Z2714 113),(R Z6530 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3759,Z7771,(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 Z1451 90),(R Z4977 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2203,Z5714,Z2203,Z2203⟩,⟨Z2872,(R Z6772 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z815 78),Z3946,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u63 Z1585 63),(R (R Z5333 u84 84) u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2337 45),Z5847,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3073 u64 64),(R Z6918 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R (R Z7326 u16 16) u40 40),(R u65 Z70 65)⟩,⟨(R u24 Z1149 24),(R Z4415 u87 87),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1870,(R Z5476 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R Z6282 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3583,(R Z7530 u64 64),(R u8 Z306 8)⟩,⟨(R u90 Z1359 90),Z4678,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z5570 u87 87),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R Z2759 u22 22),Z6594,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z591 u16 16),Z3799,Z7792,(R Z591 u16 16)⟩,⟨Z1487,Z5012,Z1487,Z1487⟩,⟨(R u107 Z2233 107),Z5757,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R Z6800 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4108,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1655,(R Z5367 u84 84),Z1655,Z1655⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z5974,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3100,(R Z7010 u40 40),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3394,(R (R Z7361 u16 16) u64 64),(R u65 Z126 65)⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨Z1888,(R Z5497 u22 22),Z1888,Z1888⟩,⟨Z2648,Z6350,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z420 1),Z3639,Z7598,(R u1 Z420 1)⟩,⟨Z1393,(R (R Z4937 u22 22) u84 84),Z1393,Z1393⟩,⟨Z2076,Z5661,Z2076,Z2076⟩,⟨Z2784,(R Z6666 u40 40),Z2784,Z2784⟩⟩,⟨⟨Z617,Z3830,(R Z7837 u40 40),Z617⟩,⟨Z1523,Z5034,Z1523,Z1523⟩,⟨(R u43 Z2252 43),Z5776,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),Z6843,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4282 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5387 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6058,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,Z7098,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7206,(R u65 Z23 65)⟩,⟨Z1042,(R Z4336 u22 22),Z1042,Z1042⟩,⟨Z1782,(R (R Z5419 u22 22) u87 87),Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z6158,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3496,(R Z7388 u16 16),(R Z191 u84 84)⟩,⟨(R u90 Z1286 90),Z4575,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z1965 u40 40),(R Z5535 u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2682 49),Z6438,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3712,Z7736,(R u90 Z501 90)⟩,⟨Z1422,(R Z4963 u22 22),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5694,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),Z6739,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u79 Z767 79),Z3878,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u78 Z1561 78),(R (R Z5319 u22 22) u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2315 109),Z5823,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6870 u40 40),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3312 u127 127),(R Z7311 u16 16),(R u1 Z42 1)⟩,⟨Z1130,(R Z4388 u87 87),Z1130,Z1130⟩,⟨Z1840,(R Z5450 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6226,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3551,(R Z7455 u40 40),(R Z244 u77 77)⟩,⟨(R u90 Z1346 90),Z4626,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z1988,(R Z5553 u87 87),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z6546 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3763,Z7777,(R u107 Z558 107)⟩,⟨(R Z1464 u84 84),Z4994,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2212 43),Z5729,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,(R Z6776 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4068 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u79 Z1601 79),(R (R Z5337 u84 84) u87 87),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5854,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3079,(R (R Z6926 u16 16) u40 40),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R Z7343 u16 16),(R u1 Z89 1)⟩,⟨(R u24 Z1153 24),Z4476,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1876,(R Z5481 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6298,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3599,Z7535,(R u79 Z341 79)⟩,⟨Z1365,Z4688,Z1365,Z1365⟩,⟨Z2026,(R Z5575 u87 87),Z2026,Z2026⟩,⟨Z2769,Z6614,Z2769,Z2769⟩⟩,⟨⟨Z597,Z3811,(R Z7797 u40 40),Z597⟩,⟨Z1493,Z5016,Z1493,Z1493⟩,⟨(R u107 Z2240 107),Z5762,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),Z6808,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z936,Z4112,Z936,Z936⟩,⟨Z1664,(R Z5371 u84 84),Z1664,Z1664⟩,⟨(R Z2482 u111 111),Z5994,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3104,(R Z7035 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z139,Z3415,(R Z7365 u16 16),Z139⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4536,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z1898 45),(R Z5503 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,Z6370,Z2652,Z2652⟩⟩,⟨⟨(R Z455 u77 77),Z3653,Z7602,(R Z455 u77 77)⟩,⟨Z1398,(R Z4942 u84 84),Z1398,Z1398⟩,⟨Z2081,Z5666,Z2081,Z2081⟩,⟨Z2790,Z6678,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z708 78),Z3845,(R Z7845 u64 64),(R u78 Z708 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5040,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2272 107),Z5781,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2976 90),(R Z6847 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z992,(R Z4292 u84 84),Z992,Z992⟩,⟨Z1742,(R Z5393 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6078 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7136 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,(R Z7151 u64 64),(R u1 Z5 1)⟩,⟨Z998,(R Z4302 u84 84),Z998,Z998⟩,⟨Z1755,(R Z5401 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6106 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z152 8),Z3433,(R (R Z7371 u16 16) u40 40),(R u8 Z152 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4554,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u109 Z1924 109),(R Z5523 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,Z6390,Z2662,Z2662⟩⟩,⟨⟨(R Z483 u26 26),Z3671,(R Z7618 u40 40),(R Z483 u26 26)⟩,⟨Z1407,(R Z4949 u84 84),Z1407,Z1407⟩,⟨Z2092,Z5674,Z2092,Z2092⟩,⟨(R u63 Z2802 63),(R Z6698 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 Z713 78),Z3859,(R Z7852 u64 64),(R u78 Z713 78)⟩,⟨(R u90 Z1550 90),Z5047,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2277 107),Z5796,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2985 90),Z6852,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3301,(R Z7286 u64 64),(R u65 Z28 65)⟩,⟨Z1068,(R Z4352 u22 22),Z1068,Z1068⟩,⟨(R u43 Z1801 43),(R (R Z5424 u22 22) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),Z6178,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3505,(R (R Z7394 u16 16) u64 64),(R u1 Z199 1)⟩,⟨(R u90 Z1335 90),Z4584,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1972,(R Z5540 u87 87),Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z6502,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,Z3722,(R Z7755 u40 40),Z512⟩,⟨Z1433,(R Z4970 u87 87),Z1433,Z1433⟩,⟨Z2175,Z5702,Z2175,Z2175⟩,⟨(R u24 Z2847 24),(R Z6763 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3883,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1573,(R (R Z5324 u22 22) u84 84),Z1573,Z1573⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5829,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u107 Z3033 107),(R Z6880 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z7317 u16 16),(R u65 Z63 65)⟩,⟨Z1141,(R Z4402 u87 87),Z1141,Z1141⟩,⟨(R Z1859 u40 40),(R Z5458 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2575,(R Z6250 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z282 78),Z3560,(R Z7474 u40 40),(R u78 Z282 78)⟩,⟨(R u90 Z1351 90),Z4644,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z1993,(R Z5560 u87 87),Z1993,Z1993⟩,⟨Z2737,(R Z6566 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z581,Z3771,(R Z7783 u40 40),Z581⟩,⟨Z1471,Z4999,Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z5747,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u88 88),Z6784,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1626,(R Z5357 u84 84),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5864,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3091,Z6950,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R Z7350 u16 16),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),Z4496,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1881,(R Z5486 u22 22),Z1881,Z1881⟩,⟨Z2626,Z6322,Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3614,(R (R Z7556 u40 40) u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1385,Z4704,Z1385,Z1385⟩,⟨Z2038,(R Z5582 u87 87),Z2038,Z2038⟩,⟨Z2776,Z6634,Z2776,Z2776⟩⟩,⟨⟨Z609,Z3818,(R (R Z7822 u40 40) u64 64),Z609⟩,⟨Z1507,Z5023,Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z5768,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,Z6829,Z2952,Z2952⟩⟩,⟨⟨Z959,(R (R Z4256 u22 22) u84 84),Z959,Z959⟩,⟨Z1674,(R Z5377 u84 84),Z1674,Z1674⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7059 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3205,(R Z7172 u64 64),(R u1 Z14 1)⟩,⟨(R u24 Z1002 24),(R (R Z4314 u22 22) u87 87),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1772,(R Z5406 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z6126,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3439,(R (R Z7377 u16 16) u40 40),(R u8 Z160 8)⟩,⟨(R Z1275 u26 26),Z4560,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1939,(R Z5527 u87 87),Z1939,Z1939⟩,⟨Z2675,Z6410,Z2675,Z2675⟩⟩,⟨⟨(R u90 Z488 90),Z3680,Z7689,(R u90 Z488 90)⟩,⟨Z1411,(R Z4955 u22 22),Z1411,Z1411⟩,⟨(R Z2100 u72 72),Z5683,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2810,(R Z6715 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R u78 (R Z719 u77 77) 78),Z3863,(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨Z1554,Z5052,Z1554,Z1554⟩,⟨(R u45 Z2300 45),Z5804,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2990 90),(R Z6862 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3305,(R Z7298 u16 16),(R u65 Z34 65)⟩,⟨(R Z1090 u87 87),(R Z4362 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),(R (R Z5428 u22 22) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6198,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3521,Z7402,(R u1 Z213 1)⟩,⟨(R u90 Z1339 90),Z4600,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z1979,(R Z5545 u87 87),Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3737,(R Z7765 u64 64),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1442 90),(R Z4974 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2195,Z5709,Z2195,Z2195⟩,⟨Z2868,(R Z6768 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u79 Z809 79),(R Z3918 u87 87),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u63 Z1579 63),(R (R Z5330 u84 84) u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2332 45),Z5839,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u127 127),Z6892,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,(R Z7322 u16 16),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R Z4410 u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1866,(R Z5462 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R Z6266 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3578,Z7522,(R u78 Z293 78)⟩,⟨(R u90 Z1356 90),Z4664,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2015,(R Z5564 u87 87),Z2015,Z2015⟩,⟨Z2751,Z6582,Z2751,Z2751⟩⟩,⟨⟨(R Z588 u16 16),Z3794,Z7788,(R Z588 u16 16)⟩,⟨Z1480,Z5007,Z1480,Z1480⟩,⟨(R u107 Z2229 107),Z5754,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),Z6796,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4100,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5361 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z5962,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3097,Z7005,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R (R Z7356 u16 16) u40 40),(R u65 Z117 65)⟩,⟨Z1163,Z4504,Z1163,Z1163⟩,⟨Z1885,(R Z5492 u22 22),Z1885,Z1885⟩,⟨Z2645,Z6338,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z411 1),Z3632,Z7589,(R u1 Z411 1)⟩,⟨Z1390,Z4716,Z1390,Z1390⟩,⟨(R Z2046 u111 111),Z5658,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2781,(R Z6654 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z614,Z3825,(R Z7833 u40 40),Z614⟩,⟨(R Z1516 u77 77),Z5030,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u43 Z2249 43),Z5772,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2963,Z6840,Z2963,Z2963⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4274 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6026 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 Z3150 109),Z7086,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3209,(R Z7183 u16 16),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),(R Z4326 u22 22),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1779,(R Z5412 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z6142,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3491,(R (R Z7385 u16 16) u40 40),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1281 90),Z4572,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1960,(R Z5532 u87 87),Z1960,Z1960⟩,⟨(R Z2679 u84 84),(R Z6426 u40 40),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u78 Z496 78),Z3686,(R Z7726 u64 64),(R u78 Z496 78)⟩,⟨Z1419,(R Z4960 u22 22),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5689,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6730 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u79 Z755 79),Z3874,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 Z1558 90),(R (R Z5316 u22 22) u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2311 45),Z5814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z6867,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3309,(R Z7307 u16 16),(R u1 Z39 1)⟩,⟨Z1126,(R Z4381 u87 87),Z1126,Z1126⟩,⟨(R u107 Z1830 107),(R Z5446 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6214,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3545,Z7444,(R u65 Z232 65)⟩,⟨(R u90 Z1343 90),Z4614,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1984,(R Z5549 u87 87),Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z6534,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3760,Z7772,(R u107 Z554 107)⟩,⟨(R u90 Z1452 90),Z4991,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2204,Z5715,Z2204,Z2204⟩,⟨Z2874,(R (R Z6773 u16 16) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z816 78),Z3954,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u63 Z1587 63),(R (R Z5334 u84 84) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2356 109),Z5848,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3075 u64 64),(R Z6919 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R Z7327 u16 16),(R u65 Z71 65)⟩,⟨(R u24 Z1150 24),(R Z4416 u87 87),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1873,(R Z5477 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6286 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3585,Z7532,(R u8 Z307 8)⟩,⟨Z1360,Z4680,Z1360,Z1360⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z5572 u87 87),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R Z2760 u22 22),(R Z6597 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z592,Z3800,(R Z7793 u64 64),Z592⟩,⟨Z1488,Z5013,Z1488,Z1488⟩,⟨(R u107 Z2234 107),Z5758,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z6801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z926 90),Z4109,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1657,(R Z5368 u84 84),Z1657,Z1657⟩,⟨Z2475,Z5978,Z2475,Z2475⟩,⟨Z3101,(R Z7015 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R Z7362 u16 16),(R u65 Z127 65)⟩,⟨(R u24 Z1206 24),Z4524,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1889,(R Z5499 u22 22),Z1889,Z1889⟩,⟨Z2649,Z6358,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z423 1),Z3641,(R Z7599 u40 40),(R u1 Z423 1)⟩,⟨Z1394,(R (R Z4938 u84 84) u87 87),Z1394,Z1394⟩,⟨Z2077,Z5663,Z2077,Z2077⟩,⟨Z2785,(R (R Z6669 u40 40) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u45 Z637 45),Z3833,(R (R Z7839 u40 40) u64 64),(R u45 Z637 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5036,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2269 107),Z5777,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),Z6844,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4284 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2500 49),Z6062,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3176,Z7125,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7256 u64 64),(R u65 Z24 65)⟩,⟨(R Z1063 u22 22),(R Z4342 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1784,(R (R Z5420 u22 22) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3498,(R Z7389 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1287 90),Z4576,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z1966 u40 40),(R Z5536 u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u49 Z2686 49),Z6442,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3713,Z7737,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1423,(R Z4964 u22 22),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5696,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6742 u40 40),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z3879,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5320 u22 22) u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2316 109),Z5824,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3015 43),(R Z6871 u40 40),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3313 u127 127),(R Z7313 u16 16),(R u1 Z43 1)⟩,⟨Z1131,(R Z4392 u87 87),Z1131,Z1131⟩,⟨Z1841,(R Z5451 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6230 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3553,Z7456,Z247⟩,⟨(R u90 Z1347 90),Z4628,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z1989,(R Z5554 u87 87),Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z6550,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3764,Z7778,Z565⟩,⟨Z1466,Z4995,Z1466,Z1466⟩,⟨(R u43 Z2213 43),Z5730,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,(R Z6777 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4076,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u79 Z1604 79),(R (R Z5338 u84 84) u87 87),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u109 Z2360 109),Z5857,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,(R Z6927 u16 16),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R Z7344 u16 16),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),Z4480,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1877,(R Z5482 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2612 113),Z6306,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3601,Z7536,(R u79 Z344 79)⟩,⟨Z1371,Z4694,Z1371,Z1371⟩,⟨Z2028,(R Z5577 u87 87),Z2028,Z2028⟩,⟨Z2770,Z6618,Z2770,Z2770⟩⟩,⟨⟨Z599,Z3813,(R Z7802 u64 64),Z599⟩,⟨Z1494,Z5017,Z1494,Z1494⟩,⟨(R (R u107 Z2241 107) u111 111),Z5763,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨Z941,Z4114,Z941,Z941⟩,⟨Z1667,(R Z5373 u84 84),Z1667,Z1667⟩,⟨(R Z2483 u111 111),Z5998,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3105,(R Z7036 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R Z7366 u16 16),Z141⟩,⟨(R u24 Z1210 24),Z4540,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z1899 45),(R Z5504 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2653,Z6374,Z2653,Z2653⟩⟩,⟨⟨Z459,Z3654,(R Z7604 u64 64),Z459⟩,⟨Z1399,(R Z4944 u84 84),Z1399,Z1399⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u63 Z2795 63),Z6682,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z709 78),Z3847,(R Z7847 u64 64),(R u78 Z709 78)⟩,⟨(R u90 Z1546 90),Z5042,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 Z2273 107),Z5784,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),Z6848,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z993,(R Z4294 u84 84),Z993,Z993⟩,⟨Z1746,(R Z5394 u84 84),Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z6082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3184 u64 64),(R Z7139 u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3197,(R Z7160 u40 40),(R u1 Z8 1)⟩,⟨Z999,(R Z4304 u84 84),Z999,Z999⟩,⟨Z1756,(R Z5403 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6110,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z154 8),Z3434,(R Z7372 u16 16),(R u8 Z154 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4555,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 Z1925 109),(R Z5524 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2665,Z6394,Z2665,Z2665⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3672,(R (R Z7622 u40 40) u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1408,(R Z4950 u84 84),Z1408,Z1408⟩,⟨(R Z2097 u72 72),Z5676,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u63 Z2804 63),Z6702,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z714 78),Z3860,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5048,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2278 107),Z5800,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2986,Z6853,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3302,(R Z7293 u16 16),(R u65 Z29 65)⟩,⟨Z1076,(R Z4356 u22 22),Z1076,Z1076⟩,⟨(R u43 Z1802 43),(R (R Z5425 u22 22) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R (R Z7396 u16 16) u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1336 90),Z4592,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1973,(R Z5542 u87 87),Z1973,Z1973⟩,⟨(R u49 Z2699 49),Z6506,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3724,(R Z7757 u40 40),(R u43 Z522 43)⟩,⟨(R Z1434 u26 26),(R Z4971 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2176,Z5703,Z2176,Z2176⟩,⟨(R u24 Z2853 24),(R Z6764 u16 16),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z3884,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1574,(R (R Z5325 u22 22) u84 84),Z1574,Z1574⟩,⟨Z2329,Z5832,Z2329,Z2329⟩,⟨(R u107 Z3035 107),(R Z6882 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R Z7318 u16 16),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R Z4404 u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1862 u40 40),(R Z5459 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2576 49),(R Z6254 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3561,(R (R Z7478 u40 40) u64 64),Z283⟩,⟨(R u90 Z1353 90),Z4652,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z1994,(R Z5561 u87 87),Z1994,Z1994⟩,⟨Z2742,Z6570,Z2742,Z2742⟩⟩,⟨⟨Z585,Z3773,(R Z7785 u40 40),Z585⟩,⟨Z1474,Z5000,Z1474,Z1474⟩,⟨(R (R u43 Z2225 43) u47 47),Z5748,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2891 u88 88),(R Z6787 u40 40),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4092,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1627 24),(R Z5358 u84 84),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5866,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3093,(R Z6991 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R (R Z7352 u16 16) u64 64),(R u1 Z104 1)⟩,⟨Z1159,Z4498,Z1159,Z1159⟩,⟨Z1882,(R Z5488 u22 22),Z1882,Z1882⟩,⟨Z2628,(R Z6326 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3618,Z7561,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1387,Z4710,Z1387,Z1387⟩,⟨Z2041,(R Z5584 u87 87),Z2041,Z2041⟩,⟨Z2778,Z6638,Z2778,Z2778⟩⟩,⟨⟨Z611,Z3820,(R Z7826 u64 64),Z611⟩,⟨Z1510,Z5024,Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z5769,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2957,(R Z6833 u40 40),Z2957,Z2957⟩⟩,⟨⟨Z960,(R (R Z4260 u84 84) u87 87),Z960,Z960⟩,⟨(R Z1675 u88 88),(R Z5378 u84 84),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2491 49),Z6014,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3137 109),(R (R Z7062 u16 16) u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3206,(R Z7174 u16 16),(R u1 Z16 1)⟩,⟨Z1004,(R (R Z4316 u22 22) u87 87),Z1004,Z1004⟩,⟨Z1773,(R Z5408 u84 84),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z6130,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3445,(R (R Z7382 u16 16) u64 64),Z161⟩,⟨(R Z1276 u26 26),Z4564,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1943,(R Z5528 u87 87),Z1943,Z1943⟩,⟨(R Z2676 u84 84),Z6414,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3682,(R Z7696 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1412,(R Z4957 u22 22),Z1412,Z1412⟩,⟨(R Z2101 u72 72),Z5684,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2816,Z6721,Z2816,Z2816⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z3866,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R u78 Z1555 78),Z5054,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2306 45),Z5807,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2991 90),(R Z6863 u40 40),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨Z35,Z3306,(R (R Z7301 u16 16) u40 40),Z35⟩,⟨(R Z1091 u87 87),(R Z4364 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5429 u22 22) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6202,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3522,(R Z7405 u40 40),(R u65 Z221 65)⟩,⟨(R u90 Z1340 90),Z4604,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1981,(R Z5546 u87 87),Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6522,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3756,(R Z7767 u64 64),(R u107 Z547 107)⟩,⟨(R u90 Z1443 90),(R Z4975 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2201,Z5711,Z2201,Z2201⟩,⟨Z2869,(R Z6769 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u79 Z810 79),Z3926,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u63 Z1581 63),(R (R Z5331 u84 84) u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2334 45),Z5840,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,(R Z6895 u40 40),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,(R Z7323 u16 16),(R u65 Z68 65)⟩,⟨Z1146,(R Z4412 u87 87),Z1146,Z1146⟩,⟨Z1867,(R Z5473 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z6274 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3579,(R Z7525 u40 40),(R Z296 u72 72)⟩,⟨(R u90 Z1357 90),Z4668,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z5566 u87 87),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R Z2756 u22 22),Z6586,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z589,Z3795,(R Z7790 u64 64),Z589⟩,⟨Z1481,Z5008,Z1481,Z1481⟩,⟨(R u107 Z2230 107),Z5755,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2916,Z6797,Z2916,Z2916⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4104,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1652,(R Z5363 u84 84),Z1652,Z1652⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5966 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3098,Z7006,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R Z7357 u16 16),(R u65 Z118 65)⟩,⟨Z1164,Z4508,Z1164,Z1164⟩,⟨Z1886,(R Z5495 u22 22),Z1886,Z1886⟩,⟨Z2646,Z6342,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3635,(R Z7591 u40 40),(R u1 Z414 1)⟩,⟨Z1391,Z4722,Z1391,Z1391⟩,⟨(R Z2047 u111 111),Z5659,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2782,(R Z6658 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z615,Z3826,(R Z7834 u40 40),Z615⟩,⟨(R Z1517 u77 77),Z5032,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u43 Z2250 43),Z5774,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2968 u26 26),Z6841,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4276 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),Z6034,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3151 109),Z7091,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3210,(R Z7184 u16 16),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),(R Z4328 u22 22),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1780,(R Z5413 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z6150,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3493,(R (R Z7386 u16 16) u40 40),(R Z189 u72 72)⟩,⟨(R u90 Z1283 90),Z4573,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1962,(R Z5533 u87 87),Z1962,Z1962⟩,⟨(R Z2680 u84 84),Z6430,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3707,Z7733,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1420,(R Z4961 u22 22),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5691,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),(R Z6732 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u79 Z756 79),Z3875,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u78 Z1559 78),(R (R Z5317 u22 22) u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5817,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6868 u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,(R Z7309 u16 16),(R u1 Z40 1)⟩,⟨Z1127,(R Z4383 u87 87),Z1127,Z1127⟩,⟨Z1833,(R Z5447 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7448,(R u65 Z233 65)⟩,⟨(R u90 Z1344 90),Z4616,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1985,(R Z5551 u87 87),Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z6538,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3761,(R Z7775 u64 64),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u90 Z1455 90),Z4992,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2205,Z5726,Z2205,Z2205⟩,⟨Z2877,(R Z6774 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z819 78),(R Z4058 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u63 Z1590 63),(R (R Z5335 u84 84) u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2357 109),Z5850,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3077 u64 64),(R Z6922 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3327,(R Z7329 u16 16),Z87⟩,⟨(R u24 Z1151 24),Z4472,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1874,(R Z5478 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3591,(R Z7533 u40 40),(R u8 Z310 8)⟩,⟨Z1361,Z4682,Z1361,Z1361⟩,⟨Z2023,(R Z5573 u87 87),Z2023,Z2023⟩,⟨Z2762,(R Z6598 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z593,Z3806,(R Z7795 u64 64),Z593⟩,⟨Z1490,Z5014,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5759,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2930 113),Z6804,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z927 90),Z4110,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1658,(R Z5369 u84 84),Z1658,Z1658⟩,⟨Z2480,Z5986,Z2480,Z2480⟩,⟨Z3102,(R (R Z7026 u40 40) u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R Z7363 u16 16),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4528,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1890,(R Z5500 u22 22),Z1890,Z1890⟩,⟨Z2650,Z6362,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3649,Z7600,(R u65 Z434 65)⟩,⟨Z1395,(R Z4940 u84 84),Z1395,Z1395⟩,⟨Z2078,Z5664,Z2078,Z2078⟩,⟨Z2786,(R (R Z6670 u40 40) u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u45 Z638 45),Z3835,(R (R Z7841 u40 40) u64 64),(R u45 Z638 45)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5038,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2270 107),Z5779,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,Z6845,Z2973,Z2973⟩⟩,⟨⟨(R u24 Z990 24),(R Z4288 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5391 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),Z6066,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3179 u64 64),(R Z7127 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7259 u40 40),(R u65 Z25 65)⟩,⟨(R Z1064 u22 22),(R Z4344 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u43 Z1789 43),(R (R Z5421 u22 22) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z6166 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3500,(R Z7390 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1290 90),Z4578,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z1967 u40 40),(R Z5537 u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2687 49),(R Z6446 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3716,(R Z7740 u64 64),(R u78 Z503 78)⟩,⟨Z1430,(R Z4967 u87 87),Z1430,Z1430⟩,⟨Z2155,Z5698,Z2155,Z2155⟩,⟨Z2840,(R Z6747 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z3880,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R u90 Z1563 90),(R (R Z5321 u22 22) u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2322 109),Z5825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6872 u40 40),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3314 u127 127),(R (R Z7314 u16 16) u40 40),(R u1 Z44 1)⟩,⟨Z1138,(R Z4396 u87 87),Z1138,Z1138⟩,⟨Z1851,(R Z5452 u22 22),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6234 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3555,Z7457,(R u8 Z251 8)⟩,⟨(R u90 Z1348 90),Z4632,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1990,(R Z5555 u87 87),Z1990,Z1990⟩,⟨Z2731,Z6554,Z2731,Z2731⟩⟩,⟨⟨Z568,Z3765,Z7779,Z568⟩,⟨Z1467,Z4996,Z1467,Z1467⟩,⟨(R u43 Z2214 43),Z5743,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2887,(R (R Z6778 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4080,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u79 Z1610 79),(R Z5352 u84 84),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u109 Z2361 109),Z5858,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3085,(R Z6928 u16 16),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R Z7345 u16 16),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),Z4484,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1878,(R Z5483 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2614 113),Z6310,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3602,Z7537,(R (R Z349 u72 72) u87 87)⟩,⟨Z1374,Z4696,Z1374,Z1374⟩,⟨Z2029,(R Z5578 u87 87),Z2029,Z2029⟩,⟨Z2773,Z6622,Z2773,Z2773⟩⟩,⟨⟨Z602,Z3814,(R Z7803 u40 40),Z602⟩,⟨Z1497,Z5018,Z1497,Z1497⟩,⟨Z2242,Z5764,Z2242,Z2242⟩,⟨Z2946,Z6811,Z2946,Z2946⟩⟩,⟨⟨Z953,Z4116,Z953,Z953⟩,⟨Z1670,(R Z5374 u84 84),Z1670,Z1670⟩,⟨(R Z2484 u111 111),Z6002,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7054 u16 16),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3418,(R Z7367 u16 16),(R u8 Z146 8)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4544,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u45 Z1904 45),(R Z5506 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2654,(R Z6378 u40 40),Z2654,Z2654⟩⟩,⟨⟨Z463,Z3656,(R Z7611 u64 64),Z463⟩,⟨Z1400,(R Z4945 u84 84),Z1400,Z1400⟩,⟨Z2086,Z5668,Z2086,Z2086⟩,⟨(R u63 Z2796 63),(R Z6686 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z710 78),Z3848,(R Z7848 u64 64),(R u78 Z710 78)⟩,⟨Z1547,Z5043,Z1547,Z1547⟩,⟨(R u107 Z2274 107),Z5786,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),Z6849,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u24 Z994 24),(R Z4296 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1748,(R Z5395 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z6094,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3185,Z7140,Z3185,Z3185⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
