import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31727 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 900818891721572376) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 131952938975276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 9395699724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11342651529) (lf 1135014318682636312) (lf 11342651529) (lf 11342651529)) (node (lf 8929043885775664726162) (lf 927833887449874460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 136353267253326) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 8781587009179482718228) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 1080971124496269356) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1117024657037197340) (lf 66524816023577) (lf 66524816023577)) (node (lf 8302034753247350751392) (lf 1117002671636545600) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148553160883421374) (lf 1099005863165591656) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878649893058) (lf 1144024267119116318) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196226605860028456) (lf 116009483042852) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 129754318340146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 7527136356769936703512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1513262256791076940) (lf 1080973873275338796) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13577312605488510992464) (lf 10738581518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 13423370268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995749) (lf 13690830876) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 9297978767246163886132) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 801732003874881574) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 98966248267922) (lf 16644333688) (lf 98966248267922) (lf 98966248267922)) (node (lf 105565801316524) (lf 7527046288075924013086) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892547) (lf 9372062987713613070400) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1098968476816965668) (lf 3178765) (lf 3178765))) (node (node (lf 15100813471) (lf 864774695634042904) (lf 15100813471) (lf 15100813471)) (node (lf 7969930299079227113608) (lf 6641602578033813061672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150634525732254580904) (lf 87970057486344) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178821) (lf 1044942878306795588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 9150503878454858579992) (lf 12684992677) (lf 12684992677)) (node (lf 15101206729) (lf 136351522422836) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 855771900063236116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1215988393071165446) (lf 878307491057238046) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 34638441930803) (lf 1008906378532012060) (lf 34638441930803) (lf 34638441930803)) (node (lf 1663131) (lf 9150666023434607001652) (lf 1663131) (lf 1663131)) (node (lf 16980599019) (lf 97867272749106) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 1008913531129298998) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 6715425577628246376478) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564517) (lf 1117024662405972080) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 93469628776486) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044227608610) (lf 8855148807692109463576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535388921925) (lf 9297969753449839362088) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187)) (node (lf 3342673) (lf 114361960628286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 1974445) (lf 10603446300) (lf 1974445) (lf 1974445)) (node (lf 778263) (lf 136352327729216) (lf 778263) (lf 778263)) (node (lf 139104664576181) (lf 801722101290909716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712271) (lf 878307491728326696) (lf 1712271) (lf 1712271)) (node (lf 31339772813337) (lf 138551887888412) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 1144024268729729078) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 107764757299268) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 972865490711117960) (lf 113263121031246) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 21475369016) (lf 9150404802561591132190) (lf 21475369016) (lf 21475369016)) (node (lf 16040927463) (lf 9298276029010826690656) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1062952877561839658) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 8855211858086892765208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 9150503887250951602216) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1062937482385784844) (lf 139104396091597) (lf 139104396091597)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 8855247886883911794712) (lf 11342766217) (lf 11342766217)) (node (lf 131405532717199) (lf 6715425585324827770924) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 1062952875548573708) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1138699) (lf 92369915805724) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 819749693805658140) (lf 31339638579237) (lf 31339638579237)) (node (lf 794713) (lf 138553498501216) (lf 794713) (lf 794713)) (node (lf 17114783987) (lf 134150351650836) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 4228276267) (lf 1144050653250650140) (lf 4228276267) (lf 4228276267)) (node (lf 843877) (lf 8265060184905422045248) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 16375873652) (lf 3195139) (lf 3195139))) (node (node (lf 88521357615255) (lf 1144046257687216240) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 9371864810638310735902) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 1827004) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277113) (lf 134153036005432) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 9150449835259330035736) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 8855446056262632734764) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 846770197963816974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997285959254020) (lf 131954482479132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573477) (lf 16643981340) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007643) (lf 9298023803242437673012) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933528) (lf 1044926383753330726) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080579607) (lf 17047249022) (lf 2080579607) (lf 2080579607)) (node (lf 1135012671898681516) (lf 9371720695450234617886) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 1080976074177642572) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1044938478649671716) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454617) (lf 1116976278524887064) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443753096) (lf 13423149096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 1098966279136378888) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1062963873886077008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 9371873814539030609944) (lf 15906349229) (lf 15906349229)) (node (lf 1728707) (lf 112162400469046) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1071944682177413140) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 918841536971112478) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 109964048203804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794717) (lf 7527136373262611120182) (lf 794717) (lf 794717)) (node (lf 2072701) (lf 1044932980823097394) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 109964049014848) (lf 1253401) (lf 1253401)) (node (lf 105565935550622) (lf 7600869293167915466782) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241477) (lf 1144052857240010876) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 12617826342) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710733) (lf 7527136365566029725736) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 666609714423037964) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490133) (lf 114362363281476) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188963496369373188) (lf 819744752580083736) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1974465) (lf 109961766223900) (lf 1974465) (lf 1974465)) (node (lf 12618104422856315682838) (lf 15034024032) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 139104664461493) (lf 97866467393556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319053) (lf 1008898681950724136) (lf 1319053) (lf 1319053)) (node (lf 66524816023607) (lf 1080976068271767580) (lf 66524816023607) (lf 66524816023607)) (node (lf 778271) (lf 9371864823832450269238) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 134153036365940) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 136352865214584) (lf 253979) (lf 253979)) (node (lf 12953559201) (lf 7527136360068471586846) (lf 12953559201) (lf 12953559201)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981128999074) (lf 100065759117336) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306960629901) (lf 9298167911833444024360) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 846766899294666764) (lf 139104127590573) (lf 139104127590573)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 7084369463003828371480) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 8855247897879028072492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 114358605185036) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885804043) (lf 1335324) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 1008900880973791260) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 139654083887216) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 103365100175396) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 1638595) (lf 3556974613) (lf 3556974613)) (node (lf 1414197357364789274) (lf 6715371534432717832222) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 106994141370981130044981282) (lf 8855365002464456196160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 846770199440212004) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 1144050657881211000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9371954882630858309662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 7231754255613330292744) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522875) (lf 13153894456) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 11611234469) (lf 927851484602286104) (lf 11611234469) (lf 11611234469)) (node (lf 15101206735) (lf 9372026947921477763116) (lf 15101206735) (lf 15101206735)) (node (lf 16175194345) (lf 12617629710) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797121271134789636) (lf 139651063988252) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702859460757) (lf 864790088797028380) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 1117002670831239220) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 801734202898137130) (lf 8523849851) (lf 8523849851))) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 3691241495) (lf 3691241495)) (node (lf 8523358271) (lf 13423067166) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1008919579651211342) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 12617809956) (lf 3293455) (lf 3293455))) (node (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 131952670539816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 90169080578056) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 1071984267280367720) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 89620398440472) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 9371954879332323426328) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852302357) (lf 136351656640566) (lf 7852302357) (lf 7852302357)) (node (lf 68727597867061) (lf 738671706507608084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 1080969471201902620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761933) (lf 9298023804341949300790) (lf 761933) (lf 761933)) (node (lf 1711436586065690716) (lf 12617777208) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10330573028832560988180) (lf 1080971125838446656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287656606) (lf 9297969747952281223198) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 9372026965513663807564) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 8707664936990316838954) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113757855906) (lf 900812294651707416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551661581) (lf 9371810772940340330536) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 738678309214519308) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 129757942218856) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520455) (lf 109962102767640) (lf 11342520455) (lf 11342520455)) (node (lf 3691405331) (lf 1116979577059786780) (lf 3691405331) (lf 3691405331)) (node (lf 2023641) (lf 113263388508236) (lf 2023641) (lf 2023641)) (node (lf 1135041812513980596) (lf 1062930883168108564) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14027071625) (lf 1135014319756378152) (lf 14027071625) (lf 14027071625)) (node (lf 35737953542185) (lf 1080977167783411740) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 9371954895824997842998) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 12751994942) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279038238836817932) (lf 1080976073842098252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 9298023791147809767454) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 122608164110348) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1098976173398360114) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 113259898847256) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 9372080988917983051816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 91268860657676) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 10994736873683535806474) (lf 9150404799263056248856) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 8264961094718503436332) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 130851279847436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403045515) (lf 100066497314844) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272217) (lf 7084369478396991160372) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 1062939682751217700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115557138605) (lf 9371702681051725103134) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876163) (lf 9150666030031676768320) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 8707664933691781955620) (lf 3211529) (lf 3211529))) (node (node (lf 10805829785) (lf 774702701744455704) (lf 10805829785) (lf 10805829785)) (node (lf 128106595131529) (lf 9298275992726942973982) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 738678308946083848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 16375513144) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 1135017067461705752) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 112162266251316) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 765699907515662356) (lf 16175145169) (lf 16175145169))) (node (node (lf 13758734477) (lf 878300893987373086) (lf 13758734477) (lf 13758734477)) (node (lf 1098981675319574676) (lf 864791188308672540) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 9150503893848021368884) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 1044928582776586282) (lf 1007731) (lf 1007731))) (node (node (lf 10268893319) (lf 864791194952532022) (lf 10268893319) (lf 10268893319)) (node (lf 4228309023) (lf 131951999451166) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 1144027568472571982) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 127554355527716) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 7084261376612771282968) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 7084360464600666636328) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 1062952875280138248) (lf 16846282987) (lf 16846282987)) (node (lf 3408207) (lf 15839232108) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 878294296514854936) (lf 13355786375) (lf 13355786375)) (node (lf 1417385) (lf 9298275989428408090648) (lf 1417385) (lf 1417385)) (node (lf 1531287651154952212) (lf 112163071557696) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 7852564533) (lf 91269397528596) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171593) (lf 1144003926154002462) (lf 1171593) (lf 1171593)) (node (lf 1107989974220062870) (lf 112163608428572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 1008916279908368438) (lf 6241755165) (lf 6241755165)) (node (lf 139105067180221) (lf 129753110380600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969714099905612644488) (lf 1135014321366990912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028280) (lf 7527091324072197799966) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 9372081009808703979598) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 11408965674) (lf 3227941) (lf 3227941))) (node (node (lf 30239321546759) (lf 6715389545532692463640) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713566560397) (lf 1080973873006903336) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 87970325921804) (lf 132507057873101) (lf 132507057873101)) (lf 3440987))) (node (node (node (lf 11342520453) (lf 1080947480969109528) (lf 11342520453) (lf 11342520453)) (node (lf 133602945179827) (lf 810740295393411100) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827015) (lf 138552156323916) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 1098981673104474132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 878300894926897196) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 1080987063388209180) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401457348688) (lf 918844288031883328) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578824383) (lf 1071971071261786192) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10478164980977407000588) (lf 1080987068958376032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1008916278297755678) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 103364025901076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 1098981675117740082) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174537) (lf 138548666662936) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806735) (lf 13423181868) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 846774595876175884) (lf 69826572574799) (lf 69826572574799)) (lf 3211625))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 7527082313574408159256) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 136350985551916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 882808890453426188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13490135177) (lf 1144021517937393688) (lf 13490135177) (lf 13490135177)) (node (lf 1089970077883973778) (lf 1008898681950502940) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023575) (lf 138552290541646) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 9003074038853966594068) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1135039055815114780) (lf 66524279021593) (lf 66524279021593)) (node (lf 1013431976714764448) (lf 1135017070146060352) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9408965512754617893054) (lf 15570567272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 8855355976573503766558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 1004407181514620964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 134152364916786) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 128654337392778) (lf 7600923333064909127704) (lf 128654337392778) (lf 128654337392778)) (node (lf 1513271052884099148) (lf 1117002670294368300) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1657386792662171752) (lf 846766899428884494) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 112163272884252) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 13825064988) (lf 103915996995733) (lf 103915996995733)) (node (lf 761883) (lf 9371765743541136310324) (lf 761883) (lf 761883)) (node (lf 1121531563521933528) (lf 91270202982438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 98966046916740) (lf 16644595832) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351550132) (lf 8264916051025648255006) (lf 138551351550132) (lf 138551351550132)) (node (lf 1892515) (lf 9372081002112122585152) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 11006312484) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454623) (lf 109961363554328) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560226109437932765320) (lf 98967321215016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579047833768) (lf 103364831543304) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 1062957276816310340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 9298077831044803428376) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 138550545711156) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 936836693356052500) (lf 16577880243) (lf 16577880243))) (node (node (lf 1216014781350232070) (lf 109962102816798) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 31339772796967) (lf 1116992771199516700) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056347) (lf 9298239976024551850036) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 103366039699506) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282224791) (lf 1116999922186387510) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 7084360459103108497438) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 1135039060915486832) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 11140530214) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 9150296712871999160344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 9371756729744811786280) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 846754804666581004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375445) (lf 130854635290686) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581225) (lf 810734797835190300) (lf 1581225) (lf 1581225)) (node (lf 974919) (lf 138551351017536) (lf 974919) (lf 974919)) (node (lf 139104933028069) (lf 846774596413046804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805682313) (lf 109964250382376) (lf 10805682313) (lf 10805682313)) (node (lf 66524279136309) (lf 139651399532572) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 8265060179407863906358) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 114361827065936) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269787) (lf 123158725681248) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 9297978755151535980574) (lf 12953575613) (lf 12953575613)) (node (lf 16577798375) (lf 9372063005305799114848) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 12617859114) (lf 3211559) (lf 3211559))) (node (node (lf 100616656707719) (lf 9150359763266782461976) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960629957) (lf 9298077839840896450600) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1098966279404814348) (lf 139104396091565) (lf 139104396091565)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9150395792063801491480) (lf 15637749927) (lf 15637749927)) (node (lf 131405532684431) (lf 7084360466799689891884) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 1071960074803331084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1006739467) (lf 107213658325020) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 109962705862684) (lf 31339638579221) (lf 31339638579221)) (node (lf 991321) (lf 139653010145376) (lf 991321) (lf 991321)) (node (lf 16577880247) (lf 747687708834709540) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 12886237248) (lf 1946329107) (lf 1946329107)) (node (lf 3422904347) (lf 1144052852273938460) (lf 3422904347) (lf 3422904347)) (node (lf 876645) (lf 8855355995265201438784) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 846768000416923684) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282391) (lf 1144046259834699888) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912794631) (lf 9371873817837565493278) (lf 6912794631) (lf 6912794631)) (node (lf 136905372803301) (lf 1062972120357503038) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 1540152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 9298023787849274884120) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595529) (lf 9150593961442522431532) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 93468018163726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887797112474035109892) (lf 136352529055772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322573461) (lf 16912449564) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696389844770045978) (lf 9371810779537410097204) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 136905708339416) (lf 1062940782262845478) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3691192343) (lf 864790095440904244) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1117004871196672076) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 1062952877159186468) (lf 3162383) (lf 3162383))) (node (node (lf 15101075617) (lf 1134990677302804504) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 112161460944936) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 10738532360) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 1071971073140834384) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 8855446045267516456984) (lf 15906218125) (lf 15906218125)) (node (lf 1990867) (lf 113261912113206) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 1098966279941685268) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671480967) (lf 1008895937332641822) (lf 10671480967) (lf 10671480967)) (node (lf 105015642841255) (lf 918839882200645660) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 8265006136212335362102) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 1062947379332612146) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759285257) (lf 109964250579008) (lf 31337759285257) (lf 31337759285257)) (node (lf 139650863194294) (lf 8264952079822667284510) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241445) (lf 8855446073854818779212) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 129753513033766) (lf 3522845) (lf 3522845))) (node (node (lf 125906229469349) (lf 6641584554839210524696) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162629) (lf 8265006128515753967656) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 8707529812508821061644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 129755526299716) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188972292462395396) (lf 819738699561877528) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131954281644200) (lf 918821190502694940) (lf 131954281644200) (lf 131954281644200)) (node (lf 1777875) (lf 16644636792) (lf 1777875) (lf 1777875)) (node (lf 1135043461982863588) (lf 103364025581588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14027071629) (lf 1008913530189774888) (lf 14027071629) (lf 14027071629)) (node (lf 31339772715033) (lf 1117004865827602460) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 8265069186607118663734) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 1540256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 138551888470140) (lf 10671579283) (lf 10671579283)) (node (lf 106115624304800) (lf 7600923336363444011038) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 9372081028500401651824) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 103366038847538) (lf 3162411) (lf 3162411))) (node (node (lf 1035920284480454790) (lf 105563317338136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 9371954888128416448552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7231862344203410636812) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 900819991233216536) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 9297969755648862617644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374734) (lf 127552744914956) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5033287691) (lf 1597468) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 1080958476085461020) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 138555109113976) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 855774099891798052) (lf 2039929) (lf 2039929))) (node (node (lf 1946329093) (lf 13826023502) (lf 1946329093) (lf 1946329093)) (node (lf 1414197357364723738) (lf 900812295054360606) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1892581) (lf 9298086860234290741312) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 93469494558756) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104910) (lf 1144052856904466556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 9150666011339979096094) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 76974940848136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 15570108472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 12684992683) (lf 1008916277895102488) (lf 12684992683) (lf 12684992683)) (node (lf 16174948559) (lf 9372062976718496792620) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 129751902421006) (lf 16175194321) (lf 16175194321))) (node (node (lf 13758472331) (lf 878294296917508126) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 109963242799132) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1135017069340753972) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 93469226237994) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691175943) (lf 1080971125033140276) (lf 3691175943) (lf 3691175943)) (node (lf 35738356211743) (lf 112160789856286) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 1080977173689270350) (lf 7315726437) (lf 7315726437)) (node (lf 3326223) (lf 8560145024297365651492) (lf 3326223) (lf 3326223))) (node (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 138549740404776) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 91268592222216) (lf 16846266603) (lf 16846266603)) (node (lf 3457357) (lf 15570796648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 107212584484888) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884109) (lf 9150666008041444212760) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531287651155116100) (lf 138550679928886) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 8121131061) (lf 846766899831537684) (lf 8121131061) (lf 8121131061))) (node (node (lf 9597722761) (lf 1116999920575774750) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974220161190) (lf 1116998268757737500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1024093) (lf 9371810780636921724982) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675347548) (lf 104464342564920) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573028832560971784) (lf 1116998271643877440) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 9371756724247253647390) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443547845) (lf 9372062994310682837068) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 9002812842170206535722) (lf 3522847) (lf 3522847))) (node (node (lf 8412490009117514285188) (lf 8264898033328603856920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 918844286421270568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 747685508469276684) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3490135) (lf 134155988795496) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187370119) (lf 109964250251288) (lf 110511187370119) (lf 110511187370119)) (node (lf 7717969971) (lf 1134993975837704220) (lf 7717969971) (lf 7717969971)) (node (lf 1777815) (lf 123158993305676) (lf 1777815) (lf 1777815)) (node (lf 1135043461982748852) (lf 1098959680723943444) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1712265) (lf 11544059948) (lf 1712265) (lf 1712265)) (node (lf 35737953542169) (lf 1117005965339246620) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 9372026953419035902006) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 1062957274937262148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1117004870861127756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 9371810767442782191646) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 950363984375562252) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 11945836594) (lf 3326251) (lf 3326251))) (node (node (lf 31338833174565) (lf 123155503644696) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854107422429315212) (lf 98967589650476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 6567806579146423091212) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 9297978751853001097240) (lf 94569476931722) (lf 94569476931722)) (node (lf 62127843434573) (lf 9371765739143089799212) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 720657313769357326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 107214597963804) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 12214255644) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885001) (lf 900819993112264756) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 1098968479770247204) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 139101174472885) (lf 94568603549726) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876131) (lf 9298239982621621616704) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 9002812838871671652388) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910169) (lf 10200776728) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668971721) (lf 9372062969021915398174) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 747685508200841224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 936853188714823742) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 1144024266716463128) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206733) (lf 113261777895476) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 801728704534691860) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918828891447050372) (lf 819744752982736926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 109963377033244) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056403) (lf 9298077846437966217268) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 1062942981286101034) (lf 1007723) (lf 1007723))) (node (node (lf 12282175639) (lf 878307492667850806) (lf 12282175639) (lf 12282175639)) (node (lf 8523341879) (lf 136350046027806) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 1080987069293920352) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 129753378816036) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 900806797093486616) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 900818892795314216) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 12617580552) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 15973449838) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 11208351879) (lf 11208351879)) (node (lf 16174653609) (lf 9372062965723380514840) (lf 16174653609) (lf 16174653609)) (node (lf 729159) (lf 113262583201856) (lf 729159) (lf 729159)) (node (lf 112434676557187077582389300) (lf 6567806583544469602324) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14026924169) (lf 1144021518340046878) (lf 14026924169) (lf 14026924169)) (node (lf 9076653868811560468630) (lf 113263120072732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 1080973873946427446) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 134151156957240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972865490711134356) (lf 1144019869408149568) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926223028280) (lf 7600878300367170224158) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274567) (lf 9150666047623862812768) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 882808892466692138) (lf 3260709) (lf 3260709))) (node (node (lf 56628540153895) (lf 900814493674995736) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 1135017068535447592) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 103364831576076) (lf 139104127639757) (lf 139104127639757)) (lf 3490139))) (node (node (node (lf 13490004101) (lf 1080947480969371672) (lf 13490004101) (lf 13490004101)) (node (lf 133602945163411) (lf 819747494782369820) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023647) (lf 139651667968076) (lf 2023647) (lf 2023647)) (node (lf 8523800691) (lf 12617678868) (lf 8523800691) (lf 8523800691))) (node (node (lf 3422724115) (lf 109964250415148) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 1117015860944044060) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457315920) (lf 927851487286640704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555360443678942) (lf 1098992669026058320) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072873654419468) (lf 1117015865977405536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940561512599404548) (lf 1080973872335814686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040680) (lf 14161510560) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 12617924658) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999399) (lf 139648178307096) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556295) (lf 112161729380396) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291535) (lf 8707664920497642422284) (lf 69826438291535) (lf 69826438291535)) (lf 3260777))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 7600869289869380583448) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 138550008840236) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 936852085981970444) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13490266249) (lf 89620801110044) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 1116985074618007580) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 131956428636256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 129752305074196) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 12080930868) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 1144046255204073500) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1013431976714698912) (lf 1144024269400817728) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 1099008062188847212) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777367054) (lf 1117024662070427760) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026930679425286276) (lf 9150503881753393463326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1826872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 104466221613112) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 114912858317001) (lf 1144024268058640428) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662138960) (lf 90169483231246) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 42333143932939) (lf 123158389325852) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460787) (lf 15033171996) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007691) (lf 7527136372163099492404) (lf 1007691) (lf 1007691)) (node (lf 136905708437736) (lf 103365234393126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 98966248267908) (lf 16912769148) (lf 98966248267908) (lf 98966248267908)) (node (lf 138551351550124) (lf 8855211861385427648542) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990891) (lf 927853686846767180) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 882808892064038948) (lf 3244301) (lf 3244301))) (node (node (lf 12953329817) (lf 1008889885857382424) (lf 12953329817) (lf 12953329817)) (node (lf 8560262138234951729288) (lf 100066832859176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052578913616040) (lf 1044923083607834632) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227973) (lf 13154877508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 9371864807339775852568) (lf 15906218149) (lf 15906218149)) (node (lf 16175079633) (lf 139650057355316) (lf 16175079633) (lf 16175079633)) (node (lf 16846315699) (lf 1044923084413141012) (lf 16846315699) (lf 16846315699))) (node (node (lf 1216014782356905990) (lf 109964250300446) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93694038668630720082395158) (lf 1135007169977434140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956932425629850) (lf 9372062981116543303732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 855781796473192498) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 900818892124225566) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 1135043458961997944) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 882808892198256678) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414891845003001860) (lf 9297870665461944008728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710789) (lf 8264961092519480180776) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 720657313635139596) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 134153170223166) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 878300893584719896) (lf 1122313) (lf 1122313)) (node (lf 16174817449) (lf 819741997224149020) (lf 16174817449) (lf 16174817449)) (node (lf 581655) (lf 139650862661696) (lf 581655) (lf 581655)) (node (lf 139104933028021) (lf 8707664924895688933396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155209) (lf 1008898681950502947) (lf 1155209) (lf 1155209)) (node (lf 35737953558569) (lf 927853678659469340) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 9150503894947532996662) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 127555966599272) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080612379) (lf 131954818703472) (lf 2080612379) (lf 2080612379)) (node (lf 106115691421857) (lf 9371765731446508404766) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257863) (lf 9372081019704308629600) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 114360618450986) (lf 3227943) (lf 3227943))) (node (node (lf 127005875314855) (lf 9371720692151699734552) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793800333) (lf 9371864816135868874792) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 10738565132) (lf 132507057627309) (lf 132507057627309)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 9297969744653746339864) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 7527082324569524437036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 12617613324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2885787659) (lf 94568939094044) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 918828887084204060) (lf 64325255864371) (lf 64325255864371)) (node (lf 729113) (lf 136355548954736) (lf 729113) (lf 729113)) (node (lf 17114783975) (lf 765702107344224292) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371210584090) (lf 92369580261406) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 876647) (lf 9150503900445091135552) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 91270471270436) (lf 3252619) (lf 3252619))) (node (node (lf 105014032031887) (lf 1135043456478969976) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893181639) (lf 8855446048566051340318) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 14966833214) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 936853181466918968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 9371810764144247308312) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 9371954890327439704108) (lf 14027448521) (lf 14027448521)) (node (lf 16175194349) (lf 1044938477173276686) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797121270128132100) (lf 138551552344092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 17046683676) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 1008916279774150708) (lf 1827037) (lf 1827037)) (node (lf 136905574121688) (lf 1098969579281874982) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3691175955) (lf 878307492533633076) (lf 3691175955) (lf 3691175955)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1135019269706186828) (lf 1990819) (lf 1990819)) (node (lf 3211535) (lf 1071960076413943844) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079192) (lf 1143997876691763224) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 113260972589096) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 7010501413119470108680) (lf 7449960491) (lf 7449960491)) (node (lf 3244363) (lf 13960183888) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 9150593950447406153752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 123157516910646) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 10738630676) (lf 8389566579) (lf 8389566579))) (node (node (lf 13892706439) (lf 1008913529518686238) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841239) (lf 927847081589604380) (lf 105015642841239) (lf 105015642841239)) (node (lf 8389402717) (lf 8855301946572114755638) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756268) (lf 1098976176351641650) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10330428896601853558792) (lf 918841539252813888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1144019871287656606) (lf 8855247890182446678046) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443613413) (lf 9150666036628746534988) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 801734195918815274) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499013) (lf 6715371531134182948888) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 8855301938875533361192) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 9002677717688710758412) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 9003074071839315427408) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740061028098481635332) (lf 878301993096364056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1008893184392282140) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 16913072252) (lf 1827033) (lf 1827033)) (node (lf 1135043461982863540) (lf 882786895388934164) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1712269) (lf 1080956280485314600) (lf 1712269) (lf 1712269)) (node (lf 66524279136297) (lf 1135019264605519900) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 1062953976402378814) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 139651400097918) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 8855301933377975222302) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9372081032898448162936) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 855781789896474674) (lf 3195179) (lf 3195179))) (node (node (lf 8486322021408760414342) (lf 13423018008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117504253868195217548) (lf 9372026945722454507560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 90169349013516) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 7527091320773662916632) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092016033906830) (lf 9371756731943835041836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 9003074034455920082956) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5033517067) (lf 98966985670684) (lf 5033517067) (lf 5033517067)) (node (lf 31339638464533) (lf 1116987273641295900) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 139654620758136) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 936838893184614436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3557007381) (lf 15033172003) (lf 3557007381) (lf 3557007381)) (node (lf 1414197356559417370) (lf 8855193846986918133790) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1925349) (lf 9150593972437638709312) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 801730897383931940) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843072142) (lf 711652306021744664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 9298239963929923944478) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 720654014831771656) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 1099008059235991608) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 11611234445) (lf 1080973871933161496) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 100067638165556) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 738678309751390228) (lf 16175177961) (lf 16175177961))) (node (node (lf 11610988677) (lf 13087522846) (lf 11610988677) (lf 11610988677)) (node (lf 846776247694688404) (lf 1116991671687872540) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 1144024268595511348) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 103365502828586) (lf 1024123) (lf 1024123))) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 113260301500446) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258181) (lf 1117005970708299854) (lf 7047258181) (lf 7047258181)) (node (lf 3358995) (lf 104464611000356) (lf 3358995) (lf 3358995))) (node (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 139649252048936) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 9127264264) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 1071986466303623276) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 734173610880778264) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 9298239960631389061144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531274456746983444) (lf 139650191573046) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 8389566565) (lf 9002749779680795328532) (lf 8389566565) (lf 8389566565))) (node (node (lf 1171597) (lf 1134996726899245086) (lf 1171597) (lf 1171597)) (node (lf 1107989974220161174) (lf 1135012667535654940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761885) (lf 918844287360794678) (lf 761885) (lf 761885)) (node (lf 1711436585663037532) (lf 114359947362360) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88520954912905) (lf 1116999922857476160) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 9372081008709192351820) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 97867943788586) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 927851485676027944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 765699906978791436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359067) (lf 130857722298476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261111943) (lf 918841536568459288) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031301390908245950482) (lf 1144001175226662940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023635) (lf 131955086458956) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 9932570644) (lf 2023543) (lf 2023543))) (node (node (lf 1712289) (lf 13087637548) (lf 1712289) (lf 1712289)) (node (lf 66524816023605) (lf 1135020364117164060) (lf 66524816023605) (lf 66524816023605)) (node (lf 12986944728738600517712) (lf 9298276005921082507318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889967) (lf 13154648132) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1279072873654468628) (lf 1135019269370642508) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 918844285750181918) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1004407179904008204) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 855787295239290930) (lf 3457325) (lf 3457325))) (node (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 100067101294636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 846770197829599244) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 128654404575394) (lf 9371765728147973521432) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192783) (lf 918844286689706028) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 747685508603494414) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476885643) (lf 105564055535644) (lf 11476885643) (lf 11476885643)) (node (lf 11363446580124630417428) (lf 12885426204) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564270233) (lf 8264961099116549947444) (lf 14564270233) (lf 14564270233)) (node (lf 113643491687329514818043960) (lf 11007164452) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810731505810817156) (lf 16107462768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139101174472877) (lf 6715389548831227346974) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 9372026958916594040896) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 97867541135396) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954585) (lf 810731499300290584) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035209) (lf 9372080983420424912926) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 765699906710355976) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522881) (lf 1062953978281427006) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884139) (lf 8265060162915189489688) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948557) (lf 123157382692916) (lf 16174948557) (lf 16174948557)) (node (lf 7852679219) (lf 87970862792724) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 878301993499017246) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 918834384642424860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 9150593965840568942644) (lf 1728667) (lf 1728667)) (node (lf 17114833147) (lf 1098971778305130538) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546515) (lf 918841538581725238) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 138549069316126) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1117015866312949856) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 130852890460196) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 7600770210677578252312) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 8855247895680004816936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 8560145008904202862600) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 16376103028) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (node (lf 1581229) (lf 9372080980121890029592) (lf 1581229) (lf 1581229)) (node (lf 974937) (lf 123158187999296) (lf 974937) (lf 974937)) (node (lf 139104933028083) (lf 765693304271880212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319055) (lf 11275624488) (lf 1319055) (lf 1319055)) (node (lf 35737953558581) (lf 131954818023452) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 1117002670965456950) (lf 15101305037) (lf 15101305037)) (node (lf 139104664395965) (lf 1310776) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972861642219094152) (lf 1144021520621748288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 21475369022) (lf 8264961087021922041886) (lf 21475369022) (lf 21475369022)) (node (lf 7047274535) (lf 9298240000213807661152) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 936852087995236394) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192706764834) (lf 7527046284777389129752) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306155323589) (lf 1144024267790204968) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 882793497290637324) (lf 139104127639725) (lf 139104127639725)) (lf 3539291))) (node (node (node (lf 92919001325701) (lf 1080971123154092056) (lf 92919001325701) (lf 92919001325701)) (node (lf 819754100241744018) (lf 864783491727163420) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826967) (lf 123159127523406) (lf 1826967) (lf 1826967)) (node (lf 8523800679) (lf 104463537258516) (lf 8523800679) (lf 8523800679))) (node (node (lf 10109040946669330530323) (lf 918841537910636588) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 35737953443865) (lf 1135030259721961500) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622460577) (lf 1008916280579457088) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443547838) (lf 13959954512) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302559) (lf 1135030262339436640) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1117002669354844190) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004648) (lf 1826976) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391797) (lf 104465550524466) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 6715425574329711493144) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 113261241024556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 97865930522636) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3309929))))) (node (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8264952076524132401176) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967695) (lf 139649520484396) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1044938477039058956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 110512261243017) (lf 107212987154460) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 11543085084) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 130851816718356) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641436780481642561560) (lf 1135043453861691420) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1013431976446263456) (lf 7600977398250670227520) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3187075) (lf 15839002732) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 1135039060579942512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026932878448541828) (lf 9298077834343338311710) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915945) (lf 1728700) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178809) (lf 129754989428792) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 8855301930079440338968) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 8855355984270085161004) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792527921232) (lf 846767998940528654) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 42334217805837) (lf 131952334995484) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 16107044892) (lf 99517816152213) (lf 99517816152213)) (node (lf 614427) (lf 9150449850652492824628) (lf 614427) (lf 614427)) (node (lf 136905708437720) (lf 936839992696242214) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 138551150149804) (lf 9150359766565317345310) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 1008918480139583564) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 936852087592583204) (lf 3293453) (lf 3293453))) (node (node (lf 15100813465) (lf 1080947480969052184) (lf 15100813465) (lf 15100813465)) (node (lf 8560262142083443769480) (lf 105564391079976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1062937482117349384) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 1044949475376562256) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 9298086838244058185752) (lf 12684992653) (lf 12684992653)) (node (lf 8855446076609906966728) (lf 105565330604086) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9224480056519836713138) (lf 1062937482922655764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480971) (lf 918823944785068062) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 1144014369366392860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 900825490804703286) (lf 1810525) (lf 1810525)) (node (lf 1144052860663513322) (lf 936846589766008882) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 6715326495144419672198) (lf 1144021519950659638) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 7527082316872943042590) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 1144050658216755320) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 1062952877293404198) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044026257412) (lf 9371657641756916432920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 900825489865179176) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 6567707499954620760076) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424597) (lf 8707800059272789360708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061028098481635332) (lf 819738698689306648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1974441) (lf 864777994168942620) (lf 1974441) (lf 1974441)) (node (lf 974871) (lf 13691846732) (lf 974871) (lf 974871)) (node (lf 136905641205941) (lf 9002812830075578630164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026907785) (lf 1008898686447255592) (lf 14026907785) (lf 14026907785)) (node (lf 35737953558553) (lf 1008918473160097820) (lf 35737953558553) (lf 35737953558553)) (node (lf 1040479) (lf 9298077847537477845046) (lf 1040479) (lf 1040479)) (node (lf 1139544861982818492) (lf 129754989854828) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 237595) (lf 136352864952440) (lf 237595) (lf 237595)) (node (lf 12953575585) (lf 900825489194090526) (lf 12953575585) (lf 12953575585)) (node (lf 15638257831) (lf 9298276037806919712880) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 129753781469226) (lf 3309863) (lf 3309863))) (node (node (lf 819747502366670982) (lf 98966247473176) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130305886822541) (lf 9150593959243499175976) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 6567779557548658819084) (lf 139104127590605) (lf 139104127590605)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 9371756720948718764056) (lf 11342749833) (lf 11342749833)) (node (lf 8191291231262545068174) (lf 8264952087519248678956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374758) (lf 107761535320076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5033271307) (lf 107213926793244) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 927836086473162780) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 138554572243056) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 90170691354660) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946361877) (lf 1638563) (lf 1946361877) (lf 1946361877)) (node (lf 1414197357364789290) (lf 6641584558137745408030) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 942183) (lf 9298077853035035983936) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 6567806592340562624548) (lf 3293443) (lf 3293443))) (node (node (lf 8191075032088930599054) (lf 1135043458626453624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893165191) (lf 9298167906335885885470) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899561) (lf 720652915320127496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 12751192120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1351139264859242508) (lf 918844285347528728) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 132506252353743) (lf 9150666019036560490540) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1062952875682791438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017453136196747268) (lf 139648916504604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460773) (lf 819754091852234780) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 1080973873812209716) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 11141382182) (lf 2056315) (lf 2056315))) (node (node (lf 2080563207) (lf 1008905283517022260) (lf 2080563207) (lf 2080563207)) (node (lf 4362592287) (lf 105563719991326) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1144026468960944204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 1098981674178215972) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 7181295691) (lf 123156577386536) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891)) (node (lf 3375437) (lf 1062977068025610344) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617319431) (lf 107212987195422) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 9298167903037351002136) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852498965) (lf 131953610063926) (lf 7852498965) (lf 7852498965)) (node (lf 8389599349) (lf 6567779561946705330196) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892837519) (lf 1080953531370700830) (lf 13892837519) (lf 13892837519)) (node (lf 135802505322675) (lf 1008911876090232860) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510321693) (lf 9150449851752004452406) (lf 6510321693) (lf 6510321693)) (node (lf 1711436586065756252) (lf 11946688562) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863194270) (lf 9150395795362336374814) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906676933) (lf 9298239989218691383372) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 846774597889441834) (lf 3408159) (lf 3408159))) (node (node (lf 6641602578041397330052) (lf 7084306412609045069848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162573) (lf 9150449844055423057960) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 81373255860236) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 129756331606096) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10268778631) (lf 878307490654584856) (lf 10268778631) (lf 10268778631)) (node (lf 3691421747) (lf 1080950779503951900) (lf 3691421747) (lf 3691421747)) (node (lf 1777863) (lf 17047289982) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498612) (lf 936830091722686484) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1319049) (lf 1116999921246863400) (lf 1319049) (lf 1319049)) (node (lf 66524279136281) (lf 1144026463994478620) (lf 66524279136281) (lf 66524279136281)) (node (lf 2089183) (lf 9298167919530025418806) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1071961175657136190) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86871821664394) (lf 1008918479804039244) (lf 86871821664394) (lf 86871821664394)) (node (lf 565315) (lf 9150449838557864919070) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 116011094343692) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 1062947375842525234) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981061849222) (lf 112160387203096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 9298275998224501112872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 846767998806310924) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 8264961083723387158552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 900819992575393836) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 107214463729692) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1144008871808172060) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950553) (lf 139654889193596) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 1044925284241702948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83417800140907063963435012) (lf 15033720928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532353863706) (lf 9297915704756752678942) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1990885) (lf 9298167925027583557696) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 846774597486788644) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 756688302966538264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 9372026940224896368670) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 720657313366704136) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 15838576696) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 1117002668952191000) (lf 15906218155) (lf 15906218155)) (node (lf 14027432137) (lf 105565196386356) (lf 14027432137) (lf 14027432137)) (node (lf 16175177937) (lf 747685509006147604) (lf 16175177937) (lf 16175177937))) (node (node (lf 13758472325) (lf 810737553727979550) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675319574692) (lf 1144013269854748700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 8855355988668131672116) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 882798996190953514) (lf 1040507) (lf 1040507))) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258149) (lf 1135020369217814606) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 114360215797796) (lf 3195157) (lf 3195157))) (node (node (lf 1351843) (lf 6715326495137909162008) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 6715425583125804515368) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 936852085713534984) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 1099008064067895404) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 878288798956634136) (lf 11208302727) (lf 11208302727)) (node (lf 12953428137) (lf 9372026936926361485336) (lf 12953428137) (lf 12953428137)) (node (lf 1531287651155116052) (lf 13423345728) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805698697) (lf 1135014319085289502) (lf 10805698697) (lf 10805698697)) (node (lf 1107986125593821334) (lf 1144019866924613660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 927851486615552054) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 127554087092280) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 720660063086346376) (lf 1135012670153392192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028280) (lf 900819991635869726) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 9372026966613175435342) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 1098971775351849002) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 6641602569237720039448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 1008916278968844328) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 801728703997820940) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 134156257230956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778629) (lf 1008913529116033048) (lf 10268778629) (lf 10268778629)) (node (lf 100617462112403) (lf 11274616860) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728663) (lf 136353133035596) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 1062952876085444628) (lf 8523817079) (lf 8523817079))) (node (node (lf 936836692953890952) (lf 810742501865848876) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 31339638497305) (lf 1144027563506122780) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348696) (lf 9372080996614564446262) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578889919) (lf 1044949473497514064) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1279072873654468620) (lf 1144026468625399884) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 927851485004939294) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 950349691261059092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 1062952878098710578) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 136349643374616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 105564659515436) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 93467883945996) (lf 1957999) (lf 1957999)) (lf 3178857)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 1053936882281627786) (lf 900825488791437336) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192781) (lf 1008916279237279788) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1098966279539032078) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 107215269134364) (lf 13624500363) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 1638428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711884953) (lf 9150404814656219037748) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543862660726840) (lf 765703206855852070) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 83572884127876) (lf 16107724912) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100905971885) (lf 900814494077648926) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990887) (lf 9298276011418640646208) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 103365099323428) (lf 3326217) (lf 3326217))) (node (node (lf 12953329823) (lf 819738698689249304) (lf 12953329823) (lf 12953329823)) (node (lf 8560262142083443769540) (lf 94569274638376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 801728703729385480) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 12752224318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 8855355973274968883224) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 131953475846196) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986896947) (lf 103364831641620) (lf 7986896947) (lf 7986896947))) (node (node (lf 43432789794823) (lf 864780749256523806) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 927841584031383580) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 9371954894725486215220) (lf 2056395) (lf 2056395)) (node (lf 16980599027) (lf 11409817642) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 139648580960286) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 1144037464077221984) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 134151425392676) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 9150395800859894513704) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 114358336749576) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 107764890763326) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (node (lf 16174817453) (lf 774706000279355420) (lf 16174817453) (lf 16174817453)) (node (lf 729111) (lf 131954281152576) (lf 729111) (lf 729111)) (node (lf 136905641320629) (lf 9002776801278559600660) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14027071631) (lf 810740302842593320) (lf 14027071631) (lf 14027071631)) (node (lf 31339772813353) (lf 136352864600092) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1135017069474971702) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 104466222415934) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972865490711134344) (lf 112163609403468) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926223028280) (lf 8855256897381701435422) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927719) (lf 9372026976508780085344) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 1044938479052324906) (lf 3326245) (lf 3326245))) (node (node (lf 10847144904496058220550) (lf 8264916047727113371672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 8855355982071061905448) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 1044923083876270092) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 1116999920173121560) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089971177462849698) (lf 109962437394460) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023623) (lf 131955220676686) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 8707800032884510294036) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1144037459110920220) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714764496) (lf 1080973874617516096) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555359906676926) (lf 1062977066146562152) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 1135030264486920288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 1135017067864358942) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196226605860044840) (lf 950357388916310052) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506485) (lf 9003074055346641010738) (lf 3506485) (lf 3506485))) (node (node (lf 31338833158153) (lf 7084360455804573614104) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 123156845821996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 103363488710668) (lf 140203907735787) (lf 140203907735787)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p31727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea875c44b0d86191a3a8c75121d60d72899c0cf081d44c621383b307d944be09890caa25b1e541ae512b8a8a17ba894c0a302ed449e3f587e8a24b16c4314823aa247040413e5121892243bc27b511f82ce05d288ec1752237425439e511982ca04a484081808e771cec0a851178252432a88ac4df0dc5427e2c5909e8d5b15842a286aca227117c27b511184de3dea887c65f0cce14ba882c68309de197433186bd2209443608790a8a217151c33851098d6a1b3a883c26f1ee9441637d91038bfe180c2975101893e056a87fc2e1059143de27390f6a1fb210c3f050ad89ce42b287dc4f1068243e60a18190a1ef13dc3f08843215b1d3442090aca1eb127c84e50d789ce435a857c4db215d43ce0b680c7031d42ce24690b28f0b1e7c3c250f19fb643be1ad90ed8fd243ae3f5879aa1d3126c2c986aaa1cf1f84872c8431081438e27085e10dc94386273867f066a1bb286fc4e70cfe0cfc37650af866e42ba86ec49109ed436e37690d99082210c3ca835aa1af133484290b7106a117441b87e309ed43560b486b509d204c4137833906221e3441b874f0301434e33f8335216d42ae27590aaa1a30e341d350cf8f7a1b3a866c8371069432e274832f02d20602864c8390f8e115a863c7e31fb543163e487eb107a1b3a861c6cf21831ef47ed50a7893e429a3e3c8290f8d42fe26a90bd891242ee22b90b9a00a3f6a85bc4e70d62421437690b5906a20dc42250b388ae0544858c7c5106e1cf2857c4e70d62421441a88370e9e2114856c18108ce1bb2855c497212542a622b87c710521d140ba50a78336429609b815aa147158437d50a18d9e13dc3dec7bd1069427e34184ef0b0614bc36285ff0df5427609d815aa1371974331852ea1331fac3a850979ffe05d284ac8370e85424e26f8502a1231fa43f5882ca11f0ccc7f1908d86b6422e3a688430f29422609d868f05a9421e19982e91da5421635886cea10705947f1908182ea41fe3a6907d90861d0283dc16d0321070e01a81c28ec301ac3b0882f0e2d15be2b8856f090941e62de860ea0ef1a3c37e50758a52147402b81eaa0e700fc05d50718a8a167211dc5450be108860dd80970476088211fc5b7012e08fc110506f8ada183a605c09d0989302624d84849743302c60482e517410fd62b685bd07ea07ba836c10f13a941ae2db821ca0d30cbc58d5065837a419282fc5b104a91db62d6875a8a17159c1059024838301440d7850b03be142428681c120be1d6a285c1af0ec21d8c41788310eaa1db40e0850b0eb513f6237847109f9419e2b0860ea0cb040415590268eb7024410c47398e72203c3ad50638936166435450618136087a82fc76b0ea91ea63ef87a887d3410c3aa43db87b60fa426245d58b56175282ec2350441416e04680aea0b30cbc1968b40a0af022c05450558a8e167a356c6290b3d1a9635284710d59414e2d885ee8e4720c4391505189c21b8a827c76f0e1a408a382c70500051c263848002903b207441887f8870f0dcc1f38386a09b06dc02282ad03ad412e1f183d709891dde41787768ef312fc1f846e78ef220843b746e18dc212cc373504986e60e1a823c061090941162b0859ea05715842ce481f901e207a126c1b7008209340e747078b5606cc383502580b607aa383c08d07a21c1a404c1b720491c1e2e988010e0e40aa389c7131011410e41787608ecb20042e9470d8e1a1d9202ec37500ba102c2b58390a08317b481fc5b30b6a131281ec1b70aaa19040eb8009050140ee3b188310ed940c610381b72076074c2898515206140ee002800703d6147410f50398b6e087a3c3c777105e1e1a81bc76b0e4140d61b980490aae0e0a819c3730092155c1c2476b905e1daa818c1eb07eb003c10f43ef87ea12c41f7502f876e0fc2393c7df0e4d40b639287a590421e92815c76b043140a60db80490aae074a3acc8050b8320843ac409f8b82027c11050278c820a0a812c5550c820a0c00481d68fe71c343f985108beb16f410f45f38be614542fa5023836601440ef502190861d3280fc641055219ba4e6c2ff05d20c044e6501d809e15740ef501b9a0228dc1798cb0a033026c2db8222a02f19dc34f901586be404e41388290f3113f627584fd0df612fc206501196262df42bb8b7a8b4b13ac24a84410a01168e2d285130b45403e27584970a053fe62768ff89aeb16f43084d739ae635d4242500d8b7e087a805d00b0c190ea60b6802087470ea423783a2a01716ec2dc84c4a01312740ae5007893a057a802c7e30b0320dc3e2457f8b0214242bf500382e640063e388290e893ffe3a187bd906e1f8a38ac7150f79118623384610dd93ff6276838d076610942074ffb89d610a47fcc38d08253fde1c684eb0852103a7fac4eb086a137427f4ff38c8a0a0a30ac5bd0445184e30a851d0c251cee3a688430e753fc6347834e9fdf127c0af4fed8dda3fae3a887eb109505860b3831082af058423981569fd315642d685fc9fcf04f40b581969fcb151c2cd45e785ea0d6a2edc5db0bce14ba7f1c4e902ca3f7a7f0c26f05910a7e137829e9fbf0ccc7ec4fdd8c3a186c7d74fdb89c6122426484f6943328647ed8ccf05c2329a50cca2914320b745054fdb85e60b9c64f4fd9826206026f5c101050136be0d781c29b2336bc01780291b2136be6f580251b5d) (ReplayFast.packedGroup 6 0x30b46078c19066245b43c688370f2e0d5a5d0cb9f05e22e8260ac5932416133c9068743182a306c08a9083165204dc0cc80831fdd47ee1788f8a8e7f1cfc414879906b547e617282fd13ae485c4ec474386621d0a834cb9f17ee1b9c83491fb17fd41a661282e505e2122431f8c1b242e3052612cc250e86301a612c33118491d0e35b863f08ba436a373cbf7173e1d0c3738bf920d248ba615d1f506ad1b9e24386e7092a12748fc8c2b09c6133c31f8c3313ca45dc087921b8fda448688f874b8f3e1d2a373c6e723f2309487c8c22829b1354087814d2236447a373c48709321b9c60f474397ee2e7c9129121245e1d0c834cc030d7a41a483b921a8e87489c8fc8743185730b487c8c2a8e8747e43a189e31866124431f4743899e138c8bb90f90fc6279441b874323bf043c88f5121973e2fdc89091df20d2308a8efd1fb183d44865cf8bf722421af483b91df22e22ffa8efd21b184544865cf8bf7244a448460f917189be45c2890d1f923be278c6198331224148965fb8b9f17f24894916922fa44e2ffa916d069180548ae2eb852ea0d3138c17f91770fd21fac3cd906906b548968e98bff17ee2fe491286bd20ee2e7c90d8c02a45304dc0cc808302b1486e27191770fd21fac3cd921b065a2fd2912cb9f244a489e26f9180a44b48a417f9225244e0bfc271848f22ee1fa43f5879b0c7e0d6c1978b28a45330ac61984890c7d489617f9225244f43e4616522589c645dc3f188370e86133c09b819901060564911c109223d4886158815aa43f19843349102a1f3139c87c51fb89d6137c8fd50f98d6e43e2420c84309ce2104376521d89d6424a90dd1f31805477e612848f0c7d1b9e603863f82ce133c27186b7066213dc3f087e30fd2210c41b87eb0f1621043a1879b06220c4c87086ed0dde447c0bb91df036a03ec31f85ad011a08643738274a123424434f52198bc21b8290bc687242b199435352138d6e139c19d867f0dd9484626786b702ce0cf487bd0f708be11747f6520f86421b82906c6870d5545b635b833b22d9482e33286a4a2e313ac0d09170a413123c35b833d21ed44ce278838d085a44ca903c2ed0cf21a7a83bc4f1068e41da902c4f10c0e033c37d847f22cd480e05b8020a403043426a91ff8ca642ca8fec4eb23f7111427f51f985fe0bf44f151f7821e42ca3a6c4e906be1e543cc884310521d34413818108ce1a7a8fad0950f2d47ce17f835e984315dc61051f1834e1692854c4d5215147be172835ea3db127c35351eb836e0ada8f4c1152151479e34186a6a3cb04540ba51d9856e476415c51e38ef61c3e00187df0e1d4786267816522ab13a48aa51df85e20d6a2fac1bb0be9477681483a29fb313a419f8fd8a3b708146d851d9808a074a8e5c48102b120ae34f85f9239620aa3e4c7eb0f91475e2d18f02a3ab13ac24c81a70a05275e17e82f113ad1ede42187b6a3a7137c81cc4eb033a12642814153837640e20a6c15308be05328e8c683220a1a8c875909ea39f12a42508174a39b122c08a865309aa115a8e5c625102b205c40a51c988e6120c35351c789c2178436f51c589c21b7a8e1c4ef0d061bf28e0c10902c605d28bcc48d22f146fe09b84f10332063c0af815b018e04648c651bda2ee46ee3f487eb0f360d828dcc42b1ff146de35a8677235946d60878174a28b13a48a248358d360b4e1698834a3670cbc094835b2116432a8cdc5e7233646c68668796a35f1adc8d6c33d1fdb139c7f651ab88ae46a68c7869aa1b7139c86d51a7821e465a8d2c16722bd468e32486e0a2e7138c26686b122e5468619e8ef08f8b134c3e2519f822a135432990a885a720dc41242d185a2120c169519d8e921fac41e47c58d6219dc245864f0f89466e35a86510d9d3fb67f68180a3331a3c8bdc4ef22f5465e3278456a32b136c249864f221943e633b833121b512b625a84ad21f1464e0419006a32313ac8b847c588ae1f143e488370fd62094422883d0d2e1bac30c86caa31f1604412518d80ee01bc010518b8cee42da850c4e3091e1334850518985921e0e1888783230f20dc3c6478190861e028c2c8250d351f3642187cd08d144be344868d0a5d4236846912ea30712a486f518189d610fc24a84fe8f3b1e7c3ce47bb902e1eea8bfc5e1087a0fc28bec10f0c9e42ca8bdc6bd0df945e608781509fd713a419f8fea9fc319e41718fe0a2ef123c26784f6a2eb138c33c86b7067645ce37690e709ed45c62228504a2df0cb41ad516d84de05828b5c0cf1ff945a62b3859ea2cf10cc20951658d0e1a9a8b1c6b121bd458626e843909fd45762c5915d0a5d457e0868174a2bb175c36086dea15b152c0e8507d82ca1ac419e817520fa42b28add07d10814566278834120f601540ca507b89e20d0487d907b02d600827f5c6b11fd63f6286ec4cf21b9455e13682d4a2271e543cd88430fd61d343f491130301455686e81290fda06043a9c79f0ea5454e7688ee9052e3a428a8c4dd087614028a7c0830b3d453626186e2a297133c24890dd02a21f948a4c8290e7d451e2e48fd69fd73fac86f5145a11a06028a1c837106a1b428a0c6b1227944fe3ca879b10861fac3a687e90302128c27b513d866a4364870512189ce133c890513b89de0d140c884c30df943f687e874ca273101c30851378d8a1b0c2975135802e)) (q (ReplayFast.packedGroup 6 0x4a4e17d81512523119c34d528f8bf21baa8d4c47f0d55191e8e68653235109e634582790c8d4a3625286eaa51712a43765183a04243948c18fd887730ee4300840ca51321148669166984b124c17d8c24a50f1ac4942c6770dd51c461d383a307120de4388858108a54a0e00b811ca503151c7f2927f8a3e19aa083c13f020d49f604d85f4a4f71adc93cc6770dd949de1c6840ea4eb19dc8b952738a9a17ba938c4970a0d430e0a290c2a4df125c27f526d8992193c7ed900508a549ae26784f702ca1f84810817ea4d3439c27b526788aa16043f184f68e2b1c5440c526581fe063a931c67724c31ac4376525fa39e1b3a339c8390d9d041e13b81068cdb19cc28b866ca30b123432784d308ae42cc2c084672309497635b83391fd9496e25383fea41304f408351e98ada07ba8bbc6bd0dfd1f5e38787d6a2eb1a3c37e516789b644228afd0b1029d4576024855703ad456635e86faa2970eb41fe513f899e495288cc7b707f9444e1d9840e81631d7439380b0a21b0e341cf4059828a016424250c3827e008285ec58322b941f624f922aa0f713548f4506b828641ea834c14322b1417626690c2a03b136c83e484389c6452a41bc4e3227d20c62749118905f1354886482989c6444a413c16920d120860b49208902f132485e4811891e45d2407c4db22bd1c1e115870690170b7414f480389da459a0e1c54303851ffe26d90848feb138c8bb47f1837241aa3f7c1bb20d51fae0dd905c8eb706c43ad43f583760fd23cfc1fd2039060e274818289f7138c27d4275836a09d20efc1b103bd07760d881dc843306cc10c437b86de0dea0e3c1af038d0ffe27283fe89f3138c27c46ed89ce1bb20c3c4e9030d05fe274817e830b13a40c246ef89ce1bba375c4e70dd51bce27386f28807139420143fd89ca0ff2200c4e5080107160d781c48f231e7c3c847d18fd61f4239ac7eb0e691d263f587488e172084385471b90421c6a3eac8310fa91c2641887088f4720c43d1473790621cda3abc8310ead1f7e41888028f67205c3d94775902e1dd2234c82908d11f7641488268f5b20dc3d647b1906e1ec23bec8370ef91f3e42187ce81fb210c07e478b90861e2a3c9c79310211f6e3c987fe8f831e4c3e047ab8f261eaa398c7df0e611c763ef871c8f13203c3c44511905e1442382c82f0e091f66417880a8e5720bc39545118fde14423ebc7f50a211f563f8851089571f7425547d38fb212aa3e8c7db09551f3e3ea84aa8f5b1f5c25544698fa211a239ac7d308d11c463e7846887631eb41d840fd8e6a03f2001c71100051c2e3858002a4b319dc8d6c6b702d246b20f0c1b103c1495e098818189d2060292ac49109eb138c27a5253826e0642378c4e70de13f7e2748fdea14713bc851515189d64542906c49f241948a624e9228a4a306ac8c85123837a448a849c4ef21251db60d9876ca0c306ec83050258372409280cc1bb2031407e2aa901ea04f06f481348098552202281ec2a9207940360dd900c9fe706f47f94615837618520ebc1b703ad07560db81d487030dcc1c0438586e60e12323c44b0c8d041e226810683a306dc0e841d3836e074a0e7c1b7039d07b60dc81ec83df06e40f7421b8376086a282c4eb0a09140e27585028a0313ac28044ff89d613fa0f5c1b903d507a60dc81e883cf06e40f343bd86ee0ef21c1c3730705103e276840e8a0f13ac283439186ea0e42111c1bb044508760dd821c843f06ec10f441189da1042206c4ed0819104e2768412882b13b420a470389de1c0a37dc4ef0df51bfe27786fe850706f41414285837a0a12140c1bd050109f60de827c84ff06f413f4deb837a37aa927c13b1fdd06562788194831f13c40c7419189e206420c9c4f103251bf627786fc8e0313bc380523b892a48ea926c6bd2385492e1a19198a1d71a24875423f837608fa285c1b90a15027e0dd809ea06308c48184ff5892a3fd27f3c4f11fcd492636286c30c06427c88786a4832f13c40cb52479e463e4c0fb8f42a48b126c921c5930d45428e34690a2a4831af483b51ff822247fa2ebc5d7225d48fe14c829b1e3d48f68c3874ea1e713c487950c98cae432291dc4eb09ba10d4280523989b6447a8efc65723bd48de0b28feaa46b20f43dac7eb0f69432626d90c8a4671f2441e52318c921a928b0c4eb22c148be2a5859ea45b04ec0ae50c98d9e0454864522b8d061a9c355865f213d437627190dc8d3b463c34e52258b923ee28fcc0c7019600828d3c49309b6469a8efc4db23d113de27184f6a37b0bb433c869aa36f1ad485050ad85a61b3a834c129236d309633b86b109b6194441a86ce982b209434b48fb89d204a40c048f989aa477a3c6c2ff0f1923de0db90ac8c7f18fc13547e989be47523a6c5770e991e3627191bc8e8704240ad46c18d821afc29746e78f361fac3f48fda8c7f1b9c3a18487093e2fdc24b8b9f0936307c31f84870936127c35e847108da1bec26785ff0c06059c47d878d0d4a11c423686310df5216e087911f200211523c6c6492136443442d463f984a0bf431f89e48e872fdc3738743173e1e3435e868309de1bec17886a70cca197433188f711f2440a3c6c6e70e861a0c90a83211f151d0e3738bf7173e41a43c6922f23f21d0c6034ba18bbe48aa3c6d069244e1b9c2c98bf7173e482c9068ba1182a) (ReplayFast.packedGroup 6 0x41eaa01cfff02ed50069258c34a7ff4ffc18e86bd0dfe3c6c778909186123afa7b8c2891d393d467ac82891e253c6e2de821c9e33123c2bb909109ed3c3e99991a49d273b4c1448e929bf7083c0e74df3997a09bc6764de79be6379c11482271bf5379e78c822b1bcd37ce7a88f0f045a37ca78ac0170245393e78a8f711e360a647274f71852e0a547334f159ee2398414d8f14a7ff492c18d86451d9d0f6e2d883db02de065406786108d3b194c34e53fd8aa207429fdc03f024505ee26c80a702f105c60b884a302f54fe60238020a7ef132c27a53f58a42149c30853f38a2a18429c1c1310cf2123c19f93832307460c27b4c139826172c2e48c0c982732ec2e68c12a7e3124c0a847b5875a17e41ea87b50dd54fbe88d92388c8b09fc32286430df905062408141081e0eec01044138826104424084c1032d47e628e859a87534f8c8fc8079a7c606540c98141075101c603c807100414e5e0209396a7db124427b53eb883a4e629f4d31d0301495e239848107490e3e98e9256819b0e3c066840ea7cf149433753a9810a4ea29f2c67f22e548f691e8310a7c705ac09e8190a177132485d5303a6060dea904c16b24114f8634d82d30da94f7e00b821ea7bb13842f586e4853f473408a829ea7b709bc50d53d98af64f5e03593d58e3a1ff2421c12b10854f4e1d684008c8f122c32353d18bc61b929ddc48b233d45b626e93ba8e77043c24681650e753f868b69187108a484a3c1c26f06721e0c7f053cf88621412950d2a10a061cd6238847322751a7e39a869ea79b125422083a6a54312d4259834525424f2e1a286fca79317dc37d53c7892a110428353c58c9e3c229e1c4310c211a76245869d08ad4f060878e4ca3ef135409591f6a77f171436853bd82ca23ea9ddc43b0a094ee62e486b50da14ede24a843f0a0d3f860988fe0a76b14942f853b38ca246da7f0c3391fc14ec63e8883c8e7704c439d9256a75f134c32790c5a18a115a9d6c5c10e494eae24684d30cae4a7c3e3883922111dfe2e786d0853f1dfc14f53a98b2e110c1d153a7899a20429d2c51f0cdd4e8e02293a18aaa075a9cfc33b067a2cb22b2c1290e7623ea1cdc4a109ed0e561cd83950909158e2b2856309094e762648456a73712242468a32a31f463c22b53518a8e4d429ccd37709e94e5e2a8825103ad4e56067818ea72704ac0a853918ca613448d5538fa46642129c6d12709e94e2e33b867919e14e26003821ea70f173c7db5385885e14129c1c4a309423fb23c2c78510991dfe3e4877ea703327c3278ca0a6ff059c26d8176a5cb133c9725363899e4d8c3fa537d8276401a9bdd327073d210e0868842a657043499553798d0e43a29bbc8410fc14dd62c186a4a6e71d243c75005a00a4732863d095218d049627085e107d50486092800902414dc626a921ba4363f6a99bc167266d4dbe8bc934b0e794db60878842a6d7193c34d53698936164c1cf52498d061bf49248700a6cf4cfc7ed536589aa3f6c9b1c7e3212a4b929b0d16726bf43343a751af8cee059409491aea6bb2fdc9a9c1ab26a54d6e24b9164a6b31f3c3a05357821e135419f88308b23137c24b8590a6ab433436740038f56000a9a9ca8726a6275203ac07500414d4e9a78bfea6a31514370534f9fb64d363f1934ba12a23e29a4c5450d494d1e08791a70f961d2c91c53458d6243229a1c64f236d4d060879334a67f1f8c99ed09524714ce608784d526714cee08784d502ca4ce684b90dca66f42540ba5335a4724cce7ff90dca663043c26a833910614ca618d866526521b82997c6410cdd4cb6088932b85c205428c1d1830fc14ca631a86a4a64f00f4824532586ee1312988d31109ed4c8e229932186f20fb298fc60708194c7687e8fda8b231af4341924d0df60d948f386ab0dca198c32e85610b214c6e32b9108a6331a1c8f383430d561bf43808667262f158489b53158dfa1c048f386ab0d8a1b0c2b085470a5d4c4e7ed9311867205a43f0902124ad4c3e0b4833d0d6e43da986c04103ad16462d8852e86fb16441be839ea61716643555309868644dc37e52a582d24a92983c5c915194c160e9800503d54c0e3d5875ea603182c304852e9fb305947ec43ff8f6e0ffa97fc16503014bf61c88484a5f7045473d525d8262497297cc8330d951ed63da884aa5ef114c97ad18f0d2d1cd639a882ca5e7154c1c0479186221e4441f52f1a5ca3ffc27b52efa24e13da976c10902b94bae09d815ea5d30e34206525fa12a433492f52e7894a0f52972c16502e9177e41e912709f1175e2ef85d6a5c70eb43e752e18906056a96fc59524154b762a98384a5b7127c96cc5950d554b5e0668020a5ab165435252d3870a153c1f852d18d2a3b623b2c5110ec916a62d487cea59f1a0c35552cd8fee15e2889c0bd22254b2e851859ea59302040ab52c78d7a4b1634186faa58702040af52c188de12040ae52bf8cfe498295ec58f0a5d4aee24f815ca573155c82452b78906057a95ac7bb0fcd4ace09b815ea56310648a552af882e13d2956c33902d2495a955c3a106f21152954c5b10be14a9e1a38190a54b0cf447d52a3a4661b2a950c4830321457e8af8456a53f134c088865708ad4a7625f83f2a5371a3c1a38702a4bb05a492e52998d624a3e33b928ea52f192435350b3822242ca94ac6c10989))) (q (q (ReplayFast.packedGroup 6 0x86a953c49723cd4a7e0a192a68387123494f41af835e070a3f8c2370fe153f611b87ee8f8b139c3e254138932504a950c1a325414e8e15993a2a9f7137c93752798d6e0cc493c517d89b645f2a17c13b285d53e6174908ea9ef122ca7645918b2242aaa7ac11526c9532e188878f230e426442294caa9e71d440c146898d1a1a2489b91030dfd53c627486b502d21f3a41ac677106a4212a77c2bd056a190433554eda3be12a486454eb833204dc0af90f3231953a62248375093e1a0c24243fd8d6e0ff2a73c6650dc1240e23882d691fb23f448189750b9a261a49bc6530c9e24da2d0c5210a321684a66859ca75f02042cf50c58cae43129c6d38d1079240624493ae91fb23f42e485cf120123f64b885cb11f91ed620d87b4a9af0ddc29383750a4210c4a6b54e586e60ddc26e843b07d5538e1b983750a42146424a8441073e0e84042859ca9c3125c8a854df8d063ccaa6ec4372981536e91986cca9b31b1c262442b8c9e10aaa6bc60f081939567278e7305123952a6ac60f0829534e10781d2a9a3130c37254cf8bf224a2a66c44329810e961b98375093a0e9292bd257200d38167028f5ca99705a4a64c33d298f1bb4a62c4670301530e006801b0176049621e8124a96313bc224837512c31a3ca58495f882e4da4092895f08322582092c37306ee0492a60c37306ea52fe041849d07414c7e219931ea97b0dcc1bb84e10bc20fca98fc37706ea4c7aa5dc5e3063e1b829b4c37306ea4da2a01c4c92806511aa5cc49f242d52de1088d72a96b059c41754b3893e11241ba8687296304ec24254afa27e3ffc8d254ad82860b62a15c2370be14fc608a84d521054c5633292a3893e479a3f5c0970fd5443618093f0877703241dd840e8b6750ac2f685b30df510ae26992a308ad0c3e215910c861b0c3c254830ca57b161c95e482f891a20ba36ac4970d064c52366c6cd09421b52a55c499212552a686e90e7a1ce484aa53c38507d55296002800701a1528e49289270a5d4c162b382070a964c12a50c21103a511f623e846d2585362e10d821d000e362a3cfc1b10f3d35f60748d7c9b1b0d5427784f1069e3632a3fc00b01753636a3f8d8ca83f0104a0f4d8b8a2a074a6c1c097043535ce2a5847b8082074a23ccd8308f211ec23e846d1b1635caa4fc56703d15276007821ea937152c109803b03a552663ae871d00cd525e38e875ca92b14742f854938e56030a6c5c22d1b1507b62b381eca9230ce45b9548f85960aea383c53b0e0d52362d58218a9172cf49088aaaa91317e464154878ada07a2a42c05b03cd520e2d385d2a9030cdc19f8c46a8ff13bc278947d865e0cc459f544d89de13c4a268b3f067231527f4c3f91fd151ee5309479a61e2ab2a35c56728d5015e02b81eaa8ef015ca3ac56703d551ce2fc8baca8e3410ca29525d8cfe4972a37c3e928a551b69d680a8a8d707ac00a852ea8d313249875467965e0cf46325465865e1adc26690f6a8c70d3c16a5461809e513aa2fc20900ae51762b681eaa8b7024410c5459809e0782a2bc5ad04310e1e2a78043070d51562ac857aa8a70144a275451976a0cf4586544f8abe077aa26c4f1273d512e30b942aa893026c30a417382ca133c0b95447891213eaa22c67f091245caa21c57b28831f6c3b4543f8ada4092a1ec4990a053cce24f86aa9b7b0a547974dad9806127c4ea42c7858e08040ff8dbc858f3ccc1028dac858b0b1c23382c4a05b00c41bd902d015550ee0148daea273018402d840e8eb314f4a1c87590ba518ae2d8856d0c5644e2a1cc02f1b5d50de03594358f561c7aa19c0f30a0d50c624c81a722a150be24c81a902b50a063208280a85b106c693542b8b6217b2a0cce4d1d3a0a5476e529589c24a529ffc3990a9200f41c252b58a8a15343514f6181fe02640104c4ba426312a7a7c1430682067c0ca43fd883a17e47a786eb08ba118c27a92b507f93d3e424884b0f76449c1fe845b09e93c4626790ef09ed175e01e854907320e0a11cc239008202ea1edd17b0d124ffc1ed85d7003e506492582851ef51f9e40a87e69bf3138482443db84ba23cc13481bb27fe06f429481b7003a006428d941922f61a3423a84830d7a1bfc2778df91e221b942f880e907b53c46005801909c202ea6facadd0aee29fa2ebc5d727fe50ac1b54c21973e30846114645881e18422ebcdf50a2a4ffc8bd868d08fe1af437f86450bae153437184b11e223d826fccf171e9e089c6fc4f61a7fe19142a88f61282b50547984e059e4e089c7025407857a407e08082849ec31af411294069bcf03d47754645844a1454a0c93ff0d7a1bfc92586e50dc212c433485551ec23c6c3228de69ec345ec346847f0d7a1bfc1348f11a85218426fad41927fe45ec35e86ff249a44bc2d885bd0dc2407c1b580e9285637a67b08f111bea08a46f44f1184563c427b0ce091e56089c7b0542b86aa09740d2935ca03f407c7bd542981aa03b42075427800e005c08f5425800a004408f54238c5241c2a10c16f0989507e2a881d2a83350649ff8f9ea8334ffca0c941d86123d8aa0dc19b0321506635e86ff04ba3c6a78cc2ed1e31505e11b8f1aa82b38341138f62a82706a490e54118aaa0742a07d3510b393c461168f10a81b01040e7540b821e282aa04c26f1ee5501e78d86fea7ff0da49ff540582ce) (ReplayFast.packedGroup 6 0x1f8c84a95e1223e0bfc08492c91765578e05980f6ab93567c3a195c913f157861978f10ab931fd43f09021222d567e55587438e861ba419b8ef106aa05f41a754cb82d2532aa7cc48b0c9e42a2948c43d07dd46c6acf835a8e871d0caf091b12bc653e462651b1abc21d0c64591b12b8a57843a195e32b924a4417f92c9175d4a460b28ed12bd20cac8a2835b0f321f743279290abd3422415295e8abc75784af155e98c9e3b6aaf3c0a713b157961808360abc71d0c55251b1abae1d0c8d889a52bc3123c38a95878fda45f63ce917ca3631d0c32791b70c9e0d54ac391b122cd577e3e8878eab8f571c3d6556984da0aea618cf091e061a5476e47b38b9230c23a1c7b30932193c2699109106620f481087c921961d0cab455c98212572484a879722f9568624c95c08f671eccad08845219a577626995db8c9e44223d9d16d0f6545f6197835c8f671ecc4fd8aad060204a48be55d98b961b323d9c7b32baf0c0476e47b3933605948ca87b28ea31d440c047b393de136c76e83010f66575a973c4fd0c0e10bc25884b3081a11fc37d47b3a76e1114ae0850508e212cc37d860714620eb4a7888330c9e56923a3c7470e961ecc41f92e6abaf4ee476e830113e957562478714ab930594ae455d389a655a2991c7c907564c8aae8c0b907dd573e2699108ab9b34a42bb8bd28e87049c3a155cb8602279aae4c4db02e91c5626684f68bcf194c2f346258c4a1c54201529188be4a42acfd59f2289571e1e486d0ab8b0d54252c3231dd50f4e26b86d1094a0f4aae1d19d02ed567e3cc845f2b3d57062228506ab77122c32995baab7f2a6408789e6ab7b172457c55bb82ca41eaadcc2e905ea0c044fe55b787963beaadac2f90d31116e1d6845aab6715dc5e355b1998e0bb45e3442b821210aaad7c48b09a2114aad6c465030156ae35e83490df954761c6842d2a39436686c9278ab5304ec043c0872011569e1a68ef0ab4b135c88455a38cd2198429745e785ea05a419785e708be45122f3c32f02d20bd42f391452b3e1e6297bc48b25ed405638687248d3315dc34c469ba02a1a6aad0c33724c5567e3ee9290a7730cbc9dc550daa1a1b32acec5130c21566e329864f19854dee24a838d08520e82868c429071a12549bd90d0ab331c8c38c44fd8c0e10bc9c284fd09fd565e34786faab2b0eb497c50c582224312ac9c67905d21a6aac8c5450b35563e174958d82624512ac5c3ad22311dfe26b877e8ec31e7c0278760ab13193c367514386b645143cb84a92285561e1978a24ab0b0cbc62e5583860246ca3c8c791221155862899560a9b314ac293837729b1560628c85210b35535629083750a4e0ddca6a557f8a36148c2ce557d80ae057a8d5c48b235555ee16c82d10d160a0a95cc049257155e688c8844a81f428ca075577808a0752a03c54d28550c5e1ce85a2836b06cc0da8316856f501c15b557582020a0aab9d25d193955c60f381e900be15baab7c1eb00be0b529dac517276955b62e68f06aad709b418a4bbb8aee2eeaab4c48b232d10ae35a842aaacf153c2da85ecaacb0bbc65155638be63c1aab0c51d0bd930c62e78c30aabb11c423982d483c711cc23882d72a42078a8bac34322e93b66aae8ed8aabf1454292866a99e719e4679447b8aaa090c23d555d9c8e052c6d3555b878a1f3aaabc2450be504fe16882d9027e0a0aaa5c04320910b3eaab954a859b0b3c1668484aab31a3c38052f98d6a53c497c446d88da1312aabc5170a4a17b2aaac41927ed554e2c09196aaa315440eb52d781924b5aaa7c55503a9553619e8c8aaa97153433555498d7a1b92aa3c67723594e4617d939083c7078c0105545906643948b155438f7a4422aa0c66d1ce554fe0df8f308eff1ad43bf553d867a49eaa9dc34306d533ce33b8cf2aa73123c27b87e50fba45249495537819e064aa9ac0bd082954ce1c683baaa63173c36651ff85f647fa9f3c51527cd0ad60db82b4a7930b4c34c51ad825246b28ffd39108ce47fa9dcc4d7277246c68d8835ca1a3125421490d0a02f19d49e44fcd866e54bc22f90169f8f3f3473f84511f8d4b9e36884a125cd47fe26891feaa5f19dc1afc33706be45143ca84a9108101d624a8429071a0e7c1d3803d00e954b6328952b8b921b32a94c64f0ca632a2a93c37508921212a92d0710a8a5252970c47125c1548e9fe81d10aaa1b7aa90c1bd03720b5aa8fc47508960a0c16b49038276240c0af51cb88de472a7c8cf991cea11447c845a1810616841d25507865e541aa8ec3a70742546e2a49048a7a721148c38310a23313443d646a191362264010445b8bf21a84312845b2232204a415d3d30e2a1892350c67710551a6634c845d0d414b0e09d92c28857122c2155519857a0ad43208284917b22ec45e8020aa2f235446b8020aa2b04e40398158aa2710b493b5511892a10a42804b258b92173c5925391892604449c8550f86620cb4563550da466114aa85c4310a0211bc239840f2a1313040c75507865a0cc45b2546b837251aa3acc22d0eb13c6633c8f18aa0b135c9dc478382d21e0a995c12b2655540e32b905ca85716dca15542d883a50b26dec2991b7949b6244926c87630dc41d850af82ca42baa74c4ef29d1540618d94e6a9ff1ac487054238ac2508aa0dc137283508e604b82389bf700ec6fd409b8136)) (q (ReplayFast.packedGroup 6 0x531241bd0e522590e6e19b87950f3620dc872912707361182aebc6572bb1561635886d0aaff192484245118a22196aa99d5ff19fd496e2c586a488cb06140c1846524b554760948184a1db43b427d5515885a54ca992c4492649518e81485572b520e1234cc2ff0d314bde7898f3b045637b297ac13b28c54bc62669084856b06f415a52ef884e4aae1d98410a21b04a4886517f8f7a1b42684c4c908a520b635a88238b961b4234fc597073d16267fe859a88fb1e8c3fc445b868627a21bfc3b3084a4ba21bec68f06861c02167c261064105fe270917e82e74bd422b409981324bc4ac284372bea342204cc09908b6342497b92f0813302640b28d092b0a020c978843725de1a4c24784cf09ee1f843f19021212a05fc08481730146208a0bfc083093a575c21b94dd259254540ac91cb024e0e9c1d0817f2afe0dfc05e95e300410266684958501061274aeb92eb059e4bc421b94dd25de50c422d84e915a22ae4567889d099204c4416810902361a7c23e919308ee120409c83a706fa00842c483b701664a5404c80f68d3f19e42458ad114fa582c17692070d3e20941c48581255520b6245889d28622b3c041849d25d62ae4aeb843729ba4b24a8a91cb14fa0e84903837f105a0084893951d288e107456655ff883a33ea977d2f11a1210f4ac292ef2beb127404181572326120409a83a106fe048a977cd092b0a020cafa82cf25e250c422d92ef2bfe317422d9602abff333490f82b102ad57d6684813b23265612adac321243d4bc622d82cf2bea4bc2802d0051fb54bc6aff845b1a124bc40418c56a5e34bc4b08518f891e1324329918f2b69584622d8c58a5e334240ab81090996123c22d92f11539583e8759102a56f11c495b560d88a23912b01c48f099e13dc3f09021255a484466952078aee481aaffc45b18b9575e09a811902b1487e35e90e2a0931af4666921f0df5342682495d722da3422afdc10f08ad57de0518170a40304a490055d788b6317499d92eea4030bec9004d09abae3422afac4df0b4a315aaebc2cf09be1694ac2c45b18ad412622d89ea9a13116c4f592ef08b64cec68484d9021e4122a9cc10f25c94126ac288308d131a2437e4bb9899204443299538939f153c82443038606273c17c89fe86070bec1818bb8ab5b08a475a52ef88b62a72936d0db2bea0d6a8c8c35d0f2e425426a8174a10f0d743ca9081a1ca49e27f2c10f0ac93f3685195911fca1b7a66dc2e90602285a5ecc82906b92f56180899a97a71e4c3b44849863e09aa40dd2ef0f351ce602281ce838f1ce40e347bb85ea0bfc18089ca88b70b3c9369081093252ac26f85a508b60204961817d069a057c843812724b2338222dd081059e137c93684990a0210c420b85a5232252aca18845b02ca1eec17f94312956464426f85a50932140420b843108b605943dd84df093214042d291912956206a3ddcbdd17aa2f4c5ec8677066e17e4378884910961eec84c95ad2295206e24c881b01e64baa40dc81b1f9a575c66d481b82ca206c670445b95c629fc56e8df515b22b6c17f845a9b5736ac74e81f51d5d575e098952eab1f56ec61e551daa3a03247fe5363837a06e416d5081a4da4d8caeb816901064df4ac7919302ae049c08490cb09aa4202ac7c32f02d2563c56055f58f2e42548e755d7a6c649b48c99587824e554e98e90ca9f9b15dc7e653639dba31a493682ff153e4d8c08492c9175149b6167926d09be1694aeb89eca323137c8c853cda12611c48bd526da4da575c4f95355a042432a936d5871fb544a60888ab6999b1af48e3471189661bf2167d5fb0e8613a41678ccd286244a49368ccb026219e4388843719f91c46a188cfd0916193c2698083093a1c42936c2cf199a50c43a1912926fa33f2894c2cf2bea059432784d30e863f6c93687e306f2425486691290d9a17141f7843718ad4bdea188c5c8e231c442b9869702ae20940849552a32f1ad42699354999b0b3c8b687432c06193c8db8a24904703dc05e817f024e464a215d0cd22110b3e3a18c5925ee1d0cafb95ff08560b3c32784d70106208c66685c902ae122c32791969047020c220848b093213a409886790e224f342b98822859f122c32795ff2bee135c3a18cff0b920b3c96491978212536c8cb42cf99fe193c34985a3178e15dc78082cf1dfd10ae97b95f72bfe1d0c24c813b232610aab05cad10aee29f2215ccff0b9210ac84e55ffa5ee5684afb53cd81061a5c2b9919309024f329f0c5c90cf20b8c9f052f7a68657fa411d2f710460de43e6960987120e829bec08326f9581e0848156ac0b042496455f7abee580e3a18c632bea05948ca56018a9e17baafec4db2bf957fe3a18c5cabfb173cae4919d0da157ee3a18c62abf30eb4a7855f78e8627aaafac743153957ce12c8bf6abe30ce48aa55ef8a3a17baaf4c51b036e14b4af4550d8b8a0de4a8655ed98263c1a862c4d3218945562669154abd753c41d583f0a6d7122c9b555938916134c327959305a64422af4c66b0575567e1ae91f5a3ea05daac6c02903891d0eac687431dba0ba462952d3a5a60fb2ac6cedd2b3e1d0cac6849925d60bfc0408bb2ab1b3b74180874313f101f603e811b02ad206e199958c8a23144440d55c989b2029c0bb559f8e863224acf95c8abc30d3c778559f891e1d0cacf84cf0fea) (q (ReplayFast.packedGroup 6 0x566c49b444b88960a0a5afcb4d04de2d7aaf7d59b169d24de3278b50926b24dc49a559b8ca6195c5cc558d865e0cb4596496189de2582aafc5132bdd49ceaaf9272994f54a468f8657194d15062a0958c926b24d432b898ea707566c6b3865719813ed65978339188d2ffe09d813706911cee5ff873b13aa069c9c1473b97fe2a1c7da8c03092e4e0c0d08b1b02ca1cec5fa93538d0e1a9c7eec649105d1cee7ee8bf72706068458d82e706661cea7eec14926a64e0a7dac14927064d4c5fb8a871f6a3f7460381672d8a2fd4920919518095b16180916f26961e5a7eec70f17ed3ed65fb830123662c6a7d8c499034e4b0a7d5c5bf1e361bea604c59f0b3a1a1c6044fa79f563f747d386191f513eae7d58fb10c3e3ed2b61c0cf1e9d5b0632791672466574ab5fcf8b1e6207cc7a45265826e057ca7580d924c95af63189674ad7705b40c756b99f7a1a547d956b786c60d9c775540f8d7a503a91fce6b247e3e22b5ac21111ed5ace1b38ed091eb0d0c34788f521115ac6799854725454d5622f93550e81479626a91e4a87b127c341813709e20674a1e84af096612d424292c500ba063a3c3c19d1ef10c1618287872cf95abe23e857cad5b09046fd56ab8a7a08b4a1c514b8f6e43948a584630dd55aa634382d4ad4f12448b956a582760b52411c4db10455a8e20f84f8ad4343d49278039024555feabf935aad3f42d4a82569da19a20b29fbc345033604dca0d8195227611c47b047bd8f7a4fdab4dc5610c1e14542ce5655acaa0652b4cc49f02761a1c275935b035250bcb318f791e66493c83284af072a151c2b182d7041a167a99ac10d26694f4e35b833b04de4f4c90956978d6a0582b4ac3631f1d5a4e2f194e6a4eb123c93a481b90360d72b48c8450dd95a3e8b3810904da192415d568d8d625a22936c67f066a49b2b45c06103d559d684f86c325894a2e2668491103659d2934c2f106c11e4635a8790880310043f04829891e49a493c439b8f2a0e6c41490e508ba4a2a039c13900e6401a0a8c12b05de0542b44c2e722795a1e33b830121b543e67dc8f3104523d8a876d0ed06b51c3e18090f8817f02fc3878770a693199c9a4504fa09e1d6ab42c6830e015a0e71f8ee905323b42b40c5490709516e2d5945aa8df0f2c1bd4f798932141a211c61b07f2108a797c5e507dd3c5e31a9070838b51bc0e24e639cc6394c79782931e2d398e7bc8e63052239e27bcc29b051e3de2b3fc61b290559f631e8274acf714dc0e2477785861ddab3cc1f3038959de77583631de159d6173916eace70cdc418539385ce4e4ab38c1a1278d59be220966d892a13fab35c34507b559a606d966782d6063ab32c3410286506c0cd816b1ec255ec238902505aa147c1415663835250f2a85c4312a15424677890911d9d175611485d497872f0c14a828f1ee52f0e73a82891cd12f0607d8116977f39341478ece85570aac6f547c597822efc5de87c517855986247926aacbf06940418156acb706842d2565789ba46023bbd0430eee51642878274a86b50d41bd564f868a593c37496571532596cb2c8c41091e136c0cd92e102124cfc27b565d9da63acc1848ec0acb7066c09b913aacb3066c09b86832275595e61e92a11889595624f8f6182be056c02a80391ec1594e01d96518a960752b27c3db18855936226812297772eec657564b8a560034141812325c20b52abbc64104fd061e0b481310672061a159c2b32aed59260269647804a01aab22c5330aba187c2bd56438a6a1e7cb20c37b0f461d8ab1fc74b02e120865ff8bf51806208458d563da10258f28abc7e10f16455c18848418d620cdc0b2875106ba119c420563d891e13ea200c7b721ca1002b1dc4d32c3158e61a0836aac6f3f6c3de9166ac6b181c9634e519ca20a4c79056338ade4bf2b18c6bd222958be1aa95b9143116fe2df821cac5b043441854e7863e539ab15c4e509964b8ab14ce891f320a5479f562781fe0472946c34b2c45100e1aa809887f70fec3d6440188061004231928caa17033ca8581a1096212d420796258902063a840d0810fc1588e09b819d03295886012853307a20deab0fc49f0276493c87a8687241a4594832961d842a51dc16b556f866604c4a7cc1650ea14e0e9e38bf8a623111493851bfa37e05aca7550fd8d064b6a85bc45d216d20865439383180e059424788f3180a0f6c195882113aa0bbc7f24dad834a4b0a479d2ad21fa5752410c1491b5a2c6c54384cf091e208460388f326222fd26d6c341068a2fd46038a87099e204203fc19b0276401c03f906897e7133c27b48f393aa36b4a178bff11e62fcc1a183db276630126d6c8f306862754844868f020223d67f986fc91e70d0c4ea83db180a2a1c0b388f32ade0424a7c48f391ea23cc6018dad263155bea17934317fd1a2e168851f0d1655bab0dc14505a958660878830ac2f24e4b0ac13b0d0e5482b09c58d0b0a44dab08c7e3219a582e266882caacf0bcc8d9550b8342542a9cec489273934262448d0887af0f5cab3529389264a4aa19c1ab2865050609e8140a6131a3c984515f891a457ab00d60107d9170e1da85c2ac071334aa18714abff0aa4afac6410ce1578e266917ea35311bc8d454c982d2439481086b72991576619b85f90de153162c986a4908321043ca46f1a042439437786f10952) (ReplayFast.packedGroup 6 0x3a740e880031dd63674115822503ba377c02097130a1e41341568517049a081caba81211d523b5c76482c31e020a34032837924ae240c64d450f844a0104b89960d1e0107767758d9d045608942a5904d03ba3714b5a82af0a1d077611294b683a3000c6ce822b044a1da40e88d8f296e36920e8c225293603946ef4023a08607c46cd855d05860772001c0231dd636743b4822b044a000c2be81cf2d5a07440028d8f0a2607ac07c8dd28afb0ab41578dc50a1f11446f140038ae614ec1bc836f0366093423d8287055a0a8407280d501da055c28783a30afa02446d08ed51c7a3b04015804d28de03ec001457d8afa392c6d4814b040a27422bec4511b2e38ec31e865a8a1f387c2288e1a81f307f43d340239dd636741158eab01f2008c015850f1ba203946cc450f9b3615740f8853b0456089410797131b42207c6d490230d2a4f5a07cc57d0aba143c7758d9d04563aac1128d9b01f2081c7518dd300825c4c756865b050e0a641468e371d42040409140f99d5636741158eeb0afa36542ae8d9b009a024428781f10a7606cc6e88ddd01f251bc0768e9481f30dbc3d087ab0e0a1c7c07c806d0292052c71a803f023a0a1c158865b1d35365674e855d1ba915f62be8d951b3a08ac3b48dd5840e374c06a8e1c8ed33aac74e457d83e21da47758d9d04563aac811857d0ffa1c746cd804d00d515f60f8853b044a15f474e8da7840e3a8c6e9869500825c4c7564d9b9b4e366c1038d989b4f08241078e8a8ed314ec3b1971d0ed136560f887a71b3a08ac755881f041e03946e8481f9b1e03546ca481da0861ff438f94590afa0bbc03647a78aba00ac29d96430f3e1734a21465b8d2a14ec01582050f4e0dec2e785cd0cb620742bf47a78f4e1ea440f87fd0cb6172c2bf4d9d9d663ac475b8eff1d563a342e282251baa369c75e8eb5207a073c0e880450076152c71c8d9d24ae3ae414c82050296272a6d3c2251b4e155481e81d300825c5a6eaceb503e23ac475b853b1d563a342e28225207a369cb5a96ad040e3af475c8d9d1d3e1a542ae92d10afa11446ea87f91c7201048394eb19d563a3411285571d62534c6ce4eb19d663aac746822520523ac41038e9e9d633aac7468049044a155c0eb8287205207c40278f051c72009c0a5806d0e2e1ddc75882a11d691dde07d87769e0b3aac74682250aae3c1277fceab1d1a3bfc8198eb69e0b413475a4eff9d563a348b482111d72081c74f855d1dfe14cc0f885c51d6a36741bc8eb3044a40f46d38ebd2e321a540228f050afa37543fc90738f4641ca81ec2ad055e40f471c51699d563a341129169008a073c1568eb4a2d33bfc7558e8d044a40a475b85c51c7245a4b8b962128223af4b8cce391b3a3acc0ab814b05322802b10c2af207945a68148eb708f640f2839c02b2da60efc091801720e540f62288ebc9dff3aac74682250b8a37eca6985550aae3af475b80e52e2e0ab4b8c4ef3841645a2755c2291d7d377674782291d65369e1129411274615549d0930d03e2008c024803b1bba369cb5a82072c423aec7238ef31dfe3b6475581b3011a0dbc2ae804f00da1c5c821870528b203ec15f903d1d9558861158e391d6e3ae47598e9f2c42052c02787ab0e3e01b26eec1f1044a37146f08ddd1b1e5ad4103853b1bbe374c6ec855d009e052c03687190e3e5c763d187db06f617342bd5717ae2e376ab8dc4511de956b6ad68ee6847718d411d45798aba15e2b8cc4511c71369e6d3822b1b39534e01d94d2ae2b3afc1138e9cad5f3ad41138e909e0b08949d1904d055a14c42a88f04a7af51042be4f05844a5ad401280451e0a073c0f8820725a208ac77f8eab0aba013c9eb857ca5a33aec75c8eb71d3e58842ae96ae9e0b089402292d11e0a5c5c2a881d304223b4477286951dd13c16826854b0aa23c12968c22504565c5475e904d0a963ae434a8eb29e0b3c149688efeae2f3b9cb8ac22b1d695c4e15793a09fdf02047f75711834e02628c2c10f23091ee639380ac8de30cdc3784461908a1d3c35b8461219511963dc874f08c9455e0b39156ae1f126c343930aae1b142c352570ba53e130c94d570989aa043c1978830ae0f1a1c24f920d20aa1a9ab82c68f05b144b6a64912cae0705a43a844018802511a8e8c49f23a15c06174916e88cf05943a8835d08ce1e543cb90e5212a473c37656ff8d7e09e2b7ec1a525914cce0878454a5634ccc88f501789c64ac480b8468adf706ac8075235a46a1b42afdc4d52bf519ce3e384a90ce55be62cc96d8adef125c0d18506adeb068c90e535989ce13540b388f90d6e4d62a32c16528c946768ce87feade7408497f56f1834e42aab77c49f237d5bb60b2833702ee1d0481090e525fe119c93056eb82ae4b841ce8f32add346740bc56e78076055ab72c5470ac6167ab34c137033243ccb34918cadc71ad432787d1107a573ab70c5bb07795b7e22f87148d47152435156dd826a4402b6dc47f07415b6624d83a68567155415956d78d061c4480756d5837a06e416856d38a6a0dea286d0430ed6408c286875a8af3077ca2085789b2300ac6c856d18a8a17b2182c28d06095b3e269864f231557d6343849f241a1a9c2a395f4ad9b04d408c9100ad9753a44ae51ab8ca60bec8d550efa1de4372b64c32d0f215b1e2d5808d015e5b1681b8218926f))))) (q (q (q (ReplayFast.packedGroup 6 0x17ee4c1894702864c5a1d7c4e511f21d0426a81670f9e0ebc84a87970e8a1f1c872878b091a0cc437781b50dda0d6c2fd867b0a21213e0c4869306da213c44388db02ce1adc198848d09aa20bc47c93590e821d1484a83af0f1643943e3879706221bbc1ad863d0bf6144617985108313224c0068149003e047c35a84d3091a14ac29386c90d8e13940b388f9021e1d043a290950e9643943e791490f2e1f8c41f83ad2726437436885c5269606244c1843986620d720c4c6b51c9213c4364837306ee112424b91ab127a251c26e83eb06621bbca6c84390bee0622724c6750d0e251c19886ec8313125c96891ab0312313c4a385f91c914d2e46488cd1b1a137434e418b83164ec4443816726961f8c86e93d711994ec6ab393b1290a510688b90210fc25c24a2054858d0613bc0a48497028e5c244569217112d4ec688b874f219a455495386492b9d45560b4832f22aa445c3a7909511f22292958c169071d062e0c593b1290a528447c810f09aa425495887e3068e3f6c926897ea943003400f801b002a1a844568347249952160c5848d112623e484a87e30e2a246aa21d1270e9223e4a20cfdb11494ec609582e726de0cb40c590f11149062e341849725a246ac09393b10316251445682e726dd062e34184972356003400f801b002a062c35093f982ce4f5e41793cf8c924a9a0c5c68325a20dcc19682e7091a45bc3cb8799219a4524ae7939308a23bd40c58fbea76349340c590aaa64f0bf41b0532584de0cb47b652b1801a007c00d801512824ac435053178d0e4b42986c4972355431624690c4a32f4dac327919710494b6619a93e49e434a8472ac6bd0d390a3e7278e5505160a3c79052d189d6125ca9352cd8426594a944c671239147dead68e90a3d75adc1b551d98d0e46ae27881432a4d12de25d84b70909462625a94d0a1670bec8594d9d848236723c9c4df09fd1dce3c9877283a3169c0e85185808a0ab40e74541852e15028b4c5552bfd452e11894d2a26b01140e942c984de0b7c164511b8b922a82883c4e5075a1ebe3e787aea1ff498c3279288a10f133c4088c40a0ff0c6c555507384de3b3a828cfe113cd411e38a845d24c1301e9098c069b330c6c6cc503d821a38f280fc49127c9366e0cf8eea9b331994a80825d04d24d243528d9904c6366c8f591d8a017043c91c4fe5803e048a7e6cfcd173e067c4ea82eb1db93f3609b819f23262fe2782c1371fdd3c0616e90f0880310742fc84008f0b0cec33f878524253bfe35e8fcc9df7125c90b4ef7824239d2771c10d09aa46aa76ac6612dfd3b26a648741223d1446afd93330a7e1442763c31b2c713af63438ebc83af001c0eb47858f0a04ac13790fe9d8b36ac5cf4ec189ee117c8654ebd892e4b6275cc47f2df13a4e7498ec49d6f106c2e486b12b0a3ad62fc914b10651ebe3d783d49d6717e475592849d634ec4a824ead826e0d2c0c84eab8f5a2112754c331210d0fa61f4943a9d4f00fc89a811e9d430c048c24e9fa7621b4274ac1211c993a362fc85c91fa93a2e0d093109bbb125c21f859321d21a9423f8ddc9c8b0d1caac4e4388e21bea71bc4dd2cc5387e21884fc9c3b16c4ace92a89c3713cc39d4de3aa42568a39bc3010e6d377e26a91b49bbb0e7cb6c8553264d376682396329baf0b9c8fb4dd5835249c4a6f966309664b1431790a30d065ac49e38dd384c6167a6e8c165105d37160b292e520fe06026dfc0b72d0136a610694769b4f04ec83282d6855719041554da59d5208047454da1827655f26cfc6850b061aaa6cec2af2821053e88d814e90870b844214d9ba03e0a1415e80092941366635f90512769365e28f86911b2b0a0c16a429f8ca60b8c14f40738106464c0398157026a4fe26c7c2e7193704ac9b7490380565b4a0a3c015003e051ca93481f86860b623fdc6830936584c35547a78212597a3c4c6832d0a4c5c37e47778d0659d47994769834e4c4239bc165091a3f92382c49126551a360f494870d1a456203cc1e9290a079c290800500f11a7600d801f02de4c922bfc679022a15fa34ad3fd28221b822bfc4d50d3915f60d593ce89fb069c7bc444f89aa5862185c32d220d0c1e0b28564860b11748c442c189fa181c25992c483c3151431485ee8183014481180c10e621d9a08bc5b10c5a17c2013c4c50d7a402a011c61f0d2a08142bf40039d563a740018ef503c236747558049044a155c0eb82a1205207c4b89904d0456534c10882070046045c0768d8f1bb2377c6f18dc51bae009c6e941179dee3b547638efb1b7e390c753802785861a540a580fb0609008e1129029040e08442ab94d30092075c150828703e241340118e451d92369476b8ea90296009c3bb804f0e2e019a011c2252052081c2ab94d30092075c150828703e25c4c826822b0c3e008c6cd8da71c6e3ab47508ea30afe052c01380fb0ff21fec18287370f120b0408b83070616113cacf40238c3e14cc0f8855d0afa36846d48d9f0d2a008c966457d8afa59120f0c0030b8a0894b8b8ee11da2155c81494d3261a07c410882071b463b94752855d009e03b477196450fee1ff4821871d03c20b0c76182a71c7e01b60a5802700d907762ae81dc8cb715642bd857d8fee143e821879e849b15740fe81dd8af6510481141d18c36157c1fc80c30bfa1e4c39940039d56) (ReplayFast.packedGroup 6 0x484c1b6833d1212476445a43fd82de185c489802705920ff4a6e896d08c7148428c8dd329bd11860b48167110d0ff6489841d074b146429386171226009c0b782c9074a17b40d283fd04ba23f47e784470106401cb7591c905623ee21fec1a5001a14ac28c86711fca472488043a5834a003429385210a3209742f895011fca4b249708157229e3cca164c94f08c2256424484c91296530404194dd299a105c1d2894d12a216641d688e107fa511cb65895d0fc21f94093813b249a1af498a87810f6e405c49d832b125a118c164446188c22534a6e894a88c3227c0b386b5129e58ac4a58833299a54144a8416f804e244c272816f08c250c43b496f1129a25444ac83ad0b92227c35a816709ae3a7a230c16f092e06a4b318f79096a137423085fb1192598c26e84eb296624f46ea925d12ed17ee24b816f03523de4b3184b508c2131ca0984eb2966244c27283ad1baa1da446b87d302ce44643e8874f108a20f42fd92ad128a541462745fb801a007c00d8015117a484c46d4461826e4acc06d818e82df244c23080270bf606ac230927102de1104462416f9226009c23085fb092e48740b786c7001a007c08f92a10dde3a2c3e9c8b1115a0efc48985270a42146430685ed1d1a22a2377c497243a4a8446b84d1075a0efc27285270a32059c08784ab0fa61d2c3e386ef0bda043c268848d2666059c0bc83d11d091bbe377923912d51b1e1d6849709ca214c42b816725425bd48ec88d7110621b488c833b0cfe5a422fdc497118217ec4a681a122a117ee437889f003e003408f83bf021e149c28c81a11d1642ac2f6895112b2106c2e48e7f0882252a230c027122605bc23084df0bf659bc4a545fb835642aa230c90d02fa06acb7d93c7096617ec36388d708c22202363c6b510e61186230896c8bf7125c275868322ea051a230c3ad02d2139495291190e9d05be013800d003e062443a816f023e4f044514189892e222a0b7c1ab1299009e0c485fb004e05a4363849702de1184478888110da4c5c90b812710ca432c3a7909523ca214a478c46102de1b1c27594b32de22512230c16f0d8e17ec01381690312244c272846112de0eb44788fdf128e1d3a478c8ad211e1364172908311e204240d392c892df5bc4a188974928f13ac26f869d0d5e4462230c2bf092e13ac0a3868324ba220a0b7c6c7092e13ac2fd802702d206240b7846110da051c3418feb1105222e26e843b09fd11861979317024e5c0a0b7c6c70bf6009c489888b09d652cc197800d003e006c00a816f0d42136c23094e9024e4bfc3a790cd11d74a9c324916688c31ad436484eb02d2139422494d9128e137423083ad1279222e36385fb004e244c4458131065e53e4a1888a2805b1ad426d937f24721b44016808d015a22e681b948c91171ad40b484e5075a44643a78fde8d8f062444588770bf6009c3638d8d12811b1e0b4832f02621d422fdc88b0312244c2fd86c71172066442788eb13061adc27894b3128225e424f81372a4e19d427288a502ce25c44b783ad22325a424b8c8a51fc224c4880810912e225fca7f933d108925c6b4994c3297923ae47588a90dde2282475c84f033a42ac46b84f1296613940b388eb12e20eb47458987189e55e4a7f4971a8621da44b848eb9d16262a46bc6b70d6a264a45cc8771d1621f22fdc331065a17ec341884f10ee4c3443646c79116062448984e50d8e21dc24b885302ce13540d09151215621d444083ad0d6a3ac2363c61709e2222c48985270a42213ca59860d0d8e260c4a09213109a1e748f788eb1167066478246c7833a42ac09b884f0d8e264c4589101021248e444bd0950f2e0d72363c19d09e252cc42783550bf20d2c7774027911606241aa8913001a0ddc224801f0036148400a88cd10ae13aca5988bd065a1da446886c709be05bc34e80270d7a225c46d46c79226222c0c488570d8e221a44bc34d0bf23f0a363c0150036003400f9517119a1da446884d30d6a149c2958167112e5414884934b0c924a9c363489789ca20cc3e783ad28622322445c9131116455444b849f001a112400f83750036005487b88d71fb61f8487288b311a2361446d8961249a4c5445e832b1e0222e26c2c33106d922ce1aa800d003e006c00a91ad11b61adc19886ed242619d445e92db296652e44598d8505e222e28d6c49f08920dd434189612b5543de8aa946925a2561ca7448978d6a13348d68897065e05a487b92d1aaa604c46c68946912f46b4006801f0036005444b88db0fc2439490988bd1b1b3634a5951ada9d2049c34184cd2aa6225c3f190cd2212458632491ec912f133427c8897118945560c4886091170624445884f10c13926084895f826e06640ad4897882e5302445c18910c2127c27881372a4e19d4a59888b128e1adc19893771fb5222e26481371fb61f843f190e5212a484c458911f02120664880484f826e53a23a9c41712be4da44b546ef887e4da20c5c4df092e47f20c4c18b0312244a230c3310f5a118233dc49722c10ebe221936886db1adc2fc86ee83130624b848189222e1d4c426832f001a007c00d801511621adc8d6925d0dde19d435085f911520db48d9915505fa3af4445436daace225c45686652882125c35341899126213c0c4869306da123447c810f0e8a42548a487e3272643742fd86b7075d)) (q (ReplayFast.packedGroup 6 0x34043841d034a3bf2142c6b7251d021e0b7891e801b246c0b78015004e14ac28c8285001a504c0438704801b05bc14288a9002a244c0068527003e148443e866b130e1f4c08f860d1316043c33b91af1d0e3b8c46883a503463b1cb5b8c4f067639f2335d34711510a1648986f30f6e0a14335885302ce17c443a8ff510e519ae29580270a320a14364866b0c9e05bc9a386c90a4e14643a988a30bda451a142c16f004e1f4414294e312d50a160b3800d003e1bcc08f816f002a009c48985270a421f4c30686a110ae12547fa96f510ea0a14464485790ae043c43948579d0e17e44b646a18fa61edc1d686a129c625b23e9c4df09d63c823e8d4e311411ede26884d511461d4e7fa88a08de7005437994130a4e14ac290851929451bce29580270a320054a09866b0c9e1bca382c66b0de706a478446a189ca1adc7594449a16a1b4221fd66b1ca910d69a18c04875f0d14a0d42c983525682142c8a3235e25da0b7c269002905364b2857711c5021e3278986802b0b24488890d004e021c0a68015299a0a1200ac14d075e0dcc006801f06ea006c00a816f114a1a8421f92270cf20e7c456857309a611220b7c14d086a05bca66887682df0534a66816e8893122c35a84438c9e070a0b7c52b0a32489c335816f06e6003400f89cd023e3e4221ac30102ce4dbc8ca812b128a489c4a043af893a125414284351282336c64d8876850b003400f801b002a0a1442986a106020cb487842858fea1f8c3f690950f3a5c0447c886c829b53340a68861050a4d343fa428589e6214c2649441288620a4443883d11624904aed88ac829b0dcc21a8167029a13bc34793a9050a12548c09527235612cc37e812706560ebc42c885705fe45121d7c30126dd0a160a6816710ee5c248ca8285119905360a689830e1e21da0a6c44306e60dd424a922707420ebc0328301029910d64528853092a0c048d9888703425702043c2c9122224340138913001a112400f83750036005437980871152107438286a1086a214c24e89612c7a22c221ac00d003e244c013890d12220b24379808700360054454841d0e0a1a8424784fb2c7a1f843f188b12042433488b88870992576c45686bd08691c1624782e9065a43b2043c00d003e006c00a81670fea133c3f087e30fda408484a879d02ea5c0408488f90e0a21b42d09229010e22f409390ca8e0b133c0b387f50fc642540ba810910c21274041922c8de7009c48894e312351bbe0cc8137232510d69fa929a859324444868027122610d44bd84c911561bbc4c2841d09f21f843f187ed2042439484a879d1b0a447c47c8991021221fc24e94b10592250a377d4cd269e21fa363c32d256110d60138911086a21fca6689850c2e538a21ac911092a009c489890d091a10d49138985115623e408797090e821d1446990e522924e4c4a191ab0d1e36144c84435804e2444489898f1156134c35a84e506e60ddc0b388f90e821d2c3e7883f075a25cc26e8435277e0faa34fc4db24721d2c41f91088bf7096419245f18d6a13941d68eb087fb3cec70b82271ecd0fee19896ce875f21fc4418881066243fa169d0b52b090b26956916f11a60b9417388ef10fe066496442b9887a02e47974285a48225fa0f7c64f26d60b4c8b341c38d9e433460a416f86e60dd424a843f0d3d051e24d930a804f0b240b7891307f60ff40138883130622c40b385fb083a25b41d7898a804f224c013814706fa4fd41d78910828f0b2401381c303de1a0c2778147093621ca0f7c5270a4207ba0e1c10f038507be1a2968504d218420e1c16f0592009c1fe89130386003400f811f03de1234483801f0a560a140b3800d0a3242a40ba8649212a479c15d86a505721f8c24d8319227e074c20e859512c907be290801510ee250408785f11cea0b0c0f78e588be3007c29582851cd1070e0b782c9004e0034295801f050e0a0c08e86c70be204440e1894105c209bc73045f1850e007c2958283001a0474363886d10a609bc08a8e688387009c143801f0a560a0c164800d023a1b1c08881c30be11b1e341852b0a320d0c925928905a917c600f852b050e0a0c006801b002a1a841378e688387244c0b7802707fa4694a578745083a45243e3870503861d4c627924b130d0a3e1478e4f051a0a44728402787f6009c4ae82c9004e21bc0b7894f113e252c1d790dd0fc64254805895927ea4b1a1fdc2c902de009c48986b707f6253c43784910d8e2304377893b0cfe0cec44f83fd27d64f944a887530be11bbe8ec849b129517c626481670bf50fee1fd85f10d8e244c13488b512123d3c48f80bd080117ee0879097288d0fee2fd85f1112605bc48986b7092219fc19d83fd27d61bbc09584e502ce4f943a992550fc21f8c87286f307f61f32377d4a911511b1e2fd816f12360cf40b4931d11f517ee1648860874b533c49942c9874a244c013816f059209a448f45f182de246a231c49f0d0e43d46d08da722c90ff626484d511490e9648983fd0fc217c4231816f074a260a231c3fd10661f840b78913004e0b2423185f1883a511a231c8a508c625047f089311b3225fc26d882d04ba23fa231c1a50276464c4b143fd82de127c48990e507fa0e944c1921306da250419e91d911990e96489802702de0b2430b84632982537420b83a487fb244c1fe90e5093e) (ReplayFast.packedGroup 6 0x12ec27788a3037a09fc7f9801f02063e7c1a381ad1326264424b85630a5d336eb5f8b9e91471af41aa8323096e1a7c09088a297a71a0c24b92a70a8e1aaa4c8c683035a264c2a392a691473dec7c5828b1cf51a7e36186830d7a4a8c8858f328acb48e49b99696894b13bcb0a94b30eed05668c681588617194434f42db86aa0b6c35e84a485b70c2c19584c305b6050c4c144b78aca1af41aa83230cda195c7de42db86560c2c16d8355132206b425b86bd064619b47de832f2b3512de36286bd09663af424b92a72ab213fc45193c285b72644185832b0d7a0d5419184b3024212dc16d81ad1cf659bc0888115134512de35e86c30aca0c2c34789910cae2f4c195835509663fcc008810319b606b424b84b72ab213fcb3784050ad60e4266dcff3065603747f34bd382420d54191866d17a50b6e2618143032e1a3c16d49918aca1af41aa83230cae264460ac66d1f792f4e73c832b027e24447c482f105ea081c08a8a8493230cac18589878d861a3c4bb813b097613bc24f813f02ba15bc040805692ef04ecaba82d486170cac2b286bd06aa0c8c36184c304fe0cbc185898712ee26449298a6529ee2d824c8d62f1da125de35e835506461594361827f06560c2c357899112ee261c35e835506461594b17866d0cae3e224c3c6bd06aa0c8c2b286c304fe0cac18586af130e1eec862899e8f7727343a5883f0f7527360b391e4930f1abc2b286bd06aa0c8c361827f06560c2c4c38991aa0631324c3c4b3201e25de0ce958c8ff704dc0ce81908def0114b284565930e25dc3fd86bd06aa0c8c59e832f13221af459e832f0aca3e1416e955918a5159635e8b3d065e05941d2892506aa1b0c36286f7069227346498777257a27e435582f3021a121c2b249cd85ea3e2a4c9c6ab1e66125c0d649918df23e7a4c3c6bd06aa0c8c35e91fb1765261699b879692ef130c4ba897702860d1c4c1c0dd032d0b6e16d943f2ab125eeb0085f292f350747bd49778d7a25dc16e86c304fe0d54191897092ef1af462949758d7a57124b9c78b0f291fee35e8aaa8eef1b0c36284bb09de04ec24f920d0ff61ddc95e85632e0d112e226844a92e309bc7b5496f82424bea4b5c6b502ce577c189496583a6001c0a949638ada07ac007861492a3193c54a494f88fa15ea4a6c53703ee15742bd49478c5a25162d8861088db11ac236494383ea00a414a814b293259e2211c3cb084517f62af945317a617f2494c5130a2a183a493c16529e5248e258840c9237246c7078fc9079e3f2a48dc91b1f9e0f3470b491b87960f447084911a47e36f472982971cf123f632b8b06916b183c83c905e91273fc41a446cb8b5a1b2a3dfc6870d060d42365d461207608620e8c05103a1108e48987a50f7e108a0e8c08b03a11a8eaf184fa885f0e0497986a2874b00344308433001a0ddc1ba840f019e22d443080bd085e246c30b8911074a4da409489232cc2224a217c945085d1a5e0879672885f00341ba837710c210bc20685f725ce24a428c927111fa248c49386770d624a1c245864f09a6211442390cd0fba1b2c34b85c50ae65394868891090c3250c4308945922200341b983771fee035c9bd4943928a250c430494590c20034218927090c300341bb8861116a44cc4884861923624440068377085a544ca6080bd10c21244094926b1125250ea71891087370cdc1cd493dab1a3ed249ac02b2c85220609290488a5700d44404493891214aa0a8c49302a124ce26d9584926304ecb82492d891a4cca48fc68f1f55244e29d946e921b1a0cb5845d58a7a1752466c44d119915060ff854083c316c40f0490980ca364247fc48d2bf523f626f93848e871b243a148f1a9aa0032477d4d70019238e12194b684a30944a0f48e1a63e003246bd24b2b6905ce24581729057106c41548d38092518a466c4772a3d232624b94328f77134c98d43038f760c0a462c4df27a122f61568045023922b66ea8c3d115a0d0c61a9659165605a4195838e915b1a0cb5894df120e24143c448aba6c24ab2452c6850ace3cca451c5130a3e19c2450c169099a2f6244fc31b1889220e507810f156d22062a19303035d21feb5b834a90fb21d49d696aa90eb00bc1e780ac820b0a94082902690e736d40fa8f2290df1384193486d86c6214e04d885290b337246e6828d1b8d215e29e943a90a7064c3e9c16d04351f467088fcf045a3cda3dbc1432af51d4e7768ecb06123aea382c4dd2476529a379c1a72b411a8624f819b256519ae24490c8860b09bc19c816902620b84b16830709420c12306d5551ffe57222d0c47122b114ae08790ba8a4f06ac988452183564f1a223c4d71d6d10d626e81a1201d0e96430891f299a24420b7c0832011021e2ca9230804f17e433f86ea802b043c9c9400d804e248c4498913001a123c0b384cf010e107427a87e3212a0054430814d899e46d200ac027002a05bc22383a5034a5374ac08263029a3b921d2c3a5010e244c00a84350019111e1d2800d122600540438027088e10d69a184cf091e107427a87e3212a059c4ba95c904ba10d2223d4dd099e123c20e84f50fc643344b5882d22ce10d418c8934874b005401383a504c616821d2c3a5002a05bc00684f3088e1384290843f89de10fa290c00d1226133c2478087083a13d43f090e5050a24a21d2c0151226))) (q (q (ReplayFast.packedGroup 6 0x2cda6d0c4e107d931c64938aa498230efc48d85b12da120ae9388f7926f614148b6959109be2cc448d89ef18f258ec55046258c6215842b985f701ba02f430889470a2a166c3128c8518fa20ac63980d507dd18962b086310c2214544a385f71822189413580d504220fbc48d8c7518e22fec20e87d08c4b15cc05e80d904c603542ce859f07de246c24d96090c49365624d83a098231584318894701ba30441f7891b18ea31c46c6c41d1df9304606e82471dd5166e9388507092a166a312cc7518e210743124c0d8aa2093c82644a78ada521c0f5806118110f5625384a9246a0f52526c345033e54da4bdc48b091212345264307adbe0602081c4290d861af4081832706d20d8c1198257060e09fc848497586123d42488d695075f3cd41448f7c860f1b0c347813f06fa15b40f58011028a365216dc16709b6570c8b34103885209746d08d8d075e10a418382db02061b1435e84bf0966087477580f5035603a44bd83f112ea30346f4941111ee1a944884c0d981a489460849758d8a08749ae8de9282223dc3528a6312e93686131842892f325e47cf4d99a7c60a0c8484d8d84d210a26bcc74108be5bca68fc9b5255a27f2665c2ef1f15327e19c8c3494c7059c32b882e94470a7c4db497593ee4ecc4f9491192ea310237cca072686282a34fc167277519ae9e49166875f10a416d81a50df219ac488849f0d3e288c259966309860ebc59b4a238966598c86a8c4c92230b6c18384290df219ac0d284b32cc61b0c35e89110d3e09fc3368657022a5b046f98ecc92231abc24390c88cd70b6c18386f90d5e19aa475cf2305163c72456c16711d51ef620f87bd2a091be64888429034a12ccb3184c3075e23d437c8b4b115a327237cc429034a244437c48ad86723bc237cc429115a10a447a82db0d5e1be47788339193e261e32790a08df310a4259966309860ebc16d86bd0df1244621481a5065659da37cc6af169e2d2c49b90a08853288c4c3891108520c1c16d81670206298cb0b86f911d6332a511ca2308512bee3a091e4944712cc8ea46f989de52cc37c480fac161ddea82802c8df3347c3bb86f9211110a6081842913fe2444183816727ae2bea214c30705b6059c0818429101e2894475c48923bd203e0818429101e31720f2c1e505b1203e16d9335060d10a6488830705b6059c214880f0e9620fc4754429922212cc24b84ff0d7a0c8c18382db02ce040c35784db024204548f28d79143e1d047fa84290f9e28841d68a2295f7261c18382db0206317499a89ea94c7261c36182bf04fe1af41919110930f040c61b4977800e4a0a488c6bd0646040c47ecca7182923d647a837c8d3f1b0c1a1813b211255d40ad43079532298c4c38d8d12220b6c86a869f11fa0d0c18348fd95864ecc56043078d1e261c488813b05aa3fcc00f80110d7a0b6c53190d50d3e1b0c4bb866d126236646c686c50e020c1c2b683270a5e23f40e481ea91fb23f457d86512c5123f69d988fd2c5136660dc89311131298e2618911130e0ebc6c682db0d861af45318a6d276629c4951910b29bd363648884b32cc6261e4c3899a9a3f1b0c35e95f504fd25c61708970930f2a6416d86af218924460818a9c8f0705a4af846f585f604443298e72860f0df42b68911040e07aa16dc6bd1556130c18382db075e369a16dc6bd05b6040c1838c630d7a12ccb318c8885b71af459e94f505b50c1e1838d990de90c1e35e8da7191206ac18346d5824239ea183c6d506fa1e0c37a82db0d7a12cc8078503024219b423884870e020cac18382fb05c233d2183c10d060e566c73947838206363416d86f51b224a846de46f58d7a27e236ac6f50d7a1b544fc46f58dea537c2b0890d0d861b1435e94a28deb1be44c384c328361bd416d86bd0d5e069447a87831a3e2d8c67a81651b41347e16d86f9130e069447a86c304fe41ca3c1cb8f1ac21e0c67748f5926223d484481011a2f517c0ab49878daa1be408186bd098628ac4c38b710332494a4c3c2db02061af436a8a2b0dea345c19186f90d8637244c386bd02ce347c6d0c48f233d1bd636a86f50df20b6c08186c30d7a12cc6e38323145640e45b88dc9130e25dc08a8da09b9309fc668826f06723dd26e3c4b30d7a1b54b3189f89b7b1af464446d58daa1af46cc8c889b4f040c6c6c6bd18c51b5616d810d02921be408186bd024236340d586d49b1b12cc0a4812105b6043437c81030d7a403c6c68da08dab255c4ac86d51b4319b41918ca71cf1366616d8d91899e3c3a6c6c1ab06d6097419348a3834a4df216dc6bd1885040e35e810318861af41aa832305b6228c50cc1991dd50b6e08182db20b20d541a486bd06aa0c8c7cf499185d2123c78848a385b6040c61a810311460b9c4f348a38206228c1968991132743c450349918206228c9458c3c91470b6c35e83550646228cadc8f8a9147228c259849709fe03d480748a385b61af41aa832314323e2a16dc8a305b6040c6204975a68630f2451c2db0d7a0d54191866d0ac7193c7de44b7835a3baa16dc2db020612dc16d84c3253e050c1958982896f0cbc59542db8d7a0d541918f9f12ea040c34783550d861b1425986f9068e12940d6849709fe10c4006899313ce241416d92bd05fa2e8a16dc9e723662caa081c6bd06aa0c8c16d8975096e1a7c34186c30d8a) (ReplayFast.packedGroup 6 0x47320b6d6d52d8600341d44105839e46143b2407982920da418d8e56807f5adc483831b13ce0c6c18e836900f24f8cb35803f032606540b6814304360414778403f920e01e418e809b06360da49f1966b00063bc4082886d21f6050cabd9627117a00fc28583090c4921b618e809b06d24f8cb35831b020a050c474957b0a16082476c83098db630c4620410584fa59745e19565198901e618e83690636241c436836327c659ac03c87b704fa0c245e18ef080f30d8c2788369063601e487d84ad028623a426084c32d52082c08286a480f306e418e83690636241c436836327c659ac13e80790612082c5e186a500061b6c776430982422adc507810f1c7638e41848e40920f0da418d89072d6e429c350803927c6048a483d6b7120d397e10d809b1cb702740c749078636241c4829413063630f4b35831b188a396c8438a989cbb123c27a4e5b826e0da40ca831b186a098cb324e59ad6e177a72bc1212781395601d949b27421a92728ce511cba3d5c1498f4c9ca3394472f828b1ea5394614c828d1cb5075e10e821b0a2a075a727c33d089d390e34391c905b138462d8862920cd2f0e19d8c3491d72f0c4758e569c1f0a247c0444b893e19248b24155800e3c5208ec15500720472082c44b020937ceb148dcd9b9a0a5c14c8e569b9b39d414d8f229b9300ec0e74dbd84fe09f429293de820b04142624dab8a2649fa541c56700ae2a0a498c343126136966d58da51d4536ae6d58ed703e63a5a6d5c1f703f63a3a2d0c5a124392f9e7219570961b056c09a9518950704ec92790070b450aa6168856d05512726347814305b20aceb85943f0329075615981d522a641944e441d583aa0ace7688ec305120a341458ee91d220acc71f49c99da23a4414a8e3e855307a40f5868f2c3507560ea9683204e002415441d5808a55d428b81d491d34f8c0a181950f6e365c81248e5a83612d481c48ab8d06040c37e4765834a01dc0ab45398a721d923e6d69f24251e46853810926cd177e0cd81372caa494a029c0531619156e08a845684e71334a82841f0bbd014e5d288ab13922a0c5f388e511d2014a049d1872d2d014e33c84db067205a435a813109d2122c32796c122ce070c3c88113021620cc41e827320421e2ca7887cd0f92061c18985af0126014c2ad84530a6a1f5a4e4d313174922ae5d28dab139222ac0b293131fd62faa455d2a30c9222aa4e4c339089e27226d5d3131505369e35a816506723f8c3a791870626433484a87769b43314c9268c5498eb09fcabb864323d9140613181a709323ec4280808125660d22635c7fb096a4752280c1a7093231ac3fd9623096a03842804c6b89e6096439d82631f62069ca18893d18ea42ac26f91f118d65c445984c7584ce09642f98da11f3a369c63c85cb18e9369e2e785cd191d368613185fa8d67068485545a98d6616a43684d8d8d0e47b264dd6b72835304626986b1060219dc32790ad26d51e6e1ae87950f36439489390469803376416b4bfda3ea0d5a5fcc2dd26492e8e144828d1e7d2c6e1b183da90fb08b443e499194f60bfc5614927865a2642487c49b0d06490a45ac4db24bd20ae24f921485530aa4aa748218c32520a3dfc53b00620dea3b0c537040636ba365c04f03ea01aa2cdc513292910260fe80c8859b02340fa82270d9503260128760808f038406a96b70c620374023826b0192090477540c9881215243188561008e036428580dd0192166c1664393975e31344f98aa505ca326a166c82b059a36ac5d842cd9b563bf420e8bac819310242a486310ac2011c2cf859d2d6e09ac06c850b01ba032406787bf10420b3445a86090725233662e84ed966e30f462693f115490e4e24d83a50d4e01cc8878dab1dba2e9c4e482f317450b3606e86310a1610242a496b701b2011c13585610b3a167c06788210f7e0e4c24d832b24e220ac35382cd1b562e9c58688a117650b3627683a5059a182484d482b9b562eba410cdab11b9011eb5b84090c62158406e821104b249f40238947019e3a746f28ebf044e20842cc8bf8808f011c415873b180236345fe482ba4fa1892023d27d019e011c312882197ee2c6c2018c02808f033c93e8549065616641c280472592189439d8b1b13aa478454346258006378475d82271d31102631885610c4a1024205882b09e60364a1480cf119a0d8c131825d24fa20846ca8dc70b3e15141f78de91b4d20861b186310ac231c42ce90710a2a37a430783431041233606e862508161024a1480cf0ac2233448783ef1b423c5c12c81e0921f1584487891b0a8a3c5c12c8116921f31dc62c84031665233606e850b0c4a102c06c84092852365448785610c62371c60888cd04b2167c2a283ef1b562eaa466c1e11199243e3128dbd0c12102c06c8d950ac20e94493890f2135249e3128409081650a46d080d91b2a36f430480cf0f7e037405e832b239247b41a495210c620e946e485450b1e09aca7381211b9a27ac4d98927133537366e68b2f089e2a726e6cdcd12362a826e6cdcd05e640f26e6d7091655372631885610b3e14bc12c8ed5022e483a6e3c54b0422167a6dec625019e0d3a466c3ef1822319a166c31f10fe0d3c0a182d7119a0b326d3c91b17f531c62a582110b3920aeb5b862508161024318856101ba02f419580d92852033c4158c5d18e2)) (q (ReplayFast.packedGroup 6 0x20b4368873b0b8a02e41f7825901ea272243cd34f18e5176e2ed873fa69e32122edd34f068e493447c874b107e541464440a5814a1cfc2ed8497111649341958b33089e27ba2edc5db10ef49341aa83488bb7176c4d9924d0656225c47c45dba49a0d540d6832b089e13542ed812110f639322edc165249a0cac35e86830cca3b548e486a52a42428c5ec8877147a176c8e2473f814a1cfc43c8497111627ba43cc0a50e7e26cc43c89f490f70454adf487993e627e42448bf30fc6433484a87e10f16059419786b5101e0c4a3dcc32f02ca225c0ba473fae121cfc24b888b16651ec65ca94ed16991cfeb84934f166d11969e78dd0878730f432b8c888433363c5b140a586aa029410c83c31382059c23294fb088226ea232c4d5035a26fc775848909ee107ca0187e3014e42544d891e5063e26d21e1c3c329f611044f643d38cca4a9a1e1c355035a13544f987b929ea3bac73c89e7063e275210cc0a5249a0cac227821929f611045984219821e49341aa81ad1c9a04841a4921709364d3c5bc40bf85ce1cfc9c940a587a602944d988f90e9620fc59e950516710296b8480a50e9620fc4fc950513e90296b8483c313f20eb40b295c909aa05d40bb80a5017e0f3c73940bf8226042c0b284d50be20eb40b284e909aa21ec43c832f0d6a25ac739868b0b56086405f846487875c240b284d513f205dc3d883cf078639ce35a94f110661b423d8d70913f25c241df868313e627d44f885c908623f3c351cbd30b650b2e86687b10b920b2a1e9c4891ce61f8c84a83d3083e2ce4a9c89f487a7122473987e3212a0f4c4d98b390d462cf21e9c4891ce61f8c86687b1212a54e44fa83d313f10b2e165952a8d47043c2e491cf0d450f4e2e4952b25ca0b2e22883d283c75a5cb47923880bb067424c8347095a4a7cb85962323e212f402e896080fb581488f406383324b0c23792c9010204ec879807d02320ea40f180210596032c0314e9782ce05da0c9c6b709ce064a746c8332b0939fe0d0889291eb19d495b4765874a0ea208dc11b0ec9177ea5985de8127024c422481fad6e23923bdc13b0d1e0d0c40f90892ab223d43bd836a8323141c23996b7032139f634192b50b651b8e25884bf0dc539e60b395c880730d04b6a80389a2f06ac8b64973ad3a21121acc32d04de25cc1ac43b584c20ed264dc1691fd525ce4b9831091af13c4b0a94b32ddd234e24f86a902ba36a416c4893a53e130c83b4881868e1a3c73e47d38cea369215ec8d3057a154ca7743b58d1e235ca9083b48f731d0484a90210fc63b023bdc2a31a2d1a260b58c9a8ceb020c9d74595893e5854a588e7888c748342ca849f1b3e118a334c7e121ca1adc19886ed0cea455a330c7b90ef5170e34384e1024a485c76a866508e654846fd43b5a43e0c7c66686610cd21af427781250bc213844408689220611d48978893076a170c3e984c49cfb066492984c30df939e61a1849f263222aa731c54b0aaa1aa26dfc5e109c210f40bf8dbf07d537ee85e86a49a9b1f8c5f949d78cca47244eb4bfb8166480a4ebc687242e4ca433295010d4a0b6424d93491de5200e92488aa828306640a04039833a12649759069007250ba302c4df0a0911267d78f29045a381a209c5cf0b9657346a643bd8d62112486f42cf867a0db213dd489192d064e14283ad1d5500ee133827b007639e4167819f019e18b431a91b9100611bc23f86ab03263e2a13dc03b033e39e416780cf0866542c13d826701d2098431896b5082610448dc832b097e027c9028de9077a2fda300c1bd036e398a260c2f305e2265a23bc115022226821decb9f13ae2a2c31f8c05183e1e6c87789e484f700ec167843301d218ec077826104ce17d413d8de9173e0c0e6dd8f3104063eca13dd15d07de246c5fd80cd9c1a3ee41158f62807739e416780cf0866050430280cd000a099c13482610c5a18c42fa81eb007637ec02080f6807700ec01b91f71d89064e181901a807703dc01d8de917ee2e7c4eb9246819b033c066848104f612fc26081430282064c1d984b108ee180427883bc819b10cc0678907019a0504303818f098209ec23f819504d239f273cc0cf120e10cc0cc81370282063c0ca84c104f639e406696b7098209ec23f86071cfb54841a54e7980ee03dc9fd91ca9ce7132427b4e6985ca0bf44fe4e61a1021fd2167c269059d050606784330822200c2609624819b033c01081412a12033243fd6b703290ef626283bd0c0e21fa5d1c01727f50a461488f731e3a0a5c7c1429197463c8c1488f989c83013c2ae93d8920f0ddc4834e3b896212d40504e39abce2852662d38903a52f0e50585931401241e1ba827b00190ad6005801d023e0ad244fc01928fd21b6aa68b368d171394ac543058cca4dd200bc017001202ea168c2991d3509ee219840e828b0434182413f801600740914079822a4734800817a807f0c6c44f803f17860d8c1b48ef0807f098c1b1890700f200fc1b4831b028a144c28e851f0d2204fca3589e71e6619bc13d8c31169d09ee44f8369234105160a2868b04f6279c09d957b00ae07ac4368156828b04fc02b81eb0022051414182d5256e279a09fc2d1027e55d497089e6801f086c10e800f002e147429281eb05060b42483c31b1531227e58d889e917b0044436c00502450c2608a84d52006) (q (ReplayFast.packedGroup 6 0x17767f1874f219a20b46d34583802627dc0098d8f18a1129e197881a88531a3c1a381430dfa130c4c1929e872b004c4fb801312f61354643934d09ed0e4e26a9179216224b21c8c4d523ca502c0ba42c1865a31420f1c68f068e52b2052ce3f1dc21144774408fa2b217748974013811e0294379808f002602920a0c6152892396a009c0130d060d5421492c50c623cca09ac011026a4bf2009c3550d063ccc0a0801302fa18c41ca414189de5854a59907c802743f498a80130cc2238483e88cb11760cb40f14013893e367c34190e9109e41f400982c10722181c0a042c1826e1a0c8f6849f09de12140cc92211af5029604780a507260b049fc88ab0656125c95392cf0c9203f45e14393a7f219ec6ee8e8b13750b069fc82c1001a19ec24b8ddd10e248aa13cc6492969078e17290f0814b023c05281e3024222ac195835502fa06b49e0868321d2279c08a80fd1c7a192417892d513a1078e04780a51156078c1a38355035a1a0c8748e571375078e052808f03c609e4324868321d24e6c1aa8429258a181c00688ab06560e4c882940510c50e4e1aa83230726129c2c188ad05ba286a2c1d6031419129e50382dd142d0e4e0908e6b022a264a13cc35508524b1431886a483c7043c34190e92736078c32481672151078e34190e906aa10a496286a525aa162c314862f03c633341c0827905e639a41738bb684f3043c09083931ce239bc73683cb1892210c61c41e386aa10a49628607001a048419184a70cb2180473488de814b023c0f180a511c209e433286491ba227ccb1b89f8814b0d540be81ad0149047e08f8a1683c7023c33181e311c209e432486650d7509e600586a50b06162c84f913704f11aee25294b5137e580c4e241e38d060d54ad5834903c623849244663811e198c3418143068e4d8c72288030c0e0032331c08f0cc6023c3329635001a1a9400596bc8cb3243c32c890f27361aec4f991bb0e291aee9cd83930d734d3438a46638d0643a432c88e10cc61924333865f04ce52d442e868321d24e6c26a9103258a1abc1c990cf0e29198e34190e90d4a4b5400584a78b164e6cb3a87892c1e0cac13684a70cb327e46c78cde82e305c452744a787261c543f0878b2d2d047e17289d2801706f4005801d036e047c15d44a5891212344df4219843227120f1c8551196235494588ba81fb0594252408f811e078c07e44a5a3ca35e483d43c38a3e065a0f1c1e306aa0a721cac6830e024b142528348853b1a0c24f86ab17a6069c8ea96d70966428c33a924f0691078e24f868309de04dca1e8787207212bc24283952351076689b92c483ab30fc08a911e837343340f140fd811e127c1aa84d501fa0a740dc842903aa076443b813b241a363485186490cc619d40ae8109273a44843e541d983aa12243d894f5187d07561aa8429116607640cc83550646220462781d51da20b945de41b9811e4c541e1849f1166066442791bf2566146c29181b9036e1f4c47643c39672323c1acc32f11410a7664280fd811e03f40ed829c861b15843248663102e19d4976429d8912135427b87ed0f3a1f8c84a849f053a04ec88f82c5821243d4077815c853b56341ae41db89aa122427b87e3212a076a0ecc49f23ce198c0ec41db833204dc911910083b322cc24f86830d561bbc965412d896a063a07ec3c3011e0d5443c88ab17fe10a424f80fd069248346c690a30c92198c33a815d021221ec59b40fd811e21e4455832b116606644498c3d022a135448a8919175e31340b382f123de09bc1ac87950f2e1ae435d87810f1642543be82c5061a05e4405829d03b2076c0468659005e1f5c09680fc8787023c43c8355064622ac5ff8429258a1a0c2778d8707860d249068d8d2bea151c16b820b094d0f0e44083c291cf4a5c854487b82ca13540ba9355215121e6047868310563224047887b10f10f0e26a8c89189a0f0c61e826f02ce5b2243dc4d50eed21e659b849f1166066442791bf0dde146c29181b9036e239c2cf8da4901f059c40786b506291dde197873f8d6a059c1ae87950f2e1e2c84a90cd062620b43bb466180a62c5a292c497259d02961a4958d1de1023e052808f0d660684b3884971116403c2598683085e0d5477a852508a23c247758323064a199c35590a30bb709642cf45259c9a048477582b1254d065e292861081bf17ac8e2408f814a023c06f81970597122426a84f70fda1e744f4832d06b900b60b38273065a00b435a831284eb033c9774197814a27cc06fc08f269e037a0b8cd8f19dd037e6c78c4c811f1a0c26a8143068e49340cb82cb0e7e176c24484f70fc21f8c3c59095219a023c52a81671d2e1ad436882d504da0c54115802c811f0d1c92689f90912135427b87e3219a42543f0878b09c60afca7680df0216044c0b38e972b9e1ad4b05864d101e1f3c18a808f0cc209d206fc48909aa13dc3f190cd0b0242541a3814302ea11548e7817102c60de406f86d08e7f135451e8a43147e122427b86b502ce1f843f1878b212a4334407956b05a90b2e0cb8347249a13542ed84e3091213dc3f19095219a0b2c52a86b526fe059cae342cb8912135427b87e3068e493420f9371059627e22edc9f3032f176c39f8879269e21ea06fc0a30b8a4a7c0cb80df07dd21ee2468347249a135447c885b0e960de441f8c890d6a) (ReplayFast.packedGroup 6 0x12247ed87e10fc61e2c84a90cd071627e484286b1126619340b38331062606d49bf87ad0b5245cc42f822b079214e21c5d34f06a3004c0ea889713e5075644089fb091a1ae464541338e161fcc099838b08d100b601681d503b742ac07a94fa83ab076c26a8c851fb61f8c84a81d5002632447ed87e3212a122401684d506a22ce499d918313ea52e4627435190c2247447c96ef13e9076e1a881db0872004c1aa85110ade3f6c42a813b069e19a242ac48909aa215419a94f5165921565959183186915be61e856f166d14466228c8b29ea2cfa1a8c1db0872004c43083510a22215443cd615056521567ed87e121ca0d541a581370332065405e80cf0802312a288c861187a245c7f08c4d056704dc278849f033253ac159816b27290d4626a8c451916045490d41db887200b4009851103b60d541a78fdb0fda1e743f190950fc2408433286c909aa0d4442a813b0cd121569cf835c86a30d541a78351223e1a1c09d810911a50d461aa8351167e3f8c6d041db8872076c288480b8d0e5a92288c0130a22322c436912d166d144621c8861122e5bba242c48505ad10e6009887908724d3c288843993e63f6c3f6879d0871144601686c91232245428847b99fc2313a39fc73f14a11ec665f8b9127e233c23c0c109213904e609c806f02bd1cfeb848b908d8f1384898451182ce23e49ac83310d6e20bc3a08745212a1e2c87287c70f2e0c4c28883108cfb0cdc23345398cfa14e22b7c337022a119a242c4850ade5a2a339c4d5105e19cc47f468baa863f6a1b8c8ad18890b0608a888283db5a3491b84a5058100b600984d506e200b40d381ed0d1604ec87a85dd232604246a48ec916fd1a2e0d383550d160d34a8386c70e7e3b4c3c08b1705ca2d8a39fc1a706aa17ec76f46c7aa0e0d541a684d5173a33dc841810925922fc41728ed28d170d5434546bb826e127c959910100ee04fc1a583a88bbb069c27585dc8d17069c405928c8bbb542c15941ed86e200b40d384d50bba0cc40f690f502121aea0f6c5dd00260dc4016833103da069ca188355069a3b4c39f8c4f246e0b9442a8b148bbb004c1b8802d03da069c26a85dd027643d48c981090f722e022eec01306e200b40f681a706aa0d34a838edf064a3b4c2ee8b972ade313a2eed431002613542ee8b65277233a22eec5dd05ca096458c462985ca44f2159c137093e1a1c46b90f52d421bbc2268101180100b61b88013005a0acc0f683310b5e18a431ec6870d6e0cc41aa94cb04da4bd2314c4d50c522e3a2d7c5af2422497467745af971e2d8c28cd0e71fb50ace016801306e207b4198873f056648dc2d790ae85672e34159844b21ad07b624f8199026e3bacae2910105624acc8f686a50d0a19d428c851b2ddd00b60098371005a35947ed81ed0fda45f45ce402d80260dc40f6802d1abe2e5c36396370b5f112c627402d802613543bb84d517223f6c3f087e30f164254866960b221219240168d8d16c907b624f84d5033222cc09b8eeb2b8a440446b8109055a0ac49598edd223e3a74352806f212a07b43f18eaf1fb607cc5f543718f6221ec24b88cb06e229540b383310b5e44b44e245af8d6e542c0d08a4722a236143458a4286e31ec4465816711f20cc435b9359105e1d043a2909506e21e2c87287c70f2e0c4c18881b50a2316bc31e848d09aa1bb41ad867d0a21232e44b873f13e91a2e3458844912f23e419888968f6321ec24b8013119629746b59709173a542c0d08d5922a231ec20d8d490c2609ec3d848cb90f6125c00984d51196295c35a81672e1223e42468b970e821d2c42d950b034220fc6ab91510da21394aad8d50919721ec009849713f6135424697090d6a23e442d874b06f220fc41695050da2171446581a122a231ea465cb29171222ee21d95d090f721ec45d89f9269e32220b8c1711fb61f843f190e5212a23e49098a1a9177135439f8c8509122296198881a914315242cf473f89aa0cc439f48819aca4d3c52e487b802621e66458877a69e27ea42ec6a720aa1aaa42ac85d189e2e0ca7f884504b2215242ec6b110ba211486689331046172412c8b2090bb53fc5964855a19a2c94499484389aa195c85b93449017127c06c92b29007418c0428eb88faf4e3c22b47d38a8a3bca3c0c33702ca119c3a88109024e440219ac1150f0100562468014817f0cd405f89c48f63110477c478185ba49b232cc8a500ad0ace5c68c4f172e0acc5ca43959cae26d2160c9bf138e271496c89b685670cd4a2240bf821e123405f4013858219641ca81670a0247943a5883f212a1e5c3a287c7022a0acc00983950cb2069ca55866d28621bcc26a87810f624e0c6b38d410d9a116422095b68f6349a45f786572a551e069348be08efb0e34a5f46598582045426a921b0cb10b06159801318810ace009839505820acc02e8499027613540d3815b02121ee459d46bb930a0d72159c01309aa0acc1978c870c53122440d42b3872a0b0431481e382761a3ca90834703c606640ca82b3019e0034031462980262cea160c3950c520b040d394aa85830e5431480130de632340098c9300260b0426a873e8cc71d3c0dcd095230e06e232cc013190d18a60098c870582181e24484d510350e56009839513ed160e2278b3a872b0e54009970916750e562c18e7f0729180636486572a81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b69728dc5212a117c6a641d59fc2281a01dc3bb007503f6207800c81d740fc2f7402d86f203f200ad0e524c1004e0168013002a03ac62041258d624312016c12503aa00b40d3801309320054ab7867d0212427462841d5824a005459d802d2a16003424c8015124246fa0bfc081256504960098015024a0cdc22789f6824b00544fb817f002a2cec0168445002a542c8b88c93091a004c273802d002a1354640816711f2216c9ac87410e960de41d6883f024a31da0bfc01513ee004c016801502fe542c198858282ff00546468013002a05fc640412589ba04920bfc33111f2456c1b6417189ca4b8a092c6b50da21f3c2e280fd87560faa075c6b70662045426a911f0e821e2c0b090950f2e4394376835b08ba0a34a0240bfacce00ea043c4b5229900b6009830f002a321a009c0150026325200ac02d010e1da407580bf010e0054016801309aa04949878125066e0d540b880fd0c923634466417189da1a1c8748cac824b049434390e91b1a19240b890bf022a2d120b8c1250d0e43a45bc4125aa0e04940b890f105e20b945a0417196963f845ae412584ce2c4419a8b0e81d700b40438769010e02fc00a801301d618f40098015010e03ac05f8355069e04ec59b86691fb503ae05f8015005a004c1aa834d2a0e03ac09285af0cca482c2c9858b02e20e047e28fbf08a2119a092c841017d03ae00a80132a0e0d541a680bf005a03ac2d7920b0b262d5c905859325be2c4c1728f8e81d702fc36480150026541c01682670cc20d443cd8b5c817f021c00a802d002602fc3b480eb02761a1c24f812502ca43a46c686491a7e122416290a8824b03ac3438b531722059c08a848922c242a2075c7690f62122463a8125188a4fc4a02864901d504961aa834d16a62fe45b240bf802600b400a8087093e0494332920b242e164ca83817106aa4b7cb49863f242e2e040b280bf2b921d048108fe319c102fe67480bf17c905c62f091c5097e36fa092c087005a1da40098125191604fe24484d5094d04960438013002a13545ce8b911fb61f8c86691090c92363426a80130912541c40d411f810248b205fcfe3211647ba043c02d002a004c26a8087031602fc09f8171023e4c3c34390e91465047e05f8171066e04fc1aa818b035a0d340928ed306e24b7c08f4171827e02fc0b2818b0e7e122416086a50b2628ea09fd709017f0d540c581ad017e0cc4af040bf831612944e383930e7e059c0bf82c123920ae2043c02d010e02fc09f81710d0e075424b867b1bba1a9c32490af147105c60168015010e02fc09f801306aa0d340b8867b1bba11140f692f324b60e020f6c4d514720cdcb7692371f7e3f041e68a1482e305c4a3281ed142d04fe26a8696817f021c009970913f5021e01680150026021c34380bf04320acc19889c50f3604fa10cc013005a005404380bf0d0e0864159c4970cf6377494b82b284334d3c09f40bf8d0e271c0b3882f0c9249145c04087805a005400984d504320e4c1e089b7017e021c86943c1802a004c44b8393938e363c5b24371940e4fc450b42b3937623fc3e388390ffe2dfa09fcb8f137e19cc324924516f102fe05f91412d1a0b944d74015802600541b8839306aa066409b849f02b64acc09f80770246007c15986ba877308b46ed4393893e485c09b835503324acc1a580d903290dc60168e8b002a004c1c983b906e23f6c3f18167212a47946214371891222b438a87e121ca0dc4a7f83a5120a0acc61a43b999120ee4198884318790ee63dd8cbe87270054009839311ae3f6c3f1909509aa0d541e04393802a0e4c4bf897d2ddd0e4e1c980150026135446b835506960ee44a0893f2ddd0ee6a7f8845212a0ee21c9c0130726325c00a801309aa322c24487150fc6433422591088727004c1c98c970912005400984d506aa1c543f1909507830d2c1dcc199026e494c8e091008727004c645438b874a008200ac02d1d1600521a8c6b10c510c1633d8ddc802b00b400981d5060a0054187c48909aa2292092cfdb0fc642543f090e5061e04943248665102e045490989fc861f13549098e97139a38e4b4989fc824b138409291c70d5e1afc87088691bf5005600a89f2860b00544fd42c18c92199416090a8802b1354087921b00290ae615c812104f21a1c087835525aa491465a8bdd04c20c8431f8695037e394a15cc687091a13541aa86652d26485c96a8ed5248a11bc31f83052a421a942c5816711f242544b687e30a5e13d420b83b91a5e183469c417f84f21784270848d09aa471c25f88f910b642541bc87e3255e0faa075d4c519c100561a8817f04f2005418781210572178c343848d021e13549228d2726b2216c1e283c1078e0de47238fc701d6372a15cc10f06aa0c8473d417f861e0d540bf82b9064105fe2f0810f21c61b8425f864911fe05fc3e580a32c7d0c3e00a868709aa0d54332969325aa170c922863f1a4e029c5eb816706620bf45fe4015891a0d541c5830f0bc2005415c8c9d0642468ca02430f891a13546c78ce326b2216c1d6837919b233ac2c9849b061d0ae624684d510b60de415c401589c2043c6eb812b002a0b9c32483930e7a471c1bc9095097e57dc1f9438b8cca4b546c78bc5066223e417e8c2a86a3059c6c7882f19e2192434392451a7d0756009802d03aa139c30b84d506a2) (ReplayFast.packedGroup 6 0x31320f1cc2d02ce078a19acd63066a32f2303cfe11899177e18585750789170e18589f30aeb386c2ba94130026474c597458b8026317a2bac9b3031a0c7413b430b86161cea2b7c93f13023f8449744ed8cae194c6b644e58cae1ffa1a9d0b5004d0c2e1a9830b13e60f1459b819b095b0d0412b88e888530d04b6a84f10bbd0c2e214830b079200e459543c9802630da185c3c900722cf42318b3b285e042418544638352118cb4c4039835204ec1a0801f00710f260098b2f0026318c2ee83570792117a253d4b310f1117e0098c60879306741e4832b095a40e2214c9e7031a26cc0d190fb096a117c4fc81a3201e27dc26d86510852421222fc1a321f612d48078a5d29ee296a214c83d0f9247321a9c353189a322c7f08c3c83ab29440ea8a16878b004c62e4353878a10140d4881f06a62cfc9cf842908be2d845a08c7506d60904488445f903e06a459f8429273e0d4c7f08b51169e538463a8b471efa097c3e68b5e88534e7c87f8b631fc22d42202c9fb20a227a21e4c65107690f1600983c507922d545b98fe116850f261a580130ff6058c6328c4727a630da1e2c01313fe28447f08a2c876b136c8c542e385c6191a1abc01318c90c3e2e48a2085ff06a4775427783463baa0f2c013165d063600989ea827f1a440f240638242043c73d405d9b223112009c05d09ca1fb43ce80132bca018a02ec18d027e018c009805d2b0610a459b418d80c6225c1e2413f80c604fc9a684e4827f01746268d8f00c501f61a7832f1f3d018e09f807d09ca1f84872801324f2018c0c6827706562cfc347934322f62cf213bc60700f9063603e858b00c62cb209fc13f00f9050623895aa80fb170c187827700fa0f140c6814102ca0cbc8c881092b520174634418d85fe01740b28013065e0d743ca90210302117c5d7818d19090bfe34786bd028204ec1aa88e12b2e180c2ff83b500ba0cbc00984ed05fe059409d805d06aa0d5c3cb9095187a5484ad194bb0c7e5724639430f80ba01f4644832f06ba1e5c86695dd002509de03e956f080901f602e8b3700c701f4187801300fa19dc374814100ba0f242368331122e49e4426879d04ee30f403191f3175d09de13b801288db0034067890711e10f26009805d0662313417490d884ef0bd432341e398324f4c6074119823209dc904407d8282004c1e484cf09ca1e343f19095033201f40f1846d00fb066427287ed0f3a1f8c84a80130f1a133c03e97011749078e0f1911f02124b245da446d858a13943f185810026473462243c988da129c0a0846d0792078c1e242ff85fe2eba1e4c46d058a017400983c9197e359426d919a894f01749208c8a88db0174626814100260ba40cc8edc880b017462643c580ba322a165c6b11045050600982cb1cc20502165c2cb00ba0d540be81ad0132004a165c2cb13f610a44d942cb859605064f9805d878a004c1aa814100ba137cb88966f13d90f16b84814086a3101430842db86923e7a0c6c2ff0e9905062e1805d09be47540098141060223e484a879706c1050602e84df2cde26ec009835100ba137cb2d950b078a1af483b81a122da16842b793cd212611cc87996e108da06340a0832b094e3bfc2458ebf1e0638842ba857701823abc2b691e90c2250942d88e4d0dbe043c32482db142515be6278d8f14690f1602e84df2cb631ba1a8c05d09be0d542229171244e1e4c23883510d7a23848ac95ab0c0617fc1e28ed511861406ad18ba10dbd0f161e28b4486a301748b884df06a10b6e33c82e90d35017602e82db1082004c1aa9711066e18f21c9c48b0c9e1f5a16dc3c505b60e4c24c8b3d124a310c1d291be87270b6c1c9805c85b701741fd801280bb004c314856f0c52126416d81a7192e140402e92eb01062dfa280c6290de618a416d80130916323c2808c5317660cb4903901323dd18a616d8629065e18f64fc8737002518a631e862905b639fc59e462985b619cc629456f86aa5c4216dc0130cb60d54b88865b0c5215bc26a82db0eee27d216dc01309161354327856f02ca13a4973844513e25b8c16d83ad0756028c4f784dd2cae19ec969462980260d54b8886288cb7004c334865b0932069c3c096c08cb7196c334856f1cfe26ca33dc0b707da54341f84669802619a4a1881a70de619f4ac9867a8cfb12640098e492d8119ee009864f16b2313ca95883d10721f243ee95d30d3204249648b108ce7363c4fc46698ade004cac989e88cb718f400984a70c9e2cfc24c8137033a3c2477592210cd918f664b86298ade27ea096c12d20710f1634f801285cb0f14af740b381660b920bfc19902fd18362998820884700ac21145fd811621f21f9c22d07e5178e30e8fe88b873aa400945af83fa59122d4c3432111162e49380128b0700a43b043d187a21efa2b7cea1002514e626a892c8a2300ac48944edab76004a272c7f50025129e3498012894b4b1c2ff86032c6a003484d401f803e592a234c4d70e8d119e21d8704887307f432d407386e601ca1f9c08b10e90f261988c8a8183024406043c58d2624da1e0d71116790eee2bb8bda8727004c38789f887030bd4ae5437187f217f21a8d66f17010d360ce90a4866b3f8467642e5887a40ba0acc137033243cc0ac42c5820641da160c32f0ea10ae641b921285673634b0a849f2962441210cc3492d09)) (q (ReplayFast.packedGroup 6 0xd4c1ea852716990f560d49271044a10a431b85f286a7089419382c9198619b411282c90be64e0c9c38cb6827f50c41128115027e185c2f9835307aa10a45c380a70b9a385c5d18e84885306a480784b5044a04dc85386a1031e0c9c5d18e55013637a21eac353044a185c2f981150cda0f541728b87014e17347418ba31c290f5601c857486a7089430b85f3022a06a424c86570b960d4c13c8e851fae3e5c9d182ab1c1e3cea1a9c2250cda0c9c7db413f827e0d4c1ea852717290f560d4849904f23a2c3dc4353844a19b41a982c917290d4e19380390852194c7de413f822a50c426a81a90d624d14272839308ba20cc41e90e50e921bb4195835324e2239420b85271706029c2e7813e86a706a44728b93276e2df2194c11509aa0e4c6a04075844a01d40c485270be606ac78381c38bbe29542e78a3e80eb135409082250cda0ca42ee83d506a628344318a0b10ca26d45018a0918261ac433b864f09160ed405381c30f6a0cac50085730aee28149f1951500ea272a1a9c2250be6135408a83bd06a63a0c2efc5cb0b9a290a1eac66d02424edc1ea8a008bbb0ca491d8a0108d319b409083d5822a3a241dec6570ca629621a9ca550726294a194c1a3136a2714a7b89c280ff058400f835300fe0ca4b78863e8653004c61b81650026177a03fc165044a004c19483d508d201fc2f985c30bba069c1de8ca9194a48dc0538c991c12005cb5043bd844a0ca40098647077a343c08a80a71cee2e8c70443bd89aa059435886d1077a20f43a4863c8c8f069c7d8924f21ea5a847c38dc902023cac1448f768c7b004c664811502f5177600989ff024211dc73b407f80261da44ff807f145511a6009943113d51166a64883287ab0894194801311f90d4e0b0801f07aa0634b78801306a62d0c5b884db0d624d1432b84e5022a1174419883d16ce43943e486eb08b20de43b48b6d0bf22dac041937a86a70894194849700261774a18876911de542c2f985c306a6029c2348e0886a7004c6878ca51a16341c66486b106a613922e1c5c30b96173468745c39a36173c68543d5803e0f540c644ed82ce064a1eac7e9044a004c1948ca70cda0f547744469913e005c5d1815887ab004c0ce8b4316de53dc5b8418b844a0c820b0c01f02c2062c6454391844a0c9a0c5c16506ae062c1ea8391035249c420b94e1282614846a481151a5e029c0bd85cf08d10f561c8941302ca045427682c907aa01e40bd8d6d0e9620fca9843d587aa50c46aa43d5a862354c6a891cd2466575a0c5c357141e062c1ea8a5d12de12b61b490aa87ab0d5c0c5849707aa283c0b284db022a195c0bc874b107e54c451d8ff514890f560538a45035645420c5ca0f03160d5a0b0c16107aa32fa231c8c90d410f5600983911955058600f81611915093e7b0819482c308941ab824f022a0584a098463064e31d47c58e7b1ef60a341448fbd27463cc20b0c497138e0584b7a8a5c849f0d5c0c594130cda504c2768225064e3ef20c5ca5b02ce01e468b8a4482c3136c4e381a32dee538420b8a45028b029c2e78469027f0f540bd401f8e76058400f813f028a062c1278063063a310a127c10f2039062e00f85c3028b311400f813f02c2322c0a2818b26b6078e3248dd08317374412784ec828b051462a4161803e04fc1ab83c5002630dc0f181490242298c0868013061653ec0c5843102c1078e0098c37021a075619e812902ca004c41884a11fda19dc630413f8e76191c31e81d5027e0694b0f413f803e078c6458a07095a04fc52741d58c8e18f40f1801f03aa19442e195728ca332fc678826f0ca2359418e8c751ef5194667890d5197d191e0f18c87003e078cac745c382ca170a31ec3c503c7078c70d863d063a504c090896f2b7e39ea31fc4df002659bc50f463d8fd206322efd3bb18c1170ea648afa8aeb10a4171c67705c6148466f43958d6219dc1c9848b0c9e04240e196fd17750e462908cb483c7007c0f1825d1c3509e609d868725d657d4b0e920c83c70f241ab830b027f059403f407380e60e8203fc657233a479200fc01f03c604fc13c8c3d003e078c09f873b029201fa13cce1b049f0c74031c14900c507261778b40827f0f2400f81e3027e0f120b0c61302c23a1a09fc01317ee04fc0a4810d0da9058662f85f918b504fe1ca8013027e2dcc0b3857516de125c9a9413f872a04342e182fb0bbe04fc24b868704f21a9a09fc14902420bec17b814309be04340098bcf12aa254c35b848d02ce42a41c886491b9a0a343a081c9049e1e2c36f81610d820cac09f45df802634840b384970d0e123447345c3821a052477b439586ae004c3c28c4683c7007c0f18395187a007c0f183951912007c0f18395024a322a1cac1490b86177c0d583948bbf170c9d581ab278e2dfa013d0e5004d170e0d181491cad15d633b8ee288533f8467a41e3803e078c1e281e50792125c0098149021a0d5c09084292a1606848a88e8b1a26343c68d841b0bf2340c22086131d0110a609283568617004c63141e3803e0f240f180131956348c6908651021a22d4412873d2525078e0098c61184a318a00fc30b0aea007c25685df04ba2c8c21481e2895b004c5128a0713be01fe18e896e803f0c2c2ba85c30bbe2cdc09b819b0c7a0d04b6a801f00fe12b460f463d866a4e2c61e862985c6) (ReplayFast.packedGroup 6 0x93412580d51c62013431f807d1f660c0c1d1806b0086153c38b80bb022e1f6404b8fbb0bc63d8a03ece311f5a093403e8635224a3eec7fc83f915ca107c578463f849a379c7d6807d15b2107c56e863504ce0c0c53f463d805251b42c14423a06a3e941e68ad8849b09347dc8e0d1bce108a314c0dd1dd5181e7a481fb83f63e2a2efc2051f1510fe0fc8f8a884710fc7d642138c5e084a126cfb901da03540728fad1c6236ec21182390486238c7b18fb30a66187c1268f49040e40a47d283a307962b62211cdbb1e62008c11282291ec6025c2fa80bb1f76010c2118fa481a7034c71845dd8e3601a22c8c61f1f5914ae30c945480473cc46dd852b1f4a0fc46dd88570ebe1f6caa585490aa63ecc7de80231f1514ae7988dbb07960fc429540a99c1a36ec2a780a91e6236ec1128227022e3d8c7dd85b7203250ac11d8e310c2e3ecc18185370ab259249ea857a815338341dc8f31004a02a439285c10e36160c7d985911c62142c3658f488b233cc470683f12c9115d62a8824529a515be118927c8ac709141dc83791f5a0e8c272863504225ad429f95572a4a19947de44e5879a40b2109c561042648ba255c53520590ee6046808b07723d8a234cde71f59116660e8d290b9634b2221c0ef1dd510fe1e78aa0885308047c543f183fe3e2a1eac2cd1e910ee680c8e30872707d45cf407d80fa2a940d08eea865b543c56b833b15710bfe54e832d15350b8e54e829d86622ab2096c137025909e6a168d3080fb01f413c8a61154a0a7437982e305fe111493784b31d7a2384acb86030bfe2a744cd956723660bf49538889221e29e21a6cad31342551c56b42e38de62a7416d89a923660bf41338a8485b7560c4cd427985c62a9203ec07d04f20b6c25b834d09be59bc0ed8a691346560c554434d89be59bc56442c182d20b0216dc07d154a137cb7d82db04f229844cd8aad02524964554432fa8be3d2216dc27900fa492c552963109be10fc16d85910cca06f444c885112e2225216dd24b1f162aa44cd82ef153509e613c82db14c20bfe1a78f9f065e2a7216dc27900fa1af4552849909be1e4c3728d87053a565c4b0856b06990a7649e82da84f301f4a098aa480fb01f413c82ff154901f65308279154a069c9e38add034e4f1c04c807d053a2bb41f88b06853b47542638e1f034e4f1c04c807d053a0fc41a8caf302d217c214ec1a701320a74575434d8b620d420b0c44715e501f603e816084f30ee41a6827914da29bc4428a6b14e6265444385c91f7255841c98a7107aa4c246658a6487730d341dc827887e30e4c7dc85c915c10ee65528aab154e2a842e48fb90726361c6c49505106640849568aa9077212cc261904107ab15342b143b9a2ea2a6a1a6ca611dd62a7413c81ad1542266c1dc8b032b06445c580874f069a4a9a1dccaab072b54149af911687271a0c351416194ce2b2c56a8ad102c22b5a1c8c4d72b090d4e5b485c916e10d3686686492b490cd61058f4885c706ac775427984f20cd41a68ae914de2c0c1718b04869b2a84555899b14c22ab4952935f2a090cd619a89a715d229bc5818b0509ae4974a648827189e20ccabf8b00866b446c555432986522a4c57485cf16050ca61948e1b0b9a2bb2194c5cb260d09e613c85c506522bf45738a6d02c22bfa194cd5f1a962e346ae82e389ae5324746427984f23ee213dcf8b1e625afc0ff945f1b7509e657e95bd15cd09de00187528443027c1f583f100860e1428a8220831319dc358844282e7004c26c84db1a1d058622c9504805b14e401684aa821b043c0b384db2a0a20cc41e87cf0e921f240bc83c70a7104163278a288127004c5b687cd16d101fe909833b012501e624c834c80eb3b9c1dc8e9080c737fc78f822d1f0d00e600f80630071007e00f807500f200fc1e4407580720524086807506d23a5203cc391003d01d60c5801e807300e461e80750072007c1128079034a05cc24f810500fe493c6d68dc92a7e2eba082c07504c600e403c817300ea069400f82252c3e15bc63a849f02c204140c488eb037e3c8c16f894106c649944368f3482e701d403c8173114600e463441c39b92073c022815683133f845e241738072058419a86770c5101fe01c860702c101e601c89f280eb0f1401cc161003e01fc01c84df282601d4b378a0080eb504c090896f022a0da47264039807201d424c81a900f2538413c81730a420b2411285f32bda32ba0b9c1a929c2089429082c91c3e17cc0b98613191e09ec7ea85cd18f105ce08a816509ca20cc41e90e50e92458c0bd8cd4827f029c2e68e1680f3059403c943109aa14841648cb30d620e54afe8cb880f30594a1884d50a420b2409f81891a8a0b2429081150cee0b8c329807902e63ec4ae64189822a575c1c9883d0e9205ec695413f8652353c03c8d6680eb059409f81c3141a1ac40c48074838704fc11281890a4e04842f981c3022a3a1209fc46913cd01d6afe8a02807300e4a098075136a00fc13b40758072504c03a812112de04541b486050862185c3098e870bf227c203ad41309be01d492889c080eb504c8b889f48073089403a849903521354a18813f06a6304c01c827907aa2d045a88b470cfe1ac405387b51c3e2d2201cc3530cda00e42908b448073089430b85f318260c9c01c8fb727020cecb5b8f9c86a7))) (q (q (ReplayFast.packedGroup 6 0x187c1ef8fac81633ee4028807d0c6215840698f490362383405883711b8e084c02881f10a9610547b1822b011a01f41df802507e10dc6058827b00a102c603e805101a63d240d88e0d0ac218c47dc80b11e62152c1088dc7082a3d8c1b882139b76084c1cc83ee86e301f41df804f004a0dc4392839c882b08c42de8cc4873b023411580ae86e31c6cb2340b180fa01440698f49036238347dc83bf045a00bc05896aa83633ee4471827b11c63cc40a58f630452158431880d51c6214343aa8857035e36ec7d28215073222820a5c5bd0fd5034e02885610c6201f46c38d890416521c0f5806100be302428a86110766109c89c405180fa0efc7dd805101a615d46dd814b1f6606c47a481fd06e238341dc8025073a51821b8c5591b760efc1f083e71f5a3e9430e8535129e240a0d8c14b1f660144069824500fa0efc1038251205238347d283b90955052e02880d30aea36ec2a882451f76238c1088e0d03a640a41dc8025008a3e9473d81b11ec6052c7a4804f036703ec3b1843f28c103ee0d9836f0e12114407d8fbd10123dea0a5c0d300a209142a8821103a6011473d85751b76238c7068025077201f41df850b1c6201347c580ab0296177439241b181a60144122855104222592069c0511f7601f479880d306e23ecc0d88f49082a38c480c8f63044e38341f080351f5a1ea430e87fd1299105679883711f6606c47a481f700a23eec03e83bf28a61d8c39187a3006a38341dc802f015500d629b83bf07ce3e9401a837a83633eec1b88fb31e6214dc069805100fa0efc0d88f63044e38341f083e71f5a3e9401a837b0f421f642f1820981aa38c20d8c3711f663cc40d880511f764064718823f013e38341f4820900ae15c420a80f31f5a0fe42148a8087d301f41df8dbb0606108a1b8c0d31e6201447dd807d077e0dc47a483e91ec6089c70683e71f4a09342a1803503ea013cb20944e87d301f40288f3101a60dc47a48fbb077e406471883e91c1a0ee401780ab0e4a1c34b5f945287d308fc02843719f760efc2858e310fe23d8c11380911c1a0f841f38fad1f4a0fe401a854306f61e8439581fb049b03946dd41fb809a030a069cf3103f63ecc1268f6300a20cd46dd8fbb0b5a01f41df80d2866b01f41df85830eba1c9c3d4855f12060cd2126cf3103f606c41268050866b3e941f38e0c849b3cc47d9853700fa0efc11f81531c1a022401780af0e4a17042148dae83f73cc40d880511f7601f41df81fb1ec616b412683351e9207d46dd80d381ca38341dc80d2866b01447dd807d077e142c718876d0ede1dc43d287270abe38341f38fa5006a150c1bd424d9ec63eec5cf8215041636ec7a482cd28c238343b183e70eae06bc7d241fb9e6206c40fd8da9042a336a0fdc0511e6206c480c8e311f7636ec01484e51c1a415c392870d03f607d43f88f4883f72e7ca298334836301447dd807d077e089412582371c1a3d8c1dc85ad01a75b142af40519f7601f47dc80d3049a01447b1822b06e101461128fb9077e0fa4107949b29a640c48148fb30a2a14c42aa8f491f4a41847de836f1c6201440fd81b10c3215642d3944f0af21d8c3ef87d50c9617421f4cfb91e6208b41b8c0e51c19093606982251f763ee403e83bf1b760fa41b88f63045638344718fb30a66186421c85df049910e64718fb32052081c21c8f4886e336ec7dc85a700fa0efc8188f490c1a3ecc299861903fa09341b88e0d004a026c23e460da0623d2403e83bf11c608447069029004a0fbc0708e31011602ac392870d087e514a1b8c3df01aa3eb41b88e30838b07141438f8b052e0a2414a8fbd1ef639ec320957487d33ee40698f3104523d8c116822507d109366dd824d1f490fa66c18e0c81a73eec7dc807d077e0fa47d9860d10021dac06986471b76196c7a486691ec61db4a2b8e31011a18fa334c20f046207ec5cf465ba0623d8c3b6865181b238c2323c0d31f7601f41df860d100e1c9c40287a51002410c4818fa50c8e1e7c7a4464780fa0efc103903120523d8c1218e0d011a009405740d39f7601f41df860d100e1c9c400876b1e62034c7b1876d1c62157c31fc0d51c19157e017905a81a701f41df860d100a170479885831b76200482186190b4e157c7a481f72d56514c0698e0c8abf3cc42c18dbb00fa0efc10490750fd63834214875887d33ee47dd807d077e0fa4471854b1c1a157c6dd914b1ec60234a2b87710e4e02bc01893ff1f49157e4718e0d00fa0efc012855f042240c41188f49087e2e7a2afd6c71ec50fc645c80ae87d33cc403e8fb907d236ec0728e0d005e0efc6d480d91c62022c05787250b825afcb5543e99e6214f47dd855f1c1a0fa47a48f310052142c71890570e4a17041f896aa8abf14f47dd84e51ec6158c7a483e9809e07d42af83e903bd158e2858e310eda1dbc2e083f110ad139611a8a8688fb38c40459453073b40540554213873a084a211c02501165924acc80aa849b240c23e852a80fb110c1268dbb00fa09140548e0d1bce3eb421185631f4a40a410882071f6610247a4423984225ad463881d3205219940228fa51f7a114473d40a98aa2091408b8fbb0472094447180ed1ec603540f882071f663eb42d68e311e9218741b8407d849a3cc46f38fad00fa38341dc80a91f4a150c272407d9bce3eb46dd8f310052) (ReplayFast.packedGroup 6 0x6c0098f31045257ca030cfb328ee36ea02fc24d00da0dc42b6945f03d607a4030805f1f1636ec00d80131b12361c21c8bcd041e108a21ccdbb0036004c31886331f6608145e3826123b90dc61268f630036004c1b88c5e884708147d943719f72006c00983711c1a08ac1f0437191c603b431d424d8036004c7b18fb91e6208a45fb82551f16006c0098261179a07fc126402b8056009470142438ace51d40308370843f144c28a949d03d5083e2a58c0883bb1a3c34641c58ee6178a044c225043d01b60368263011101b67dc801b002602240ee8e0d00da083c121406d83ba38347a481c51f663ee4044842300da3ecc7dc82318c3e11a2036cf8b1b76006c00981f108723d8c1188bf7014e01b423444398036004c1158bf704b607d2211c1dd1c1a006c0098fb90112090e1218f3083bb07147dc80891f6614cc7a481f101aa38c40ee861f084507762ae81dd0af63d8c3fb814b2086514c7dd442381da3eb20e2c01b00263ee404482111e6207141f8ce0d048708b4af941c59e92022406a82111e6208546dd80291f7214f40f88e3104863d8c0a581c51f75090e114824287331af49ee43178e561c5a121c50d0eaa215a0fac58b154d02260fa8fb91e9238341cc808907e20c5c798842304ba2e7c81482430872172c5d944399c1a006c12e8b9f014e2f7c6f383ee8853013c03540898732006c00981f51c1a3d247dc83f10852110c5e684391b76022407985911f65110e7068fb904ba2e7c1158d8b1ec510e6012801b00262f345e584250e2e1c6439187a307a23e94814822504623d8c046850d015a38c420f80e11f5910a61cc81f51c1a3d247dc8f31062f5aac3ae871d062e1096027964687e30e6400d801303ea38347dc83f11e6209841348bf72052029c9488bc88847006c0098ba687e308b41f843999e9210fc18bc4431b7502262a583170112168c8a58fad1f760e647b1861b0e0e3e921fad4d3293615543524223813e184c83c927d04450fa62598778872712cc94e42438dc2199434a41f587d207d40a582351f723eec06a80ed1c623eb404f83f90c36104463f41f587d2035407680e51f723d247b18e311f5a36ec0fa825d04863cc44718fb30a6607f430f81dc848708a41c941f59e92006c00980e51b763ee40fa8f31048611ec1fa8bf70dc2170a0fac1f5174d0fd61df8f4911c640a47d98fa5126a09321f4c3e9029608d400d8fbb0026035407682691c623eb404f83f90822316a1f4c3e911c6006c7d9801301ca09a46dd85df174d0fc61308b9e87d30fa412f8fb91ec63cc41148cda87d3006c7dc8f631e62004c11483e184c22fda1efcc5d073b004c552437180be302219ac54b20890cbe1be8be684f715b4a1f948703d60d0c34780610dfa12fc2dc864484731584309860f125216ec93b9044844715ac207421da3525be20d7c1af1f5d04b60968fa884271c6c406420983d2079c289800503a5073e7178dc3045a388a0d8c5bf0dfd06be79482291ebd04b67ae82291e4d034e2de8d752a2a088a061c5610ad21aaa058cd73039e074c33386a4815f089410e40898a9640aa03ec91f07e9014686182d6809711d425d86fa806b067409640018002030a00dc051011218b42d8801b0aea09142a88dbb0bde02bc7d9803503e207f40e98f49000a517201ac051011218b400d82450aa216c42f780af1f6615d46dd807d077e00d470683b9004a012c7a4804f0156566403540af8ac208e201ac5751b760efc1f388e304a23e947d982070a6a00ac4818f491f161e843d487ab009e157440e401b80a209ec798808900a201f41df801b1b7602bc7b180e51c1a00bc113855f0e4a17046d781af0a6e3e947d9821507321ab200dcf31011201f41df8065006a3d2400d8f6301a63834113855f0e42143405840d3809e00a41df83e71f4a150ca1b837a816318a4718401b8112014403e8d871b1206ec11b9019047e054c04f8e311c1a006c04e83e90a8a158494a81e0815f53f404440359e6200a40328051011201f42b68947076602bc89c81eb04163ecc7c587f11ec60cd41138e0d006a1ea43ae967b0a820a541448fbd1cf641947bd40af811201442b689470c5a01f41f0862b084a383471887d307d1022602880b11f6602bc0d880af03e2022403e80511f7202c47d980d31c1a0efc01281fd1e9250fc8188e311ec608ac1ce903728b502be044807d00a23ee40588fb301a602bc6dd945f041e3d242ae80f307de155c814914b044a3d8c2d5904f0ca102be0588fb3015e3d2403e80511f72034c7068025077e084c718808b041202aa109c05100fa3ee40588fb301a638340128089077e15bc7b1839d04131c94386879e815f01f40288fb901623ecc0698e0d01120efc103943f084638c2044c0b11f6601447988089060607dc197408980fa01447dc80b11f66034c706802f045a0efcb55875d0e4e157c0578f6301121852069c0d30bbe06c66dd945f0c0d034e12680d31e62090c1df804b1e9206c47d6806d1f1506c61df83df126a3e92036c04f0aba16bc3fb87f90ffa410c3d1871d28b2240c03682c31f4a39ec7bd82a722b9012e2b6820703d640a40258fa5120600aca1b40d382963d8c2d5822901a636eca2f8f4903ee517c7a4855d02963d8c11485ab209e0822069c533077e160c3ae875f0f521c4c48185d31f4a)) (q (ReplayFast.packedGroup 6 0x2df21dcc6b509a6019c1dc85c52bd620ca1dcc6b509a6193c03392f9264620f21d5c49925d50e5e1cb8b0683ab043c0ea8c64805b059427486b50059094e7538de081272dcc0498b54820b136c51481052b5e0f1ca78402d89aa043c016817504a61d043a287cf0f8e0eac9908538872f2ad44d4812516110e4628a91f8861f0c3c515437785b65244669433f96e20cfc66842dba9020b6a1bac33d13710dc655a8b0713520444300435bae22299a197ca2b06062dc218bd4db234d0c0e094816509aa043c88e917885b70cec5aa42d5821e4fbc8bc402d805a46d2166c4e702190b061aa82c12e22045a160c01305430b6c08b427b85460b5212fc99f24ba2652109c213049a03541188013047220cc87294ff04a22a6c24b80131336069c975425180260e54530424d80262ab4109824b8462090ea858013088e2a8a11cc5c9072108de009829c846b0cdc009835b0f2a4084aec86f12a3a2bd42fb80bd1ff62b82118c0131541087e00981a1042e0c0438791b314e9085e0098ea91359084e0098aa683d304a41604091833a0242016c7450e961f1c01641df98c6039c0878a9c83bb02645b341b38cae32e208bc01314c103ee00980eb98222652073c48b0c9e134c3eb40d580262ab2064c30100262c2c53981292a5d031651696cf145502a60098aa881231264959408f80262aaa03ec2d70542085a033c4d32b11016e0098a9a8097004c4cd4047802629da014c013153d008e6828d011a06006e269864f091620d2000c629000200ac1358dbb00363ecc718804d0002008c11282451e620c0c2c194970461006e00d8fbb1b760004015826b0046092c0148e0c8037379c000802b0ac2008c35694230b621514047801b002608e430886832a263ff42d9890b01d500a601185451b12361c11b82451ec6083c1ea8f30800318a4015801b002638c40008f4904163ecc0148fbb1bce3eb430e83f919fe3fe4688402980023d241038f311b7600a4718804d03e2008c2d8856d03ba18441fb80471ec6024403594930e2d011e11b807c800336ec718804d03e2011c7d9804b1f76514c6f387671f5a1c7439883f9000201aa025ce311b76008c02594171ec5012e2ae804d0046408c06481e90ece3834054871d1e6200a403540479b7638c402681f100560844798802900b63eb40238fbb07f2514c3b3871d0e62019c06281491dd605f40d640479c62008c0258dbb04223cc401480230a8a01340f8802b0036011c706824b022e0f9c7d281df00d5016e1088f31004600ac00d80ed1c1a011c025d4fd1ec5011e00982272be500ae13480470046098ca7e8f630056142c02d8f310606035412e8e0d044e2e7a015c02329fa3d8c0158dbb0096177c7d9404b84c6011c6c48d8700461514107402b9b76011c1318e3101ce3eec0158fb3009a012c7d685e3042608c2025c26304ba2e7c02380e71f76006c01180ed1c1a029c0258bb517622eac21394728057013401185451de61fc47b1809100563eb41fc8231062e07ea015c0910046151402680ed072e38347d2802b2c921c5c38c876b0eda08941138f3101f6074c0228e7a81cf098c023821f0045011e1348f4904c6011c7d98dbb03fa013c118850f0e2d011e1318dbb1e92013c0118545048640647b180471f76035470683b9004a0b34798824503a640a40228fa5036639ea023c0230a8a36eca1182351c2210fc20380e706e6011c46e87888487098c7a48dbb04863eec21f804f28c21d9c38e82308487008c2a282630d5a08d47fe825d022d08d62b0894683bf008c38b871920861e8c0ef850906f60efc08b942b044a14347b142318046591c0358e0d0052094479841e9877e013c011879f126a1d9c7d2871d07ce591c70640d18a8a045c2b08589128d016e10390250a3a1544122805b04d217ba02dc207048a4ff410490250aa2074c00382512052016c134859b01ba1b1c76380d083bb16c483740eba1361b8a025c04b09de09741be832f03ba07a425984c30a2603aa0eec1dd22b1087e2b685b10c1e521c4a3825d249609ec21385f283d738a41138e22830333f420c8cfa81fb34640098b0081cf16c42b086ad0c22102c6ca40b1827a599a047c37506ee03f2036d23d0301017eb578dda808317a4047402380da008c8188f31004601b4020805f0ada02c412b826500fa41e2058cfb90046017c0a58e0d045a02c202fc26300da082c7d98fb90046006c009826707e23eec30c801b002608d404f80d501da38c47d6841107f23442020c06d0046258c7dc8fbb0082017c0738fb30c3209a45d840e780da008c6c48d87293e09a4121825d043d01861168e0c8083006c009805f174d008e01180410c2e3ee46c48d8700da081c12682311f65008e0308263004502c600d80132be501867b18fb91e6208a4011805f04ba2e7a02fcf3100c201b2011cf631f723cc411480410036004c0368bf704aa017c7dd945f017203b40118fac80bf08a430c861b1f663eb407385631b750106020826300bd0106036805f03d609a40208bb104ba02c2126c54b041f090ca4f40b19f164c147d982051b76534c1fa85552d7230ba020cfb91ec609a4112822b1c1a238c020847b01623e2cb5c8c8c83d7017c7b18f311f7208a403681eb00c22ec20f5c25f173e01867c581ff0402018202fc06d00be081c02f8fb91ec6) (q (ReplayFast.packedGroup 6 0x1ec02c8013003600b401380e7012628ac4dc8a111442289c06bd5450471024e00d805900f6009c073802d01ae004c16d844f0125039e0098305143e036c9ab83f081b7004c66340d78026114419f844e810b004c664935716d1009e03d8059005a0214a85967101ae004c68186b101b608e44198cc7004e33ea06dc01319fd035e0098cf8812308e462740859d16006a03dc01b092e1a1c35586a7054a0ac403d813b245a0b5c106865880f7016400989eb0036016403d8687092e1a9c324802d02e6004c2468dd1021e1f5c5b8407b80361a1c24b86a7054a13ac0a182d72a1659c40d08dd9095e140a038c091133a0b744cf40598036076c5568a9d00b201c400d8079034e021203cd1d5095e069c9e386f3092e13ac9068d8d02763ec4b7240718de600b4126808e80b3039c02c825f00b201e4073802d01d61adc06d968907ee299202cc04b00360c8c03c88ef064a00b40738aa11556084c02c93c703d20fc202cc02d092e1a1c35585d70d4e0ac433384eb01e2038c06b84ff123612bc25884b52ac208f42f68059020e02842948071004201ec42e40798036039c07d80791356265464d899e80f3039c00d80fb0d6e0c94b448a6523660bf403c40fb892e47f4263868726f21a9c3248ae1210a20cca6483f081d72c0c5628a7305ce08d2073c01b2ce23a2c0738ae104862b72073c01b1d1600b4576824b15d1036e21a8b0281230b9c1798aae810b0cc4ad3407984b629ea01ac02d1541006e279803500f2108c01a84f3003e0214048803500f2148400d83191a8a23bc2908d4712ce28dc6a08499237e0efa042c03509e6007c0488085006a01e426a852100360c6406d8c05186630bc35a82cc81b7043c6a28d470d62059c727817b16fa1d04a85843e812301e41648085006a1354290801b09e600e418c89f7021e3514611877f014e059cb744085805a006c63b4079806a117c00dc035002613cc01c801b0636137c03c966f1a0901e627980350072006c18d802d0192137cb3791d5002627ac03c84d9002633fc0b3954703260fc4a858cfa80f345c472783f0803713cc01a8039005a006c03c83190a4206ac048808501b61bcc3d9956281b728ec1ea85cf062d02160d58521268e5b0451d81090de6055c0428d50812314846a44079803600d40098d23268e28b40d393c71a09006e2798035007200b403c83190a42135424580910d62006c0c4958910761dd413482632b9a308420980a7045e08045d44091805a00d403c84d50a4202443798e1f01ce34b2048c4d50a42024463c80e72a16036a073cd4309da34da048c521088a494425a809101b70f1c4fc40918356064203cc03500f20242064c01318b101e6358801301ce193c08783b50192069c03c93c703b903260098a1f2ce20dd2048c0350026255c4ac80c9034e13f49e381dd2cd20242064c01303be28aa01ac02d006a032406d84df2cde2b7a06dcaeb01b6148456f40db960e2c2407583968193036c01a802d02c2032426f91d52cde03ec63d8ab723fe26b207dc67701f62b2c5589391134103ee33b838114d20cdc86d835f095204a48d886531339032601a8161019219b410b80fb0c9e29d4b8881e4842f0d6c10b40fb81f64f1c04c839e81f7069c07d840a81930f040644161ace200a45644035806a2aa2075c6f31c3e058407e4035806a036e2908a9e806b00d406d84fd2e2211041f840db81b61b2401a80eb042f26840ef8ad681b700d406d87e90781036e01a80c901b60d3453340db89be59bc10f840314d103260648ad4806b00d426980db0a42542c571864f210a20cc8728adb04d20a1456e40db806a59c403383fb15c500d601a907f042d00d63c3803501b6024210bd67115c659c4564870f042d10fe0b88d3487733934b8d8f0883cb04844d691291d1100b626e91d50059075609d82d6805b45b40d5802d031a266a016c88b092e45b40d5802d08be222c24b8aa8805b00b4445847122da06840d583b9002607548bd832b089e2cba0eac01322da06ac4458497034207540f243b9a2da06ac54e958322da06840d58ff507e103ee9a384d30c9e03ec09490b3156e304455840fb94ce03ec53a402d9116125c8b681a1035610ec26e843f07720c942298013005a2dba229c0a915a50ee68b681ab064a02e421d843f1116121c0d084dd08a64d1c1dc8a6688a710fc8b681ab064a02e421d888b090e13741dc916d0342045a075c0eb01a910fe8b681ab0342222c24b8ff508a210fc681445196e2004c539444784c20c92221c4a90da510feac18d4483c7078c8b24439803e266a21acad1160a5a34627414f82ca04a40a744238636007a033c06715a5106693192bf199d104635b831281d71ac400980eb066e5a1c02540c9819226aa205c013133a0bd400d42e380265b3c563406795ae1ac4033883321ca0b8c931407980ce20f43e480792ba5101e00991970cf22aea125c43504950b4e16994fe862f193c18b43f780260e54550414f891a377c087814e87eb004c54c4079821201e21f8cb67073f004c5344253821e094c7234085891613543278e1b0b961b3441e88390f921f7422983f1234e0de45228a3b02ce17c404284950882169452484b1071a1034b4d839e87e3122c04080832d820424a178bdd240e33821ead34713c90f1eaa38b7e877f386c16588332992) (ReplayFast.packedGroup 6 0x5f40098a2b065e113c177807b06563344b37868f0e21016600e801300b201f40498b6680fb00b400e801300b200645b689b900fa137cb378b6680fb004c2288353062d0166b38801d0026315a00cc269003100ce0b280131a1e46545104019803a004c1f082690316006c00c805900fa149401980990b2606a4438407d80b2021400c807d0de628da02cc0850032007418d805909b2006c973810f019205946e8817b0c921d04953807d1a8a57e469a40c98032006c95080c90a4a02642c988c28193021400c801b254201f45be40858032007418d8059003601f404286f313d902160428165232a31b2042d2a109b2043c5bf85cf0c9e469c3e587c70e9620e4221817a80fb0da49db4019844a006c016832522e2006202cc01d003600b402c92a100fa021406485270de62902064cdd10c924a9c63b408580364b9c006802d170a231c042407d80fa00b406486f313dd03269a3801c8133006c048d2e7001a021624b922a80fb0164016831b18f1016601680c9003900d632781b2803b007400d802d020600d40d5805909be0c7413485a1215615f470e86df27ce184403cc5132749016601a81ab003a006c081802d00b2125c3418527258a49c42188bd3254e1aac33890a3032d0166290810322ea0164b3186f3098e2acc56c8ae115be2aec56e865709164f8202cc66d0a42040c8ba81211566268c37a837105c22b0a01ac03509be59bc564803509be59bc8ea89a3006a137cb3780590d660074559956707e1016654e801b006a137cb37801d005a01e403e805914d101f626f966f23aa01c455d810309d60684a85921d0b4211ac23990f32dc213140b5827d28122aca03cce7f14c2016655484df2cde4754ac189a2806b0c8c00ec059003a00d426f90ab063616940424035803a006c016807d0122125c9388e7d006a0c646ea91e706520ac404c4035806a00749e3807d0036024457096d700b205f456e80d300f20d22069cac9072a268a04cc99b01e63b62048c07d003a4f1c02c8035003600b4048831906520264069857d086212cc283847106c61bf2069c4d101a60d4458040d389a2193caca8ada813300749e38ae0812300749e38059010b026456f407d84d2111a019c01b201e149493884b30c5e4b1200ec03309be0c6cb378ac9003600cc02c831b003a03d40be81410f25007607a8033003601640be86bd2b2e1a3c26f84eb0d3a1e4c239801d0c12182c03e8de30dbd01f6019879308e60c6c18f802d003601640be81a700321af4acb919906561a3c26f966f07a63bfc36d92a90aa203bc135807d291e042456f835d0f32452488689a2803b00cc00d86bd2b2e0c7c26f966f005a01640be831b003200d470e86df25e603a448d401989d6137c35e869d25ce47f4042846b08e2006400e91592dc25082019c05902fa006c07581ab024a125c341852500660d2437e870109661b142b093c309fd00ce1928225005a125c00d8e7d0a4a016401a8287254e0a9415782b115562a74341849702fa02442178add0b920944019409189ae4a9c3248bd30d06125c275966f2e1e161425784b3090a083c96286fd024e034c19581f50b923cec7b391431e9602440f981c1030904960d381ab01d60164092817d006a2a7416080fd072a26a2092cb0715aa560c4d5410785520df207dcf1b036100ce7428f811e763f2c0198bc10a86071a075c1ab088d0246215874e80b3006c02c809109be14142228431063e168470d831b006a00b470e956d03e9024602c8091278e29a4073d27108624f1c00d85250d06403c25986fb0c5e428c95083250c2214542ed409180b2006c9e38a69278e4a844498ac915522aac203830105d2266c4c8849902fd021635e84df23fa11c48ac95ab0c0617fc76a850080b306840d5811714cd009e29292c70cca449436f401b812213cc00f80270036039c016809109aa49c420b808501f6016418c8e1b0a4210c46978d49170234e405385cf02ca035e35a910681232ab4042c4f301d6007c06b80eb012203ec00d80270632039c083816524e2105c26c84971c36029c2938431024a1ac42e78085220e34cc51896990f9a335a042c4d9010904962738d431a6e17341d686b70f5d041e00d80e724e2024406b80eb01f6016426c8b7f02ce4c442188b7b0be22dda06bc0d701d6024407d8059004e006c01684f31a522dd469681ab09b649c401c84310632349460e8973059d03ee01384ad003503ae048801b005a035c073927121562a8420b8ae115ba10c435882391d6a2b6a073c1ab004d035e00d8527004d02462908026810b078c0484059804e01642908c6e80b3009c00d84f3010a0164231843880b3009c042801b092e5bd429084f3003e016455540858036009c0d1900f0a42131cb7b8417092e5bd40168319010a118c4f6408598ce2a7c0878c6d028a386a02cc1251565009e00d80590026009ca7d808508823412042c05909e6007c00d802709be475407380d700b2004c0168efb063e0b6c5fb808516ce0594ae4874120423f6447d8a10810b004c0428a2081cf009c26f966e81af006c359802780b2009c1ab4093888213f2013c05909e6009c00f407b8026340a013c02d00b2004c00d807b004e024c3b481a7278e33e45b380131a06036c06b8cfe812305940bb87410e96408441f8fd90121024e1a58c6a804f))))) (q (q (q (ReplayFast.packedGroup 6 0x4d741dc407d8326062c18c800b00fa27e4244817b13a901f60168319029a064403e849b23ce19240bf414d8032014c0a680e7189e04ac17582d5154d065e4fa80e713f1064e0c5802d033e0d14b42868327961b1426187350d561584526861080fb01f4570419180322d8c3308a7302560bac9b6414da18e05320c5c019027e31720c4c2eb0605051e20e916b159904fe09289ea8017002c34785fb005a0d0cb6a86fd0d861b1409f814186861a3c35286ab054a557209fc3a5257904969a78a9c806b023c630400b8032049409f802d191200d4005864909a600648848833107a1f244f988ff030a2b0201ac00b0c92134c341814700324e6c9e586af0d9e20f43e48457154a043c4f9400b86324b5400586a50b0e163c0a0801913e6006462684d3003205840c288330069061681092ad166d058600c8b2326622a4209fc01918ba04960928649027e05840bf89c52626286a0bfc49314e64c4c562416189921a2a09fc13f005a049432486832796053c555849313f1053e357905c824b04fc0168489024a4b54352800b0b0e163c0a0814f02c227e40bdc9b3133605ce5f987e10fc6408486692ad2c16313a0b0c4c927da1f8c84a816102e30514555416189924fb43f19095219a0514b058a6f0f06313a0a7c489180a1c543f087e3204242540a689d9255a26c20a6c14515121e0c52f414582ce05320a0c68327960e9489b413f864a049618c8a9d063203ee9a789ea81b73f6c0dc87e281af00641ce408f81ae0064047839c81af0064349801d18ba023e06b9343011d035e349801d2686318a02cc4d30f59009e266960b083a4e3200ec319003a301418c8027180500ce08496c0804f4d0c019401d805a0074013898d131e01649fb8b9880b3007401380fb19ea2c1c00c8d61005a04c419c8dc50212597c6a24027804e00745554027805a007401381a506c62cf409b81952276036495b402781f6009c00e848f17e61f848108058804f009c00ec0d7155209a400e40cb82124d9200ec0d7005a007406d8105034a046c59d8345026e43cc0ca93e30dde032c4b38969004104160b380e701d7032462740e7a182582a00ec01d01af035c134802d034a046c35a80eb01ce0d1409b8195019e003448083a9021206f4af440e781d61ad401680e709b603ec24781a50032193c4809589021220e4b2f92c90fba19848de8b5681f7036c01640eb805a069408d801901d60d1409b8195019e003448b83a881d700b40738019171a036c07540e784d24d0c07340eb805a069408d84db0032172c416883b06c6098c40a80530aee188c31385f7082e1c0437f848308fe4adc25984bf2326103407292d304f1039e016801901b6321426d882d106640849568c4c81b706943bd402d805a2aac0168aa901af1ad44c380d380322a92016c319005a27549a7802d00670c6439d402d806600b44fc4033805a00cc9a189f681930ce41c740938b9602168bf95d4805b00b41348c93010a024c06483451679032618c80fb04c60264aaf927320e230c204cc0031e0d024e0cf8b3d010b4cec0134059a55a314a016c02d04d2016400d8c8c80b357543f190cd212a1f843c584db0632059c8db86b526fe48e432486d10456042418a826d05760da41318d8b1d7d00d64168c84806700644f9402d80324d1c64340278032322200ec019190d006eb0890dc80330064013801b03560d8cb6b4019804e006c58d80270a4200646a2801b004e0064019810322ea14849508b7d1962435466e40198032009c29080591a86016400c80270a42006c13185a3005a007401980350776097400c802d0be6386c2e68fd080b300cc336802703564f1201acc77020645d4336852104c6168cae6803517c632ec67382f90afd00d601a8fd28067009c00e852103560064016831900b202140198e1f09fa105c70d8c9302ce13542e780a70d6a441c64040339c3600cc70d85f3014e094c51b408580b2009c18c801d005a1354290801b254200640428e1f09fa105c0498e1b191e029c5bd85cf02ca035c69940938032009c016801b003a0c6402c808509fa17cc70d80ed027d02162f985212542386c0428d430c9e28d46e88b7a810b06acab6407d94724cc466f4059805a31dc0168c79004e0c6401685210032193c22c8059003200b401383190be614840d58fd705624a0496495cd1fa10166013801d0a4200b463c9347145d00ce2e785cd1acd009e00e801b004e00cc26f807d0d665bc4b3784d511560cac1e4818d2c5a0fc2019c323004f00cc03e831f00361af426f802d004d00ce0198019003a006c02c81a723aa024c25980850a4a4b149538bd3208a0ac496440858026340203ec01d0066117a02cc01d00b200cc009801b00fa11944f5407d82ca004c514844f029e377c1958d0100ca1d1424a966f08821f1c25985390dfa0de4b6d4059806600740098c6100fa01645b3407d803600b400e801300663184292807d02e659c42c68585118222fc22889b903b21e24087832b02ce1ad491c8565105e1d04136864902e243ac9808b6a80fb00cc00e8013005a2da468680598342039a019c0332e220162019c01d00b2004c00d803309be59bc50f8303089e0bbc195919901b500ce00e84d500b2059434980190026006c016803300fa193c6e88a27061e1b34419883d0e921f24082817680fb) (ReplayFast.packedGroup 6 0x35419880350016008c266930f00260074532889911365bbc4cf4035899a124440d40238662004c00e82e31585007619882b880370074011803500da006c18c805900622a6c9088b2c806312243de86b5099a19fc909833b273221144258417083a433484c960b0062297c5468a8b151e061c1c69112806313349098845219a56142e3960b06761ad4244867f273210743de84e3242200c43d38b1e80b3133428c80932c1620f48938059261e299202cd21121ba26da00dc319099a006c6279213067621144259095230e160486691272b0a016485381090912511c22a841706f20f2c03f88a711525bba03fc5c502ce10440bc80a304560fbc61340598676016480f89a680b313349098845219a56148c3909506760c640b394a908222784115937e80370c6400d90a7021201643c8889911365bba02cc4890f7a1ad426684e30cfe484c19d9399108a1074866960b2b0a171c018888d111e5bba018d213108a160422a836f230e4254423833b0cfe1f5c32a864d0d6a059c03f805902f206d42088271012a00c409983b080370c64064801b133e2a2424887bd004e2af455f80cf1ffa2aea00dc3190192036c00d89e881b70c649a089d88193133433f92130676211486690852c16541432480c92d4e2662064d4a913ba276c21b88031f9900d6005803501922e5c9898c4e81930c64244807d0192039c54b40c982ce039c0648b28806b002c01a8b051312262c9a08e5914ad00d600580350f2222bc45896ee818b4cfc38a40358632002c01a8a97135a12443de802715de2bdc1d9913315c500d618c800b2682039c4f240238016008c01a851916aa484455c403586ee334c9588b728047002c00e8023006a01b628c8c4e806b008c01a832d15724afc422884b219a449c56495051596051ca2340358a3224e449d934f2dde2842011cad712ba256c9a796ef1459007600e800b099a008c18c803500da03144088c4e818b123c18c86b50f7a4e9c04980272c1620cc872953d250a2d645ad85f706fe2d5a049ca8924222c72036c06d011e484c422884b219a4264b058b011fb22e4a047cb6124222b0a036cb2724222a5201ac319006a123c03e806d11e62e5a036c319091e01b403ecac7183605cc5b2406d8d6a133404988f3165100d65848c33020a2e6a011c00b003a0ddc01184191096426493a8ccf15a63f645b740239a42334c4798b72803b00740058023189e00d403686b518a219dc24787bd00fa582c013883321ca1bac6258c490bee09d203ec31913b21bbc60b406d943a1bbc6704035a686333a011c01d00161334011831904c600d40368811191901b65f68d6919e60bb48cb4035806a484c42290cd2c163f3201ac6b5130e296c3778d468047133400580350bf60074005806d067601f43778d012b62008a03ec00b018a28a2036c4cd1a423c645e8403581fa204468e401d8016007401a8c4f00362a6a01ac4910e2a1f843f190e5219a484cb058c90803b0074623831917e90076005801d09221c543f090e5180d007618c84910e2a1f84872921318c9002e00e80d7001500760058013003a2aac1ac8116803b007401a8683020e01b201ac00b06aa0c9400582590026266c53b86e7264d00760058013011e2aa2005c03504d2002c01a801d25460ac448694df2dfa597c822817080a7059c35a84e303da2fccb0187e10fc640843c580590226042c97f83132d2e0254b3e812f23c500d6029800b006a2384485907c80db127c4af40538032317463180350016014c03e806d00a6002c3478f3280db01b409d868f023e042413d82ad0656036c0f68a9c823f04ec95d808300de51d416c82d7065609b40bd406d8d1e041c24f811e80a7006462e807d00a606dc49c8957117e050444e405380fa01b402940db81b6299a036c93b08c20324460405382c21a0c005849f0bf601f400c806d0d52192432f866705620abc0c58053069224f40939301290e369407780f525820b1c7c683a72a65049e0a7870280db01f41a4807d127a06240b0800b0bf6049c036817e824f199c3c4406d927a01b4156833502de049c597816927d101b649e8185165e1ad40b4814d057605bc136812700d906160c28b6702d205320c5ccd108a20ce40bf418982c201f410c4185aad205ea0a6c109071e05320bfccd115aa11440b2838e82f71ad45b3816906221e3c8939099060d058603e808f199e4c4c5b74141867205020a6cb5503da2ae20a0c663255901f600c8c5d18c605040058035109e1a0c244807d2dde1bbc28d85230b3d050600588b30069041e15891ec80fb127c35486492c05002e0c58269001500b626485cb22fe3f6a005c18b005a0c6400584ef003201f40b0834302820df48ba81e10ac212ec48f810705460a94721820f00ae15240a6836900063b644f9416180fa062c0058193003227cc00c816119de2fa457e8189171d058600c8c850d6a134c00c831902c2172c0bd8649296a1b4c5608185106505ee18c802d02c21a0c8f386a508de126c0bd8f1b03c2158419a904506c6145437e83690c2212fca14862482f700b40b8c3632d09058600c89df02c2306203ec18b005a0c6400584ef00fa0d0c0a0837d22ea158425d84bf0d8a041c30882a3054a479c721846f041e50fc2a4840f082e05340cb84c9091213d43f1909502e205140738aa6829b)) (q (ReplayFast.packedGroup 6 0x3dc4767401184d2004201acedd1d9e0b0c757401184c602540cd81370022036443f401184ba04f401a8055189e00445de8fe117d900d61318095027a0114099819b026e030406c8195031e0d8c0b58087231200d42a6852d0cdd030609e8133012a03040674011827a02540cd81570e72015409986ef0b460042067c19b02ae04246228bb5231e3252060c095033604dc09e8157021204cc0604011827e048c00880ce827f0014067c1e71b490306b5b8195017a033c2008c3b175a463c6404045827a04cc02a8095033604dc022806f0102020c0f3825d0181034e09b84f102d648240c7827f019e147c32180d28183168c0be810b1b92397c7b18f491e623ecc2ae81f701821942022c09500aa066c37781570d1219b48918109024600140228291027d050612e810a827f098c2d181e71b4a1f1209ec095033601fc8f541359b2638041028e12826702540cd813710fe025406c86a080ab015404a4131868206549f1808f06d6365c3db810b04ae409202ac19b0682015409840bf822a4dc204ac135012a02fc0098133017e063204ac095079202fe9a78095017e0d14b3588ab028e04d40cf93e304fa133c090814d0cda04541de87c71cce20e488493da826b025416280be8267124486e87e52292050205fc1331b2202fc04a83c88267004c4f580bf826a364404a8135026604fc622403b886602fc240813d007502fe06790f3017d053626784f312f60ef42ad4147812a279a0a0d32b188d04fea548c34826b04d404a8404826b0254099c19f068204c613188e8824b01fc7754095826202540098124826302540c6412f80fe0ada038c01300e1007e03f801e824f14cc295411f80fe0ad208bc07f10dd044e00c88c4821701fc193410780fe0c82082c07f064503f603f96ac81f70064b1840db80fe3622005c00b0579035684e8b0c81a7113409a40c983fa3902062ca83293d013e02789428137166410e409580fe366a047d63900ff006403f800b06360f7a03fc00b00fe025404793150136004c054848f099213dc3f6879d2e022a6a04dc00b011e025434784c900fe4c54054848f0d7a1bf4195881a803b0cdc00e408f80160c6c03f801301360bfc047409b8136025403f8013018a0a8405440c5801601fc92692170656121c264881a81370254005807f068e493405486e700262f541b0409580fe004c14e808f8dce0d7203fc00b00fe0c6c54e408580063bb203fc00b00fe3f6c3f09021010a4ab40b384cf0fc642540ba81090636023c24e8083245a311a047c00b0636315a042c08500160c6c597408580160c6c03f86ef091206640428167099e0c7c5fb84f70fc6425473c817702ea028c08492c9011e002c18d8c58811f13842f0843d252208848148624810b01fc244819902ce133c27b87e3212a05d408492c900160c6c424407f80160c6c07d406d92962524b774055833601b200ac137049e494a005c01504c2002a011d21324f6023a00ac0150649006e6fb822d1e250056134800b80320054644801b0016006400a8c8a8037005402a801b002a006403f8b8d15f20cf401190ff1ab5008e00c807f002a006c0428a4b171a008c6278019063230a457c84db02d20cf49098845212a461c86684112b0a08ac0bc87a71a75021600c8af91c9e2e3203fc3190036005400c8aa509b61cec416883329922cda02ac01907bd006e00a80d3003200541e280150032321418c80150e76006400d801500aa2a9200dc319002a1cec00a8019033e006c5524055859620cc8729213190e313494c96c318f9006e00c82cb10665adc8729213189a050c34382d92d520a9400d401d86ba1e541cd902121ca128c25094c6802b005400e830b1555007600a800b003a0154042807f161635b46b58b9d01960694b7e965f0776475a042c055003a0054005802300fe2c2c5ce8cf7067204c46e281092cbe352203fc055002a522a02ac0150016325c00e8015191e04dc0cd96b7032a02f420080cf190500f69088b3c803b00547ed87e3212a2aac0a289f880375c340ca4015802a07d403f8015003a006c011803d0d62133498789871725008e011805480ff00540fa801b003a005418c84cd261e122403f8a6f0d72270203fc341033e13340a190fb032a058c04d8fdb0fc64254866958500062a4c6ef89e0806b43cc236918c80470d946c682a51015005600d8023003a00d46c68649054a4bc4b01880b10661174195801480ab43d41588d8c806b007402a8013066200d44cd406781ce4d044d84055827e0c6402a80e7150d015618c848901ce41b40624023803a1334011801310522aa2011c01d0036008c02a806680db0d0408d816c80ab0c6435884cd261e00f44c3802d164d00f618c813b0682066cb6a81950136424415182a502ae0ee402a8373007a41aa033c01d0d62261c6304023803a008c18c80670d6213344fb80850b962752033c49106321c54b0187e3212a4334b05814512a1008e4f5800b269e019a00ec01d0036002c582802300da01fc52b406d801600749a08b048047002c00e93431ad1007600580d50036002c011801d093e01b40738319152e01fe225963680db006c343800b15ae1a9c3249636803b002c00e831901ce016654b934113c90076005801c8047002c011934301ce30ca011c3192686348200ecad7269e28b200dc01b0016) (q (ReplayFast.packedGroup 6 0x14e005805280c33ee40308f3081033a74783822d1bc901f612e8a8680e7492c264947a80db3d0c6d981ff1e19019e0f98db080bb22f40ae40599e723e4c0ff8dc080ab00641b5405394c21334a3c403d801a00e201dc0191dd500ce8ef8d7923c900c62798038804f0fac11f83ec804701fca9d4015868622aa005c269002a002c0138fdb0fc202fc81092ad2802133c24480150016008c01380bf1fb61f8c2c087e10062433484a878b007600cc6609343198500ee7ed87e120424ab405f93812c6e3282019c5a9114609b44078cb28063040c951890d29be192485184570cea0694b034027804600540058489001a13cc0138b4d29da2e549258c4f053e2e4c486803129bd009e011800b002a009c019800d007600f414f8b3a807b492c596403b801a2caa019c00d05ca00cc5cc8b51022a463c1318b168067122400684cf29da459c41e91270f9213d46848417083a2d141bc877d1691009e011801500162434a6f8027115500c608190a30cea2c6c0004027802a040c85184f30cea0d8c000402380160054006802700463f6c3f080bf204200c49258c9f23c2347a018c0bf09e64d3c37c8a0c80470484006803d004600c49258033021e2ee40e48e748067288c4da40278206059c45591750656009c8f0838f017e27f2018c00d138a36445a84023891200349a094ed1369002e00a803b004600c40198fdb0fc240849568c4f2496002a019c03100fe00342798b9300b201746278679001a13cc5ca803303de5bf417686608063059c2ca80eb00a9008e03f8fdb0fc2408401192ad189e0d0c2798030804700347ed87e5229227040879341172a492c0118c4f02a22e4a01dc03b00a5002e0d2893104c6097403f80cb02ae002c02b8dab01490176131940f00563ecc041901080b3069400688a304c640442d1807f1dc9014e02c8fdb0fc24084956801500a60f6c19591e108b5014e9a7805313f24d0c073825d13c50166029801500b2059c99c924b00fe00344e189b71f160bb413189ae80b3003402c934f1389016600693412686270a029c07f002a014c951849f29be192440b8109034a09740ab949b01a901562ca890d262a127c03f800d09e6046c0d2825d0272098c0f3866103a65afa029c07f050e12242798023004e3f6c3f09021255a00c4195834323c2219c4358053143500c61b5802d81de0002011c68300fe4b1c90592150ac24d4424d8dd280430a5c71a4015802a00b40109211017e3112010c021001a00c40118b53053e2d944518b80804700c40108055001a228c9cf8023108a16048e68b2a80ab0034598403d801a02fc5a7402d805a00ee0d281248063003459d402d804e4cec90889fa804f3f6c3f19095001a05144d94015802a009c0168fdb24221f8405f9021255a0694b0f8ca2805b009c00a800d034a00b45a9961f18ea2d941378f7305be098c58c402d834a0034b0f802d0f722d32016c6b7034a127c244800d099e02fc5a0867f06764e6420b88b7083a2d145a48083071a54540394027802a00860109211017e01745074021801a02fc5954015802a01fc010920b10564d4434281a511e9008600a802d093e12240d2811b02725b340108fdb0fc21f8c8109095255a009c87a81092472325a013c00d19ee097403e40218912003446c8b9d172e236c01087bd17120edc5fd802717164b5ca8a842700764aaa013c489004e0974594402d802a3f6c3f090e509120694016849f0272046cb669211001a00c446788d1004254545bd403ba5a6097478d8e3a806348440068055108a433401d9211001a097402c803d001a00c202ccb632c16024a01dc00d242200ea02ad213165a00ee4518b30805b484400684cf005a1f8c8668b390d6e48440068b3506da4e7c59e825d1146208c58f402da42613d40168c4f11462dea016c41d1669005600a800d02ce00b401d8fdb0fc21f8c8109095028a01fc33286e32a02482c4e392ad143a275c90b832b08de3844a9a81828077059c99c9211001a26ca016c87702ce54042e2920b0ae600349089339137a270420e85f9288e1f9c3104015801a00b47ed87e3212a0054006803c805b4d0435a803b14ae00b412e805880774d040069211138209740334015973a54e452e4011894a479a006c0950dde020403680950332005401d800d0022004c62c848f099e13cc009818100a9020604a8199026e00541308e5f0022041c0098bf700da00340b38081025e0c2405182670bc24864a088de881031a4ca948c1480db02540cc8124801b025437780110026020403681331a02122404a849f0332005401d800d0022004ca76894901a6448c6638d031fc2474468240d38332034c0ac413380da04be00883c880db004404a801300da3402040c011002602540608c60802b00540088013017e30da02ac4f50fc616048e68c36802b02543778095002a020403f84f30001005604a80130022005434980550332475a02ad5b319fd0056008801318c2015400a80950d7a021e0cc81371fde1a0c24f86ef0d56428c42e401580aa004404a8013002a06dc296895b12a65854b0b8fe11256199409740158022004c63080950022004c0438014819f066475640158182127c0cc81372566056c03b8fe506960052060c4f1094d021eb7786ef1295015604a8011020a2862008c095002204f405f964e808b) (ReplayFast.packedGroup 6 0x1d54a1c404b91d6042a00ec10b003a004c2f38aa8803b007402d8355020a012c09d80d705664b1c6c6849f061a4832025c10b2ace012a00ec013155a007406b40538026014a02dc17100b505ce364810482e30ccc08582dd2119042e085807f01a505be03889a115620b8455c416d828e00020b5c6270fce13ea03ec01f00f904a6094915e801f42e4684400b954e07d4005800e826f089409b4163844a414a03ec8bb00f9058612e807c81a30894068415b844a088a0acc39900f90106020807c81bf037c03e4155844a44aa0a9c2251b0505461128152829f089411d414d844a4aa20a3c22529a50516112891e827f08942df4113822601f209ec2250fdd04e61129304826b08946c54133844a17d2098c2252051027e112809e825f0894806411b848a01f208bc1cd00f90456124807c820f090403e40c5848e01f205dc23300f902e6112826a816f089410d40b584c201f2053c5e500f9023e11285f2810b089405d4075844a041a01fc25900f9008605a807c803f17ac03e4015817201f2007c02d19090016b5d838a8007001412e807f04d2000c08b800f20524ff409e400f84ba005c03f836900fa00fc00781210041003e12e8017000a0d8c1b4807d007e01fc36d80150436003c4bb8dbd11d5005612e8132800b2c6c1b1800506d2097403e807f0032360c03a801f0db655dc00a886d0109007e00f80750202097403f940d06d201f4010803e80eb09746c1807f281a0d8c1b4807d007e0a4436d8276803f097406280b700fe50341b4807d007e048c047807f018a02dc091825d281a01f400f803e800b029c062836900fe039c00296b727c601d2062c2690005001603f80e706d20014b5b8764814f0da412e836310a60da403f8363014e097403e80c5007e04c41b4807f06c6029c12e807d0c4a03161b4825d00fa00fc03f8d9d00124ff447b8dc90e72070c728812f0456216408a8111026a265a053d3e311d209f201ac5bd006901461d2805080830e940204075874a2fea02fc3a529d501561d2910e80770e948974035874a14ba00dc3fd25ee08a400d402d835600ea00bc2632d6e069401680550016005c5d7402d94ee005e12e8017005a069424f815703e24adc01a826900b100d67319134805b01d408d8017005a09a40f881a504ba01640e9854b1f66069412e81f104d201d400b80592052046c0e9854b24ae055c153807d0272017c1d58e3709fa08240768135014e573401a8ce480eb005c13481f1034a09740e1805880bf04e40058d3b0aee34f200bc0e5005a07c40d2825d00fa005c03a971704ba362a00bc575034a00b41b580e504ba1fbc00b402d834a09a412e81f100fe070c016805983e2017c0628059027e08041018db4827f476c791402d874a09740d281f100fe070c073836300fa01dc1d48141007e0f6c016413d8726548a09cc1f11bea2b7a09bc5f5012904ce312807c80430084099829505a104ce76d829b1d1d00860108e4a81930504082406d9bd60a42033c5330191017e036887303f2019a00bc36304ba017c03e400984ba075a001c01704ba01fc0eb836904ba01f40018008825f04bc0998f6f05263e52099c12f05320a2c7bf400986d20024783412f9d0639941468e70802f005c085c25d00fa00fc08540a5aaee37ca00fd0271be5005e052801f00fe097400b9027174637ca05fc20b041d029600480be813b0974052807c803f002412e807d003e029403f825d174623aa00fc13304ba0d8c00f807d1e361bfc1b481bf10a6098ca288e92803f0d8c00f825d013e002403f807d02161b7436b813704c6086c0078007013a04e409784c4827359346c08d77051635fa09bc25d1b0504ce12e85be825f513423c401f851e097403f81550435002612e87ef04ba17cc1b4807d007e1b6c004812f052209742f98369001204bc36d807d276a00fc03f801e825f01fc60696e72aa1007eaba8df2801309742f9807d007e1b6c9da807f003e0a0caba80092aa237ca00fc13300322a94099825d0be61b6400f8137026604bc12e807d0be600fc36d8139014e0a4403f9397181a045442c4139803229b44d28ac104de0ce417083631ed904de099825d0be64ed4b35836904ba01f401f807f003200e44d28aff0f0a2b041a08d98826709742f9807f026630348ae83690db60ee2099c07f04ba4ed400a827f00fa17cc01f81318db60a42097caa104ba17cc36c8019025e04c4671801fa2ea007a098c015189104be12e85f3276a01fc15f827f04ba01f401f826f06d23b3a095c0192229049675f8e9d044e3792073c0e701d7004c44840e79216039c075825d00fa00fc0dd81b7037a0a4436d83631222049478e8f5504523e02092c1bb036e25d2075c14101cf039c48281b7037a3cc47bd82892d65039e0dd81bd12f1035628993f281a70f2454c40cb84ba1fba02fc36700bd02fe12e807d06d20202052c3690c49025612a8de900f9024e095932c811f2efc74e407d8e762a1c009800b17ed011e0238ba680e700341ef405385e20bd45424021804238f200ac263002a067c1a0808f11d1005600a800b00e500b67788e9d037e514200ac00b0029008e0058a98802b2aac03e80150286067c3648130802b09a402984890016005404a8092802b1b2412e810b09e600540168022812b193cb01407d801601f2049c0e71601)))) (q (q (ReplayFast.packedGroup 6 0x2e600480b8822f03a4022411580120f7a016ca9d001300b40044003800612da088c00302a5042e00181ce820f000c0d74105800604b2080c003026d03fe001815881fb000c22440e580063e9a071c0031c0903660018dee81af000c78540d5800635c2069c0031add033e0018e06819b000c70140cb80063d6a064c0031f4103160018f448187000c70540c180063cc205dc0031e5902b60018f24812b000c04a40a580063e6a051c0031af5027e0018dda813b000c6db409b8006389a04cc0031d49025e0018e2c8127000c71140918006370a046c0031c19021e0018fb280ff000c7a4402b80063ef200fc0031c61002600f80090006058400c80e500550026001807f0012058409a81cb04ca05b203fc003003e034c0b0401f8196000c01580e502f90006001801f21f250542f080e922da000c048800080f7000ca0a4075846e519a00fc003003e005404a407380060002038c0031f7501b61fc81fa80c70f34a1a964880c3000c7dc405b8006361a02cc0031f5901560018ee480a7000c6d1404b80061b82022c0031dd500f600190f8806f000c8fb401d800636ea00dc00300c10066066800380aa041c0018109003a01540b0810b00fe006c01e82c5014a23aa001c01d00aa058403f80190036000c01e82c502de3bda00dc019008a00dc00e819900aa058400d8107016a00fc02c8052808b006402a8161021601c401bc055003601d46da8f59018a041c700804b1e46023431e8f92803301540b0801900e6007602a816100da00dc530805502c200dc00e8a9c806f01540b0801907be00dc802810a806f0154009816100c500be07a80988037006c01780e301fa00dc085807f02460404022402f81fa006c08580e32831006e07e801b1c02042c03f8ded052a0a246e78dfd020204746f2401b8036045401780ef1e0d006e02d80fd014601d400d8141042a18d405c405b80f603f402d822701de3a7202dc07b005e03f408a80f31e763f4406c8fcf0a6e38cc0438fd528be3d2c0fb850d00b5021e0e2876c80f700bc07e80a300ea3d9c08a80ef024900be07e80a300ea171400d80d901e600bc7898e2b1eca14f42fe83cf07e61ca4389967f1ed2517c7a081f31eb100be07980ef005e0f3c77e402f8b56023407e80750146171400d80d9013a00bc39087290ed61c4c03d81730ba901ee712876d0eb63cf4a2f8f0c805f03f403a80a30b8a006c07780ad005e3a7203ac0bb00ab050403a403d80f60154001807f0242021c036803d021639d40b782f32e1e268a03dc055010e01fc036803d0006048408584c11ce90156043807f00da000c090810b003201ec049805505ee39d2049c07f00da00f400c800300f6042c5678fdb0fca45240498ab92e1e2b22043c00300fe01b401e8097133501b6001810b00fe00640d681210136393202fc4f3002200e202ec1810235015e24c815e804f027c0134017888210ec1c140038192030c00180d5002e01b403f80c10332035a00bc057002e01b403f80e70206032406a84a5010d015e00b849f00fe039c02b80d5019e017c07f920880af030c24f807f0d0e483409d82d70ace015c02e947481ab01b403a810480db030c6c6849f00fe042c8f686a523921a0406a86f700d90356085807f02ba4b3413f828e8187005c03a803e81434ae491d9032813711dc009801d0222265204bc11102150246072941480f726840068a248097012c2a3807f00f619ba029c10b0032014c02a404b8096042c148807f00f655d2042cc5d001a2a7203dc51f0a2e02d401f859c8097042c6f9804b0a8e01fc997406380c62b4a038c17515a60bec4d040638026042c00c817716de53d468a403b8b6200ea02ac1791795014679e8f69044e3862027c7fd0e3a109201ac097010900ce00c80348023125c44580110066076c73e4033803200cc01ac4df2a9100ce953803300221a0c24b801909de01ec93884ff035603bc06e80e9034212bc25884b3096a470c962804f2a260f0c06a86710d56026c10780350172028404a9169022e01441a4404f8d0601ec24b888b085e13fc25992c524e203a407781ab09fa4a9c019801100322f4c35580c3208a3bcc6e3803f012a051409980630b7a509c02a80710b863d1c73b8db91e563e8c2a1804e80f700443418497003203b407a84410862403c25992c50786035435580c3006a371c04a40338022125c00c81b70376039c0198ff507a639f404a80e9278d00ce24b8011006603ac4a440338a461a0c131885c8023149c24b818300f622ac1958e8b153e008c009801116ce05a4019407b81221bcc08f401181ce004403d41838d0643a20c0c211017105fe0098aec82fb0584015857528290546003815082a707ac6e140d380c2054c87c4089800e022205bc09f027e302c05b4023804630f41fa802d186d008e01180d282e3132cb5140cf802e033a04ec09d0129024e2468092806b06ec01a414182e2050208fc11f01cd034631680d080f701ec570417b803e0fba0bcc00d14f905de569800d1a2903e607c8df0806b158401a417580260bd417989a882e3098c00140df8d7a037a082c10700fe0414abb8161069224f47c783af0215041601f8161020a19740ba920d02761a1c24f807f01de05c40ae4175a41a1a1c03f90f502e355d445e947503a9035e14082ab2db901160228edc80b7) (ReplayFast.packedGroup 6 0x49c40014017a2da000a002c0030252000c0d080050c0a007a002c0030342001493880a8800b193c00c80050026006c01f800b008e046c2bb82ed0cd50016001801702ce004c002935b1fba019a00bc01701520014009934700cd005e00f800303420056001800f89be01b2002c1430006067402b80430009000e001800d81de0112001c01301460034057800300ce005424f807d002e00bc007837900d204240ab9343003e03d402740178026028c042805b099e005a00ac013014602140018067001a00540574017a61e00da00ac04b0026016c00e84890002005400b812107de15cc2e280a702d6002a00bc0131fb61f84810805b06f2005a00ec01d009a0de4029404d882e013409a8001000e005420e805d07dd014e7ed87e12042004c00bc017021248b4029400d8026028c0068063883e01ba006c0130146003402384cf010a13e43f1909500b60594ae4803e801b004c05184cf09f20034032806300df006c00540638026028c042805b0006019c3f1909525ca04243f09021099e004c031807d1e32046c00e922c80c7004c0318053a55a046a006c00d1dfa03bc04e400d8026000c033808301ea014a001c115001a05240014049826a0124026404f80320054027406d825e140a035c03309be06842828431128901a6017881680c7127c916405d814e002a002c13b00de01dc0cc8119000a031c1c540558052546c0264051826a04ca00bc489002d010600c8040809f00640bd4029874e00a2026c3a10051012e21b8028809310b4014404381d602da01ec6b5021900d600c8112805f1924327801f0032037a013c5492055009600c80fe803f0494555401d893a00a200dc0b5003301140778000802f13249334001822e0002003caa30026048a000c007003a005c48480190036007c0178025015a024c01380350242038c2a2800100a20f34045804d07f201b4397872d0e661e9438d87230f820dec03480ab084214fc2494035802e009c01e801e804f04f400d4025806a006c00c8007004e00940904027806a006c2db8019000e05540a7802700e500d600c8035003e007401780170222089c00380cb0a86242403180e3007b03d4b8a402f8036406400f801701ba5c5200fc01f0122037404f4001829a00040b1401f803e007400b80070036006448481210052151402680bd01a6035405c80bf03e2166406c806b01a21c5ca3880c28037006400e8007002e2424030801b005e04843e885110f561c7c01e80430216013401a806a8087142c05c80d903e210a201ec0610a221eac38f822d007a042c28580b901ae07c4212403d8a7600d4031402f802e020200fc0f5013d006e066822d0159006600b801b000e007a00bc007002e006400fc6370c6a048200cc08d003a00bc0038019024203d404c840900a9006602e8017803a00bc003801700c2048400c801f019a031420480c8803f038400f83d10f561c7c01e8097013607f4212403d87a21eac38f9649006b07c405c401f81f2033a00cc007002e04843198061005e007409b8087011a01fc038804f024d005e00c8061005e152c1088415002e18e4046807f00e201640e8810f003d00be8188035005e001c09c8120806b081c00380b9027218dc090402581ea01cc8b6808f280e04fc0954017842202e2003c07b000e00941338131002e010c01a803c802f001c133813100f6006a003c07b0016001c02180ed01d201cc05080170a92546c1ec8466802f0184072814b020a187c083400780f6005c025807b00c2002c2e685cb01b601cc024843b012a01843e8861f0c3603f405d85490ac204046ba80072a2a0e1200bc07b003601ec030800b0b96173400b80db009301cc7fa9032802f154c00b80491bf2050496e401780f6005c0198072810303d4040401780f602542a9800b00e6076c00b86130862056a00bc09500c2051400b87d10c3602ea00bc441002e0e44044414581ca04a622080288177030c11680ba80f700a403d812907ba023c0a28140825301ec0a883e30251054603d808f028a04a6b36807280f70e1c0128129257201ea0a3cff50051036e0bf80da828b137c0394141acde01ca09bc087003a07f403f412982a2273a087c0dd008902c60878128800b02c40024135871a00a2015c66d005504ce014843112465442097c495005104b620b811c807700cc07d854d22f600ec8bb4075846202ba004c00900e90176004805c824b002418540db8012170a060c009194d02de004890a816700241a740af80123162051c00918b9019e00489ea80b70024597403780123192012c117006e009425c84bd096a019a01bc3e70a9e176431a8037014604c201bc0af00f50096012803700b604f403d405b804a153c02d80372066165c051c207028e0074046807f0812021a033c0b70031009601b80a30aae016c30b82070422051c046807f003a021c030802500cd028e01b801a80b710f40518131006e011c05980db0036016c82540b3804606fc06040a3826200dc03d8037027a0fa201bc3e507ce028c0598267026203a409780368247002462d40a3824603a4051412387b20f946be84c481e303c40224083810600a2090c3a3005102a6054807c823b4ba4014407d80123182014c0290239009e21d84df004e01f208ec00918ad011e0048046810b002404240038012000a08dc009188d)) (q (ReplayFast.packedGroup 4 0x1ba010c62700dd007600680748037068408a40198c2e5b4200bc61707ad00360068147001d004e07a8044801f006c039400180022a6a005c001133500260008aac800b00045304003805a00060058003001200040098011004a0012005c003000200c2004c00100460024007800b0002000c009805f015247343e388392a5a02ba007c003000213cc00480390022005c00f80fb00f2000c00880a900660004073804109be004c8ea806b001d005e0008022801f019c900805a8013000400184f30026017c01c8103006a0016060802a8003000c00081a7001202a4002801300b6019c0b28017001e465400f4017800600040d380090026019c002805b015246bc01b4009800604a400081a7000a004c00894fb003e016c03380092c7500560978048801f000c00081a7000a004c02d800301f6192447f87c320424ef4195811f007500060018129000a004c00b84d500b602bc2748015003e0004007800b010600f4033400f80ca000c00993110152193c058808300cd00060028017003a003c000802100de004c00180af025e015409a800708363bf2007c0030032003c00f40198036002c0548019007e011c2bb80f7017a004c00180af0b9204bc0138007294a0eb420d80550c4e0e241ff8812804f000c097804900a204d40138028803b) (q (ReplayFast.packedGroup 3 0x105c36480ef000e005c00a4001803a000c0068019000a006c00e8003001a0064002874301520044004947d09ae009401580b305a6002c052800101e60eaa00dc1a70056002a006c01d004a1b2403080210036151400680290b6a016400e8063004604b463e4021822a007400d8573004a105c010401b803a009c35286492b4a20f4893802e8033006400d80448033006400e402180422064893802c804f045426b8063015239743f190cd004d00be0168114802f153c00b8029023900b60b8806e80570e54037401984e601ba006c00d003201ba00bc01700dd00a6037800d2895009ea82806e804b172403740238836) (ReplayFast.packedGroup 1 0x130002000c3c9812f00070454001800f01e20162000c001003d000e031801c800300340008417025e141c00e802500c2007400680010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31727 : (runProg 6 (evenMask 217) (s31727,get4 s31727 0) p31727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h36 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s31727 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1004,(R Z4982 u36 36),Z1004,Z1004⟩,⟨Z2020,(R (R Z5427 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2816,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z184 72),Z4116,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1304,(R Z5081 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R (R Z5569 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),Z7280,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,(R Z5187 u78 78),Z1432,Z1432⟩,⟨Z2483,(R Z5758 u36 36),Z2483,Z2483⟩,⟨(R Z3262 u128 128),(R Z7390 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1778 u106 106),(R Z5284 u36 36),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R Z2654 u36 36),(R Z6310 u92 92),(R Z2654 u36 36),(R Z2654 u36 36)⟩,⟨Z3572,(R (R Z7729 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u93 93),Z5013,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R Z2071 u8 8) u36 36),(R Z5477 u36 36),(R (R Z2071 u8 8) u36 36),(R (R Z2071 u8 8) u36 36)⟩,⟨(R Z2861 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z244,(R (R Z4156 u36 36) u78 78),Z244,Z244⟩,⟨Z1338,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1338,Z1338⟩,⟨(R u45 Z2300 45),Z5596,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),(R Z7309 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4410 u23 23) u87 87),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5214,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2513 113),Z5787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z7451 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u72 Z812 72),(R Z4911 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1885,Z5314,Z1885,Z1885⟩,⟨Z2678,(R (R Z6769 u16 16) u92 92),Z2678,Z2678⟩,⟨Z3632,(R Z7777 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),Z5033,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u72 Z2093 72),(R (R Z5518 u23 23) u87 87),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u113 Z2928 113),(R Z7180 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4216,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1361,(R Z5133 u78 78),Z1361,Z1361⟩,⟨(R u109 Z2326 109),Z5647,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3139 109),(R (R Z7343 u16 16) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4496,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,Z5235,Z1604,Z1604⟩,⟨(R u49 Z2531 49),(R Z5811 u36 36),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,(R (R Z7500 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z905,Z4933,Z905,Z905⟩,⟨Z1944,Z5350,Z1944,Z1944⟩,⟨(R u113 Z2726 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3696,(R (R Z7807 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4068 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u43 Z2221 43),(R (R Z5548 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2979,(R Z7238 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4276,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1416,(R (R Z5163 u36 36) u78 78),Z1416,Z1416⟩,⟨(R u109 Z2363 109),(R Z5679 u36 36),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4596 u36 36),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5255,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2602 113),Z5866,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R Z7601 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z960,Z4962,Z960,Z960⟩,⟨Z1985,Z5394,Z1985,Z1985⟩,⟨Z2774,(R Z6928 u16 16),Z2774,Z2774⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1021 88),Z4987,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2038,Z5431,Z2038,Z2038⟩,⟨Z2827,(R Z7005 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z194,(R Z4126 u78 78),Z194,Z194⟩,⟨Z1309,(R Z5090 u78 78),Z1309,Z1309⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z5579 u23 23) u87 87),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R u107 Z3037 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z459,(R (R Z4376 u23 23) u87 87),Z459,Z459⟩,⟨(R u29 Z1477 29),(R Z5191 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),Z5763,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z751,Z4718,Z751,Z751⟩,⟨Z1784,Z5291,Z1784,Z1784⟩,⟨Z2664,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2664,Z2664⟩,⟨Z3585,(R (R Z7739 u30 30) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5018,Z1102,Z1102⟩,⟨Z2080,Z5499,Z2080,Z2080⟩,⟨Z2867,(R Z7098 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z268 u8 8),(R Z4176 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1342,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u45 Z2311 45),Z5615,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3102 u92 92),(R Z7315 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4420 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1571 u78 78),Z5221,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2517 113),(R Z5792 u36 36),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3380,(R Z7456 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z822,(R Z4918 u78 78),Z822,Z822⟩,⟨Z1889,(R (R (R Z5331 u23 23) u36 36) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2687 49),(R Z6777 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3639,(R Z7783 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),Z5041,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5524 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7185 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z330 72),Z4224,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1383,(R (R Z5148 u36 36) u78 78),Z1383,Z1383⟩,⟨(R u45 (R u42 Z2330 42) 45),Z5664,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3158,(R Z7348 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z565,(R Z4554 u36 36),Z565,Z565⟩,⟨(R (R Z1619 u87 87) u93 93),Z5240,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z5816 u36 36),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z922,(R (R Z4938 u23 23) u87 87),Z922,Z922⟩,⟨Z1953,Z5374,Z1953,Z1953⟩,⟨Z2748,(R Z6907 u92 92),Z2748,Z2748⟩,⟨Z3713,(R (R Z7822 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4074,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5064 u36 36) u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u43 (R Z2225 u41 41) 43),(R (R (R Z5554 u23 23) u36 36) u87 87),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨Z2990,(R (R Z7247 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4295,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1420,(R Z5168 u78 78),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5686,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R (R Z7368 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4612 u36 36),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 Z1665 88),Z5269,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R (R Z7631 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4967 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1989,Z5410,Z1989,Z1989⟩,⟨Z2778,(R Z6937 u30 30),Z2778,Z2778⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),Z4992,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2046,Z5439,Z2046,Z2046⟩,⟨(R Z2836 u87 87),(R (R Z7026 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z5097 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2249 43),(R (R Z5583 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R (R Z7298 u16 16) u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u42 Z475 42),(R (R (R Z4388 u23 23) u36 36) u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5196,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u49 Z2505 49),Z5770,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,(R Z7414 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z773,Z4728,Z773,Z773⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨Z2670,Z6724,Z2670,Z2670⟩,⟨Z3596,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R Z5022 u36 36),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u72 Z2084 72),Z5505,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u88 Z2873 88),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4188 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1352,(R Z5117 u78 78),Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R Z5622 u36 36),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7321 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4452,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1576 29),(R (R (R Z5226 u23 23) u36 36) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2522,(R Z5797 u36 36),Z2522,Z2522⟩,⟨Z3388,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1913,(R (R Z5336 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2708 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,(R Z7788 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4050 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z5050,Z1140,Z1140⟩,⟨(R u42 Z2175 42),(R (R Z5529 u23 23) u87 87),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2959,(R Z7192 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u87 87),Z4240,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),(R Z5153 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z5670,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4576,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1623 u87 87),Z5245,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2555 113),Z5834,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,Z7584,Z3465,Z3465⟩⟩,⟨⟨Z931,(R Z4943 u36 36),Z931,Z931⟩,⟨Z1962,Z5381,Z1962,Z1962⟩,⟨Z2755,(R Z6917 u16 16),Z2755,Z2755⟩,⟨Z3719,(R (R Z7845 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4086 u36 36),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1266 29),(R Z5070 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2229 107),(R (R Z5559 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2997 u106 106),(R Z7253 u92 92),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z397 72),Z4308,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1424,(R Z5174 u78 78),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5701,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4636,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5275,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6068 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R Z7695 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z989,(R (R Z4972 u23 23) u87 87),Z989,Z989⟩,⟨Z1993,Z5417,Z1993,Z1993⟩,⟨Z2783,(R (R Z6958 u64 64) u128 128),Z2783,Z2783⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1065 u23 23),Z4999,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,Z5449,Z2051,Z2051⟩,⟨Z2841,(R (R Z7035 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z231 65),(R Z4142 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1323,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨(R u107 Z2275 107),Z5588,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3074 u64 64),(R Z7303 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z488,(R (R Z4403 u23 23) u87 87),Z488,Z488⟩,⟨Z1556,Z5207,Z1556,Z1556⟩,⟨(R u113 Z2509 113),Z5783,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨(R u72 Z808 72),(R Z4906 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1879,Z5310,Z1879,Z1879⟩,⟨Z2674,(R Z6764 u16 16),Z2674,Z2674⟩,⟨Z3616,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5027 u36 36),Z1127,Z1127⟩,⟨Z2089,(R (R Z5513 u23 23) u87 87),Z2089,Z2089⟩,⟨(R u88 Z2885 88),(R Z7175 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u72 Z289 72),Z4204,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1356 u92 92),(R Z5128 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z5629,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7327 u16 16),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u107 Z547 107),Z4474,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1584 29),(R (R Z5231 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2527 49),(R Z5801 u36 36),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,(R (R Z7482 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4927,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),Z5342,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R Z6852 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3682,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5054,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u42 (R Z2180 u41 41) 42),(R (R Z5543 u23 23) u87 87),(R u42 (R Z2180 u41 41) 42),(R u42 (R Z2180 u41 41) 42)⟩,⟨(R u42 Z2966 42),(R (R Z7214 u64 64) u128 128),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4250,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1411 u92 92),(R (R Z5157 u36 36) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2338 45),(R Z5675 u36 36),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3193,(R (R Z7358 u16 16) u92 92),Z3193,Z3193⟩⟩,⟨⟨Z613,Z4584,Z613,Z613⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5250,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),Z5852,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z944,Z4954,Z944,Z944⟩,⟨Z1976,(R Z5386 u36 36),Z1976,Z1976⟩,⟨Z2763,(R (R Z6922 u16 16) u92 92),Z2763,Z2763⟩,Z3737⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4105,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1284,(R Z5075 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2235 107),(R (R Z5564 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3009 43),(R Z7263 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z406,Z4320,Z406,Z406⟩,⟨Z1428,(R Z5183 u78 78),Z1428,Z1428⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5753 u36 36),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3252,(R Z7385 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R Z696 u30 30),Z4696,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,(R Z5280 u36 36),Z1731,Z1731⟩,⟨Z2650,(R Z6199 u30 30),Z2650,Z2650⟩,⟨Z3557,(R Z7703 u30 30),Z3557,Z3557⟩⟩,⟨⟨Z997,(R (R Z4977 u23 23) u87 87),Z997,Z997⟩,⟨Z2006,(R (R (R Z5422 u23 23) u36 36) u87 87),Z2006,Z2006⟩,⟨Z2795,(R Z6983 u30 30),Z2795,Z2795⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z4983,Z1005,Z1005⟩,⟨Z2021,(R (R Z5428 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2818,(R Z7002 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z185 72),Z4120,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1305 u93 93),(R Z5083 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2240 107),(R (R Z5570 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),Z7288,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R Z5188 u78 78),Z1433,Z1433⟩,⟨(R Z2484 u128 128),(R Z5759 u36 36),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3263,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,Z5288,Z1780,Z1780⟩,⟨Z2659,Z6320,Z2659,Z2659⟩,⟨Z3574,(R (R Z7732 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R (R Z1094 u87 87) u93 93),Z5014,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z2072 u8 8) u36 36),(R Z5478 u36 36),(R (R Z2072 u8 8) u36 36),(R (R Z2072 u8 8) u36 36)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7073 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z247,(R Z4160 u78 78),Z247,Z247⟩,⟨Z1339,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1339,Z1339⟩,⟨(R u45 Z2301 45),Z5597,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3099 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4412 u23 23) u87 87),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5217,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2514 113),Z5788,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z813,(R (R Z4912 u36 36) u78 78),Z813,Z813⟩,⟨Z1886,(R (R Z5327 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2679,(R (R Z6770 u16 16) u30 30),Z2679,Z2679⟩,⟨Z3633,(R Z7778 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z5034,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u72 Z2094 72),(R (R Z5519 u23 23) u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u113 Z2934 113),(R Z7182 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4218 u36 36),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1362,(R Z5135 u78 78),Z1362,Z1362⟩,⟨(R u109 Z2327 109),Z5648,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4504,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1605,Z5237,Z1605,Z1605⟩,⟨(R u49 Z2532 49),(R Z5812 u36 36),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z906,Z4934,Z906,Z906⟩,⟨Z1947,Z5351,Z1947,Z1947⟩,⟨Z2731,(R Z6892 u30 30),Z2731,Z2731⟩,⟨Z3707,(R (R Z7816 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5060 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u43 Z2222 43),(R (R Z5549 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2983,(R Z7239 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z390 72),(R Z4280 u36 36),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1417,(R (R Z5164 u36 36) u78 78),Z1417,Z1417⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5682,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3207 u128 128),(R (R Z7364 u16 16) u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z618,(R Z4604 u36 36),Z618,Z618⟩,⟨(R u88 Z1653 88),Z5256,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2603 113),Z5867,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z970,Z4963,Z970,Z970⟩,⟨Z1986,Z5395,Z1986,Z1986⟩,⟨Z2775,(R Z6930 u16 16),Z2775,Z2775⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1022 88),Z4988,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2041,Z5433,Z2041,Z2041⟩,⟨Z2830,(R Z7006 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z195 1),(R Z4128 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R (R Z5093 u36 36) u78 78),Z1310,Z1310⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z5580 u23 23) u87 87),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R u107 Z3041 107),(R Z7293 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4382 u23 23) u87 87),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u29 Z1483 29),(R Z5192 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2491 49),Z5764,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3321,(R Z7402 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z756,Z4720,Z756,Z756⟩,⟨(R u43 Z1804 43),Z5297,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2665,Z6616,Z2665,Z2665⟩,⟨Z3589,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5019,Z1105,Z1105⟩,⟨Z2081,Z5500,Z2081,Z2081⟩,⟨Z2869,(R (R Z7106 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z269 u8 8),(R Z4180 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1343,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u45 (R Z2312 u41 41) 45),Z5616,(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7316 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4430,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1572,(R (R Z5222 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z5793 u36 36),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,(R Z7457 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u72 Z823 72),(R Z4919 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1890,(R (R Z5332 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3641,(R Z7784 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R u88 Z1137 88),Z5047,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5525 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2947,(R Z7186 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z331 72),Z4234,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1397,(R Z5149 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2331 45),Z5667,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),(R Z7349 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z579,(R Z4556 u36 36),Z579,Z579⟩,⟨(R (R Z1620 u87 87) u93 93),Z5242,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),Z5828,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R (R Z7563 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z924,Z4939,Z924,Z924⟩,⟨Z1955,Z5377,Z1955,Z1955⟩,⟨Z2749,Z6913,Z2749,Z2749⟩,⟨Z3715,(R (R Z7829 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4075,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5065 u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2226 107),(R (R (R Z5556 u23 23) u36 36) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u106 106),(R (R Z7248 u30 30) u92 92),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z394 72),Z4296,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1421,(R Z5169 u78 78),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5688,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4616 u36 36),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5270,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),Z5871,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R (R Z7688 u30 30) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4969 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1990,Z5411,Z1990,Z1990⟩,⟨Z2780,Z6939,Z2780,Z2780⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z4993 u36 36),Z1031,Z1031⟩,⟨Z2047,Z5441,Z2047,Z2047⟩,⟨(R Z2837 u87 87),(R (R Z7030 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1317,(R Z5098 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2252 43),(R (R Z5584 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,(R Z7299 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z4396 u23 23) u87 87),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5199 u36 36),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u113 Z2506 113),Z5772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R (R Z7422 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z774,Z4732,Z774,Z774⟩,⟨Z1866,Z5307,Z1866,Z1866⟩,⟨Z2671,(R (R Z6730 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3613,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1123 88),(R Z5024 u36 36),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u72 Z2085 72),Z5507,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u88 Z2876 88),(R (R Z7169 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u72 Z277 72),Z4192,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R (R Z5118 u36 36) u78 78),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z5623 u36 36),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),(R (R Z7322 u16 16) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z532 43),Z4456,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1578,(R (R Z5227 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u49 Z2523 49),(R Z5798 u36 36),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3390,Z7463,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4923 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z5338 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3675,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4052 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1141,Z5051,Z1141,Z1141⟩,⟨(R u42 (R Z2176 u41 41) 42),(R (R Z5530 u23 23) u87 87),(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨(R u42 Z2962 42),(R Z7193 u30 30),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u72 Z380 72),Z4244,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1408 u92 92),(R Z5154 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z5671,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R Z3183 u30 30),(R (R Z7354 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z591 u16 16),Z4578,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5246,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),Z5836,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩,⟨⟨Z932,Z4947,Z932,Z932⟩,⟨Z1964,(R Z5382 u36 36),Z1964,Z1964⟩,⟨Z2757,(R Z6918 u16 16),Z2757,Z2757⟩,⟨Z3722,(R (R Z7848 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z176,(R Z4088 u36 36),Z176,Z176⟩,⟨(R u29 Z1267 29),(R Z5071 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2230 107),(R (R Z5561 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2998 u106 106),(R Z7255 u92 92),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4314 u23 23) u87 87),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1425,(R Z5175 u78 78),Z1425,Z1425⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,⟨Z3237,(R Z7379 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4640,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5276,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z6070,Z2628,Z2628⟩,⟨Z3525,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z991,(R (R Z4974 u23 23) u87 87),Z991,Z991⟩,⟨Z1994,(R (R Z5418 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2784,Z6960,Z2784,Z2784⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5000,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2052,Z5453,Z2052,Z2052⟩,⟨Z2843,(R Z7037 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),(R Z4144 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨(R u107 Z2276 107),(R Z5589 u36 36),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3075 u64 64),(R Z7305 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4404 u23 23) u87 87),Z499,Z499⟩,⟨Z1558,(R (R Z5208 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u113 Z2510 113),Z5784,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,Z7442,Z3353,Z3353⟩⟩,⟨⟨Z809,(R (R (R Z4907 u23 23) u78 78) u87 87),Z809,Z809⟩,⟨Z1880,Z5311,Z1880,Z1880⟩,⟨Z2675,(R Z6765 u16 16),Z2675,Z2675⟩,⟨Z3618,(R Z7770 u30 30),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5028 u36 36),Z1129,Z1129⟩,⟨(R u72 Z2090 72),(R (R Z5514 u23 23) u87 87),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R Z2887 u128 128),(R Z7177 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4206,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5129 u36 36) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2323 109),Z5630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7328 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u107 Z548 107),Z4476,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1585 29),(R (R Z5232 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2528 49),(R Z5807 u36 36),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R (R Z7485 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4928 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),(R Z5343 u36 36),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3684,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1240 88),Z5055,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2212 43),(R (R Z5544 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2968,Z7216,Z2968,Z2968⟩⟩,⟨⟨(R u72 Z386 72),Z4252,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1412,(R (R Z5158 u36 36) u78 78),Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R Z5676 u36 36),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,(R (R Z7360 u16 16) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R Z614 u92 92),Z4586,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5251,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2578 49),Z5863,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7598 u30 30),Z3493,Z3493⟩⟩,⟨⟨Z945,(R Z4957 u36 36),Z945,Z945⟩,⟨Z1979,(R Z5388 u36 36),Z1979,Z1979⟩,⟨Z2768,(R (R Z6923 u16 16) u30 30),Z2768,Z2768⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4107,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1296,(R Z5076 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2236 107),(R (R Z5565 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4336 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,(R Z5184 u78 78),Z1429,Z1429⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5754 u36 36),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3258 u128 128),(R Z7386 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4700,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1754 u36 36),(R Z5281 u36 36),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R Z2651 u36 36),(R (R Z6258 u16 16) u30 30),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3560,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨Z998,(R (R Z4978 u23 23) u87 87),Z998,Z998⟩,⟨Z2008,(R (R Z5423 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2804,Z6988,Z2804,Z2804⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z4984,Z1009,Z1009⟩,⟨Z2028,(R (R Z5429 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2819,(R Z7003 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z186 72),(R Z4122 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1306 u93 93),(R Z5085 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2241 107),(R (R Z5577 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4370 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1437,(R Z5189 u78 78),Z1437,Z1437⟩,⟨(R Z2485 u128 128),(R Z5760 u36 36),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3317,(R Z7393 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z749 u16 16),Z4712,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1781 u106 106),Z5289,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2662,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2662,Z2662⟩,⟨Z3579,(R (R Z7733 u30 30) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨Z2076,(R Z5480 u36 36),Z2076,Z2076⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z256,(R Z4172 u78 78),Z256,Z256⟩,⟨Z1340,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1340,Z1340⟩,⟨(R u45 Z2309 45),Z5609,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7311 u16 16) u30 30),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4414 u23 23) u87 87),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5218,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R Z5789 u36 36),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R Z7454 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z820 72),(R Z4916 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1887,(R (R Z5328 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2680,(R Z6774 u16 16),Z2680,Z2680⟩,⟨Z3635,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z5035,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u72 Z2095 72),(R (R Z5520 u23 23) u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2937 113),(R Z7183 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4220 u36 36),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1381,(R Z5136 u78 78),Z1381,Z1381⟩,⟨(R u109 Z2328 109),Z5651,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),(R Z7345 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4508,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,(R Z5238 u36 36),Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R Z5814 u36 36),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,(R Z7532 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z907,Z4935,Z907,Z907⟩,⟨Z1949,Z5358,Z1949,Z1949⟩,⟨Z2734,(R Z6901 u16 16),Z2734,Z2734⟩,⟨Z3708,(R (R Z7817 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨(R u88 Z1245 88),(R Z5061 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u43 Z2223 43),(R (R Z5550 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2985,Z7244,Z2985,Z2985⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4293,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1418,(R Z5165 u78 78),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5684,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3208 u128 128),(R (R Z7365 u16 16) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4608 u36 36),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1654,Z5257,Z1654,Z1654⟩,⟨(R u113 Z2604 113),Z5868,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R Z7622 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z971,Z4965,Z971,Z971⟩,⟨Z1987,Z5396,Z1987,Z1987⟩,⟨Z2776,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2776,Z2776⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z4989,Z1025,Z1025⟩,⟨Z2043,Z5435,Z2043,Z2043⟩,⟨Z2834,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z200 1),(R Z4130 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,(R Z5094 u78 78),Z1311,Z1311⟩,⟨(R u43 (R u42 Z2246 42) 43),(R (R Z5581 u23 23) u87 87),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u107 Z3042 107),(R Z7294 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z471,(R (R Z4384 u23 23) u87 87),Z471,Z471⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5194 u23 23) u87 87),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u49 Z2495 49),Z5765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3322,(R (R Z7410 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z764,Z4722,Z764,Z764⟩,⟨(R u107 Z1815 107),Z5303,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,(R (R Z6628 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3591,(R Z7742 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R u72 Z2082 72),Z5502,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u88 Z2870 88),(R Z7140 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4184 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1350,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u109 Z2313 109),(R Z5620 u36 36),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7318 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z528 43),Z4432,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u29 Z1573 29),(R (R Z5223 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2519 113),(R Z5794 u36 36),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3384,(R Z7458 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R Z826 u78 78),(R Z4920 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),(R (R Z5333 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6785,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3665,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5048,Z1138,Z1138⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5527 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u42 Z2952 42),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u72 Z333 72),Z4236,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1398,(R Z5150 u78 78),Z1398,Z1398⟩,⟨(R u45 Z2332 45),Z5668,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7351 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4560,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1621 u93 93),Z5243,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2553 113),Z5832,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7578 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z926,Z4940,Z926,Z926⟩,⟨Z1956,Z5378,Z1956,Z1956⟩,⟨Z2750,Z6915,Z2750,Z2750⟩,⟨Z3716,Z7838,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4076,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1254,(R Z5068 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R (R (R Z5557 u23 23) u36 36) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2995 u106 106),(R Z7250 u92 92),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4298,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1422,(R Z5170 u78 78),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5699,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7373 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4620 u36 36),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,Z5273,Z1678,Z1678⟩,⟨(R u113 Z2614 113),Z5872,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R Z7689 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z986,(R (R (R Z4970 u23 23) u36 36) u87 87),Z986,Z986⟩,⟨Z1991,Z5414,Z1991,Z1991⟩,⟨Z2781,(R (R Z6945 u64 64) u128 128),Z2781,Z2781⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),Z4994,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2048,Z5442,Z2048,Z2048⟩,⟨(R Z2838 u87 87),Z7032,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4138 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1321,(R Z5099 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2273 107),(R (R Z5585 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,(R Z7301 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4401 u23 23) u87 87),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5204,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2507 113),Z5780,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7434 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z775,(R Z4904 u78 78),Z775,Z775⟩,⟨Z1869,Z5308,Z1869,Z1869⟩,⟨Z2672,(R Z6732 u16 16),Z2672,Z2672⟩,⟨Z3614,(R Z7764 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1124 88),(R Z5025 u36 36),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2086,(R (R Z5509 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u88 Z2879 88),(R Z7173 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4200 u23 23) u87 87),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1354 u92 92),(R Z5124 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5624 u36 36),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7323 u16 16) u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u107 Z542 107),Z4460,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1579,(R (R Z5228 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u49 Z2525 49),(R Z5799 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3401,(R (R Z7467 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4924,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),(R (R Z5339 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,(R Z7791 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z5052,Z1146,Z1146⟩,⟨(R u42 (R Z2177 u41 41) 42),(R (R Z5531 u23 23) u87 87),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨(R u42 Z2963 42),Z7200,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4246,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1409 u92 92),(R Z5155 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z5672 u36 36),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7356 u16 16) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z602,Z4580,Z602,Z602⟩,⟨Z1625,Z5248,Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z5837,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R (R Z7587 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z933,(R (R Z4952 u23 23) u87 87),Z933,Z933⟩,⟨Z1967,(R Z5383 u36 36),Z1967,Z1967⟩,⟨Z2759,(R Z6919 u16 16),Z2759,Z2759⟩,⟨Z3733,(R (R Z7850 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z177,Z4092,Z177,Z177⟩,⟨Z1278,(R Z5072 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2233 107),(R (R Z5562 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z4316 u23 23) u87 87),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1426,(R Z5176 u78 78),Z1426,Z1426⟩,⟨(R Z2457 u16 16),Z5705,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3248,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4644,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5277 u36 36),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,Z6072,Z2633,Z2633⟩,⟨Z3531,(R Z7697 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z992,(R (R Z4975 u23 23) u87 87),Z992,Z992⟩,⟨Z1995,(R (R Z5419 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2786,(R Z6962 u30 30),Z2786,Z2786⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5001,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2057,(R Z5473 u36 36),Z2057,Z2057⟩,⟨Z2846,(R Z7054 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z237 65),(R Z4150 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1328 u30 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2277 107),Z5593,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3076,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4406 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1560,Z5210,Z1560,Z1560⟩,⟨(R u113 Z2511 113),Z5785,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R (R Z7443 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z810,(R Z4908 u78 78),Z810,Z810⟩,⟨Z1882,Z5312,Z1882,Z1882⟩,⟨Z2676,(R Z6766 u16 16),Z2676,Z2676⟩,⟨Z3619,(R Z7772 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,Z5031,Z1130,Z1130⟩,⟨(R u72 Z2091 72),(R (R Z5516 u23 23) u87 87),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u49 Z2902 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z300,Z4208,Z300,Z300⟩,⟨(R Z1359 u92 92),(R Z5130 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z5644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3134 109),(R Z7330 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4484,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1588 29),(R (R Z5233 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2529 49),(R Z5808 u36 36),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R (R Z7487 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4930,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,Z5348,Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6858,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3686,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4066 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5056,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u43 Z2213 43),(R (R Z5546 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2973,(R Z7217 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z4258 u23 23) u87 87),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1414,(R (R Z5161 u36 36) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2357 109),(R Z5677 u36 36),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3203,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u92 92),Z4588,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5253,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),Z5864,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7599 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R Z958 u23 23),Z4958,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1981,(R Z5389 u36 36),Z1981,Z1981⟩,⟨Z2769,(R Z6925 u16 16),Z2769,Z2769⟩,Z3741⟩⟩,⟨⟨⟨Z181,Z4108,Z181,Z181⟩,⟨(R Z1301 u93 93),(R Z5078 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2237 107),(R (R Z5567 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3016 43),(R (R Z7271 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z429 u41 41),Z4340,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1430,(R Z5185 u78 78),Z1430,Z1430⟩,⟨Z2479,(R Z5756 u36 36),Z2479,Z2479⟩,⟨(R Z3260 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z724,Z4702,Z724,Z724⟩,⟨Z1769,(R Z5282 u36 36),Z1769,Z1769⟩,⟨(R Z2652 u36 36),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2652 u36 36),(R Z2652 u36 36)⟩,⟨Z3564,(R (R Z7711 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z999,Z4979,Z999,Z999⟩,⟨Z2017,(R (R Z5424 u23 23) u87 87),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R (R Z6991 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),Z4986,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2032,(R (R Z5430 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2821,(R Z7004 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z187,(R Z4124 u78 78),Z187,Z187⟩,⟨Z1307,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨Z2242,(R (R Z5578 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u107 Z3035 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z455,(R (R Z4372 u23 23) u87 87),Z455,Z455⟩,⟨Z1439,(R Z5190 u78 78),Z1439,Z1439⟩,⟨(R Z2486 u128 128),Z5761,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3318,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z750,Z4716,Z750,Z750⟩,⟨(R Z1782 u106 106),Z5290,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2663,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3581,(R (R Z7737 u30 30) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5017,Z1101,Z1101⟩,⟨(R u72 Z2079 72),Z5484,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7086 u30 30),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z267,(R Z4174 u78 78),Z267,Z267⟩,⟨Z1341,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨(R u45 Z2310 45),Z5614,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7314 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4416 u23 23) u87 87),Z512,Z512⟩,⟨(R (R Z1570 u78 78) u93 93),Z5219,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z5791 u36 36),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,(R Z7455 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u72 Z821 72),(R Z4917 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1888,(R (R Z5330 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z6775 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3637,(R Z7782 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),Z5040,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2096,(R (R Z5522 u23 23) u87 87),Z2096,Z2096⟩,⟨Z2942,(R Z7184 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z328 72),Z4222,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1382,(R Z5137 u78 78),Z1382,Z1382⟩,⟨Z2329,(R Z5663 u36 36),Z2329,Z2329⟩,⟨(R Z3153 u93 93),(R Z7347 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z559,Z4512,Z559,Z559⟩,⟨Z1617,Z5239,Z1617,Z1617⟩,⟨(R u113 Z2550 113),(R Z5815 u36 36),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,(R Z7535 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z908,Z4936,Z908,Z908⟩,⟨Z1950,(R Z5373 u36 36),Z1950,Z1950⟩,⟨Z2736,Z6906,Z2736,Z2736⟩,⟨Z3710,Z7819,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4073,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5063 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u43 Z2224 43),(R (R (R Z5551 u23 23) u36 36) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2987,Z7246,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z392 72),Z4294,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1419,(R Z5167 u78 78),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5685,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3210 u128 128),(R (R Z7366 u16 16) u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4610 u36 36),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 Z1659 88),(R Z5268 u36 36),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2605 113),Z5869,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R (R Z7629 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4966 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1988,Z5409,Z1988,Z1988⟩,⟨Z2777,Z6935,Z2777,Z2777⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),Z4990,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2044,Z5438,Z2044,Z2044⟩,⟨(R Z2835 u87 87),(R (R Z7021 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4132 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1315,(R Z5095 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2248 43),(R (R Z5582 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z4386 u23 23) u36 36) u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5195,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u49 Z2496 49),Z5766,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨Z772,Z4724,Z772,Z772⟩,⟨(R u107 Z1828 107),Z5305,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2669,(R Z6715 u16 16),Z2669,Z2669⟩,⟨Z3595,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5021 u36 36),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨Z2872,(R Z7141 u30 30),Z2872,Z2872⟩⟩,⟨⟨Z272,(R Z4186 u78 78),Z272,Z272⟩,⟨Z1351,(R Z5115 u78 78),Z1351,Z1351⟩,⟨(R u109 Z2314 109),(R Z5621 u36 36),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z530 43),Z4450,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1575 29),(R (R Z5225 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2521 113),(R Z5795 u36 36),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3385,(R Z7459 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1904 45),(R (R Z5335 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2700 49),Z6786,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3671,(R Z7787 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z5049,Z1139,Z1139⟩,⟨(R u42 Z2174 42),(R (R Z5528 u23 23) u87 87),(R u42 Z2174 42),(R u42 Z2174 42)⟩,⟨(R u42 Z2958 42),Z7191,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u72 Z335 72),Z4238,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1399,(R Z5152 u78 78),Z1399,Z1399⟩,⟨(R u45 Z2333 45),Z5669,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5244,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),Z5833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z7579 u30 30),Z3462,Z3462⟩⟩,⟨⟨Z930,Z4942,Z930,Z930⟩,⟨Z1959,Z5379,Z1959,Z1959⟩,⟨Z2754,(R (R Z6916 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3718,(R (R Z7839 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4084,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1255 29),(R Z5069 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2228 107),(R (R (R Z5558 u23 23) u36 36) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2996 u106 106),(R Z7251 u92 92),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4304,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1423,(R Z5171 u78 78),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5700,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7374 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4632,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5274,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6066 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R Z7693 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4971 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1992,Z5415,Z1992,Z1992⟩,⟨Z2782,(R Z6950 u30 30),Z2782,Z2782⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),Z4997,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2049,(R Z5445 u36 36),Z2049,Z2049⟩,⟨Z2840,(R (R Z7033 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),(R Z4140 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R Z5101 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2274 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3073 u64 64),(R Z7302 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z480,(R (R Z4402 u23 23) u87 87),Z480,Z480⟩,⟨(R u29 Z1492 29),Z5206,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u113 Z2508 113),Z5781,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R Z7435 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z776,(R Z4905 u78 78),Z776,Z776⟩,⟨Z1875,Z5309,Z1875,Z1875⟩,⟨Z2673,(R Z6748 u16 16),Z2673,Z2673⟩,⟨Z3615,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1125 88),(R Z5026 u36 36),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u72 Z2088 72),(R (R Z5511 u23 23) u87 87),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u88 Z2882 88),(R Z7174 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u72 Z286 72),Z4202,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1355 u92 92),(R Z5126 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z5628,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7325 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u107 Z545 107),Z4464,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,(R (R Z5230 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u49 Z2526 49),(R Z5800 u36 36),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,(R (R Z7478 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4925,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),Z5340,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R Z6850 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7792 u30 30),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1238 88),Z5053,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u42 (R Z2178 u41 41) 42),(R (R (R Z5542 u23 23) u36 36) u87 87),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨(R u42 Z2965 42),(R (R Z7201 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u72 Z384 72),Z4248,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1410 u92 92),(R Z5156 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2337 45),(R Z5673 u36 36),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3191,(R (R Z7357 u16 16) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R Z612 u92 92),Z4582,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5249 u36 36),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2558 113),Z5849,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R Z7595 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z934,Z4953,Z934,Z934⟩,⟨Z1975,(R Z5385 u36 36),Z1975,Z1975⟩,⟨Z2762,(R Z6921 u16 16),Z2762,Z2762⟩,⟨Z3735,(R (R Z7851 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4104,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1283,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1283,Z1283⟩,⟨(R u107 Z2234 107),(R (R Z5563 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),(R Z7261 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z401 72),Z4318,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1427,(R Z5177 u78 78),Z1427,Z1427⟩,⟨(R (R Z2458 u16 16) u64 64),Z5707,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3250,(R Z7383 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4648,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5278 u36 36),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2646,Z6174,Z2646,Z2646⟩,⟨Z3553,(R Z7701 u30 30),Z3553,Z3553⟩⟩,⟨⟨Z993,(R (R Z4976 u23 23) u87 87),Z993,Z993⟩,⟨Z1996,(R (R Z5421 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2787,(R (R Z6970 u64 64) u128 128),Z2787,Z2787⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1091 u87 87),(R Z5012 u36 36),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2063,(R Z5476 u36 36),Z2063,Z2063⟩,⟨Z2852,(R Z7066 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z239 65),(R Z4152 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u30 30),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2278 107),Z5595,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3077 u64 64),(R Z7307 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4408 u23 23) u87 87),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1563,(R Z5213 u36 36),Z1563,Z1563⟩,⟨(R u113 Z2512 113),Z5786,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z7444 u30 30) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z811 72),(R Z4909 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1884,(R (R Z5313 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2677,(R Z6768 u16 16),Z2677,Z2677⟩,⟨Z3620,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z5032,Z1131,Z1131⟩,⟨Z2092,(R (R Z5517 u23 23) u87 87),Z2092,Z2092⟩,⟨(R u49 Z2908 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z318,Z4214,Z318,Z318⟩,⟨Z1360,(R Z5131 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5646,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z554 107),Z4494,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,(R (R Z5234 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z5810 u36 36),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R (R Z7488 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨Z1943,Z5349,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3691,(R (R Z7802 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4067 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1242 88),(R Z5058 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2214 43),(R (R Z5547 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2976,Z7225,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z388 72),Z4262,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1415,(R (R Z5162 u36 36) u78 78),Z1415,Z1415⟩,⟨(R u109 Z2358 109),(R Z5678 u36 36),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4592 u36 36),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5254,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z5865,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,(R Z7600 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R Z959 u23 23),Z4961,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1982,Z5393,Z1982,Z1982⟩,⟨Z2771,(R Z6927 u16 16),Z2771,Z2771⟩,Z3756⟩⟩,⟨⟨⟨Z182,Z4112,Z182,Z182⟩,⟨(R Z1302 u93 93),(R (R Z5079 u36 36) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2238 107),(R (R Z5568 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z7279,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1431,(R Z5186 u78 78),Z1431,Z1431⟩,⟨(R Z2482 u128 128),(R Z5757 u36 36),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3261 u128 128),(R Z7388 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4704,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R Z5283 u36 36),Z1770,Z1770⟩,⟨(R Z2653 u36 36),Z6306,(R Z2653 u36 36),(R Z2653 u36 36)⟩,⟨Z3569,Z7728,Z3569,Z3569⟩⟩,⟨⟨Z1003,Z4981,Z1003,Z1003⟩,⟨Z2018,(R (R Z5426 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2815,(R (R Z6992 u30 30) u92 92),Z2815,Z2815⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31727 ok31727)
